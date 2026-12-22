module

public import PaperLib.Geometry.DiscreteConformal.EquilateralPolyhedralSurface
public import PaperLib.Geometry.DiscreteConformal.PolyhedralSurfaceEnergy

/-!
# Spoke-Laplacian Delaunay Angle Asymptotics and Kouřimská Surface Energy Convergence

This module proves spoke-Laplacian cosine-telescoping asymptotics for vertex-scaled geodesic
triangulations satisfying `GeodesicTriangulation.IsDelaunayAt`, removing the angle-convergence
hypothesis in Kouřimská's theorem, with
`[Nontrivial]` witnesses on `tetraRibbonGraph.Vertex`.

## Main declarations
- `DiscreteConformal.cos_add_cos_nonneg_of_nonneg_of_add_le_pi`
- `DiscreteConformal.GeodesicTriangulation.cos_dartOppAngle_add_nonneg_of_isDelaunayAt`
-
`DiscreteConformal.GeodesicTriangulation.kourimska_dartCornerAngle_of_tendsto_atTop_of_isDelaunayAt`
- `DiscreteConformal.GeodesicTriangulation.kourimska_dartCornerAngle_tendsto_of_isDelaunayAt`
- `DiscreteConformal.GeodesicTriangulation.kourimska_sum_faceEnergy_tendsto_of_isDelaunayAt`
- `DiscreteConformal.exists_divergent_isDelaunayAt_tetraGeodesicTriangulation`
- `DiscreteConformal.exists_isAdmissible_not_isDelaunayAt_tetraGeodesicTriangulation`

## References

* Xu Xu, Chao Zheng, *Prescribing discrete Gaussian curvature on polyhedral surfaces*,
  arXiv:2110.12326 (2021) (source licensed under CC BY 4.0).
-/

public section
open PaperLib
noncomputable section

open Filter Metric Real Set Topology

namespace DiscreteConformal

/-! ### Part 1: Delaunay Cosine-Sum Nonnegativity and Combinatorial Helpers -/

/-- For nonnegative real angles `α, β ≥ 0` with `α + β ≤ π`, `cos α + cos β ≥ 0`. -/
theorem cos_add_cos_nonneg_of_nonneg_of_add_le_pi {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β ≤ Real.pi) : 0 ≤ Real.cos α + Real.cos β := by
  have hsub := Real.cos_le_cos_of_nonneg_of_le_pi hα (sub_le_self Real.pi hβ)
    (le_sub_iff_add_le.mpr hsum)
  rw [Real.cos_pi_sub] at hsub; linarith

private lemma fin3_add :
    (0 : Fin 3) + 1 = 1 ∧ (0 : Fin 3) + 2 = 2 ∧ (1 : Fin 3) + 1 = 2 ∧
      (1 : Fin 3) + 2 = 0 ∧ (2 : Fin 3) + 1 = 0 ∧ (2 : Fin 3) + 2 = 1 := by decide

section RibbonHelpers
variable {G : PaperLib.RibbonGraph.{0}}

private lemma vertexOf_rot_symm (d : G.D) : G.vertexOf (G.rot.symm d) = G.vertexOf d := by
  conv_rhs => rw [← G.rot.apply_symm_apply d]
  exact (G.vertexOf_rot _).symm

private lemma vertexOf_facePerm (d : G.D) : G.vertexOf (G.facePerm d) = G.vertexOf (G.edgeRev d) :=
  by rw [G.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
       vertexOf_rot_symm]

private lemma edgeRev_rot_eq_facePerm_sq (htri : G.IsTriangulation) (d : G.D) :
    G.edgeRev (G.rot d) = (G.facePerm^[2]) d := by
  have hsq : (G.facePerm^[2]) d = G.facePerm.symm d := G.facePerm.injective (by
    rw [← Function.iterate_succ_apply' G.facePerm 2 d, Equiv.apply_symm_apply]
    exact facePerm_iterate_three htri d)
  rw [hsq, ← Equiv.Perm.inv_def, G.facePerm_def, inv_inv, Equiv.Perm.mul_apply]

private lemma triCornerVert_one (d : G.D) : triCornerVert G d 1 = G.vertexOf (G.edgeRev d) := by
  rw [triCornerVert_def, triFaceDart_one, vertexOf_facePerm]

private lemma triCornerVert_two_of_isTriangulation (htri : G.IsTriangulation) (d : G.D) :
    triCornerVert G d 2 = G.vertexOf (G.edgeRev (G.rot d)) := by
  rw [triCornerVert_def, triFaceDart_two]; exact congrArg _ (edgeRev_rot_eq_facePerm_sq htri d).symm

private lemma triOppEdge_one_of_isTriangulation (htri : G.IsTriangulation) (d : G.D) :
    triOppEdge G d 1 = G.edgeOf (G.rot d) := by
  rw [triOppEdge_def, fin3_add.2.2.1, triFaceDart_two, ← G.edgeOf_edgeRev (G.rot d)]
  exact congrArg G.edgeOf (edgeRev_rot_eq_facePerm_sq htri d).symm

private lemma triOppEdge_two (d : G.D) : triOppEdge G d 2 = G.edgeOf d := by
  rw [triOppEdge_def, fin3_add.2.2.2.2.1, triFaceDart_zero]

private lemma exists_rot_iterate_eq_of_vertexOf_eq {x y : G.D}
    (hxy : G.vertexOf x = G.vertexOf y) : ∃ m : ℕ, (G.rot^[m]) x = y := by
  obtain ⟨k, hk⟩ := (Quotient.exact hxy : Equiv.Perm.SameCycle G.rot x y)
  have hnn := Int.emod_nonneg k (Int.natCast_ne_zero.mpr (orderOf_pos G.rot).ne')
  exact ⟨(k % (orderOf G.rot : ℤ)).toNat, by
    rw [← Equiv.Perm.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf, hk]⟩

private lemma triCornerVert_injective_of_no_loop (htri : G.IsTriangulation)
    (hnoloop : ∀ d : G.D, G.vertexOf (G.edgeRev d) ≠ G.vertexOf d) (d : G.D) :
    Function.Injective (triCornerVert G d) := by
  have h10 : ∀ z : G.D, triCornerVert G z 1 ≠ triCornerVert G z 0 := fun z ↦ by
    rw [triCornerVert_one, triCornerVert_zero]; exact hnoloop z
  have h21 : triCornerVert G d 2 ≠ triCornerVert G d 1 := by
    have hs := h10 (G.facePerm d); rwa [triCornerVert_facePerm htri d] at hs
  have h02 : triCornerVert G d 0 ≠ triCornerVert G d 2 := by
    have hs := h10 (G.facePerm (G.facePerm d))
    rwa [triCornerVert_facePerm htri (G.facePerm d), Function.comp_apply, Function.comp_apply,
      triCornerVert_facePerm htri d] at hs
  have hd10 := h10 d; intro i j hij; fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
end RibbonHelpers

private lemma cos_vertexScalingAngle_eq {l u : Fin 3 → ℝ}
    (hu : IsVertexScalingAdmissible l u) (i : Fin 3) :
    Real.cos (vertexScalingAngle l u i) =
      ((l (i + 1) * Real.exp ((u (i + 1 + 1) + u (i + 1 + 2)) / 2)) ^ 2 +
        (l (i + 2) * Real.exp ((u (i + 2 + 1) + u (i + 2 + 2)) / 2)) ^ 2 -
        (l i * Real.exp ((u (i + 1) + u (i + 2)) / 2)) ^ 2) /
      (2 * (l (i + 1) * Real.exp ((u (i + 1 + 1) + u (i + 1 + 2)) / 2)) *
        (l (i + 2) * Real.exp ((u (i + 2 + 1) + u (i + 2 + 2)) / 2))) := by
  have hnn : ∀ k : Fin 3, 0 ≤ l k := fun k ↦ ((isVertexScalingAdmissible_iff.mp hu).1 k).le
  have harc := euclidAngle_eq_arccos (isVertexScalingAdmissible_iff.mp hu).2 i
  rw [← vertexScalingAngle_def, euclidEdgeLen_vertexScaling hnn,
    euclidEdgeLen_vertexScaling hnn, euclidEdgeLen_vertexScaling hnn] at harc
  have hpos := vertexScalingAngle_pos hu i; have hlt := vertexScalingAngle_lt_pi hu i
  rw [harc] at hpos hlt ⊢
  exact Real.cos_arccos (Real.arccos_lt_pi.mp hlt).le (Real.arccos_pos.mp hpos).le

private lemma tendsto_zero_of_bdd_mul_tendsto_zero {f g : ℕ → ℝ}
    (hf : ∃ M : ℝ, ∀ n : ℕ, |f n| ≤ M) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n ↦ f n * g n) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hf
  refine squeeze_zero_norm' (a := fun n ↦ max M 0 * |g n|) (Eventually.of_forall fun n ↦ ?_)
    (by simpa [mul_zero] using tendsto_const_nhds.mul hg.abs)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hM n).trans (le_max_left _ _)) (abs_nonneg _)

private lemma tendsto_sum_finset_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_perm_sub_eq_zero {α : Type*} (e : Equiv.Perm α) (O : Finset α)
    (he : ∀ {z}, z ∈ O → e z ∈ O) (hs : ∀ {z}, z ∈ O → e.symm z ∈ O) (f : α → ℝ) :
    (∑ z ∈ O, (f (e z) - f z)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Finset.sum_bij (fun z _ ↦ e z) (fun _ hz ↦ he hz) (fun _ _ _ _ h ↦ e.injective h)
    (fun z hz ↦ ⟨e.symm z, hs hz, e.apply_symm_apply z⟩) (fun _ _ ↦ rfl)

private lemma tendsto_spoke_cos_asymp {b R₁ R₂ S : ℕ → ℝ} {bl Rstar : ℝ}
    (hb : Tendsto b atTop (𝓝 bl)) (hbl : 0 < bl) (hR₁ : Tendsto R₁ atTop (𝓝 Rstar))
    (hRs : 0 < Rstar) (hS_pos : ∀ n, 0 < S n) (hS_inv : Tendsto (fun n ↦ (S n)⁻¹) atTop (𝓝 0))
    (hb_pos : ∀ n, 0 < b n) (hR₁_pos : ∀ n, 0 < R₁ n)
    (hδ_bdd : ∃ M : ℝ, ∀ n, |(R₁ n ^ 2 - R₂ n ^ 2) * S n| ≤ M) : Tendsto (fun n ↦
      ((b n) ^ 2 + (R₁ n * S n) ^ 2 - (R₂ n * S n) ^ 2) / (2 * b n * (R₁ n * S n)) -
        (R₁ n ^ 2 - R₂ n ^ 2) * S n / (2 * Rstar * bl)) atTop (𝓝 0) := by
  simp_rw [show ∀ n : ℕ,
      ((b n) ^ 2 + (R₁ n * S n) ^ 2 - (R₂ n * S n) ^ 2) / (2 * b n * (R₁ n * S n)) -
        (R₁ n ^ 2 - R₂ n ^ 2) * S n / (2 * Rstar * bl) = b n / (2 * R₁ n) * (S n)⁻¹ +
        ((R₁ n ^ 2 - R₂ n ^ 2) * S n) * ((2 * R₁ n * b n)⁻¹ - (2 * Rstar * bl)⁻¹) from fun n ↦ by
    have hS_ne := (hS_pos n).ne'; have hb_ne := (hb_pos n).ne'; have hR₁_ne := (hR₁_pos n).ne'
    have hRs_ne := hRs.ne'; have hbl_ne := hbl.ne'; field_simp; ring]
  have ht1 : Tendsto (fun n ↦ b n / (2 * R₁ n) * (S n)⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using (hb.div ((tendsto_const_nhds (x := (2 : ℝ))).mul hR₁)
      (by positivity)).mul hS_inv
  have ht2 : Tendsto
      (fun n ↦ ((R₁ n ^ 2 - R₂ n ^ 2) * S n) * ((2 * R₁ n * b n)⁻¹ - (2 * Rstar * bl)⁻¹))
      atTop (𝓝 0) := tendsto_zero_of_bdd_mul_tendsto_zero hδ_bdd (by
    have hinv := ((((tendsto_const_nhds (x := (2 : ℝ))).mul hR₁).mul hb).inv₀ (by positivity)).sub
      (tendsto_const_nhds (x := (2 * Rstar * bl)⁻¹))
    rwa [sub_self] at hinv)
  simpa using ht1.add ht2

private lemma cyclic_zero_mean_tendsto_zero {α : Type*} (rot : Equiv.Perm α) (O : Finset α)
    {x : α} (hxO : x ∈ O) (hrotO : ∀ {z}, z ∈ O → rot z ∈ O)
    (hrotSymmO : ∀ {z}, z ∈ O → rot.symm z ∈ O) (horbit : ∀ z ∈ O, ∃ m : ℕ, (rot^[m]) x = z)
    {wt : α → ℝ} (hwt_pos : ∀ z ∈ O, 0 < wt z) {Q h : α → ℕ → ℝ} (hh_nn : ∀ z ∈ O, ∀ n, 0 ≤ h z n)
    (herr : ∀ z ∈ O, Tendsto (fun n ↦ h z n - (Q z n - Q (rot.symm z) n)) atTop (𝓝 0))
    (hmean : ∀ n, (∑ z ∈ O, wt z * Q z n) = 0) : Tendsto (Q x) atTop (𝓝 0) := by
  let err : α → ℕ → ℝ := fun z n ↦ h z n - (Q z n - Q (rot.symm z) n)
  have hsum_h : Tendsto (fun n ↦ ∑ z ∈ O, h z n) atTop (𝓝 0) := by
    have heq_sum : ∀ n : ℕ, (∑ z ∈ O, h z n) = ∑ z ∈ O, err z n := fun n ↦ by
      simp_rw [show ∀ z : α, h z n = err z n - (Q (rot.symm z) n - Q z n) from
        fun _ ↦ by dsimp only [err]; ring]
      rw [Finset.sum_sub_distrib, sum_perm_sub_eq_zero rot.symm O hrotSymmO hrotO (Q · n), sub_zero]
    simp_rw [heq_sum]; exact tendsto_sum_finset_zero O herr
  have hh_tendsto : ∀ z ∈ O, Tendsto (h z) atTop (𝓝 0) := fun z hz ↦
    squeeze_zero (fun n ↦ hh_nn z hz n)
      (fun n ↦ Finset.single_le_sum (fun y hy ↦ hh_nn y hy n) hz) hsum_h
  have hQ_step : ∀ z ∈ O, Tendsto (fun n ↦ Q (rot z) n - Q z n) atTop (𝓝 0) := fun z hz ↦ by
    have hdiff := (hh_tendsto (rot z) (hrotO hz)).sub (herr (rot z) (hrotO hz))
    have hsimp : (fun n ↦ h (rot z) n - err (rot z) n) = fun n ↦ Q (rot z) n - Q z n := by
      ext n; dsimp only [err]; rw [rot.symm_apply_apply]; ring
    rwa [sub_zero, hsimp] at hdiff
  have hQ_sub_x : ∀ z ∈ O, Tendsto (fun n ↦ Q z n - Q x n) atTop (𝓝 0) := fun z hz ↦ by
    have hiter : ∀ m : ℕ, (rot^[m]) x ∈ O ∧
        Tendsto (fun n ↦ Q ((rot^[m]) x) n - Q x n) atTop (𝓝 0) := fun m ↦ by
      induction m with
      | zero => exact ⟨hxO, by simp⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨hrotO ih.1, by simpa [sub_add_sub_cancel] using (hQ_step _ ih.1).add ih.2⟩
    obtain ⟨m, rfl⟩ := horbit z hz; exact (hiter m).2
  let W : ℝ := ∑ z ∈ O, wt z
  have hW_pos : 0 < W := lt_of_lt_of_le (hwt_pos x hxO)
    (Finset.single_le_sum (fun z hz ↦ (hwt_pos z hz).le) hxO)
  have hQx_eq : Q x = fun n ↦ -(∑ z ∈ O, wt z * (Q z n - Q x n)) / W := funext fun n ↦ by
    have h0 : (∑ z ∈ O, wt z * (Q z n - Q x n)) + W * Q x n = 0 := by
      dsimp only [W]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (hmean n)
    exact (eq_div_iff hW_pos.ne').mpr (by linarith)
  rw [hQx_eq]
  have hnum0 : Tendsto (fun n ↦ ∑ z ∈ O, wt z * (Q z n - Q x n)) atTop (𝓝 0) :=
    tendsto_sum_finset_zero O fun z hz ↦ by
      have hm := (tendsto_const_nhds (x := wt z)).mul (hQ_sub_x z hz); rwa [mul_zero] at hm
  have hdiv := hnum0.neg.div_const W; rwa [neg_zero, zero_div] at hdiv

namespace GeodesicTriangulation
section DelaunayAsymptotics
variable {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S} {g : PolyhedralMetric S embed}

/-- Under `T.IsAdmissible u` and `T.IsDelaunayAt u`, across every dart `d : T.G.D` the sum of
cosines of `T.dartOppAngle u d` and `T.dartOppAngle u (T.G.edgeRev d)` is nonnegative. -/
theorem cos_dartOppAngle_add_nonneg_of_isDelaunayAt (T : GeodesicTriangulation g) {u : V → ℝ}
    (hu : T.IsAdmissible u) (hdel : T.IsDelaunayAt u) (d : T.G.D) :
    0 ≤ Real.cos (T.dartOppAngle u d) + Real.cos (T.dartOppAngle u (T.G.edgeRev d)) := by
  have hpos : ∀ z, 0 < T.dartOppAngle u z := fun z ↦ by
    rw [T.dartOppAngle_def, T.dartCornerAngle_def]; exact vertexScalingAngle_pos (hu.apply _) 0
  exact cos_add_cos_nonneg_of_nonneg_of_add_le_pi (hpos d).le (hpos _).le
    ((T.isDelaunayAt_def u).mp hdel d)

private lemma dartOppAngle_eq_vertexScalingAngle_two (T : GeodesicTriangulation g)
    (u : V → ℝ) (d : T.G.D) : T.dartOppAngle u d = vertexScalingAngle (T.edgeLen ∘ triOppEdge T.G d)
      (u ∘ T.vertEquiv ∘ triCornerVert T.G d) 2 := by
  rw [T.dartOppAngle_def, ← T.dartCornerAngle_triFaceDart, triFaceDart_two]; rfl

private lemma dartOppAngle_edgeRev_rot_eq_vertexScalingAngle_one (T : GeodesicTriangulation g)
    (u : V → ℝ) (d : T.G.D) : T.dartOppAngle u (T.G.edgeRev (T.G.rot d)) =
      vertexScalingAngle (T.edgeLen ∘ triOppEdge T.G d)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G d) 1 := by
  have hfp4 : (T.G.facePerm^[2]) ((T.G.facePerm^[2]) d) = T.G.facePerm d := by
    calc (T.G.facePerm^[2]) ((T.G.facePerm^[2]) d)
        = T.G.facePerm ((T.G.facePerm^[3]) d) := by simp [Function.iterate_succ_apply]
      _ = T.G.facePerm d := by rw [facePerm_iterate_three T.htri]
  rw [T.dartOppAngle_def, edgeRev_rot_eq_facePerm_sq T.htri, hfp4, ← triFaceDart_one,
    T.dartCornerAngle_triFaceDart]

private lemma dartCornerAngle_limits_of_cos_dartOppAngle_zero (T : GeodesicTriangulation g)
    {w : ℕ → V → ℝ} (hw : ∀ n, T.IsAdmissible (w n)) {x : T.G.D}
    (hx : Tendsto (fun n ↦ w n (T.vertEquiv (T.G.vertexOf x))) atTop atTop)
    (hc₁_ex : ∃ c₁ : ℝ, Tendsto (fun n ↦ w n (T.vertEquiv (T.G.vertexOf (T.G.edgeRev x))))
      atTop (𝓝 c₁))
    (hc₂_ex : ∃ c₂ : ℝ, Tendsto (fun n ↦ w n (T.vertEquiv (T.G.vertexOf (T.G.edgeRev (T.G.rot x)))))
      atTop (𝓝 c₂))
    (hcos : Tendsto (fun n ↦ Real.cos (T.dartOppAngle (w n) x)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ T.dartCornerAngle (w n) x) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ T.dartCornerAngle (w n) (T.G.facePerm x)) atTop (𝓝 (Real.pi / 2)) ∧
      Tendsto (fun n ↦ T.dartCornerAngle (w n) ((T.G.facePerm^[2]) x))
        atTop (𝓝 (Real.pi / 2)) := by
  have hangle2 : Tendsto (fun n ↦ T.dartCornerAngle (w n) ((T.G.facePerm^[2]) x)) atTop
      (𝓝 (Real.pi / 2)) := by
    have harc := (Real.continuous_arccos.tendsto 0).comp hcos; rw [Real.arccos_zero] at harc
    refine harc.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
    rw [T.dartOppAngle_def, T.dartCornerAngle_def]
    exact Real.arccos_cos (vertexScalingAngle_pos ((hw n).apply _) 0).le
      (vertexScalingAngle_lt_pi ((hw n).apply _) 0).le
  obtain ⟨c₁, hc₁⟩ := hc₁_ex; obtain ⟨c₂, hc₂⟩ := hc₂_ex
  obtain ⟨M₁, hM₁⟩ := hc₁.bddAbove_range; obtain ⟨M₂, hM₂⟩ := hc₂.bddAbove_range
  have hle1 : ∀ n, (w n ∘ T.vertEquiv ∘ triCornerVert T.G x) (0 + 1) ≤ max M₁ M₂ := fun n ↦ by
    simp only [Function.comp_apply, zero_add, triCornerVert_one]
    exact (hM₁ ⟨n, rfl⟩).trans (le_max_left _ _)
  have hle2 : ∀ n, (w n ∘ T.vertEquiv ∘ triCornerVert T.G x) (0 + 2) ≤ max M₁ M₂ := fun n ↦ by
    simp only [Function.comp_apply, zero_add, triCornerVert_two_of_isTriangulation T.htri]
    exact (hM₂ ⟨n, rfl⟩).trans (le_max_right _ _)
  have h0_top : Tendsto (fun n ↦ (w n ∘ T.vertEquiv ∘ triCornerVert T.G x) 0) atTop atTop := by
    simpa only [Function.comp_apply, triCornerVert_zero] using hx
  have hangle0 : Tendsto (fun n ↦ T.dartCornerAngle (w n) x) atTop (𝓝 0) := by
    simpa only [T.dartCornerAngle_def] using (tendsto_vertexScalingAngle_zero_and_mul_zero_of_atTop
      (fun n ↦ (hw n).apply x) 0 hle1 hle2 h0_top).1
  refine ⟨hangle0, ?_, hangle2⟩
  have hsum_pi : ∀ n : ℕ, T.dartCornerAngle (w n) (T.G.facePerm x) =
      Real.pi - T.dartCornerAngle (w n) x - T.dartCornerAngle (w n) ((T.G.facePerm^[2]) x) :=
    fun n ↦ by
      have hpi := sum_vertexScalingAngle_eq_pi ((hw n).apply x)
      rw [Fin.sum_univ_three, ← T.dartCornerAngle_triFaceDart, ← T.dartCornerAngle_triFaceDart,
        ← T.dartCornerAngle_triFaceDart, triFaceDart_zero, triFaceDart_one, triFaceDart_two] at hpi
      change _ = Real.pi - T.dartCornerAngle (w n) x -
        T.dartCornerAngle (w n) (T.G.facePerm (T.G.facePerm x)); linarith
  simp_rw [hsum_pi]
  have hlim := ((tendsto_const_nhds (x := Real.pi)).sub hangle0).sub hangle2
  rwa [show Real.pi - 0 - Real.pi / 2 = Real.pi / 2 by ring] at hlim

/-! ### Part 2: Spoke-Laplacian Cosine Telescoping at Divergent Vertices -/

/-- Spoke-Laplacian Delaunay corner-angle limits at a divergent vertex: along an admissible
Delaunay sequence `w : ℕ → V → ℝ` satisfying Kouřimská's vertex dichotomy with at least one
convergent vertex, at every dart `x : T.G.D` whose source vertex diverges to `+∞`, the apex corner
angle converges to `0` while the two base corner angles converge to `π / 2`. -/
theorem kourimska_dartCornerAngle_of_tendsto_atTop_of_isDelaunayAt (T : GeodesicTriangulation g)
    {w : ℕ → V → ℝ} (hw : ∀ n, T.IsAdmissible (w n)) (hdel : ∀ n, T.IsDelaunayAt (w n))
    (hdich : ∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ w n v) atTop (𝓝 c)) ∨
      Tendsto (fun n ↦ w n v) atTop atTop)
    (hconv₀ : ∃ v₀ : V, ∃ c₀ : ℝ, Tendsto (fun n ↦ w n v₀) atTop (𝓝 c₀)) {x : T.G.D}
    (hx : Tendsto (fun n ↦ w n (T.vertEquiv (T.G.vertexOf x))) atTop atTop) :
    Tendsto (fun n ↦ T.dartCornerAngle (w n) x) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ T.dartCornerAngle (w n) (T.G.facePerm x)) atTop (𝓝 (Real.pi / 2)) ∧
      Tendsto (fun n ↦ T.dartCornerAngle (w n) ((T.G.facePerm^[2]) x))
        atTop (𝓝 (Real.pi / 2)) := by
  let v₀ : T.G.Vertex := T.G.vertexOf x
  let O : Finset T.G.D := Finset.univ.filter (fun z : T.G.D ↦ T.G.vertexOf z = v₀)
  have hxO : x ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
  have hrotO : ∀ {z : T.G.D}, z ∈ O → T.G.rot z ∈ O := fun {z} hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [T.G.vertexOf_rot, (Finset.mem_filter.mp hz).2]⟩
  have hrotSymmO : ∀ {z : T.G.D}, z ∈ O → T.G.rot.symm z ∈ O := fun {z} hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [vertexOf_rot_symm, (Finset.mem_filter.mp hz).2]⟩
  let S : ℕ → ℝ := fun n ↦ Real.exp (w n (T.vertEquiv v₀) / 2)
  have hS_pos : ∀ n : ℕ, 0 < S n := fun _ ↦ Real.exp_pos _
  have hS_inv : Tendsto (fun n ↦ (S n)⁻¹) atTop (𝓝 0) := by
    rw [show (fun n ↦ (S n)⁻¹) = fun n ↦ Real.exp (-w n (T.vertEquiv v₀) / 2) from
      funext fun n ↦ by dsimp only [S]; rw [neg_div, Real.exp_neg]]
    exact Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp hx).atBot_div_const two_pos)
  let R : T.G.D → ℕ → ℝ := fun z n ↦
    T.edgeLen (T.G.edgeOf z) * Real.exp (w n (T.vertEquiv (T.G.vertexOf (T.G.edgeRev z))) / 2)
  let b : T.G.D → ℕ → ℝ := fun z n ↦
    T.edgeLen (triOppEdge T.G z 0) * Real.exp ((w n (T.vertEquiv (triCornerVert T.G z 1)) +
      w n (T.vertEquiv (triCornerVert T.G z 2))) / 2)
  have hR_pos : ∀ z n, 0 < R z n := fun _ _ ↦ mul_pos (T.edgeLen_pos _) (Real.exp_pos _)
  have hb_pos : ∀ z n, 0 < b z n := fun _ _ ↦ mul_pos (T.edgeLen_pos _) (Real.exp_pos _)
  have hlen1 : ∀ z ∈ O, ∀ n : ℕ, T.edgeLen (triOppEdge T.G z 1) *
      Real.exp ((w n (T.vertEquiv (triCornerVert T.G z 2)) +
        w n (T.vertEquiv (triCornerVert T.G z 0))) / 2) = R (T.G.rot z) n * S n := fun z hz n ↦ by
    rw [triOppEdge_one_of_isTriangulation T.htri, triCornerVert_two_of_isTriangulation T.htri,
      triCornerVert_zero, (Finset.mem_filter.mp hz).2]; dsimp only [R, S]
    rw [add_div, Real.exp_add, mul_assoc]
  have hlen2 : ∀ z ∈ O, ∀ n : ℕ, T.edgeLen (triOppEdge T.G z 2) *
      Real.exp ((w n (T.vertEquiv (triCornerVert T.G z 0)) +
        w n (T.vertEquiv (triCornerVert T.G z 1))) / 2) = R z n * S n := fun z hz n ↦ by
    rw [triOppEdge_two, triCornerVert_zero, triCornerVert_one, (Finset.mem_filter.mp hz).2]
    dsimp only [R, S]
    rw [add_div, Real.exp_add, mul_comm (Real.exp (w n (T.vertEquiv v₀) / 2)), ← mul_assoc]
  have hv₀_nc : ¬ ∃ c : ℝ, Tendsto (fun n ↦ w n (T.vertEquiv v₀)) atTop (𝓝 c) := fun ⟨c, hc⟩ ↦ by
    obtain ⟨n, hn1, hn2⟩ := ((hx.eventually_gt_atTop (c + 1)).and
      ((tendsto_order.mp hc).2 (c + 1) (by linarith))).exists; linarith
  have hnb_conv : ∀ z ∈ O,
      ∃ c : ℝ, Tendsto (fun n ↦ w n (T.vertEquiv (T.G.vertexOf (T.G.edgeRev z)))) atTop (𝓝 c) :=
    fun z hz ↦ T.kourimska_divergent_neighbor_convergent hw hdich hconv₀ z
      (by rwa [(Finset.mem_filter.mp hz).2])
  have hR_ex : ∀ z : T.G.D, ∃ rl : ℝ, z ∈ O → 0 < rl ∧ Tendsto (R z) atTop (𝓝 rl) := fun z ↦ by
    by_cases hz : z ∈ O
    · obtain ⟨c, hc⟩ := hnb_conv z hz; exact ⟨T.edgeLen (T.G.edgeOf z) * Real.exp (c / 2), fun _ ↦
        ⟨mul_pos (T.edgeLen_pos _) (Real.exp_pos _),
          tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp (hc.div_const 2))⟩⟩
    · exact ⟨1, fun h ↦ (hz h).elim⟩
  have hb_ex : ∀ z : T.G.D, ∃ bl : ℝ, z ∈ O → 0 < bl ∧ Tendsto (b z) atTop (𝓝 bl) := fun z ↦ by
    by_cases hz : z ∈ O
    · obtain ⟨c₁, hc₁⟩ := hnb_conv z hz; obtain ⟨c₂, hc₂⟩ := hnb_conv (T.G.rot z) (hrotO hz)
      refine ⟨T.edgeLen (triOppEdge T.G z 0) * Real.exp ((c₁ + c₂) / 2), fun _ ↦
        ⟨mul_pos (T.edgeLen_pos _) (Real.exp_pos _), ?_⟩⟩
      dsimp only [b]; rw [triCornerVert_one, triCornerVert_two_of_isTriangulation T.htri]
      exact tendsto_const_nhds.mul
        ((Real.continuous_exp.tendsto _).comp ((hc₁.add hc₂).div_const 2))
    · exact ⟨1, fun h ↦ (hz h).elim⟩
  choose R_lim hR_lim using hR_ex; choose b_lim hb_lim using hb_ex
  have hspoke_diff : ∀ z ∈ O, ∀ n : ℕ, |R (T.G.rot z) n - R z n| * S n < b z n := fun z hz n ↦ by
    have htri_adm := isVertexScalingAdmissible_iff_tri.mp ((hw n).apply z)
    have ht1 := htri_adm.2 1; have ht2 := htri_adm.2 2
    simp only [Function.comp_apply, fin3_add] at ht1 ht2; rw [hlen1 z hz n, hlen2 z hz n] at ht1 ht2
    change _ < b z n + _ at ht2; change _ < _ + b z n at ht1
    rw [← abs_of_pos (hS_pos n), ← abs_mul, sub_mul]
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hR_lim_rot : ∀ z ∈ O, R_lim (T.G.rot z) = R_lim z := fun z hz ↦ by
    have hdiff0 := squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun n ↦ (le_div_iff₀ (hS_pos n)).mpr (hspoke_diff z hz n).le)
      (by simpa [div_eq_mul_inv, mul_zero] using (hb_lim z hz).2.mul hS_inv)
    exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique
      (((hR_lim (T.G.rot z) (hrotO hz)).2.sub (hR_lim z hz).2).abs) hdiff0))
  let Rstar : ℝ := R_lim x; have hRstar_pos : 0 < Rstar := (hR_lim x hxO).1
  have horbit : ∀ z ∈ O, ∃ m : ℕ, (T.G.rot^[m]) x = z := fun z hz ↦
    exists_rot_iterate_eq_of_vertexOf_eq (Finset.mem_filter.mp hz).2.symm
  have hR_tendsto : ∀ z ∈ O, Tendsto (R z) atTop (𝓝 Rstar) := fun z hz ↦ by
    have hiter : ∀ m : ℕ, (T.G.rot^[m]) x ∈ O ∧ R_lim ((T.G.rot^[m]) x) = Rstar := fun m ↦ by
      induction m with
      | zero => exact ⟨hxO, rfl⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply']; exact ⟨hrotO ih.1, (hR_lim_rot _ ih.1).trans ih.2⟩
    obtain ⟨m, rfl⟩ := horbit z hz; exact (hiter m).2 ▸ (hR_lim _ hz).2
  let δ : T.G.D → ℕ → ℝ := fun z n ↦ (R (T.G.rot z) n ^ 2 - R z n ^ 2) * S n
  have hδ_bdd : ∀ z ∈ O, ∃ M : ℝ, ∀ n : ℕ, |δ z n| ≤ M := fun z hz ↦ by
    obtain ⟨M, hM⟩ := ((hb_lim z hz).2.mul
      ((hR_tendsto (T.G.rot z) (hrotO hz)).add (hR_tendsto z hz))).bddAbove_range
    refine ⟨M, fun n ↦ ?_⟩
    have hsum_pos : 0 < R (T.G.rot z) n + R z n := add_pos (hR_pos _ n) (hR_pos _ n)
    have hfac : |δ z n| = (|R (T.G.rot z) n - R z n| * S n) * (R (T.G.rot z) n + R z n) := by
      dsimp only [δ]; rw [show R (T.G.rot z) n ^ 2 - R z n ^ 2 =
        (R (T.G.rot z) n - R z n) * (R (T.G.rot z) n + R z n) by ring,
        abs_mul, abs_mul, abs_of_pos hsum_pos, abs_of_pos (hS_pos n)]; ring
    exact hfac ▸ (mul_le_mul_of_nonneg_right (hspoke_diff z hz n).le hsum_pos.le).trans
      (hM ⟨n, rfl⟩)
  let Q : T.G.D → ℕ → ℝ := fun z n ↦ δ z n / (2 * Rstar * b_lim z)
  have hcos_sub_Q : ∀ z ∈ O,
      Tendsto (fun n ↦ Real.cos (T.dartOppAngle (w n) z) - Q z n) atTop (𝓝 0) := fun z hz ↦ by
    refine (tendsto_spoke_cos_asymp (hb_lim z hz).2 (hb_lim z hz).1
      (hR_tendsto (T.G.rot z) (hrotO hz)) hRstar_pos hS_pos hS_inv (hb_pos z)
      (hR_pos (T.G.rot z)) (hδ_bdd z hz)).congr fun n ↦ ?_
    rw [T.dartOppAngle_eq_vertexScalingAngle_two, cos_vertexScalingAngle_eq ((hw n).apply z) 2]
    simp only [Function.comp_apply, fin3_add, hlen1 z hz n, hlen2 z hz n]; rfl
  have hcos_rev_add_Q : ∀ z ∈ O, Tendsto (fun n ↦ Real.cos (T.dartOppAngle (w n) (T.G.edgeRev z)) +
      Q (T.G.rot.symm z) n) atTop (𝓝 0) := fun z hz ↦ by
    let y : T.G.D := T.G.rot.symm z; have hyO : y ∈ O := hrotSymmO hz
    have hδy : ∃ M : ℝ, ∀ n, |(R y n ^ 2 - R (T.G.rot y) n ^ 2) * S n| ≤ M := by
      obtain ⟨M, hM⟩ := hδ_bdd y hyO
      exact ⟨M, fun n ↦ by rw [← neg_sub (R (T.G.rot y) n ^ 2), neg_mul, abs_neg]; exact hM n⟩
    refine (tendsto_spoke_cos_asymp (hb_lim y hyO).2 (hb_lim y hyO).1 (hR_tendsto y hyO)
      hRstar_pos hS_pos hS_inv (hb_pos y) (hR_pos y) hδy).congr fun n ↦ ?_
    have hlen0 : T.edgeLen (triOppEdge T.G y 0) * Real.exp
        ((w n (T.vertEquiv (triCornerVert T.G y 1)) +
          w n (T.vertEquiv (triCornerVert T.G y 2))) / 2) = b y n := rfl
    nth_rw 1 [← T.G.rot.apply_symm_apply z]
    rw [T.dartOppAngle_edgeRev_rot_eq_vertexScalingAngle_one,
      cos_vertexScalingAngle_eq ((hw n).apply y) 1]
    simp only [Function.comp_apply, fin3_add, hlen1 y hyO n, hlen2 y hyO n, hlen0]; ring
  let wt : T.G.D → ℝ := fun z ↦ 2 * Rstar * b_lim z
  have hwt_pos : ∀ z ∈ O, 0 < wt z := fun z hz ↦ by
    dsimp only [wt]; have hbl := (hb_lim z hz).1; positivity
  have hQx_zero : Tendsto (Q x) atTop (𝓝 0) := by
    refine cyclic_zero_mean_tendsto_zero T.G.rot O hxO hrotO hrotSymmO horbit hwt_pos
      (h := fun z n ↦ Real.cos (T.dartOppAngle (w n) z) +
        Real.cos (T.dartOppAngle (w n) (T.G.edgeRev z)))
      (fun z _ n ↦ T.cos_dartOppAngle_add_nonneg_of_isDelaunayAt (hw n) (hdel n) z)
      (fun z hz ↦ ?_) (fun n ↦ ?_)
    · have hsum := (hcos_sub_Q z hz).add (hcos_rev_add_Q z hz)
      rw [add_zero] at hsum; exact hsum.congr fun n ↦ by ring
    · rw [Finset.sum_congr rfl fun z hz ↦ mul_div_cancel₀ _ (hwt_pos z hz).ne']; dsimp only [δ]
      rw [← Finset.sum_mul, sum_perm_sub_eq_zero T.G.rot O hrotO hrotSymmO fun z ↦ R z n ^ 2,
        zero_mul]
  exact T.dartCornerAngle_limits_of_cos_dartOppAngle_zero hw hx (hnb_conv x hxO)
    (hnb_conv (T.G.rot x) (hrotO hxO)) (by simpa using (hcos_sub_Q x hxO).add hQx_zero)

/-- Unconditional Delaunay corner-angle convergence under Kouřimská's hypotheses: along a Delaunay
sequence `w : ℕ → V → ℝ` in `Ω_T` whose vertex values each converge in `ℝ` or diverge to `+∞` with
at least one convergent vertex, every dart corner angle `T.dartCornerAngle (w n) d` converges in
`ℝ`. -/
theorem kourimska_dartCornerAngle_tendsto_of_isDelaunayAt (T : GeodesicTriangulation g)
    {w : ℕ → V → ℝ} (hw : ∀ n, T.IsAdmissible (w n)) (hdel : ∀ n, T.IsDelaunayAt (w n))
    (hdich : ∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ w n v) atTop (𝓝 c)) ∨
      Tendsto (fun n ↦ w n v) atTop atTop)
    (hconv₀ : ∃ v₀ : V, ∃ c₀ : ℝ, Tendsto (fun n ↦ w n v₀) atTop (𝓝 c₀)) (d : T.G.D) :
    ∃ α : ℝ, Tendsto (fun n ↦ T.dartCornerAngle (w n) d) atTop (𝓝 α) := by
  obtain ⟨k, c₁, c₂, hc₁, hc₂⟩ := T.kourimska_face_two_convergent hw hdich hconv₀ d
  rcases hdich (T.vertEquiv (triCornerVert T.G d k)) with ⟨ck, hck⟩ | hatTop
  · choose cm hcm using (fun m : Fin 3 ↦ by
      rcases (by fin_cases k <;> fin_cases m <;> decide : m = k ∨ m = k + 1 ∨ m = k + 2) with
        rfl | rfl | rfl
      exacts [⟨ck, hck⟩, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩] :
      ∀ m : Fin 3, ∃ cm : ℝ, Tendsto (fun n ↦ (w n ∘ T.vertEquiv ∘ triCornerVert T.G d) m)
        atTop (𝓝 cm))
    let L : Fin 3 → ℝ := fun i ↦
      (T.edgeLen ∘ triOppEdge T.G d) i * Real.exp ((cm (i + 1) + cm (i + 2)) / 2)
    have hL_pos : ∀ i : Fin 3, 0 < L i := fun _ ↦ mul_pos (T.edgeLen_pos _) (Real.exp_pos _)
    have hlen : ∀ i : Fin 3, Tendsto (fun n ↦ (T.edgeLen ∘ triOppEdge T.G d) i *
        Real.exp (((w n ∘ T.vertEquiv ∘ triCornerVert T.G d) (i + 1) +
          (w n ∘ T.vertEquiv ∘ triCornerVert T.G d) (i + 2)) / 2)) atTop (𝓝 (L i)) := fun i ↦
      tendsto_const_nhds.mul
        ((Real.continuous_exp.tendsto _).comp (((hcm (i + 1)).add (hcm (i + 2))).div_const 2))
    have hcos : Tendsto (fun n ↦ Real.cos (T.dartCornerAngle (w n) d)) atTop
        (𝓝 ((L 1 ^ 2 + L 2 ^ 2 - L 0 ^ 2) / (2 * L 1 * L 2))) := by
      have hden_ne : 2 * L 1 * L 2 ≠ 0 := by have h1 := hL_pos 1; have h2 := hL_pos 2; positivity
      refine (((((hlen 1).pow 2).add ((hlen 2).pow 2)).sub ((hlen 0).pow 2)).div
        ((tendsto_const_nhds.mul (hlen 1)).mul (hlen 2)) hden_ne).congr fun n ↦ ?_
      dsimp only [Pi.div_apply]
      rw [T.dartCornerAngle_def, cos_vertexScalingAngle_eq ((hw n).apply d) 0, zero_add, zero_add]
    refine ⟨_, ((Real.continuous_arccos.tendsto _).comp hcos).congr fun n ↦ ?_⟩
    dsimp only [Function.comp_apply]; rw [T.dartCornerAngle_def]
    exact Real.arccos_cos (vertexScalingAngle_pos ((hw n).apply d) 0).le
      (vertexScalingAngle_lt_pi ((hw n).apply d) 0).le
  · have hx_top : Tendsto (fun n ↦ w n (T.vertEquiv (T.G.vertexOf (triFaceDart T.G d k))))
        atTop atTop := by simpa only [← triCornerVert_def] using hatTop
    obtain ⟨h0, h1, h2⟩ :=
      T.kourimska_dartCornerAngle_of_tendsto_atTop_of_isDelaunayAt hw hdel hdich hconv₀ hx_top
    obtain ⟨m, hm⟩ := exists_triFaceDart_eq_of_faceOf_eq T.htri (faceOf_triFaceDart T.G d k).symm
    rw [← hm]; fin_cases m; exacts [⟨0, h0⟩, ⟨Real.pi / 2, h1⟩, ⟨Real.pi / 2, h2⟩]

/-- Unconditional convergence of the face-energy sum under Kouřimská's hypotheses and Delaunay
preservation: along an admissible Delaunay sequence `w : ℕ → V → ℝ` whose vertex values each
converge in `ℝ` or diverge to `+∞` with at least one convergent vertex,
`∑ f : T.G.Face, T.faceEnergy f (w n)` converges in `ℝ`. -/
theorem kourimska_sum_faceEnergy_tendsto_of_isDelaunayAt (T : GeodesicTriangulation g)
    {w : ℕ → V → ℝ} (hw : ∀ n, T.IsAdmissible (w n)) (hdel : ∀ n, T.IsDelaunayAt (w n))
    (hdich : ∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ w n v) atTop (𝓝 c)) ∨
      Tendsto (fun n ↦ w n v) atTop atTop)
    (hconv₀ : ∃ v₀ : V, ∃ c₀ : ℝ, Tendsto (fun n ↦ w n v₀) atTop (𝓝 c₀)) :
    ∃ L : ℝ, Tendsto (fun n ↦ ∑ f : T.G.Face, T.faceEnergy f (w n)) atTop (𝓝 L) :=
  T.kourimska_sum_faceEnergy_tendsto hw hdich hconv₀
    (T.kourimska_dartCornerAngle_tendsto_of_isDelaunayAt hw hdel hdich hconv₀)

end DelaunayAsymptotics
end GeodesicTriangulation

/-! ### Part 3: Non-Vacuity and Non-Tautology Witnesses on `[Nontrivial tetraRibbonGraph.Vertex]` -/

private lemma unit_admissible_and_acute_of_at_most_one_pos {l u : Fin 3 → ℝ}
    (hl : ∀ i, l i = 1) (hu_nn : ∀ i, 0 ≤ u i) (hu_pair : ∀ i j, i ≠ j → u i = 0 ∨ u j = 0) :
    IsVertexScalingAdmissible l u ∧ vertexScalingAngle l u 0 ≤ Real.pi / 2 := by
  have hge (i) : 1 ≤ Real.exp (u i / 2) := Real.one_le_exp (div_nonneg (hu_nn i) zero_le_two)
  have hadm : IsVertexScalingAdmissible l u := by
    rw [isVertexScalingAdmissible_iff_tri]
    refine ⟨fun i ↦ by rw [hl]; exact one_pos, fun i ↦ ?_⟩; simp only [hl, one_mul]
    by_cases hi0 : u i = 0
    · rcases hu_pair (i + 1) (i + 2) (by fin_cases i <;> decide) with h10 | h20 <;>
        (rw [hi0]; first | rw [h10] | rw [h20]) <;> simp only [zero_add, add_zero] <;>
        linarith [Real.exp_pos 0]
    · rw [(hu_pair i (i + 1) (by fin_cases i <;> decide)).resolve_left hi0,
        (hu_pair i (i + 2) (by fin_cases i <;> decide)).resolve_left hi0]
      simp only [add_zero, zero_add, zero_div, Real.exp_zero]; linarith [hge i]
  refine ⟨hadm, ?_⟩
  have hcos_nn : 0 ≤ Real.cos (vertexScalingAngle l u 0) := by
    rw [cos_vertexScalingAngle_eq hadm 0]; simp only [hl, one_mul, zero_add, fin3_add]
    refine div_nonneg ?_ (by positivity)
    by_cases h0 : u 0 = 0
    · rcases hu_pair 1 2 (by decide) with h1 | h2 <;> (rw [h0]; first | rw [h1] | rw [h2]) <;>
        simp only [zero_add, add_zero, zero_div, Real.exp_zero] <;> ring_nf <;> positivity
    · rw [(hu_pair 0 1 (by decide)).resolve_left h0, (hu_pair 0 2 (by decide)).resolve_left h0]
      simp only [add_zero, zero_add, zero_div, Real.exp_zero]; nlinarith [hge 0]
  by_contra hgt; push Not at hgt
  linarith [Real.cos_pi_div_two ▸ Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (vertexScalingAngle_lt_pi hadm 0).le hgt]

private lemma no_loop_of_eq_tetraRibbonGraph {G : PaperLib.RibbonGraph.{0}}
    (hG : G = tetraRibbonGraph) (d : G.D) : G.vertexOf (G.edgeRev d) ≠ G.vertexOf d := by
  subst hG; revert d; decide

/-- Non-vacuity witness (`[Nontrivial tetraRibbonGraph.Vertex]`): on the tetrahedral equilateral
geodesic triangulation, there exists an admissible Delaunay sequence `w` satisfying Kouřimská's
hypotheses with both a convergent vertex and a genuinely divergent vertex (`w n v₀ → +∞`). -/
theorem exists_divergent_isDelaunayAt_tetraGeodesicTriangulation :
    let T := equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph
    ∃ (w : ℕ → tetraRibbonGraph.Vertex → ℝ) (v₀ : tetraRibbonGraph.Vertex),
      (∀ n, T.IsAdmissible (w n)) ∧ (∀ n, T.IsDelaunayAt (w n)) ∧
      (∀ v, (∃ c : ℝ, Tendsto (fun n ↦ w n v) atTop (𝓝 c)) ∨
        Tendsto (fun n ↦ w n v) atTop atTop) ∧
      (∃ v₁ : tetraRibbonGraph.Vertex, ∃ c₁ : ℝ, Tendsto (fun n ↦ w n v₁) atTop (𝓝 c₁)) ∧
      Tendsto (fun n ↦ w n v₀) atTop atTop := by
  classical
  let T := equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
    isTriangulation_tetraRibbonGraph
  have hnoloop : ∀ d : T.G.D, T.G.vertexOf (T.G.edgeRev d) ≠ T.G.vertexOf d :=
    no_loop_of_eq_tetraRibbonGraph (equilateralGeodesicTriangulation_G _ _)
  have hT_edge : ∀ e : T.G.Edge, T.edgeLen e = 1 := equilateralGeodesicTriangulation_edgeLen _ _
  obtain ⟨d₀⟩ := ((PaperLib.RibbonGraph.isConnected_iff _).mp T.hconn).1
  let v₀ := T.vertEquiv (T.G.vertexOf d₀); let v₁ := T.vertEquiv (T.G.vertexOf (T.G.edgeRev d₀))
  have hv₁_ne : v₁ ≠ v₀ := fun heq ↦ hnoloop d₀ (T.vertEquiv.injective heq)
  let w : ℕ → tetraRibbonGraph.Vertex → ℝ := fun n v ↦ if v = v₀ then (n : ℝ) else 0
  have hface : ∀ (n : ℕ) (d : T.G.D), IsVertexScalingAdmissible (T.edgeLen ∘ triOppEdge T.G d)
      (w n ∘ T.vertEquiv ∘ triCornerVert T.G d) ∧ T.dartCornerAngle (w n) d ≤ Real.pi / 2 :=
    fun n d ↦ by
      have hinj := triCornerVert_injective_of_no_loop T.htri hnoloop d; rw [T.dartCornerAngle_def]
      refine unit_admissible_and_acute_of_at_most_one_pos (fun _ ↦ hT_edge _) (fun i ↦ by
        dsimp only [Function.comp_apply, w]; split_ifs; exacts [Nat.cast_nonneg n, le_rfl])
        fun i j hij ↦ ?_
      dsimp only [Function.comp_apply, w]
      by_cases hi : T.vertEquiv (triCornerVert T.G d i) = v₀
      · exact Or.inr (by
          have hj : T.vertEquiv (triCornerVert T.G d j) ≠ v₀ := fun hj0 ↦
            hij (hinj (T.vertEquiv.injective (hi.trans hj0.symm))); simp [hj])
      · exact Or.inl (by simp [hi])
  refine ⟨w, v₀, fun n ↦ (T.isAdmissible_def _).mpr fun d ↦ (hface n d).1,
    fun n ↦ (T.isDelaunayAt_def _).mpr fun d ↦ ?_,
    fun v ↦ ?_, ⟨v₁, 0, by simp [w, hv₁_ne]⟩, by simpa [w] using tendsto_natCast_atTop_atTop⟩
  · rw [T.dartOppAngle_def, T.dartOppAngle_def]
    linarith [(hface n ((T.G.facePerm^[2]) d)).2,
      (hface n ((T.G.facePerm^[2]) (T.G.edgeRev d))).2]
  · by_cases hv : v = v₀
    exacts [Or.inr (by simpa [w, hv] using tendsto_natCast_atTop_atTop),
      Or.inl ⟨0, by simp [w, hv]⟩]

/-- Non-tautology witness (`[Nontrivial tetraRibbonGraph.Vertex]`): on the tetrahedral equilateral
geodesic triangulation, there exists an admissible conformal factor `u ∈ Ω_T` that violates
`T.IsDelaunayAt u`. -/
theorem exists_isAdmissible_not_isDelaunayAt_tetraGeodesicTriangulation :
    let T := equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph
    ∃ u : tetraRibbonGraph.Vertex → ℝ, T.IsAdmissible u ∧ ¬ T.IsDelaunayAt u := by
  classical
  let T := equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
    isTriangulation_tetraRibbonGraph
  have hnoloop : ∀ d : T.G.D, T.G.vertexOf (T.G.edgeRev d) ≠ T.G.vertexOf d :=
    no_loop_of_eq_tetraRibbonGraph (equilateralGeodesicTriangulation_G _ _)
  have hT_edge : ∀ e : T.G.Edge, T.edgeLen e = 1 := equilateralGeodesicTriangulation_edgeLen _ _
  obtain ⟨d₀⟩ := ((PaperLib.RibbonGraph.isConnected_iff _).mp T.hconn).1
  let v₁ := T.vertEquiv (T.G.vertexOf d₀); let v₂ := T.vertEquiv (T.G.vertexOf (T.G.edgeRev d₀))
  let u : tetraRibbonGraph.Vertex → ℝ := fun v ↦ if v = v₁ ∨ v = v₂ then 1 else 0
  have hexp_gt_two : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_half_sq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_half_gt_one : 1 < Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hexp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [show Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 by
      rw [← Real.exp_add]; norm_num,
      Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0), Real.exp_pos (1 / 2 : ℝ)]
  have hadm : T.IsAdmissible u := by
    rw [T.isAdmissible_def]; intro d; rw [isVertexScalingAdmissible_iff_tri]
    refine ⟨fun _ ↦ by simp only [Function.comp_apply, hT_edge]; norm_num, fun i ↦ ?_⟩
    simp only [Function.comp_apply, hT_edge, one_mul]
    have h01 : ∀ k : Fin 3, u (T.vertEquiv (triCornerVert T.G d k)) = 0 ∨
        u (T.vertEquiv (triCornerVert T.G d k)) = 1 := fun k ↦ by dsimp only [u]; split_ifs <;> simp
    rcases h01 i with h0 | h0 <;> rcases h01 (i + 1) with h1 | h1 <;>
      rcases h01 (i + 2) with h2 | h2 <;> rw [h0, h1, h2] <;>
      simp only [show (0 + 0 : ℝ) / 2 = 0 by ring, show (0 + 1 : ℝ) / 2 = 1 / 2 by ring,
        show (1 + 0 : ℝ) / 2 = 1 / 2 by ring, show (1 + 1 : ℝ) / 2 = 1 by ring, Real.exp_zero] <;>
      nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos 1]
  refine ⟨u, hadm, fun hdel ↦ ?_⟩
  have hcos_opp : ∀ z : T.G.D,
      (T.vertEquiv (triCornerVert T.G z 0) = v₁ ∧ T.vertEquiv (triCornerVert T.G z 1) = v₂) ∨
        (T.vertEquiv (triCornerVert T.G z 0) = v₂ ∧ T.vertEquiv (triCornerVert T.G z 1) = v₁) →
      Real.cos (T.dartOppAngle u z) = 1 - Real.exp 1 / 2 := fun z h01 ↦ by
    have hinj := triCornerVert_injective_of_no_loop T.htri hnoloop z
    have hne : ∀ k : Fin 3, (2 : Fin 3) ≠ k →
        T.vertEquiv (triCornerVert T.G z 2) ≠ T.vertEquiv (triCornerVert T.G z k) :=
      fun _ hk h ↦ hk (hinj (T.vertEquiv.injective h))
    have hu0 : u (T.vertEquiv (triCornerVert T.G z 0)) = 1 := by
      dsimp only [u]; split_ifs with h; exacts [rfl, absurd (h01.elim (Or.inl ·.1) (Or.inr ·.1)) h]
    have hu1 : u (T.vertEquiv (triCornerVert T.G z 1)) = 1 := by
      dsimp only [u]; split_ifs with h; exacts [rfl, absurd (h01.elim (Or.inr ·.2) (Or.inl ·.2)) h]
    have hu2 : u (T.vertEquiv (triCornerVert T.G z 2)) = 0 := by
      dsimp only [u]; split_ifs with h
      · rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h with h | h <;>
          first | exact (hne 0 (by decide) (h.trans h0.symm)).elim
                | exact (hne 1 (by decide) (h.trans h1.symm)).elim
      · rfl
    rw [T.dartOppAngle_eq_vertexScalingAngle_two, cos_vertexScalingAngle_eq (hadm.apply z) 2]
    simp only [Function.comp_apply, hT_edge, one_mul, fin3_add, hu0, hu1, hu2,
      show (1 + 0 : ℝ) / 2 = 1 / 2 by ring, show (0 + 1 : ℝ) / 2 = 1 / 2 by ring,
      show (1 + 1 : ℝ) / 2 = 1 by ring]
    have hexp_ne := (Real.exp_pos 1).ne'
    rw [show Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 by rw [sq, hexp_half_sq],
      show 2 * Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 2 * Real.exp 1 by
        rw [mul_assoc, hexp_half_sq]]; field_simp; ring
  linarith [T.cos_dartOppAngle_add_nonneg_of_isDelaunayAt hadm hdel d₀,
    hcos_opp d₀ (Or.inl ⟨by rw [triCornerVert_zero], by rw [triCornerVert_one]⟩),
    hcos_opp (T.G.edgeRev d₀)
      (Or.inr ⟨by rw [triCornerVert_zero], by rw [triCornerVert_one, T.G.edgeRev_apply_apply]⟩)]

end DiscreteConformal
