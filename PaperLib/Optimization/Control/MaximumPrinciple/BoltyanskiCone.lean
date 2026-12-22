/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ConvexTaylor
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Boltyanski Approximating Cones, Epigraph Cones, and Brouwer Linear Separation

First-order conical approximations and Brouwer-degree hyperplane separation on finite-dimensional
real inner product spaces:

1. **Cones**: `Optimization.IsCone` with `@[simp, grind =]` characterizations, zero membership
   (`Optimization.IsCone.zero_mem`), and additive closure of convex cones
   (`Optimization.IsCone.add_mem`).
2. **Boltyanski approximating cones**: `Optimization.IsBoltyanskiCone` (continuous first-order
   parameterizations `F(c) = y + L c + o(‖c‖)` on a convex cone `C ⊆ ℝᵐ`), monotonicity,
   linear-equivalence invariance, full-space cones (`Optimization.isBoltyanskiCone_univ`), and
   the metric-space variation criterion (`Optimization.isBoltyanskiCone_image_ball_of_variation`).
3. **Epigraph cones**: `Optimization.epigraphOn` and `Optimization.epigraphBoltyanskiCone` in
   `WithLp 2 (E × ℝ)`, proving `Optimization.isBoltyanskiCone_epigraphOn`.
4. **Linear separation of Boltyanski cones**: `Optimization.exists_hyperplane_sep_boltyanskiCones`
   via geometric Hahn–Banach separation and Brouwer's fixed-point theorem
   (`TauCeti.brouwerFixedPoint_closedBall`).
5. **Subspace non-separation sharpness witness**:
   `Optimization.not_hyperplane_sep_subspaces_witness` on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Optimization.IsCone`, `Optimization.isCone_def`, `Optimization.isCone_iff`,
  `Optimization.IsCone.zero_mem`, `Optimization.IsCone.add_mem`.
* `Optimization.IsBoltyanskiCone`, `Optimization.isBoltyanskiCone_def`,
  `Optimization.isBoltyanskiCone_iff`, `Optimization.IsBoltyanskiCone.mem`,
  `Optimization.IsBoltyanskiCone.nonempty`, `Optimization.IsBoltyanskiCone.zero_mem`,
  `Optimization.IsBoltyanskiCone.convex`, `Optimization.IsBoltyanskiCone.isCone`,
  `Optimization.IsBoltyanskiCone.mono`, `Optimization.IsBoltyanskiCone.of_linearEquiv`,
  `Optimization.isBoltyanskiCone_univ`,
  `Optimization.isBoltyanskiCone_image_ball_of_variation`.
* `Optimization.epigraphOn`, `Optimization.epigraphOn_def`, `Optimization.mem_epigraphOn_iff`,
  `Optimization.epigraphBoltyanskiCone`, `Optimization.epigraphBoltyanskiCone_def`,
  `Optimization.mem_epigraphBoltyanskiCone_iff`, `Optimization.isBoltyanskiCone_epigraphOn`.
* `Optimization.exists_hyperplane_sep_boltyanskiCones`.
* `Optimization.not_hyperplane_sep_subspaces_witness`.

## References

* Cristina Cipriani, Alessandro Scagliotti, Tobias Wöhrer, *A minimax optimal control approach
  for robust neural ODEs*, arXiv:2310.17584 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Optimization

/-! ### Cones in real modules -/

section Cones

/-- A subset `C` of a real scalar-action type `E` is a *cone* if `t • c ∈ C` for every `c ∈ C`
and every `0 ≤ t`. -/
def IsCone {E : Type*} [SMul ℝ E] (C : Set E) : Prop :=
  ∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C

/-- Definitional unfolding of `Optimization.IsCone`. -/
theorem isCone_def {E : Type*} [SMul ℝ E] (C : Set E) :
    IsCone C ↔ ∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C := Iff.rfl

/-- Membership-level characterization of `Optimization.IsCone`. -/
@[simp, grind =]
theorem isCone_iff {E : Type*} [SMul ℝ E] (C : Set E) :
    IsCone C ↔ ∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C := Iff.rfl

/-- Every nonempty cone in a real module contains `0`. -/
theorem IsCone.zero_mem {E : Type*} [AddCommMonoid E] [Module ℝ E] {C : Set E}
    (hC : IsCone C) (hne : C.Nonempty) : (0 : E) ∈ C := by
  obtain ⟨c, hc⟩ := hne; simpa using hC c hc 0 le_rfl

/-- A convex cone in a real module is closed under addition. -/
theorem IsCone.add_mem {E : Type*} [AddCommMonoid E] [Module ℝ E] {C : Set E}
    (hcone : IsCone C) (hconv : Convex ℝ C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    x + y ∈ C := by
  have hmid := hconv hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simpa [← smul_add] using hcone _ hmid 2 (by norm_num)

end Cones

/-! ### Private little-o, arithmetic, and Euclidean coordinate helpers -/

section PrivateHelpers

private lemma mul_le_half_of_le_div {a b t : ℝ} (ha : 0 < a) (ht : t ≤ b / (2 * a)) :
    a * t ≤ b / 2 := by
  have hmul := mul_le_mul_of_nonneg_left ht ha.le
  rwa [show a * (b / (2 * a)) = b / 2 by field_simp [ha.ne']] at hmul

private lemma eventually_norm_sub_le_of_isLittleO_nhdsWithin {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {C : Set E} {g : E → F}
    (hg : g =o[𝓝[C] 0] (fun c ↦ ‖c‖)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ c ∈ C ∩ Metric.ball (0 : E) r, ‖g c‖ ≤ ε * ‖c‖ := by
  obtain ⟨r, hr, hbound⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1
    (Asymptotics.isLittleO_iff.1 hg hε)
  refine ⟨r, hr, fun c ⟨hcC, hc_ball⟩ ↦ ?_⟩
  have hb := hbound ⟨hc_ball, hcC⟩
  rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c)] at hb

private lemma isLittleO_nhdsWithin_of_forall_pos {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {C : Set E} {g : E → F}
    (h : ∀ ε > 0, ∃ r > 0, ∀ c ∈ C ∩ Metric.ball (0 : E) r, ‖g c‖ ≤ ε * ‖c‖) :
    g =o[𝓝[C] 0] (fun c ↦ ‖c‖) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε; obtain ⟨r, hr, hbound⟩ := h ε hε
  rw [Metric.nhdsWithin_basis_ball.eventually_iff]
  refine ⟨r, hr, fun c ⟨hc_ball, hcC⟩ ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c)]; exact hbound c ⟨hcC, hc_ball⟩

private def projC (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun c := WithLp.toLp 2 (fun i : Fin m ↦ c i.castSucc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projR (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] ℝ where
  toFun c := c (Fin.last m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma projC_apply {m : ℕ} (c : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    (projC m c).ofLp i = c.ofLp i.castSucc := rfl

private lemma projR_apply {m : ℕ} (c : EuclideanSpace ℝ (Fin (m + 1))) :
    projR m c = c.ofLp (Fin.last m) := rfl

private lemma projC_snoc {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    projC m (WithLp.toLp 2 (Fin.snoc c.ofLp r)) = c := by ext i; rw [projC_apply]; simp

private lemma projR_snoc {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    projR m (WithLp.toLp 2 (Fin.snoc c.ofLp r)) = r := by rw [projR_apply]; simp

private lemma norm_sq_eq_projC_add_projR {m : ℕ} (c : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖c‖ ^ 2 = ‖projC m c‖ ^ 2 + (projR m c) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [projC_apply, projR_apply, Real.norm_eq_abs, sq_abs]

private lemma norm_projC_le {m : ℕ} (c : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖projC m c‖ ≤ ‖c‖ := by
  have hsq : ‖projC m c‖ ^ 2 ≤ ‖c‖ ^ 2 := by
    rw [norm_sq_eq_projC_add_projR]; linarith [sq_nonneg (projR m c)]
  nlinarith [norm_nonneg (projC m c), norm_nonneg c]

private lemma norm_prodLp_le_add {E : Type*} [NormedAddCommGroup E] (z : WithLp 2 (E × ℝ)) :
    ‖z‖ ≤ ‖z.fst‖ + |z.snd| := by
  have hsq : ‖z‖ ^ 2 ≤ (‖z.fst‖ + |z.snd|) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
    nlinarith [norm_nonneg z.fst, abs_nonneg z.snd]
  nlinarith [norm_nonneg z, norm_nonneg z.fst, abs_nonneg z.snd]

end PrivateHelpers

/-! ### Boltyanski approximating cones -/

section BoltyanskiCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `IsBoltyanskiCone K_set y K_cone` asserts that `y ∈ K_set` and `K_cone` is the linear image
`L '' C` of a nonempty convex cone `C ⊆ ℝᵐ` (`0 < m`) via a continuous parameterization
`F : C ∩ ball 0 δ → K_set` (`0 < δ`) satisfying `F c = y + L c + o(‖c‖)` as `c → 0` in `C`. -/
def IsBoltyanskiCone (K_set : Set E) (y : E) (K_cone : Set E) : Prop :=
  y ∈ K_set ∧ ∃ (m : ℕ) (C : Set (EuclideanSpace ℝ (Fin m)))
    (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E) (δ : ℝ) (F : EuclideanSpace ℝ (Fin m) → E),
    0 < m ∧ C.Nonempty ∧ Convex ℝ C ∧ IsCone C ∧ K_cone = L '' C ∧ 0 < δ ∧
    ContinuousOn F (C ∩ Metric.ball 0 δ) ∧
    (∀ c ∈ C ∩ Metric.ball 0 δ, F c ∈ K_set) ∧
    (fun c ↦ F c - (y + L c)) =o[𝓝[C] 0] (fun c ↦ ‖c‖)

/-- Definitional unfolding of `Optimization.IsBoltyanskiCone`. -/
theorem isBoltyanskiCone_def (K_set : Set E) (y : E) (K_cone : Set E) :
    IsBoltyanskiCone K_set y K_cone ↔
      y ∈ K_set ∧ ∃ (m : ℕ) (C : Set (EuclideanSpace ℝ (Fin m)))
        (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E) (δ : ℝ) (F : EuclideanSpace ℝ (Fin m) → E),
        0 < m ∧ C.Nonempty ∧ Convex ℝ C ∧ IsCone C ∧ K_cone = L '' C ∧ 0 < δ ∧
        ContinuousOn F (C ∩ Metric.ball 0 δ) ∧
        (∀ c ∈ C ∩ Metric.ball 0 δ, F c ∈ K_set) ∧
        (fun c ↦ F c - (y + L c)) =o[𝓝[C] 0] (fun c ↦ ‖c‖) := Iff.rfl

/-- Characterization of `Optimization.IsBoltyanskiCone`. -/
@[simp, grind =]
theorem isBoltyanskiCone_iff (K_set : Set E) (y : E) (K_cone : Set E) :
    IsBoltyanskiCone K_set y K_cone ↔
      y ∈ K_set ∧ ∃ (m : ℕ) (C : Set (EuclideanSpace ℝ (Fin m)))
        (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E) (δ : ℝ) (F : EuclideanSpace ℝ (Fin m) → E),
        0 < m ∧ C.Nonempty ∧ Convex ℝ C ∧ IsCone C ∧ K_cone = L '' C ∧ 0 < δ ∧
        ContinuousOn F (C ∩ Metric.ball 0 δ) ∧
        (∀ c ∈ C ∩ Metric.ball 0 δ, F c ∈ K_set) ∧
        (fun c ↦ F c - (y + L c)) =o[𝓝[C] 0] (fun c ↦ ‖c‖) := Iff.rfl

/-- The base point `y` belongs to the approximated set `K_set`. -/
theorem IsBoltyanskiCone.mem {K_set : Set E} {y : E} {K_cone : Set E}
    (h : IsBoltyanskiCone K_set y K_cone) : y ∈ K_set := h.1

/-- A Boltyanski approximating cone is nonempty. -/
theorem IsBoltyanskiCone.nonempty {K_set : Set E} {y : E} {K_cone : Set E}
    (h : IsBoltyanskiCone K_set y K_cone) : K_cone.Nonempty := by
  obtain ⟨_, _, C, L, _, _, _, hC_ne, _, _, rfl, _⟩ := h; exact hC_ne.image L

/-- Every Boltyanski approximating cone is closed under nonnegative scalar multiplication. -/
theorem IsBoltyanskiCone.isCone {K_set : Set E} {y : E} {K_cone : Set E}
    (h : IsBoltyanskiCone K_set y K_cone) : IsCone K_cone := by
  obtain ⟨_, _, C, L, _, _, _, _, _, hC_cone, rfl, _⟩ := h
  rintro _ ⟨c, hc, rfl⟩ t ht; exact ⟨t • c, hC_cone c hc t ht, map_smul L t c⟩

/-- Every Boltyanski approximating cone contains `0`. -/
theorem IsBoltyanskiCone.zero_mem {K_set : Set E} {y : E} {K_cone : Set E}
    (h : IsBoltyanskiCone K_set y K_cone) : (0 : E) ∈ K_cone :=
  h.isCone.zero_mem h.nonempty

/-- Every Boltyanski approximating cone is convex. -/
theorem IsBoltyanskiCone.convex {K_set : Set E} {y : E} {K_cone : Set E}
    (h : IsBoltyanskiCone K_set y K_cone) : Convex ℝ K_cone := by
  obtain ⟨_, _, C, L, _, _, _, _, hC_conv, _, rfl, _⟩ := h; exact hC_conv.linear_image L

/-- Monotonicity of `IsBoltyanskiCone` in the approximated set `K_set`. -/
theorem IsBoltyanskiCone.mono {K₁ K₂ : Set E} {y : E} {K_cone : Set E}
    (h : IsBoltyanskiCone K₁ y K_cone) (hsub : K₁ ⊆ K₂) :
    IsBoltyanskiCone K₂ y K_cone := by
  obtain ⟨hy, m, C, L, δ, F, hm, hC_ne, hC_conv, hC_cone, hK, hδ, hcont, hmem, ho⟩ := h
  exact ⟨hsub hy, m, C, L, δ, F, hm, hC_ne, hC_conv, hC_cone, hK, hδ, hcont,
    fun c hc ↦ hsub (hmem c hc), ho⟩

/-- Transport of a Boltyanski approximating cone under a linear equivalence in finite
dimensions. -/
theorem IsBoltyanskiCone.of_linearEquiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E] (e : E ≃ₗ[ℝ] E') {K_set : Set E} {y : E} {K_cone : Set E}
    (h : IsBoltyanskiCone K_set y K_cone) :
    IsBoltyanskiCone (e '' K_set) (e y) (e '' K_cone) := by
  obtain ⟨hy, m, C, L, δ, F, hm, hC_ne, hC_conv, hC_cone, rfl, hδ, hcont, hmem, ho⟩ := h
  have he_cont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  refine ⟨Set.mem_image_of_mem e hy, m, C, e.toLinearMap.comp L, δ, e ∘ F, hm, hC_ne, hC_conv,
    hC_cone, by ext x; simp, hδ, he_cont.continuousOn.comp hcont (Set.mapsTo_image F _),
    fun c hc ↦ Set.mem_image_of_mem e (hmem c hc), isLittleO_nhdsWithin_of_forall_pos fun ε hε ↦ ?_⟩
  set M : ℝ := ‖e.toLinearMap.toContinuousLinearMap‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨r, hr, hbound⟩ := eventually_norm_sub_le_of_isLittleO_nhdsWithin ho (div_pos hε hM)
  refine ⟨r, hr, fun c hc ↦ ?_⟩
  rw [show (e ∘ F) c - (e y + (e.toLinearMap.comp L) c) = e (F c - (y + L c)) by
    simp [map_sub, map_add]]
  calc ‖e (F c - (y + L c))‖
      ≤ ‖e.toLinearMap.toContinuousLinearMap‖ * ‖F c - (y + L c)‖ :=
        e.toLinearMap.toContinuousLinearMap.le_opNorm _
    _ ≤ M * ((ε / M) * ‖c‖) := by gcongr; exacts [by linarith, hbound c hc]
    _ = ε * ‖c‖ := by field_simp [hM.ne']

/-- **Metric-space variation criterion**: if `V : EuclideanSpace ℝ (Fin m) → U` is continuous at
`0` with `V 0 = u_star`, `y_map ∘ V` is continuous on `C ∩ ball 0 δ`, and
`y_map (V c) = y_map u_star + L c + o(‖c‖)` as `c → 0` in `C`, then `L '' C` is a Boltyanski
approximating cone at `y_map u_star` to the local reachable set `y_map '' Metric.ball u_star ε₀`
for every `ε₀ > 0`. -/
theorem isBoltyanskiCone_image_ball_of_variation {U : Type*} [MetricSpace U]
    {y_map : U → E} {u_star : U} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {m : ℕ} (hm : 0 < m) {C : Set (EuclideanSpace ℝ (Fin m))}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_cone : IsCone C)
    (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E) {δ : ℝ} (hδ : 0 < δ)
    {V : EuclideanSpace ℝ (Fin m) → U} (hV0 : V 0 = u_star) (hV_cont : ContinuousAt V 0)
    (hcomp_cont : ContinuousOn (y_map ∘ V) (C ∩ Metric.ball 0 δ))
    (ho : (fun c ↦ y_map (V c) - (y_map u_star + L c)) =o[𝓝[C] 0] (fun c ↦ ‖c‖)) :
    IsBoltyanskiCone (y_map '' Metric.ball u_star ε₀) (y_map u_star) (L '' C) := by
  have hpre : V ⁻¹' Metric.ball u_star ε₀ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin m)) :=
    hV_cont.preimage_mem_nhds (hV0 ▸ Metric.ball_mem_nhds u_star hε₀)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨⟨u_star, Metric.mem_ball_self hε₀, rfl⟩, m, C, L, min δ δ₁, y_map ∘ V, hm, hC_ne,
    hC_conv, hC_cone, rfl, lt_min hδ hδ₁_pos,
    hcomp_cont.mono (Set.inter_subset_inter_right C (Metric.ball_subset_ball (min_le_left _ _))),
    fun c ⟨_, hc_ball⟩ ↦ ⟨V c, hδ₁_sub (Metric.ball_subset_ball (min_le_right _ _) hc_ball), rfl⟩,
    ho⟩

end BoltyanskiCone

section BoltyanskiConeUniv

/-- The ambient space `Set.univ` is its own Boltyanski approximating cone at every point `y` in a
finite-dimensional real inner product space. -/
theorem isBoltyanskiCone_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (y : E) :
    IsBoltyanskiCone Set.univ y Set.univ := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hn | hn
  · have hsub : Subsingleton E := Module.finrank_zero_iff.1 hn
    refine ⟨Set.mem_univ y, ⟨1, Set.univ, 0, 1, fun _ ↦ y, zero_lt_one, Set.univ_nonempty,
      convex_univ, fun _ _ _ _ ↦ Set.mem_univ _, ?_, zero_lt_one, continuousOn_const,
      fun _ _ ↦ Set.mem_univ _, by simp⟩⟩
    ext x; simp [Subsingleton.elim x 0]
  · let b := stdOrthonormalBasis ℝ E
    let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →ₗ[ℝ] E := b.repr.symm.toLinearMap
    refine ⟨Set.mem_univ y, ⟨Module.finrank ℝ E, Set.univ, L, 1, fun c ↦ y + L c, hn,
      Set.univ_nonempty, convex_univ, fun _ _ _ _ ↦ Set.mem_univ _, ?_, zero_lt_one,
      (continuous_const.add L.continuous_of_finiteDimensional).continuousOn,
      fun _ _ ↦ Set.mem_univ _, by simp⟩⟩
    ext x
    exact ⟨fun _ ↦ ⟨b.repr x, Set.mem_univ _, b.repr.symm_apply_apply x⟩, fun _ ↦ Set.mem_univ _⟩

end BoltyanskiConeUniv

/-! ### Epigraph Boltyanski approximating cones -/

section EpigraphBasic

/-- Epigraph `{(z, r) ∈ E × ℝ | z ∈ R ∧ f z ≤ r}` of `f : E → ℝ` restricted to `R : Set E`,
embedded in the `L²` product inner product space `WithLp 2 (E × ℝ)`. -/
def epigraphOn {E : Type*} (f : E → ℝ) (R : Set E) : Set (WithLp 2 (E × ℝ)) :=
  {z | z.fst ∈ R ∧ f z.fst ≤ z.snd}

/-- Definitional unfolding of `Optimization.epigraphOn`. -/
theorem epigraphOn_def {E : Type*} (f : E → ℝ) (R : Set E) :
    epigraphOn f R = {z : WithLp 2 (E × ℝ) | z.fst ∈ R ∧ f z.fst ≤ z.snd} := rfl

/-- Membership characterization of `Optimization.epigraphOn`. -/
@[simp, grind =]
theorem mem_epigraphOn_iff {E : Type*} {f : E → ℝ} {R : Set E} {z : WithLp 2 (E × ℝ)} :
    z ∈ epigraphOn f R ↔ z.fst ∈ R ∧ f z.fst ≤ z.snd := Iff.rfl

end EpigraphBasic

section EpigraphCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Epigraph tangent cone `{(v, supportFun (∂f(y)) v + η) | v ∈ R_cone, η ≥ 0}` in
`WithLp 2 (E × ℝ)` associated with a convex function `f : E → ℝ`, point `y : E`, and cone
`R_cone : Set E`. -/
def epigraphBoltyanskiCone (f : E → ℝ) (y : E) (R_cone : Set E) : Set (WithLp 2 (E × ℝ)) :=
  {z | z.fst ∈ R_cone ∧ ∃ η : ℝ, 0 ≤ η ∧
    z.snd = supportFun (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y) z.fst + η}

/-- Definitional unfolding of `Optimization.epigraphBoltyanskiCone`. -/
theorem epigraphBoltyanskiCone_def (f : E → ℝ) (y : E) (R_cone : Set E) :
    epigraphBoltyanskiCone f y R_cone =
      {z : WithLp 2 (E × ℝ) | z.fst ∈ R_cone ∧ ∃ η : ℝ, 0 ≤ η ∧
        z.snd = supportFun
          (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y) z.fst + η} := rfl

/-- Membership characterization of `Optimization.epigraphBoltyanskiCone`. -/
@[simp, grind =]
theorem mem_epigraphBoltyanskiCone_iff {f : E → ℝ} {y : E} {R_cone : Set E}
    {z : WithLp 2 (E × ℝ)} :
    z ∈ epigraphBoltyanskiCone f y R_cone ↔
      z.fst ∈ R_cone ∧ ∃ η : ℝ, 0 ≤ η ∧
        z.snd = supportFun
          (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y) z.fst + η := Iff.rfl

/-- **Epigraph Boltyanski cone theorem**: in a finite-dimensional real inner product space, if
`R_cone` is a Boltyanski approximating cone at `y` to `R` and `f : E → ℝ` is globally convex, then
`epigraphBoltyanskiCone f y R_cone` is a Boltyanski approximating cone at `(y, f y)` to
`epigraphOn f R`. -/
theorem isBoltyanskiCone_epigraphOn [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {R : Set E} {y : E} {R_cone : Set E}
    (hR : IsBoltyanskiCone R y R_cone) :
    IsBoltyanskiCone (epigraphOn f R) (WithLp.toLp 2 (y, f y))
      (epigraphBoltyanskiCone f y R_cone) := by
  obtain ⟨hyR, m, C, L, δ, F, hm_pos, hC_ne, hC_conv, hC_cone, rfl, hδ_pos, hF_cont, hF_mem,
    hF_o⟩ := hR
  set K := TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y
  have hK_ne : K.Nonempty := nonempty_subdifferential_innerₗ_of_finiteDimensional hf y
  have hK_comp : IsCompact K := isCompact_subdifferential_innerₗ hf y
  have hσ_cont : Continuous (supportFun K) := continuous_supportFun hK_ne hK_comp
  have hσ_smul : ∀ {r : ℝ}, 0 ≤ r → ∀ v : E, supportFun K (r • v) = r * supportFun K v :=
    fun hr v ↦ supportFun_smul_of_nonneg hK_ne (bddAbove_inner_of_isCompact hK_comp v) hr
  let C_tilde : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {c | projC m c ∈ C ∧ supportFun K (L (projC m c)) ≤ projR m c}
  have hC_tilde_ne : C_tilde.Nonempty := ⟨0, ⟨hC_cone.zero_mem hC_ne, by
    change supportFun K (L 0) ≤ 0; rw [map_zero, supportFun_zero K hK_ne]⟩⟩
  have hC_tilde_cone : IsCone C_tilde := fun c ⟨hcC, hc_le⟩ t ht ↦ ⟨hC_cone _ hcC t ht, by
    simp only [map_smul, hσ_smul ht, smul_eq_mul]; exact mul_le_mul_of_nonneg_left hc_le ht⟩
  have hC_tilde_conv : Convex ℝ C_tilde :=
    fun c₁ ⟨hc₁C, hc₁_le⟩ c₂ ⟨hc₂C, hc₂_le⟩ a b ha hb hab ↦ ⟨hC_conv hc₁C hc₂C ha hb hab, by
      simp only [map_add, map_smul, smul_eq_mul]
      calc supportFun K (a • L (projC m c₁) + b • L (projC m c₂))
          ≤ supportFun K (a • L (projC m c₁)) + supportFun K (b • L (projC m c₂)) :=
            supportFun_add_le hK_ne hK_comp _ _
        _ = a * supportFun K (L (projC m c₁)) + b * supportFun K (L (projC m c₂)) := by
            rw [hσ_smul ha, hσ_smul hb]
        _ ≤ a * projR m c₁ + b * projR m c₂ := by gcongr⟩
  let L_tilde : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] WithLp 2 (E × ℝ) :=
    { toFun := fun c ↦ WithLp.toLp 2 (L (projC m c), projR m c)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext <;> simp [map_add]
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext <;> simp [map_smul] }
  have hL_image : epigraphBoltyanskiCone f y (L '' C) = L_tilde '' C_tilde := by
    ext z; simp only [mem_epigraphBoltyanskiCone_iff, Set.mem_image, C_tilde, L_tilde,
      Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨c, hcC, hzc⟩, η, hη, hzs⟩
      refine ⟨WithLp.toLp 2 (Fin.snoc c.ofLp (supportFun K (L c) + η)),
        ⟨by rwa [projC_snoc], by rw [projC_snoc, projR_snoc]; linarith⟩, ?_⟩
      apply WithLp.ofLp_injective; ext <;> simp [projC_snoc, projR_snoc, hzc, hzs, K]
    · rintro ⟨c, ⟨hcC, hc_le⟩, rfl⟩
      exact ⟨⟨projC m c, hcC, rfl⟩, projR m c - supportFun K (L (projC m c)),
        sub_nonneg.2 hc_le, by simp [K]⟩
  let F_tilde : EuclideanSpace ℝ (Fin (m + 1)) → WithLp 2 (E × ℝ) :=
    fun c ↦ WithLp.toLp 2 (F (projC m c), f (F (projC m c)) + projR m c -
      supportFun K (L (projC m c)))
  have hmaps : Set.MapsTo (projC m) (C_tilde ∩ Metric.ball 0 δ) (C ∩ Metric.ball 0 δ) := by
    rintro c ⟨⟨hcC, _⟩, hc_ball⟩; rw [Metric.mem_ball, dist_zero_right] at hc_ball
    refine ⟨hcC, ?_⟩; rw [Metric.mem_ball, dist_zero_right]
    exact (norm_projC_le c).trans_lt hc_ball
  have hF_tilde_cont : ContinuousOn F_tilde (C_tilde ∩ Metric.ball 0 δ) := by
    have h1 : ContinuousOn (fun c ↦ F (projC m c)) (C_tilde ∩ Metric.ball 0 δ) :=
      hF_cont.comp (projC m).continuous_of_finiteDimensional.continuousOn hmaps
    have h2 : ContinuousOn (fun c ↦ f (F (projC m c)) + projR m c -
        supportFun K (L (projC m c))) (C_tilde ∩ Metric.ball 0 δ) :=
      ((hf.locallyLipschitz.continuous.continuousOn.comp h1 (Set.mapsTo_image _ _)).add
        (projR m).continuous_of_finiteDimensional.continuousOn).sub
        ((hσ_cont.comp L.continuous_of_finiteDimensional).continuousOn.comp
          (projC m).continuous_of_finiteDimensional.continuousOn (Set.mapsTo_image _ _))
    exact (WithLp.prod_continuous_toLp 2 E ℝ).continuousOn.comp (h1.prodMk h2)
      (Set.mapsTo_image _ _)
  have hF_tilde_mem : ∀ c ∈ C_tilde ∩ Metric.ball 0 δ, F_tilde c ∈ epigraphOn f R := fun c hc ↦
    ⟨hF_mem _ (hmaps hc), by
      simp only [F_tilde, WithLp.toLp_fst, WithLp.toLp_snd]; linarith [hc.1.2]⟩
  refine ⟨⟨hyR, le_rfl⟩, m + 1, C_tilde, L_tilde, δ, F_tilde, Nat.succ_pos m, hC_tilde_ne,
    hC_tilde_conv, hC_tilde_cone, hL_image, hδ_pos, hF_tilde_cont, hF_tilde_mem,
    isLittleO_nhdsWithin_of_forall_pos fun ε hε ↦ ?_⟩
  obtain ⟨L₀, U, hU_nhds, hLip⟩ := hf.locallyLipschitz y
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.1 hU_nhds
  set L_clm := L.toContinuousLinearMap
  have hL_pos : 0 < ‖L_clm‖ + 1 := by positivity
  have hL₀_pos : 0 < (L₀ : ℝ) + 1 := by positivity
  obtain ⟨r₁, hr₁_pos, hr₁_bound⟩ := eventually_norm_sub_le_of_isLittleO_nhdsWithin
    (C := (Set.univ : Set E))
    (by simpa only [nhdsWithin_univ] using hasLittleO_sub_supportFun_subdifferential hf y)
    (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 3) hL_pos))
  obtain ⟨r₂, hr₂_pos, hr₂_bound⟩ := eventually_norm_sub_le_of_isLittleO_nhdsWithin hF_o
    (lt_min (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 3) hL₀_pos))
      (by norm_num : (0 : ℝ) < 1 / 2))
  set r := min (r₀ / (2 * (‖L_clm‖ + 1))) (min (r₀ / 2) (min (r₁ / (‖L_clm‖ + 1)) r₂))
  have hr_pos : 0 < r := by positivity
  refine ⟨r, hr_pos, fun c_tilde ⟨⟨hcC, _⟩, hc_ball⟩ ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hc_ball
  set c := projC m c_tilde
  have hc_le : ‖c‖ ≤ ‖c_tilde‖ := norm_projC_le c_tilde
  have hc_r : ‖c‖ < r := hc_le.trans_lt hc_ball
  have hc_r₂ : c ∈ C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r₂ := ⟨hcC, by
    rw [Metric.mem_ball, dist_zero_right]
    exact hc_r.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  set ρ := F c - (y + L c)
  have hρ_bound1 : ‖ρ‖ ≤ (ε / (3 * ((L₀ : ℝ) + 1))) * ‖c‖ :=
    (hr₂_bound c hc_r₂).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg c))
  have hρ_bound2 : ‖ρ‖ ≤ (1 / 2) * ‖c‖ :=
    (hr₂_bound c hc_r₂).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg c))
  have hLc_bound : ‖L c‖ ≤ ‖L_clm‖ * ‖c‖ := L_clm.le_opNorm c
  have hLc_r₀ : ‖L c‖ < r₀ / 2 := by
    have h1 := mul_le_half_of_le_div hL_pos (hc_r.le.trans (min_le_left _ _))
    nlinarith [norm_nonneg L_clm, norm_nonneg c]
  have hρ_r₀ : ‖ρ‖ < r₀ / 2 := by
    have h1 : ‖c‖ ≤ r₀ / 2 := hc_r.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hyLc_ball : y + L c ∈ Metric.ball y r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  have hFc_ball : F c ∈ Metric.ball y r₀ := by
    have hsub : F c - y = L c + ρ := by dsimp only [ρ]; abel
    rw [Metric.mem_ball, dist_eq_norm, hsub]; exact (norm_add_le (L c) ρ).trans_lt (by linarith)
  have hf_lip_eps : |f (F c) - f (y + L c)| ≤ (ε / 3) * ‖c‖ := by
    have hdist := hLip.dist_le_mul (F c) (hr₀_sub hFc_ball) (y + L c) (hr₀_sub hyLc_ball)
    rw [Real.dist_eq, dist_eq_norm] at hdist
    have hdiv : (L₀ : ℝ) * (ε / (3 * ((L₀ : ℝ) + 1))) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [L₀.coe_nonneg]
    exact hdist.trans <| (mul_le_mul_of_nonneg_left hρ_bound1 L₀.coe_nonneg).trans
      ((by ring : (L₀ : ℝ) * ((ε / (3 * ((L₀ : ℝ) + 1))) * ‖c‖) =
        ((L₀ : ℝ) * (ε / (3 * ((L₀ : ℝ) + 1)))) * ‖c‖).le.trans
        (mul_le_mul_of_nonneg_right hdiv (norm_nonneg c)))
  have htaylor_eps : |f (y + L c) - f y - supportFun K (L c)| ≤ (ε / 3) * ‖c‖ := by
    have hLc_ball1 : L c ∈ Metric.ball (0 : E) r₁ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hmul := mul_le_mul_of_nonneg_left (hc_r.le.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hL_pos.le
      rw [mul_div_cancel₀ _ hL_pos.ne'] at hmul; nlinarith [norm_nonneg L_clm, norm_nonneg c]
    have hdiv : (ε / (3 * (‖L_clm‖ + 1))) * ‖L_clm‖ ≤ ε / 3 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg L_clm]
    exact (hr₁_bound (L c) ⟨Set.mem_univ _, hLc_ball1⟩).trans <|
      (mul_le_mul_of_nonneg_left hLc_bound (by positivity)).trans
      ((by ring : (ε / (3 * (‖L_clm‖ + 1))) * (‖L_clm‖ * ‖c‖) =
        ((ε / (3 * (‖L_clm‖ + 1))) * ‖L_clm‖) * ‖c‖).le.trans
        (mul_le_mul_of_nonneg_right hdiv (norm_nonneg c)))
  have hρ_eps : ‖ρ‖ ≤ (ε / 3) * ‖c‖ := by
    have hdiv : ε / (3 * ((L₀ : ℝ) + 1)) ≤ ε / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [L₀.coe_nonneg]
    exact hρ_bound1.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg c))
  set Δ := F_tilde c_tilde - (WithLp.toLp 2 (y, f y) + L_tilde c_tilde)
  have hΔ_snd : Δ.snd =
      (f (F c) - f (y + L c)) + (f (y + L c) - f y - supportFun K (L c)) := by
    change (f (F c) + projR m c_tilde - supportFun K (L c)) - (f y + projR m c_tilde) =
      (f (F c) - f (y + L c)) + (f (y + L c) - f y - supportFun K (L c)); ring
  have habs := abs_add_le (f (F c) - f (y + L c)) (f (y + L c) - f y - supportFun K (L c))
  have hnorm := norm_prodLp_le_add Δ
  rw [show Δ.fst = ρ from rfl, hΔ_snd] at hnorm
  exact (by linarith : ‖Δ‖ ≤ ε * ‖c‖).trans (mul_le_mul_of_nonneg_left hc_le hε.le)

end EpigraphCone

/-! ### Linear separation of Boltyanski approximating cones -/

section ConeSeparation

private lemma norm_cone_combo_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E) (u : Fin (n + 1) → E) {lam : Fin (n + 1) → ℝ}
    (h0 : ∀ k, 0 ≤ lam k) (h2 : ∀ k, lam k ≤ 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖t • (a + ∑ k : Fin (n + 1), lam k • u k)‖ ≤
      (‖a‖ + ∑ k : Fin (n + 1), 2 * ‖u k‖) * t := by
  rw [norm_smul, Real.norm_of_nonneg ht, mul_comm t]
  refine mul_le_mul_of_nonneg_right ?_ ht
  have hsum : ‖∑ k : Fin (n + 1), lam k • u k‖ ≤ ∑ k : Fin (n + 1), 2 * ‖u k‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (h0 k)]
      exact mul_le_mul_of_nonneg_right (h2 k) (norm_nonneg _)
  linarith [norm_add_le a (∑ k : Fin (n + 1), lam k • u k)]

private lemma continuous_finset_smul_sum {E F : Type*} [TopologicalSpace E] [AddCommMonoid F]
    [TopologicalSpace F] [Module ℝ F] [ContinuousAdd F] [ContinuousSMul ℝ F] {n : ℕ}
    (lam : E → Fin (n + 1) → ℝ) (hlam : ∀ k, Continuous (fun z ↦ lam z k))
    (u : Fin (n + 1) → F) :
    Continuous (fun z ↦ ∑ k : Fin (n + 1), lam z k • u k) := by
  classical
  induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction with
  | empty => simp [continuous_const]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]; exact ((hlam k).smul continuous_const).add ih

private lemma exists_hyperplane_sep_boltyanskiCones_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K₁ K₂ : Set E} {y : E} {C₁ C₂ : Set E}
    (h₁ : IsBoltyanskiCone K₁ y C₁) (h₂ : IsBoltyanskiCone K₂ y C₂)
    (hsep : ∃ r₀ > 0, K₁ ∩ K₂ ∩ Metric.ball y r₀ = {y})
    (hnot : ¬ ∃ S : Submodule ℝ E, (S : Set E) = C₂) :
    ∃ ψ : E, ψ ≠ 0 ∧ (∀ v₁ ∈ C₁, inner ℝ ψ v₁ ≤ 0) ∧ (∀ v₂ ∈ C₂, 0 ≤ inner ℝ ψ v₂) := by
  classical
  by_contra! hno_sep
  have hn_pos : 0 < Module.finrank ℝ E := by
    by_contra! hn0
    have hsub : Subsingleton E := Module.finrank_zero_iff.1 (Nat.le_zero.1 hn0)
    refine hnot ⟨⊥, ?_⟩; ext x; simp [Subsingleton.elim x 0, h₂.zero_mem]
  set n : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let D : Set E := {w : E | ∃ v₁ ∈ C₁, ∃ v₂ ∈ C₂, w = v₁ - v₂}
  have hD_zero : (0 : E) ∈ D := ⟨0, h₁.zero_mem, 0, h₂.zero_mem, (sub_zero (0 : E)).symm⟩
  have hD_conv : Convex ℝ D := by
    rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩ _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩ s t hs ht hst
    exact ⟨s • u₁ + t • v₁, h₁.convex hu₁ hv₁ hs ht hst, s • u₂ + t • v₂,
      h₂.convex hu₂ hv₂ hs ht hst, by simp only [smul_sub, add_sub_add_comm]⟩
  have hD_cone : IsCone D := by
    rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩ t ht
    exact ⟨t • v₁, h₁.isCone v₁ hv₁ t ht, t • v₂, h₂.isCone v₂ hv₂ t ht, smul_sub t v₁ v₂⟩
  have hD_span : Submodule.span ℝ D = ⊤ := by
    by_contra hne_top
    obtain ⟨ψ, hψ_mem, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt Submodule.orthogonal_eq_bot_iff.1 hne_top)
    have hψD : ∀ w ∈ D, inner ℝ ψ w = 0 :=
      fun w hw ↦ inner_eq_zero_symm.1 (hψ_mem w (Submodule.subset_span hw))
    obtain ⟨v₂, hv₂, hgt⟩ := hno_sep ψ hψ_ne fun v₁ hv₁ ↦ by
      have h0 := hψD (v₁ - 0) ⟨v₁, hv₁, 0, h₂.zero_mem, rfl⟩
      simp only [sub_zero] at h0; exact h0.le
    have h0 := hψD (0 - v₂) ⟨0, h₁.zero_mem, v₂, hv₂, rfl⟩
    simp only [zero_sub, inner_neg_right, neg_eq_zero] at h0; linarith
  have hD_aff : affineSpan ℝ D = ⊤ := by
    rw [eq_top_iff]; intro x _
    have h0_aff : (0 : E) ∈ affineSpan ℝ D := subset_affineSpan ℝ D hD_zero
    have hmem : ∀ z ∈ Submodule.span ℝ D, z ∈ affineSpan ℝ D := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw => exact subset_affineSpan ℝ D hw
      | zero => exact h0_aff
      | add u v _ _ hu hv =>
        simpa using AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.add_mem _ (AffineSubspace.vsub_mem_direction hu h0_aff)
            (AffineSubspace.vsub_mem_direction hv h0_aff)) h0_aff
      | smul c u _ hu =>
        simpa using AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ c (AffineSubspace.vsub_mem_direction hu h0_aff)) h0_aff
    exact hmem x (hD_span ▸ Submodule.mem_top)
  obtain ⟨x₀, hx₀_int⟩ := hD_conv.interior_nonempty_iff_affineSpan_eq_top.2 hD_aff
  have h0_int : (0 : E) ∈ interior D := by
    by_contra h0_not
    obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_point_open hD_conv.interior isOpen_interior h0_not
    simp only [map_zero] at hℓ
    set ψ : E := -(InnerProductSpace.toDual ℝ E).symm ℓ
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
      have hℓ0 : ℓ = 0 := by
        have h1 : (InnerProductSpace.toDual ℝ E).symm ℓ = 0 := by simpa [ψ] using h0
        simpa using congrArg (InnerProductSpace.toDual ℝ E) h1
      have hx₀_pos := hℓ x₀ hx₀_int; rw [hℓ0, zero_apply] at hx₀_pos; exact hx₀_pos.false
    have hψ_nonpos : ∀ w ∈ D, inner ℝ ψ w ≤ 0 := fun w hw ↦ by
      have hseq : ∀ k : ℕ, 0 ≤ ℓ ((1 - 1 / ((k : ℝ) + 2)) • w + (1 / ((k : ℝ) + 2)) • x₀) :=
        fun k ↦ (hℓ _ (hD_conv.combo_self_interior_mem_interior hw hx₀_int
          (sub_nonneg.2 (by rw [div_le_one (by positivity)]; linarith))
          (by positivity) (sub_add_cancel _ _))).le
      have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hvec : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) • w + (1 / ((k : ℝ) + 2)) • x₀)
          atTop (𝓝 ((1 - (0 : ℝ)) • w + (0 : ℝ) • x₀)) :=
        ((tendsto_const_nhds.sub ht).smul tendsto_const_nhds).add (ht.smul tendsto_const_nhds)
      rw [sub_zero, one_smul, zero_smul, add_zero] at hvec
      have hℓw : 0 ≤ ℓ w :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds (ℓ.continuous.tendsto w |>.comp hvec) hseq
      have hinner : inner ℝ ψ w = -ℓ w := by
        simp [ψ, inner_neg_left, InnerProductSpace.toDual_symm_apply]
      linarith
    obtain ⟨v₂, hv₂, hv₂_lt⟩ := hno_sep ψ hψ_ne fun v₁ hv₁ ↦ by
      simpa using hψ_nonpos (v₁ - 0) ⟨v₁, hv₁, 0, h₂.zero_mem, rfl⟩
    have hneg := hψ_nonpos (0 - v₂) ⟨0, h₁.zero_mem, v₂, hv₂, rfl⟩
    simp only [zero_sub, inner_neg_right] at hneg; linarith
  have hD_univ : D = Set.univ := by
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0_int)
    ext x; simp only [Set.mem_univ, iff_true]
    by_cases hx0 : x = 0
    · exact hx0 ▸ hD_zero
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      set t : ℝ := (ε / 2) / ‖x‖
      have ht_pos : 0 < t := div_pos (half_pos hε_pos) hx_pos
      have htx_ball : t • x ∈ Metric.ball (0 : E) ε := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
          div_mul_cancel₀ _ hx_pos.ne']; exact half_lt_self hε_pos
      rw [(inv_smul_smul₀ ht_pos.ne' x).symm]
      exact hD_cone _ (hε_ball htx_ball) t⁻¹ (inv_nonneg.2 ht_pos.le)
  have hv₀_ex : ∃ v₀ ∈ C₁ ∩ C₂, v₀ ≠ 0 := by
    have hnot_neg : ¬ ∀ u ∈ C₂, -u ∈ C₂ := fun hneg ↦ hnot ⟨{
      carrier := C₂, zero_mem' := h₂.zero_mem
      add_mem' := h₂.isCone.add_mem h₂.convex
      smul_mem' := fun c x hx ↦ by
        by_cases hc : 0 ≤ c
        · exact h₂.isCone x hx c hc
        · simpa using h₂.isCone (-x) (hneg x hx) (-c) (neg_nonneg.2 (not_le.1 hc).le) }, rfl⟩
    push Not at hnot_neg
    obtain ⟨u₀, hu₀, hu₀_neg⟩ := hnot_neg
    obtain ⟨v₁, hv₁, v₂, hv₂, huv⟩ := hD_univ ▸ Set.mem_univ u₀
    have hv₁C₂ : v₁ ∈ C₂ := by
      rw [show v₁ = u₀ + v₂ by rw [huv]; abel]; exact h₂.isCone.add_mem h₂.convex hu₀ hv₂
    refine ⟨v₁, ⟨hv₁, hv₁C₂⟩, fun hv₁0 ↦ hu₀_neg ?_⟩
    rwa [show -u₀ = v₂ by rw [huv, hv₁0]; abel]
  obtain ⟨v₀, ⟨hv₀C₁, hv₀C₂⟩, hv₀_ne⟩ := hv₀_ex
  obtain ⟨r₀, hr₀_pos, hr₀_eq⟩ := hsep
  obtain ⟨_, m₁, C₁', L₁, δ₁, F₁, _, _, hC₁'_conv, hC₁'_cone, rfl, hδ₁_pos, hF₁_cont,
    hF₁_mem, hF₁_o⟩ := h₁
  obtain ⟨_, m₂, C₂', L₂, δ₂, F₂, _, _, hC₂'_conv, hC₂'_cone, rfl, hδ₂_pos, hF₂_cont,
    hF₂_mem, hF₂_o⟩ := h₂
  obtain ⟨a₁, ha₁, ha₁_eq⟩ := hv₀C₁
  obtain ⟨a₂, ha₂, ha₂_eq⟩ := hv₀C₂
  let w : Fin (n + 1) → E := Fin.snoc (fun k : Fin n ↦ b k) (- ∑ k : Fin n, b k)
  have hw_mem : ∀ k : Fin (n + 1), ∃ u₁k ∈ C₁', ∃ u₂k ∈ C₂', L₁ u₁k - L₂ u₂k = w k := fun k ↦ by
    obtain ⟨_, ⟨u₁k, hu₁k, rfl⟩, _, ⟨u₂k, hu₂k, rfl⟩, hwk⟩ := hD_univ ▸ Set.mem_univ (w k)
    exact ⟨u₁k, hu₁k, u₂k, hu₂k, hwk.symm⟩
  choose u₁ hu₁ u₂ hu₂ hu_eq using hw_mem
  set U₁ : ℝ := ∑ k : Fin (n + 1), ‖L₁ (u₁ k)‖
  have hU₁_nn : 0 ≤ U₁ := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀_ne
  set κ : ℝ := (2 * U₁ + 2) / ‖v₀‖
  have hκ_pos : 0 < κ := div_pos (by linarith) hv₀_pos
  set a₁' := κ • a₁
  set a₂' := κ • a₂
  have ha₁' : a₁' ∈ C₁' := hC₁'_cone a₁ ha₁ κ hκ_pos.le
  have ha₂' : a₂' ∈ C₂' := hC₂'_cone a₂ ha₂ κ hκ_pos.le
  have hLa_eq : L₁ a₁' = L₂ a₂' := by simp only [a₁', a₂', map_smul, ha₁_eq, ha₂_eq]
  have hLa_norm : ‖L₁ a₁'‖ = 2 * U₁ + 2 := by
    rw [map_smul, ha₁_eq, norm_smul, Real.norm_of_nonneg hκ_pos.le, div_mul_cancel₀ _ hv₀_pos.ne']
  set r : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  have hr_lt_one : r < 1 := by
    rw [div_lt_one (by positivity)]; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn_pos; linarith
  let lam : E → Fin (n + 1) → ℝ :=
    fun z ↦ Fin.snoc (fun k : Fin n ↦ 1 / ((n : ℝ) + 1) + b.repr z k) (1 / ((n : ℝ) + 1))
  have hlam_cont : ∀ k : Fin (n + 1), Continuous (fun z : E ↦ lam z k) :=
    Fin.lastCases (by simp only [lam, Fin.snoc_last]; exact continuous_const) fun j ↦ by
      simp only [lam, Fin.snoc_castSucc]
      exact continuous_const.add ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp
        b.repr.continuous)
  have hlam_nonneg : ∀ z ∈ Metric.closedBall (0 : E) r, ∀ k : Fin (n + 1), 0 ≤ lam z k := by
    intro z hz k; rw [Metric.mem_closedBall, dist_zero_right] at hz
    refine Fin.lastCases (by simp only [lam, Fin.snoc_last]; positivity) (fun j ↦ ?_) k
    simp only [lam, Fin.snoc_castSucc]
    have hbj : |b.repr z j| ≤ 1 / (2 * ((n : ℝ) + 1)) := by
      have h1 : ‖(b.repr z) j‖ ≤ ‖b.repr z‖ := PiLp.norm_apply_le (b.repr z) j
      rw [b.repr.norm_map z, Real.norm_eq_abs] at h1; exact h1.trans hz
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1))) := by field_simp
    linarith [(abs_le.1 hbj).1]
  have hlam_le_two : ∀ z ∈ Metric.closedBall (0 : E) r, ∀ k : Fin (n + 1), lam z k ≤ 2 := by
    intro z hz k; rw [Metric.mem_closedBall, dist_zero_right] at hz
    refine Fin.lastCases
      (by simp only [lam, Fin.snoc_last]; rw [div_le_iff₀ (by positivity)]; linarith)
      (fun j ↦ ?_) k
    simp only [lam, Fin.snoc_castSucc]
    have hbj : |b.repr z j| ≤ 1 := by
      have h1 : ‖(b.repr z) j‖ ≤ ‖b.repr z‖ := PiLp.norm_apply_le (b.repr z) j
      rw [b.repr.norm_map z, Real.norm_eq_abs] at h1; exact h1.trans (hz.trans hr_lt_one.le)
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith [(abs_le.1 hbj).2]
  have hlam_sum_w : ∀ z : E, ∑ k : Fin (n + 1), lam z k • w k = z := fun z ↦ by
    rw [Fin.sum_univ_castSucc]
    simp only [lam, w, Fin.snoc_castSucc, Fin.snoc_last, add_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum, smul_neg, add_neg_cancel_comm]
    change ∑ x : Fin n, b.repr z x • b x = z; exact b.sum_repr z
  let c₁ : ℝ → E → EuclideanSpace ℝ (Fin m₁) :=
    fun t z ↦ t • (a₁' + ∑ k : Fin (n + 1), lam z k • u₁ k)
  let c₂ : ℝ → E → EuclideanSpace ℝ (Fin m₂) :=
    fun t z ↦ t • (a₂' + ∑ k : Fin (n + 1), lam z k • u₂ k)
  have hc₁_mem : ∀ {t : ℝ}, 0 ≤ t → ∀ z ∈ Metric.closedBall (0 : E) r, c₁ t z ∈ C₁' :=
    fun {t} ht z hz ↦ hC₁'_cone _ (hC₁'_cone.add_mem hC₁'_conv ha₁'
      (Finset.sum_induction _ (fun x ↦ x ∈ C₁')
        (fun _ _ hx hy ↦ hC₁'_cone.add_mem hC₁'_conv hx hy)
        (hC₁'_cone.zero_mem ⟨a₁, ha₁⟩)
        (fun k _ ↦ hC₁'_cone (u₁ k) (hu₁ k) (lam z k) (hlam_nonneg z hz k)))) t ht
  have hc₂_mem : ∀ {t : ℝ}, 0 ≤ t → ∀ z ∈ Metric.closedBall (0 : E) r, c₂ t z ∈ C₂' :=
    fun {t} ht z hz ↦ hC₂'_cone _ (hC₂'_cone.add_mem hC₂'_conv ha₂'
      (Finset.sum_induction _ (fun x ↦ x ∈ C₂')
        (fun _ _ hx hy ↦ hC₂'_cone.add_mem hC₂'_conv hx hy)
        (hC₂'_cone.zero_mem ⟨a₂, ha₂⟩)
        (fun k _ ↦ hC₂'_cone (u₂ k) (hu₂ k) (lam z k) (hlam_nonneg z hz k)))) t ht
  have hL_diff : ∀ t : ℝ, ∀ z : E, L₁ (c₁ t z) - L₂ (c₂ t z) = t • z := fun t z ↦ by
    simp only [c₁, c₂, map_smul, map_add, map_sum, ← smul_sub, add_sub_add_comm, hLa_eq,
      sub_self, zero_add, ← Finset.sum_sub_distrib, ← smul_sub, hu_eq, hlam_sum_w z]
  set M : ℝ := (‖a₁'‖ + ∑ k : Fin (n + 1), 2 * ‖u₁ k‖) +
    (‖a₂'‖ + ∑ k : Fin (n + 1), 2 * ‖u₂ k‖) + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∑ k : Fin (n + 1), 2 * ‖u₁ k‖ := Finset.sum_nonneg fun k _ ↦ by positivity
    have h2 : 0 ≤ ∑ k : Fin (n + 1), 2 * ‖u₂ k‖ := Finset.sum_nonneg fun k _ ↦ by positivity
    linarith [norm_nonneg a₁', norm_nonneg a₂']
  have hc₁_norm : ∀ {t : ℝ}, 0 ≤ t → ∀ z ∈ Metric.closedBall (0 : E) r, ‖c₁ t z‖ ≤ M * t := by
    intro t ht z hz
    have h2 : 0 ≤ ∑ k : Fin (n + 1), 2 * ‖u₂ k‖ := Finset.sum_nonneg fun k _ ↦ by positivity
    exact (norm_cone_combo_le a₁' u₁ (hlam_nonneg z hz) (hlam_le_two z hz) ht).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg a₂']) ht)
  have hc₂_norm : ∀ {t : ℝ}, 0 ≤ t → ∀ z ∈ Metric.closedBall (0 : E) r, ‖c₂ t z‖ ≤ M * t := by
    intro t ht z hz
    have h1 : 0 ≤ ∑ k : Fin (n + 1), 2 * ‖u₁ k‖ := Finset.sum_nonneg fun k _ ↦ by positivity
    exact (norm_cone_combo_le a₂' u₂ (hlam_nonneg z hz) (hlam_le_two z hz) ht).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg a₁']) ht)
  have hL₁c₁_lower : ∀ {t : ℝ}, 0 ≤ t → ∀ z ∈ Metric.closedBall (0 : E) r,
      2 * t ≤ ‖L₁ (c₁ t z)‖ := by
    intro t ht z hz
    simp only [c₁, map_smul, map_add, map_sum, norm_smul, Real.norm_of_nonneg ht]
    have hsum : ‖∑ k : Fin (n + 1), lam z k • L₁ (u₁ k)‖ ≤ 2 * U₁ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k : Fin (n + 1), ‖lam z k • L₁ (u₁ k)‖
          ≤ ∑ k : Fin (n + 1), 2 * ‖L₁ (u₁ k)‖ := Finset.sum_le_sum fun k _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hlam_nonneg z hz k)]
              exact mul_le_mul_of_nonneg_right (hlam_le_two z hz k) (norm_nonneg _)
        _ = 2 * U₁ := by dsimp only [U₁]; rw [Finset.mul_sum]
    have htri := norm_sub_norm_le (L₁ a₁') (-∑ k : Fin (n + 1), lam z k • L₁ (u₁ k))
    rw [norm_neg, sub_neg_eq_add] at htri; nlinarith
  obtain ⟨η₁, hη₁_pos, hη₁_bound⟩ := eventually_norm_sub_le_of_isLittleO_nhdsWithin
    hF₁_o (by positivity : (0 : ℝ) < r / (2 * M))
  obtain ⟨η₂, hη₂_pos, hη₂_bound⟩ := eventually_norm_sub_le_of_isLittleO_nhdsWithin
    hF₂_o (by positivity : (0 : ℝ) < r / (2 * M))
  set L₁_clm := L₁.toContinuousLinearMap
  have hL₁_clm_pos : 0 < ‖L₁_clm‖ * M + 1 := by positivity
  set t : ℝ := min (δ₁ / (2 * M)) (min (δ₂ / (2 * M))
    (min (min η₁ η₂ / (2 * M)) (r₀ / (2 * (‖L₁_clm‖ * M + 1)))))
  have ht_pos : 0 < t := by positivity
  have hMt_δ₁ : M * t < δ₁ :=
    (mul_le_half_of_le_div hM_pos (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos)
  have hMt_δ₂ : M * t < δ₂ :=
    (mul_le_half_of_le_div hM_pos
      ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hδ₂_pos)
  have hMt_η : M * t < min η₁ η₂ :=
    (mul_le_half_of_le_div hM_pos
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).trans_lt
      (half_lt_self (lt_min hη₁_pos hη₂_pos))
  have hc₁_ball_δ : ∀ z ∈ Metric.closedBall (0 : E) r, c₁ t z ∈ C₁' ∩ Metric.ball 0 δ₁ :=
    fun z hz ↦ ⟨hc₁_mem ht_pos.le z hz, by
      rw [Metric.mem_ball, dist_zero_right]; exact (hc₁_norm ht_pos.le z hz).trans_lt hMt_δ₁⟩
  have hc₂_ball_δ : ∀ z ∈ Metric.closedBall (0 : E) r, c₂ t z ∈ C₂' ∩ Metric.ball 0 δ₂ :=
    fun z hz ↦ ⟨hc₂_mem ht_pos.le z hz, by
      rw [Metric.mem_ball, dist_zero_right]; exact (hc₂_norm ht_pos.le z hz).trans_lt hMt_δ₂⟩
  have hρ₁_bound : ∀ z ∈ Metric.closedBall (0 : E) r,
      ‖F₁ (c₁ t z) - (y + L₁ (c₁ t z))‖ ≤ (r / 2) * t := fun z hz ↦ by
    have hc_η : c₁ t z ∈ C₁' ∩ Metric.ball 0 η₁ := ⟨hc₁_mem ht_pos.le z hz, by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hc₁_norm ht_pos.le z hz).trans_lt (hMt_η.trans_le (min_le_left _ _))⟩
    exact (hη₁_bound _ hc_η).trans <|
      (mul_le_mul_of_nonneg_left (hc₁_norm ht_pos.le z hz) (by positivity)).trans_eq
        (by field_simp [hM_pos.ne'])
  have hρ₂_bound : ∀ z ∈ Metric.closedBall (0 : E) r,
      ‖F₂ (c₂ t z) - (y + L₂ (c₂ t z))‖ ≤ (r / 2) * t := fun z hz ↦ by
    have hc_η : c₂ t z ∈ C₂' ∩ Metric.ball 0 η₂ := ⟨hc₂_mem ht_pos.le z hz, by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hc₂_norm ht_pos.le z hz).trans_lt (hMt_η.trans_le (min_le_right _ _))⟩
    exact (hη₂_bound _ hc_η).trans <|
      (mul_le_mul_of_nonneg_left (hc₂_norm ht_pos.le z hz) (by positivity)).trans_eq
        (by field_simp [hM_pos.ne'])
  let Φ_raw : E → E := fun z ↦ z - t⁻¹ • (F₁ (c₁ t z) - F₂ (c₂ t z))
  have hΦ_maps : Set.MapsTo Φ_raw (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r) := by
    intro z hz; rw [Metric.mem_closedBall, dist_zero_right]
    have hdiff : F₁ (c₁ t z) - F₂ (c₂ t z) =
        t • z + ((F₁ (c₁ t z) - (y + L₁ (c₁ t z))) - (F₂ (c₂ t z) - (y + L₂ (c₂ t z)))) := by
      rw [← hL_diff t z]; abel
    have hΦ_eq : Φ_raw z =
        -t⁻¹ • ((F₁ (c₁ t z) - (y + L₁ (c₁ t z))) - (F₂ (c₂ t z) - (y + L₂ (c₂ t z)))) := by
      simp only [Φ_raw, hdiff, smul_add, inv_smul_smul₀ ht_pos.ne', neg_smul]; abel
    rw [hΦ_eq, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le)]
    have hnorm_sub :
        ‖(F₁ (c₁ t z) - (y + L₁ (c₁ t z))) - (F₂ (c₂ t z) - (y + L₂ (c₂ t z)))‖ ≤ r * t :=
      (norm_sub_le _ _).trans (by linarith [hρ₁_bound z hz, hρ₂_bound z hz])
    exact (mul_le_mul_of_nonneg_left hnorm_sub (inv_nonneg.2 ht_pos.le)).trans_eq
      (by field_simp [ht_pos.ne'])
  have hΦ_cont : ContinuousOn Φ_raw (Metric.closedBall (0 : E) r) := by
    have hc₁_cont : Continuous (c₁ t) :=
      (continuous_const.add (continuous_finset_smul_sum lam hlam_cont u₁)).const_smul t
    have hc₂_cont : Continuous (c₂ t) :=
      (continuous_const.add (continuous_finset_smul_sum lam hlam_cont u₂)).const_smul t
    exact continuousOn_id.sub (continuousOn_const.smul
      ((hF₁_cont.comp hc₁_cont.continuousOn hc₁_ball_δ).sub
        (hF₂_cont.comp hc₂_cont.continuousOn hc₂_ball_δ)))
  let Φ_map : C(Metric.closedBall (0 : E) r, Metric.closedBall (0 : E) r) :=
    ⟨hΦ_maps.restrict Φ_raw _ _, hΦ_cont.mapsToRestrict hΦ_maps⟩
  obtain ⟨z_star, hz_fix⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : E) hr_pos.le Φ_map
  have hy_star_eq : F₁ (c₁ t z_star.val) = F₂ (c₂ t z_star.val) := by
    have hsmul0 : t⁻¹ • (F₁ (c₁ t z_star.val) - F₂ (c₂ t z_star.val)) = 0 :=
      sub_eq_self.1 (congrArg Subtype.val hz_fix)
    exact sub_eq_zero.1 ((smul_eq_zero_iff_right (inv_ne_zero ht_pos.ne')).1 hsmul0)
  set y_star := F₁ (c₁ t z_star.val)
  have hy_star_ball : y_star ∈ Metric.ball y r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdecomp : y_star - y = L₁ (c₁ t z_star.val) +
        (F₁ (c₁ t z_star.val) - (y + L₁ (c₁ t z_star.val))) := by abel
    have hL₁_norm : ‖L₁ (c₁ t z_star.val)‖ ≤ ‖L₁_clm‖ * (M * t) :=
      (L₁_clm.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (hc₁_norm ht_pos.le z_star.val z_star.property) (norm_nonneg L₁_clm))
    have hupper : (‖L₁_clm‖ * M + 1) * t ≤ r₀ / 2 := mul_le_half_of_le_div hL₁_clm_pos
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have htri : ‖y_star - y‖ ≤ ‖L₁ (c₁ t z_star.val)‖ +
        ‖F₁ (c₁ t z_star.val) - (y + L₁ (c₁ t z_star.val))‖ := by
            rw [hdecomp]; exact norm_add_le _ _
    have hρ₁ := hρ₁_bound z_star.val z_star.property
    nlinarith [hr_lt_one, ht_pos, half_lt_self hr₀_pos]
  have hy_star_ne : y_star ≠ y := fun heq ↦ by
    have h0 : ‖y_star - y‖ = 0 := by rw [heq, sub_self, norm_zero]
    have hdecomp : y_star - y = L₁ (c₁ t z_star.val) +
        (F₁ (c₁ t z_star.val) - (y + L₁ (c₁ t z_star.val))) := by abel
    have hlow := norm_sub_norm_le (L₁ (c₁ t z_star.val))
      (-(F₁ (c₁ t z_star.val) - (y + L₁ (c₁ t z_star.val))))
    rw [norm_neg, sub_neg_eq_add, ← hdecomp] at hlow
    nlinarith [hL₁c₁_lower ht_pos.le z_star.val z_star.property, hρ₁_bound z_star.val
        z_star.property]
  have hmem_inter : y_star ∈ K₁ ∩ K₂ ∩ Metric.ball y r₀ :=
    ⟨⟨hF₁_mem _ (hc₁_ball_δ z_star.val z_star.property),
      hy_star_eq ▸ hF₂_mem _ (hc₂_ball_δ z_star.val z_star.property)⟩, hy_star_ball⟩
  rw [hr₀_eq, Set.mem_singleton_iff] at hmem_inter; exact hy_star_ne hmem_inter

/-- **Linear separation of Boltyanski approximating cones**: in a finite-dimensional real inner
product space `E`, if `C₁` and `C₂` are Boltyanski approximating cones at `y` to `K₁` and `K₂`,
`K₁` and `K₂` are locally separated at `y` (`K₁ ∩ K₂ ∩ ball y r₀ = {y}` for some `r₀ > 0`), and at
least one of `C₁, C₂` is not a linear subspace of `E`, then there exists `ψ ≠ 0` separating `C₁`
and `C₂`: `inner ℝ ψ v₁ ≤ 0 ≤ inner ℝ ψ v₂` for all `v₁ ∈ C₁` and `v₂ ∈ C₂`. -/
theorem exists_hyperplane_sep_boltyanskiCones {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K₁ K₂ : Set E} {y : E} {C₁ C₂ : Set E}
    (h₁ : IsBoltyanskiCone K₁ y C₁) (h₂ : IsBoltyanskiCone K₂ y C₂)
    (hsep : ∃ r₀ > 0, K₁ ∩ K₂ ∩ Metric.ball y r₀ = {y})
    (hnot : (¬ ∃ S : Submodule ℝ E, (S : Set E) = C₁) ∨
      (¬ ∃ S : Submodule ℝ E, (S : Set E) = C₂)) :
    ∃ ψ : E, ψ ≠ 0 ∧ (∀ v₁ ∈ C₁, inner ℝ ψ v₁ ≤ 0) ∧ (∀ v₂ ∈ C₂, 0 ≤ inner ℝ ψ v₂) := by
  rcases hnot with hnot₁ | hnot₂
  · obtain ⟨r₀, hr₀, hseq⟩ := hsep
    have hsep' : ∃ r₀ > 0, K₂ ∩ K₁ ∩ Metric.ball y r₀ = {y} :=
      ⟨r₀, hr₀, by simpa only [Set.inter_comm K₂ K₁] using hseq⟩
    obtain ⟨ψ, hψ_ne, hC₂, hC₁⟩ := exists_hyperplane_sep_boltyanskiCones_aux h₂ h₁ hsep' hnot₁
    refine ⟨-ψ, neg_ne_zero.2 hψ_ne, fun v₁ hv₁ ↦ ?_, fun v₂ hv₂ ↦ ?_⟩
    · rw [inner_neg_left]; linarith [hC₁ v₁ hv₁]
    · rw [inner_neg_left]; linarith [hC₂ v₂ hv₂]
  · exact exists_hyperplane_sep_boltyanskiCones_aux h₁ h₂ hsep hnot₂

end ConeSeparation

/-! ### Subspace non-separation sharpness witness -/

section Witness

private lemma inner_euclidean2_cone (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

/-- **Sharpness of the non-subspace hypothesis in `exists_hyperplane_sep_boltyanskiCones`**:
the coordinate axes `K₁ = ℝ × {0}` and `K₂ = {0} × ℝ` in `EuclideanSpace ℝ (Fin 2)` are both
linear subspaces intersecting solely at `{0}`, are Boltyanski approximating cones to themselves at
`0`, and admit no nonzero linear separator (`ψ = 0`). -/
theorem not_hyperplane_sep_subspaces_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let K₁ : Set E := {x | x 1 = 0}
    let K₂ : Set E := {x | x 0 = 0}
    (∃ S₁ : Submodule ℝ E, (S₁ : Set E) = K₁) ∧
      (∃ S₂ : Submodule ℝ E, (S₂ : Set E) = K₂) ∧
      IsBoltyanskiCone K₁ 0 K₁ ∧
      IsBoltyanskiCone K₂ 0 K₂ ∧
      K₁ ∩ K₂ ∩ Metric.ball (0 : E) 1 = {0} ∧
      ∀ ψ : E, (∀ v₁ ∈ K₁, inner ℝ ψ v₁ ≤ 0) → (∀ v₂ ∈ K₂, 0 ≤ inner ℝ ψ v₂) → ψ = 0 := by
  intro E K₁ K₂
  have hself : ∀ (C : Set E), (0 : E) ∈ C → Convex ℝ C → IsCone C → IsBoltyanskiCone C 0 C :=
    fun C h0 hconv hcone ↦ ⟨h0, ⟨2, C, LinearMap.id, 1, id, by norm_num, ⟨0, h0⟩, hconv, hcone,
      by ext; simp, zero_lt_one, continuousOn_id, fun c hc ↦ hc.1, by simp⟩⟩
  refine ⟨⟨{
      carrier := K₁, zero_mem' := by change (0 : E) 1 = 0; simp
      add_mem' := @fun x y hx hy ↦ by change (x + y) 1 = 0; rw [PiLp.add_apply, hx, hy, add_zero]
      smul_mem' := @fun c x hx ↦ by change (c • x) 1 = 0; rw [PiLp.smul_apply, hx, smul_zero] },
      rfl⟩,
    ⟨{
      carrier := K₂, zero_mem' := by change (0 : E) 0 = 0; simp
      add_mem' := @fun x y hx hy ↦ by change (x + y) 0 = 0; rw [PiLp.add_apply, hx, hy, add_zero]
      smul_mem' := @fun c x hx ↦ by change (c • x) 0 = 0; rw [PiLp.smul_apply, hx, smul_zero] },
      rfl⟩,
    hself K₁ (by change (0 : E) 1 = 0; simp)
      (fun x hx z hz a b _ _ _ ↦ by
        change (a • x + b • z) 1 = 0
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hx, hz, smul_zero, smul_zero,
          add_zero])
      (fun x hx t _ ↦ by change (t • x) 1 = 0; rw [PiLp.smul_apply, hx, smul_zero]),
    hself K₂ (by change (0 : E) 0 = 0; simp)
      (fun x hx z hz a b _ _ _ ↦ by
        change (a • x + b • z) 0 = 0
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hx, hz, smul_zero, smul_zero,
          add_zero])
      (fun x hx t _ ↦ by change (t • x) 0 = 0; rw [PiLp.smul_apply, hx, smul_zero]),
    ?_, fun ψ h1 h2 ↦ ?_⟩
  · ext x; simp only [Set.mem_inter_iff, K₁, K₂, Metric.mem_ball, dist_zero_right,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hx1, hx0⟩, _⟩ ↦ by ext i; fin_cases i <;> simp [hx0, hx1], fun h ↦ by simp [h]⟩
  · have h1a := h1 (WithLp.toLp 2 ![1, 0]) (by simp [K₁])
    have h1b := h1 (WithLp.toLp 2 ![-1, 0]) (by simp [K₁])
    have h2a := h2 (WithLp.toLp 2 ![0, 1]) (by simp [K₂])
    have h2b := h2 (WithLp.toLp 2 ![0, -1]) (by simp [K₂])
    rw [inner_euclidean2_cone] at h1a h1b h2a h2b
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      zero_add, mul_neg] at h1a h1b h2a h2b
    ext i; fin_cases i <;> simp <;> linarith

end Witness

end Optimization

end
