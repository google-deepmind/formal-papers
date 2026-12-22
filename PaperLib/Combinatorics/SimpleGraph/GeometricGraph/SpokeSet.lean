module

public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.CrossingFamily
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Spoke Sets for Planar Crossing Families

This module defines spoke sets (`PaperLib.EuclideanGeometry.IsSpokeSet`) for finite point sets in
`EuclideanSpace ℝ (Fin 2)` and proves Schnider's spoke-set existence theorem
(`PaperLib.EuclideanGeometry.exists_spokeSet_of_crossingFamily`): every crossing family `F` on a
nonempty finite planar point set `P` admits a spoke set `S` of cardinality `F.card`.

## Main declarations

* `PaperLib.EuclideanGeometry.IsSpokeSet`, `PaperLib.EuclideanGeometry.isSpokeSet_def`,
  `PaperLib.EuclideanGeometry.isSpokeSet_iff`: a finite collection `S` of pairwise nonparallel
  affine lines in `EuclideanSpace ℝ (Fin 2)` such that every unbounded connected component of
  `(⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ` contains at least one point of `P`.
* `PaperLib.EuclideanGeometry.exists_spokeSet_of_crossingFamily`: existence of a spoke set `S` with
  `S.card = F.card` for any crossing family `F` on a nonempty finite set `P`.

## References

* Tim Gehrunger, *Linear crossing families via dual levels*, arXiv:2609.29449 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set
open scoped Affine

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry
open scoped _root_.EuclideanGeometry

noncomputable section

/-! ### 1. Planar Quarter-Turn Rotation, Similarity Perturbation, and Spoke Lines -/

private lemma inner_fin_two (v q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v q = v.ofLp 0 * q.ofLp 0 + v.ofLp 1 * q.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private def rot90 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[-z 1, z 0]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp

private lemma rot90_ofLp_zero (z : EuclideanSpace ℝ (Fin 2)) :
    (rot90 z).ofLp 0 = -z.ofLp 1 := rfl

private lemma rot90_ofLp_one (z : EuclideanSpace ℝ (Fin 2)) :
    (rot90 z).ofLp 1 = z.ofLp 0 := rfl

private lemma inner_rot90_self (z : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rot90 z) z = 0 := by
  simp only [inner_fin_two, rot90_ofLp_zero, rot90_ofLp_one]
  ring

private lemma inner_rot90_left (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rot90 x) y = -inner ℝ x (rot90 y) := by
  simp only [inner_fin_two, rot90_ofLp_zero, rot90_ofLp_one]
  ring

private lemma inner_rot90_rot90 (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rot90 x) (rot90 y) = inner ℝ x y := by
  simp only [inner_fin_two, rot90_ofLp_zero, rot90_ofLp_one]
  ring

private lemma rot90_rot90 (z : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 z) = -z := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.neg_apply, rot90_ofLp_zero,
      rot90_ofLp_one]

private lemma orthonormal_decomp_2d (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v • u + inner ℝ (rot90 u) v • rot90 u = ‖u‖ ^ 2 • v := by
  rw [← real_inner_self_eq_norm_sq]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, inner_fin_two, rot90_ofLp_zero,
      rot90_ofLp_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    ring

private lemma det_inner_rot90_identity (w x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ w x * inner ℝ (rot90 w) y - inner ℝ w y * inner ℝ (rot90 w) x =
      ‖w‖ ^ 2 * inner ℝ (rot90 x) y := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_fin_two, rot90_ofLp_zero, rot90_ofLp_one]
  ring

private def simRot (ε : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.id + ε • rot90

private lemma simRot_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    simRot ε x = x + ε • rot90 x := rfl

private lemma inner_simRot (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (simRot ε x) (simRot ε y) = (1 + ε ^ 2) * inner ℝ x y := by
  simp only [simRot_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_rot90_left, rot90_rot90, inner_neg_right]
  ring

private lemma inner_simRot_rot90_left (ε : ℝ) (u y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (simRot ε (rot90 u)) y = inner ℝ (rot90 u) y - ε * inner ℝ u y := by
  rw [simRot_apply, rot90_rot90, inner_add_left, real_inner_smul_left, inner_neg_left]
  ring

private lemma rot90_simRot (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot90 (simRot ε x) = simRot ε (rot90 x) := by
  simp only [simRot_apply, map_add, map_smul]

private lemma simRot_surjective (ε : ℝ) (v' : EuclideanSpace ℝ (Fin 2)) :
    ∃ w : EuclideanSpace ℝ (Fin 2), simRot ε w = v' := by
  refine ⟨(1 + ε ^ 2)⁻¹ • (v' - ε • rot90 v'), ?_⟩
  have h1 : 1 + ε ^ 2 ≠ 0 := by positivity
  rw [map_smul, map_sub, map_smul, simRot_apply, simRot_apply, rot90_rot90]
  have hvec : (v' + ε • rot90 v') - ε • (rot90 v' + ε • (-v')) = (1 + ε ^ 2) • v' := by
    module
  rw [hvec, smul_smul, inv_mul_cancel₀ h1, one_smul]

private def spokeLine (m u : EuclideanSpace ℝ (Fin 2)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' m (ℝ ∙ u)

private lemma finrank_spokeLine {m u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    Module.finrank ℝ (spokeLine m u).direction = 1 := by
  rw [spokeLine, AffineSubspace.direction_mk']
  exact finrank_span_singleton hu

private lemma exists_smul_eq_of_inner_rot90_eq_zero {u y : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (h0 : inner ℝ (rot90 u) y = 0) : ∃ c : ℝ, c • u = y := by
  have hdecomp := orthonormal_decomp_2d u y
  rw [h0, zero_smul, add_zero] at hdecomp
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  refine ⟨(‖u‖ ^ 2)⁻¹ * inner ℝ u y, ?_⟩
  rw [mul_smul, hdecomp, smul_smul, inv_mul_cancel₀ hnorm, one_smul]

private lemma mem_spokeLine_iff {m u x : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    x ∈ spokeLine m u ↔ inner ℝ (rot90 u) (x - m) = 0 := by
  rw [spokeLine, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rw [← hc, real_inner_smul_right, inner_rot90_self, mul_zero]
  · exact exists_smul_eq_of_inner_rot90_eq_zero hu

private lemma not_parallel_spokeLine {m₁ u₁ m₂ u₂ : EuclideanSpace ℝ (Fin 2)}
    (h : inner ℝ (rot90 u₂) u₁ ≠ 0) :
    ¬ ((spokeLine m₁ u₁) ∥ (spokeLine m₂ u₂)) := by
  intro hpar
  have hdir := AffineSubspace.Parallel.direction_eq hpar
  rw [spokeLine, spokeLine, AffineSubspace.direction_mk', AffineSubspace.direction_mk'] at hdir
  have hu1 : u₁ ∈ ℝ ∙ u₂ := hdir ▸ Submodule.mem_span_singleton_self u₁
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu1
  apply h
  rw [← hc, real_inner_smul_right, inner_rot90_self, mul_zero]

/-! ### 2. Crossing Segment Midpoint-Normal Sign Relations -/

private lemma midpoint_sub_eq_left (a b : EuclideanSpace ℝ (Fin 2)) :
    a - (1 / 2 : ℝ) • (a + b) = -(1 / 2 : ℝ) • (b - a) := by
  module

private lemma midpoint_sub_eq_right (a b : EuclideanSpace ℝ (Fin 2)) :
    b - (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (b - a) := by
  module

private lemma inner_rot90_unit_sub (a b : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rot90 (‖b - a‖⁻¹ • (b - a))) (b - a) = 0 := by
  rw [map_smul, real_inner_smul_left, inner_rot90_self, mul_zero]

private lemma inner_unit_sub {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    inner ℝ (‖b - a‖⁻¹ • (b - a)) (b - a) = ‖b - a‖ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hu_norm : ‖‖b - a‖⁻¹ • (b - a)‖ = 1 := norm_smul_inv_norm hba
  calc inner ℝ (‖b - a‖⁻¹ • (b - a)) (b - a)
      = inner ℝ (‖b - a‖⁻¹ • (b - a)) (‖b - a‖ • (‖b - a‖⁻¹ • (b - a))) := by
          rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hba)]
    _ = ‖b - a‖ * ‖‖b - a‖⁻¹ • (b - a)‖ ^ 2 := by
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    _ = ‖b - a‖ := by rw [hu_norm, one_pow, mul_one]

private lemma inner_simRot_unit_midpoint_right (ε : ℝ) {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) :
    let u := ‖b - a‖⁻¹ • (b - a)
    inner ℝ (simRot ε (rot90 u)) (b - (1 / 2 : ℝ) • (a + b)) = -(ε / 2) * ‖b - a‖ := by
  intro u
  rw [inner_simRot_rot90_left, midpoint_sub_eq_right, real_inner_smul_right,
    real_inner_smul_right, inner_rot90_unit_sub, inner_unit_sub hab]
  ring

private lemma inner_simRot_unit_midpoint_left (ε : ℝ) {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) :
    let u := ‖b - a‖⁻¹ • (b - a)
    inner ℝ (simRot ε (rot90 u)) (a - (1 / 2 : ℝ) • (a + b)) = (ε / 2) * ‖b - a‖ := by
  intro u
  rw [inner_simRot_rot90_left, midpoint_sub_eq_left, real_inner_smul_right,
    real_inner_smul_right, inner_rot90_unit_sub, inner_unit_sub hab]
  ring

private lemma crossing_normal_sign {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hcr : AreCrossingSegments a₁ b₁ a₂ b₂) (ha₁ : a₁ ≠ b₁) (ha₂ : a₂ ≠ b₂) :
    let m₂ := (1 / 2 : ℝ) • (a₂ + b₂)
    let u₁ := ‖b₁ - a₁‖⁻¹ • (b₁ - a₁)
    let n₂ := rot90 (‖b₂ - a₂‖⁻¹ • (b₂ - a₂))
    inner ℝ n₂ u₁ ≠ 0 ∧
      0 < inner ℝ n₂ (b₁ - m₂) * inner ℝ n₂ u₁ ∧
      0 < inner ℝ n₂ (a₁ - m₂) * inner ℝ n₂ (-u₁) := by
  intro m₂ u₁ n₂
  set u₂ := ‖b₂ - a₂‖⁻¹ • (b₂ - a₂)
  have hba₁ : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr ha₁.symm
  have hba₂ : b₂ - a₂ ≠ 0 := sub_ne_zero.mpr ha₂.symm
  have hn1 : 0 < ‖b₁ - a₁‖ := norm_pos_iff.mpr hba₁
  have hu2_ne : u₂ ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hba₂)) hba₂
  have hba₁_eq : b₁ - a₁ = ‖b₁ - a₁‖ • u₁ :=
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hba₁) (b₁ - a₁)).symm
  have ha2_mem : inner ℝ n₂ (a₂ - m₂) = 0 := by
    rw [midpoint_sub_eq_left, real_inner_smul_right, inner_rot90_unit_sub, mul_zero]
  have hb2_mem : inner ℝ n₂ (b₂ - m₂) = 0 := by
    rw [midpoint_sub_eq_right, real_inner_smul_right, inner_rot90_unit_sub, mul_zero]
  have hcr' := hcr
  rw [areCrossingSegments_iff] at hcr'
  obtain ⟨p, hp₁, hp₂, _⟩ := hcr'
  obtain ⟨s, _, hps⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp hp₂).1
  obtain ⟨t, ⟨ht0, ht1⟩, hpt⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp hp₁).1
  have hp_line₂ : p - m₂ = (1 - s) • (a₂ - m₂) + s • (b₂ - m₂) := by
    rw [← hps, AffineMap.lineMap_apply_module]
    module
  have hp_mem : inner ℝ n₂ (p - m₂) = 0 := by
    rw [hp_line₂, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ha2_mem, hb2_mem, mul_zero, mul_zero, add_zero]
  have ha1_sub : a₁ - m₂ = (p - m₂) - t • (b₁ - a₁) := by
    rw [← hpt, AffineMap.lineMap_apply_module]
    module
  have hb1_sub : b₁ - m₂ = (p - m₂) + (1 - t) • (b₁ - a₁) := by
    rw [← hpt, AffineMap.lineMap_apply_module]
    module
  have hn2_ba1 : inner ℝ n₂ (b₁ - a₁) = ‖b₁ - a₁‖ * inner ℝ n₂ u₁ := by
    conv_lhs => rw [hba₁_eq]
    rw [real_inner_smul_right]
  have ha1_in : inner ℝ n₂ (a₁ - m₂) = -t * ‖b₁ - a₁‖ * inner ℝ n₂ u₁ := by
    rw [ha1_sub, inner_sub_right, hp_mem, zero_sub, real_inner_smul_right, hn2_ba1]
    ring
  have hb1_in : inner ℝ n₂ (b₁ - m₂) = (1 - t) * ‖b₁ - a₁‖ * inner ℝ n₂ u₁ := by
    rw [hb1_sub, inner_add_right, hp_mem, zero_add, real_inner_smul_right, hn2_ba1]
    ring
  have hn2u1_ne : inner ℝ n₂ u₁ ≠ 0 := by
    intro hzero
    have ha1_0 : inner ℝ n₂ (a₁ - m₂) = 0 := by rw [ha1_in, hzero, mul_zero]
    obtain ⟨c₁, hc₁⟩ := exists_smul_eq_of_inner_rot90_eq_zero hu2_ne ha2_mem
    obtain ⟨c₂, hc₂⟩ := exists_smul_eq_of_inner_rot90_eq_zero hu2_ne hb2_mem
    obtain ⟨c₃, hc₃⟩ := exists_smul_eq_of_inner_rot90_eq_zero hu2_ne ha1_0
    have hcol : Collinear ℝ ({a₂, b₂, a₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨m₂, u₂, fun q hq ↦ ?_⟩
      rcases hq with rfl | rfl | rfl
      · exact ⟨c₁, eq_add_of_sub_eq hc₁.symm⟩
      · exact ⟨c₂, eq_add_of_sub_eq hc₂.symm⟩
      · exact ⟨c₃, eq_add_of_sub_eq hc₃.symm⟩
    exact hcr.symm.not_collinear_one_two_three hcol
  refine ⟨hn2u1_ne, ?_, ?_⟩
  · rw [hb1_in]
    have hpos : (1 - t) * ‖b₁ - a₁‖ * inner ℝ n₂ u₁ * inner ℝ n₂ u₁ =
        (1 - t) * ‖b₁ - a₁‖ * (inner ℝ n₂ u₁) ^ 2 := by ring
    rw [hpos]
    have ht1' : 0 < 1 - t := sub_pos.mpr ht1
    positivity
  · rw [ha1_in, inner_neg_right]
    have hpos : -t * ‖b₁ - a₁‖ * inner ℝ n₂ u₁ * -inner ℝ n₂ u₁ =
        t * ‖b₁ - a₁‖ * (inner ℝ n₂ u₁) ^ 2 := by ring
    rw [hpos]
    positivity

private lemma same_sign_sub_of_abs_lt {α δ : ℝ} (h : |δ| < |α|) : 0 < (α - δ) * α := by
  have hα : 0 < |α| := lt_of_le_of_lt (abs_nonneg δ) h
  have hdiff : 0 < |α| - |δ| := sub_pos.mpr h
  have hle : δ * α ≤ |δ| * |α| := by
    rw [← abs_mul]
    exact le_abs_self (δ * α)
  have hid : (α - δ) * α = |α| ^ 2 - δ * α := by
    rw [sq_abs]
    ring
  nlinarith

private lemma pos_mul_of_same_sign {a b c d : ℝ}
    (h1 : 0 < a * b) (h2 : 0 < b * c) (h3 : 0 < d * c) : 0 < d * a := by
  have hb : 0 < b ^ 2 := sq_pos_of_ne_zero (right_ne_zero_of_mul (ne_of_gt h1))
  have hc : 0 < c ^ 2 := sq_pos_of_ne_zero (right_ne_zero_of_mul (ne_of_gt h2))
  have hprod : 0 < (a * b) * (b * c) * (d * c) := mul_pos (mul_pos h1 h2) h3
  have hfac : (a * b) * (b * c) * (d * c) = (d * a) * (b ^ 2 * c ^ 2) := by ring
  rw [hfac] at hprod
  exact pos_of_mul_pos_left hprod (by positivity)

/-! ### 3. Connected Components of Spoke-Line Complements and Recession Ray -/

private lemma connectedComponentIn_compl_spokeLines {k : ℕ}
    (m u : Fin k → EuclideanSpace ℝ (Fin 2)) (hu : ∀ i, u i ≠ 0)
    (S : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hS : ∀ L, L ∈ S ↔ ∃ i : Fin k, L = spokeLine (m i) (u i))
    {x : EuclideanSpace ℝ (Fin 2)}
    (hxU : x ∈ (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ) :
    let σ : Fin k → ℝ := fun i ↦ if 0 < inner ℝ (rot90 (u i)) (x - m i) then 1 else -1
    connectedComponentIn (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ x =
      {y | ∀ i : Fin k, 0 < σ i * inner ℝ (rot90 (u i)) (y - m i)} := by
  intro σ
  set U : Set (EuclideanSpace ℝ (Fin 2)) :=
    (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ
  set C : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | ∀ i : Fin k, 0 < σ i * inner ℝ (rot90 (u i)) (y - m i)}
  set C' : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | ∀ i : Fin k, 0 ≤ σ i * inner ℝ (rot90 (u i)) (y - m i)}
  have mem_U_iff : ∀ y, y ∈ U ↔ ∀ i : Fin k, inner ℝ (rot90 (u i)) (y - m i) ≠ 0 := by
    intro y
    simp only [U, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro h i hi
      exact h (spokeLine (m i) (u i)) ((hS _).mpr ⟨i, rfl⟩)
        ((mem_spokeLine_iff (hu i)).mpr hi)
    · intro h L hL hyL
      obtain ⟨i, rfl⟩ := (hS L).mp hL
      exact h i ((mem_spokeLine_iff (hu i)).mp hyL)
  have hσ_ne : ∀ i, σ i ≠ 0 := fun i ↦ by
    dsimp [σ]
    split_ifs <;> norm_num
  have hxC : x ∈ C := by
    intro i
    have hxi := (mem_U_iff x).mp hxU i
    dsimp [σ]
    split_ifs with hpos
    · simpa using hpos
    · have hneg : inner ℝ (rot90 (u i)) (x - m i) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hxi
      linarith
  have hCU : C ⊆ U := by
    intro y hyC
    rw [mem_U_iff]
    intro i hzero
    have hyi := hyC i
    rw [hzero, mul_zero] at hyi
    exact lt_irrefl 0 hyi
  have hC_conv : Convex ℝ C := by
    rw [show C = ⋂ i : Fin k, {y | 0 < σ i * inner ℝ (rot90 (u i)) (y - m i)} by
      ext y; simp [C]]
    refine convex_iInter fun i y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_
    simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    have hsub : (a • y₁ + b • y₂) - m i = a • (y₁ - m i) + b • (y₂ - m i) := by
      calc (a • y₁ + b • y₂) - m i = (a • y₁ + b • y₂) - (a + b) • m i := by rw [hab, one_smul]
        _ = a • (y₁ - m i) + b • (y₂ - m i) := by module
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hlin : σ i * (a * inner ℝ (rot90 (u i)) (y₁ - m i) +
        b * inner ℝ (rot90 (u i)) (y₂ - m i)) =
        a * (σ i * inner ℝ (rot90 (u i)) (y₁ - m i)) +
        b * (σ i * inner ℝ (rot90 (u i)) (y₂ - m i)) := by ring
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact hy₂
    · have h1 : 0 < a * (σ i * inner ℝ (rot90 (u i)) (y₁ - m i)) := mul_pos ha_pos hy₁
      have h2 : 0 ≤ b * (σ i * inner ℝ (rot90 (u i)) (y₂ - m i)) :=
        mul_nonneg hb (le_of_lt hy₂)
      linarith
  have hC_sub : C ⊆ connectedComponentIn U x :=
    calc C = connectedComponentIn C x := (hC_conv.isPreconnected.connectedComponentIn hxC).symm
      _ ⊆ connectedComponentIn U x := connectedComponentIn_mono x hCU
  have hC_open : IsOpen C := by
    rw [show C = ⋂ i : Fin k, {y | 0 < σ i * inner ℝ (rot90 (u i)) (y - m i)} by
      ext y; simp [C]]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
    exact continuous_const.mul (continuous_const.inner (continuous_id.sub continuous_const))
  have hC'_closed : IsClosed C' := by
    rw [show C' = ⋂ i : Fin k, {y | 0 ≤ σ i * inner ℝ (rot90 (u i)) (y - m i)} by
      ext y; simp [C']]
    refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
    exact continuous_const.mul (continuous_const.inner (continuous_id.sub continuous_const))
  have h_pre_eq : (Subtype.val ⁻¹' C : Set U) = Subtype.val ⁻¹' C' := by
    ext ⟨y, hyU⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, C, C']
    refine ⟨fun h i ↦ le_of_lt (h i), fun h i ↦ lt_of_le_of_ne (h i) ?_⟩
    exact (mul_ne_zero (hσ_ne i) ((mem_U_iff y).mp hyU i)).symm
  have hA_clopen : IsClopen (Subtype.val ⁻¹' C : Set U) :=
    ⟨h_pre_eq ▸ hC'_closed.preimage continuous_subtypeVal,
      hC_open.preimage continuous_subtypeVal⟩
  have h_comp : connectedComponent (⟨x, hxU⟩ : U) ⊆ Subtype.val ⁻¹' C :=
    IsClopen.connectedComponent_subset hA_clopen hxC
  refine Set.Subset.antisymm ?_ hC_sub
  rw [connectedComponentIn_eq_image hxU]
  rintro y ⟨⟨z, hzU⟩, hz, rfl⟩
  exact h_comp hz

private lemma exists_unit_recession_of_unbounded {k : ℕ}
    (m n : Fin k → EuclideanSpace ℝ (Fin 2)) (σ : Fin k → ℝ)
    (hunb : ¬ Bornology.IsBounded
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin k, 0 < σ i * inner ℝ (n i) (y - m i)}) :
    ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧ ∀ i : Fin k, 0 ≤ σ i * inner ℝ (n i) v := by
  set C : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | ∀ i : Fin k, 0 < σ i * inner ℝ (n i) (y - m i)}
  have hex : ∀ r : ℕ, ∃ y ∈ C, (r + 1 : ℝ) < ‖y‖ := by
    intro r
    have hnot : ¬ (C ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + 1 : ℝ)) := fun h ↦
      hunb ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨r + 1, h⟩)
    obtain ⟨y, hyC, hy_ball⟩ := Set.not_subset.mp hnot
    refine ⟨y, hyC, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy_ball
    exact hy_ball
  choose y hyC hy_norm using hex
  have hy_pos : ∀ r : ℕ, 0 < ‖y r‖ := fun r ↦ by
    have hr : (0 : ℝ) < r + 1 := by positivity
    linarith [hy_norm r]
  let u_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun r ↦ ‖y r‖⁻¹ • y r
  have hu_sphere : ∀ r : ℕ, u_seq r ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun r ↦ by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (norm_ne_zero_iff.mp (ne_of_gt (hy_pos r)))
  obtain ⟨v, hv_sphere, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).tendsto_subseq hu_sphere
  refine ⟨v, mem_sphere_zero_iff_norm.mp hv_sphere, fun i ↦ ?_⟩
  have htend_inner : Filter.Tendsto (fun r ↦ σ i * inner ℝ (n i) (u_seq (φ r)))
      Filter.atTop (nhds (σ i * inner ℝ (n i) v)) :=
    Filter.Tendsto.const_mul (σ i)
      ((continuous_const.inner continuous_id).tendsto v |>.comp hφ_tend)
  have hinv_le : ∀ r : ℕ, ‖y (φ r)‖⁻¹ ≤ ((r : ℝ) + 1)⁻¹ := fun r ↦ by
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hle : (r : ℝ) + 1 ≤ ‖y (φ r)‖ := by
      have h1 : (r : ℝ) + 1 ≤ (φ r : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le r) 1
      linarith [hy_norm (φ r)]
    exact inv_anti₀ hr1 hle
  have hinv_tend : Filter.Tendsto (fun r : ℕ ↦ ‖y (φ r)‖⁻¹) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun r ↦ inv_nonneg.mpr (le_of_lt (hy_pos (φ r)))) hinv_le
    have hadd : Filter.Tendsto (fun r : ℕ ↦ (r : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hadd
  have htail_tend : Filter.Tendsto
      (fun r : ℕ ↦ ‖y (φ r)‖⁻¹ * (σ i * inner ℝ (n i) (m i))) Filter.atTop (nhds 0) := by
    simpa using hinv_tend.mul_const (σ i * inner ℝ (n i) (m i))
  have hdiff_tend : Filter.Tendsto
      (fun r : ℕ ↦ σ i * inner ℝ (n i) (u_seq (φ r)) -
        ‖y (φ r)‖⁻¹ * (σ i * inner ℝ (n i) (m i)))
      Filter.atTop (nhds (σ i * inner ℝ (n i) v)) := by
    simpa using htend_inner.sub htail_tend
  have hle_neg : -(σ i * inner ℝ (n i) v) ≤ 0 := by
    refine le_of_tendsto hdiff_tend.neg (Filter.Eventually.of_forall fun r ↦ ?_)
    have hpos_r := hyC (φ r) i
    have hyn : 0 < ‖y (φ r)‖ := hy_pos (φ r)
    have hid : σ i * inner ℝ (n i) (u_seq (φ r)) -
        ‖y (φ r)‖⁻¹ * (σ i * inner ℝ (n i) (m i)) =
        ‖y (φ r)‖⁻¹ * (σ i * inner ℝ (n i) (y (φ r) - m i)) := by
      simp only [u_seq, real_inner_smul_right, inner_sub_right]
      ring
    rw [hid]
    exact neg_nonpos.mpr (le_of_lt (mul_pos (inv_pos.mpr hyn) hpos_r))
  linarith

private lemma exists_strict_recession {k : ℕ}
    (u n : Fin k → EuclideanSpace ℝ (Fin 2)) (σ : Fin k → ℝ)
    (hu : ∀ i, u i ≠ 0) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hn : ∀ i, n i = rot90 (u i))
    (hnonpar : ∀ i j : Fin k, i ≠ j → inner ℝ (n j) (u i) ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (hv_norm : ‖v‖ = 1)
    (hv_nonneg : ∀ i : Fin k, 0 ≤ σ i * inner ℝ (n i) v) :
    ∃ v' : EuclideanSpace ℝ (Fin 2), ∀ i : Fin k, 0 < σ i * inner ℝ (n i) v' := by
  classical
  by_cases hall : ∀ i : Fin k, inner ℝ (n i) v ≠ 0
  · refine ⟨v, fun i ↦ lt_of_le_of_ne (hv_nonneg i) ?_⟩
    have hσ_ne : σ i ≠ 0 := by rcases hσ i with h | h <;> norm_num [h]
    exact (mul_ne_zero hσ_ne (hall i)).symm
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hother : ∀ j : Fin k, j ≠ i₀ → inner ℝ (n j) v ≠ 0 := by
      intro j hji hj0
      have hdecomp_i := orthonormal_decomp_2d v (u i₀)
      have hdecomp_j := orthonormal_decomp_2d v (u j)
      have hrot_i : inner ℝ (rot90 v) (u i₀) = 0 := by
        rw [inner_rot90_left, ← hn i₀, real_inner_comm, hi₀, neg_zero]
      have hrot_j : inner ℝ (rot90 v) (u j) = 0 := by
        rw [inner_rot90_left, ← hn j, real_inner_comm, hj0, neg_zero]
      rw [hv_norm, one_pow, one_smul, hrot_i, zero_smul, add_zero] at hdecomp_i
      rw [hv_norm, one_pow, one_smul, hrot_j, zero_smul, add_zero] at hdecomp_j
      apply hnonpar i₀ j hji.symm
      rw [← hdecomp_i, real_inner_smul_right, hj0, mul_zero]
    have hother_pos : ∀ j : Fin k, j ≠ i₀ → 0 < σ j * inner ℝ (n j) v := fun j hji ↦ by
      have hσ_ne : σ j ≠ 0 := by rcases hσ j with h | h <;> norm_num [h]
      exact lt_of_le_of_ne (hv_nonneg j) (mul_ne_zero hσ_ne (hother j hji)).symm
    let b : Fin k → ℝ := fun j ↦
      (σ j * inner ℝ (n j) v) / (|inner ℝ (n j) (n i₀)| + 1)
    let B : Finset ℝ := insert 1 ((Finset.univ.erase i₀).image b)
    have hB_ne : B.Nonempty := Finset.insert_nonempty _ _
    let η : ℝ := B.min' hB_ne
    have hη_pos : 0 < η := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr_img
      · norm_num
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr_img
        have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        have hnum := hother_pos j hji
        positivity
    have hη_bound : ∀ j : Fin k, j ≠ i₀ →
        η * |inner ℝ (n j) (n i₀)| < σ j * inner ℝ (n j) v := by
      intro j hji
      have hj_mem : b j ∈ B := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem b (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
      have hle : η ≤ b j := Finset.min'_le B (b j) hj_mem
      have hden : 0 < |inner ℝ (n j) (n i₀)| + 1 := by positivity
      have hmul : η * (|inner ℝ (n j) (n i₀)| + 1) ≤ σ j * inner ℝ (n j) v := by
        calc η * (|inner ℝ (n j) (n i₀)| + 1)
            ≤ b j * (|inner ℝ (n j) (n i₀)| + 1) := mul_le_mul_of_nonneg_right hle (le_of_lt hden)
          _ = σ j * inner ℝ (n j) v := div_mul_cancel₀ _ (ne_of_gt hden)
      linarith
    refine ⟨v + (η * σ i₀) • n i₀, fun j ↦ ?_⟩
    by_cases hji : j = i₀
    · subst hji
      rw [inner_add_right, real_inner_smul_right, hi₀, zero_add]
      have hσ_sq : σ j * (η * σ j * inner ℝ (n j) (n j)) = η * (σ j ^ 2 * inner ℝ (n j) (n j)) := by
        ring
      rw [hσ_sq]
      have hσ1 : σ j ^ 2 = 1 := by rcases hσ j with h | h <;> norm_num [h]
      have hn_pos : 0 < inner ℝ (n j) (n j) := by
        rw [hn j, inner_rot90_rot90, real_inner_self_eq_norm_sq]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hu j))
      rw [hσ1, one_mul]
      exact mul_pos hη_pos hn_pos
    · rw [inner_add_right, real_inner_smul_right]
      have hbd := hη_bound j hji
      have habs : -(η * (σ j * σ i₀ * inner ℝ (n j) (n i₀))) ≤
          η * |inner ℝ (n j) (n i₀)| := by
        have hσj : |σ j| = 1 := by rcases hσ j with h | h <;> norm_num [h]
        have hσi0 : |σ i₀| = 1 := by rcases hσ i₀ with h | h <;> norm_num [h]
        have heq : |σ j * σ i₀ * inner ℝ (n j) (n i₀)| = |inner ℝ (n j) (n i₀)| := by
          rw [abs_mul, abs_mul, hσj, hσi0, one_mul, one_mul]
        calc -(η * (σ j * σ i₀ * inner ℝ (n j) (n i₀)))
            ≤ |-(η * (σ j * σ i₀ * inner ℝ (n j) (n i₀)))| := le_abs_self _
          _ = |η| * |σ j * σ i₀ * inner ℝ (n j) (n i₀)| := by rw [abs_neg, abs_mul]
          _ = η * |inner ℝ (n j) (n i₀)| := by rw [abs_of_pos hη_pos, heq]
      have hlin : σ j * (inner ℝ (n j) v + η * σ i₀ * inner ℝ (n j) (n i₀)) =
          σ j * inner ℝ (n j) v + η * (σ j * σ i₀ * inner ℝ (n j) (n i₀)) := by ring
      rw [hlin]
      linarith

/-! ### 4. Main Spoke-Set Construction Theorem -/

/-- A finite collection `S` of affine lines in `EuclideanSpace ℝ (Fin 2)` is a **spoke set**
for a finite point set `P` if `S` consists of pairwise nonparallel `1`-dimensional affine
subspaces such that every unbounded connected component of `(⋃ L ∈ S, (L : Set _))ᶜ` contains
at least one point of `P`. -/
def IsSpokeSet (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (S : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  (∀ L ∈ S, Module.finrank ℝ L.direction = 1) ∧
  (S : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).Pairwise (fun L₁ L₂ ↦ ¬ (L₁ ∥ L₂)) ∧
  ∀ x ∈ (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ,
    ¬ Bornology.IsBounded
      (connectedComponentIn (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ x) →
    ∃ p ∈ P,
      p ∈ connectedComponentIn (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ x

/-- Definitional expansion of `PaperLib.EuclideanGeometry.IsSpokeSet`. -/
theorem isSpokeSet_def (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (S : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) :
    IsSpokeSet P S ↔
      (∀ L ∈ S, Module.finrank ℝ L.direction = 1) ∧
      (S : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).Pairwise (fun L₁ L₂ ↦ ¬ (L₁ ∥ L₂)) ∧
      ∀ x ∈ (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ,
        ¬ Bornology.IsBounded
          (connectedComponentIn (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ x) →
        ∃ p ∈ P,
          p ∈ connectedComponentIn (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ x := by
  rfl

/-- Characterization of `PaperLib.EuclideanGeometry.IsSpokeSet`. -/
theorem isSpokeSet_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {S : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))} :
    IsSpokeSet P S ↔
      (∀ L ∈ S, Module.finrank ℝ L.direction = 1) ∧
      (S : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).Pairwise (fun L₁ L₂ ↦ ¬ (L₁ ∥ L₂)) ∧
      ∀ x ∈ (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ,
        ¬ Bornology.IsBounded
          (connectedComponentIn (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ x) →
        ∃ p ∈ P,
          p ∈ connectedComponentIn (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ x :=
  Iff.rfl

/-- **Schnider's spoke-set theorem**: every crossing family `F` on a nonempty finite planar point
set `P` admits a spoke set `S` with `S.card = F.card`. -/
theorem exists_spokeSet_of_crossingFamily
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : P.Nonempty)
    {F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hF : IsCrossingFamilyOn P F) :
    ∃ S : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      S.card = F.card ∧ IsSpokeSet P S := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · refine ⟨∅, rfl, ?_⟩
    rw [isSpokeSet_def]
    refine ⟨fun L hL ↦ (Finset.notMem_empty L hL).elim, by simp, ?_⟩
    intro x _ _
    obtain ⟨p, hp⟩ := hP
    have huniv : (⋃ L ∈ (∅ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
        (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ = Set.univ := by
      ext y; simp
    rw [huniv, isPreconnected_univ.connectedComponentIn (Set.mem_univ x)]
    exact ⟨p, hp, Set.mem_univ p⟩
  · rw [isCrossingFamilyOn_iff, isCrossingFamily_iff] at hF
    obtain ⟨⟨hF_diag, hF_cross⟩, hF_mem⟩ := hF
    set k := F.card
    have hk_pos : 0 < k := Finset.card_pos.mpr hF_ne
    let e := F.equivFin.symm
    let a : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ (e i).val.out.1
    let b : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ (e i).val.out.2
    have hab_eq : ∀ i : Fin k, s(a i, b i) = (e i).val := fun i ↦ (e i).val.out_eq
    have haP : ∀ i : Fin k, a i ∈ P := fun i ↦
      hF_mem (e i).val (e i).property (a i) (hab_eq i ▸ Sym2.mem_mk_left (a i) (b i))
    have hbP : ∀ i : Fin k, b i ∈ P := fun i ↦
      hF_mem (e i).val (e i).property (b i) (hab_eq i ▸ Sym2.mem_mk_right (a i) (b i))
    have hab_ne : ∀ i : Fin k, a i ≠ b i := fun i ↦ by
      have hnd := hF_diag (e i).val (e i).property
      rw [← hab_eq i, Sym2.mk_isDiag_iff] at hnd
      exact hnd
    have hcross : ∀ i j : Fin k, i ≠ j → AreCrossingSegments (a i) (b i) (a j) (b j) := by
      intro i j hij
      have hij_edge : (e i).val ≠ (e j).val := fun heq ↦
        hij (e.injective (Subtype.ext heq))
      obtain ⟨c₁, c₂, d₁, d₂, hc, hd, hcr⟩ :=
        hF_cross (e i).val (e i).property (e j).val (e j).property hij_edge
      have hs1 : s(a i, b i) = s(c₁, c₂) := (hab_eq i).trans hc
      have hs2 : s(a j, b j) = s(d₁, d₂) := (hab_eq j).trans hd
      rcases Sym2.eq_iff.mp hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcr
      · exact hcr.swap_right
      · exact hcr.swap_left
      · exact hcr.swap_left.swap_right
    let m : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ (1 / 2 : ℝ) • (a i + b i)
    let u : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ ‖b i - a i‖⁻¹ • (b i - a i)
    let n : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ rot90 (u i)
    have hnorm_ba : ∀ i, 0 < ‖b i - a i‖ :=
      fun i ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hab_ne i).symm)
    have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦
      norm_smul_inv_norm (sub_ne_zero.mpr (hab_ne i).symm)
    have hcr_geom : ∀ i j : Fin k, i ≠ j →
        inner ℝ (n j) (u i) ≠ 0 ∧
        0 < inner ℝ (n j) (b i - m j) * inner ℝ (n j) (u i) ∧
        0 < inner ℝ (n j) (a i - m j) * inner ℝ (n j) (-u i) :=
      fun i j hij ↦ crossing_normal_sign (hcross i j hij) (hab_ne i) (hab_ne j)
    let boundA : Fin k × Fin k → ℝ := fun p ↦
      |inner ℝ (n p.2) (a p.1 - m p.2)| / (|inner ℝ (u p.2) (a p.1 - m p.2)| + 1)
    let boundB : Fin k × Fin k → ℝ := fun p ↦
      |inner ℝ (n p.2) (b p.1 - m p.2)| / (|inner ℝ (u p.2) (b p.1 - m p.2)| + 1)
    let offDiag : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    let Bset : Finset ℝ := insert 1 (offDiag.image boundA ∪ offDiag.image boundB)
    have hBset_ne : Bset.Nonempty := Finset.insert_nonempty _ _
    let ε : ℝ := (1 / 2 : ℝ) * Bset.min' hBset_ne
    have hBset_pos : ∀ r ∈ Bset, (0 : ℝ) < r := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr_un
      · norm_num
      · rcases Finset.mem_union.mp hr_un with hrA | hrB
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hrA
          have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          have ha_ne : inner ℝ (n p.2) (a p.1 - m p.2) ≠ 0 := by
            have hpos := (hcr_geom p.1 p.2 hp_ne).2.2
            exact left_ne_zero_of_mul (ne_of_gt hpos)
          positivity
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hrB
          have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          have hb_ne : inner ℝ (n p.2) (b p.1 - m p.2) ≠ 0 := by
            have hpos := (hcr_geom p.1 p.2 hp_ne).2.1
            exact left_ne_zero_of_mul (ne_of_gt hpos)
          positivity
    have hmin_pos : 0 < Bset.min' hBset_ne := (Finset.lt_min'_iff Bset hBset_ne).mpr hBset_pos
    have hε_pos : 0 < ε := by positivity
    have hε_lt_A : ∀ i j : Fin k, i ≠ j → ε < boundA (i, j) := fun i j hij ↦ by
      have hmem : boundA (i, j) ∈ Bset := Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem boundA
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)))
      have hle : Bset.min' hBset_ne ≤ boundA (i, j) := Finset.min'_le Bset _ hmem
      dsimp only [ε]
      linarith
    have hε_lt_B : ∀ i j : Fin k, i ≠ j → ε < boundB (i, j) := fun i j hij ↦ by
      have hmem : boundB (i, j) ∈ Bset := Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem boundB
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)))
      have hle : Bset.min' hBset_ne ≤ boundB (i, j) := Finset.min'_le Bset _ hmem
      dsimp only [ε]
      linarith
    let u_ε : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ simRot ε (u i)
    let n_ε : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ simRot ε (n i)
    have hn_ε_eq : ∀ i, n_ε i = rot90 (u_ε i) := fun i ↦ (rot90_simRot ε (u i)).symm
    have hu_ε_ne : ∀ i, u_ε i ≠ 0 := fun i ↦ by
      intro h0
      have h1 : inner ℝ (u_ε i) (u_ε i) = 0 := by rw [h0, inner_zero_left]
      rw [inner_simRot, real_inner_self_eq_norm_sq, hu_norm i, one_pow, mul_one] at h1
      linarith [sq_nonneg ε]
    have hnonpar_inner : ∀ i j : Fin k, i ≠ j → inner ℝ (n_ε j) (u_ε i) ≠ 0 := by
      intro i j hij
      rw [inner_simRot]
      exact mul_ne_zero (by positivity) (hcr_geom i j hij).1
    let L_ε : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ spokeLine (m i) (u_ε i)
    have hL_nonpar : ∀ i j : Fin k, i ≠ j → ¬ ((L_ε i) ∥ (L_ε j)) := fun i j hij ↦
      not_parallel_spokeLine (hn_ε_eq j ▸ hnonpar_inner i j hij)
    have hL_inj : Function.Injective L_ε := fun i j hij ↦ by
      by_contra hne
      exact hL_nonpar i j hne (hij ▸ AffineSubspace.Parallel.refl _)
    let S : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := Finset.univ.image L_ε
    have hS_mem : ∀ L, L ∈ S ↔ ∃ i : Fin k, L = spokeLine (m i) (u_ε i) := fun L ↦
      ⟨fun hL ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hL; ⟨i, hi.symm⟩,
       fun ⟨i, hi⟩ ↦ hi ▸ Finset.mem_image_of_mem L_ε (Finset.mem_univ i)⟩
    refine ⟨S, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective Finset.univ hL_inj, Finset.card_fin]
    · intro L hL
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
      exact finrank_spokeLine (hu_ε_ne i)
    · intro L₁ hL₁ L₂ hL₂ hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL₁
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hL₂
      exact hL_nonpar i j (fun hij ↦ hne (congrArg L_ε hij))
    · intro x hxU hunb
      let σ : Fin k → ℝ := fun i ↦ if 0 < inner ℝ (n_ε i) (x - m i) then 1 else -1
      have hσ_cases : ∀ i, σ i = 1 ∨ σ i = -1 := fun i ↦ by
        dsimp [σ]; split_ifs <;> simp
      have hcomp_eq : connectedComponentIn
          (⋃ L ∈ S, (L : Set (EuclideanSpace ℝ (Fin 2))))ᶜ x =
          {y | ∀ i : Fin k, 0 < σ i * inner ℝ (n_ε i) (y - m i)} := by
        simpa only [hn_ε_eq, σ] using
          connectedComponentIn_compl_spokeLines m u_ε hu_ε_ne S hS_mem hxU
      rw [hcomp_eq] at hunb ⊢
      obtain ⟨v, hv_norm, hv_nonneg⟩ := exists_unit_recession_of_unbounded m n_ε σ hunb
      obtain ⟨v', hv'_pos⟩ := exists_strict_recession
        u_ε n_ε σ hu_ε_ne hσ_cases hn_ε_eq hnonpar_inner v hv_norm hv_nonneg
      obtain ⟨w, hw⟩ := simRot_surjective ε v'
      have hw_pos : ∀ i : Fin k, 0 < σ i * inner ℝ (n i) w := fun i ↦ by
        have hv'_i := hv'_pos i
        rw [← hw, inner_simRot] at hv'_i
        have hlin : σ i * ((1 + ε ^ 2) * inner ℝ (n i) w) =
            (1 + ε ^ 2) * (σ i * inner ℝ (n i) w) := by ring
        rw [hlin] at hv'_i
        exact pos_of_mul_pos_right hv'_i (by positivity)
      let z : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦
        if inner ℝ (n i) w < 0 then u i else -u i
      have hJw_pos : ∀ i : Fin k, 0 < inner ℝ (rot90 w) (z i) := fun i ↦ by
        dsimp [z]
        split_ifs with hlt
        · rw [inner_rot90_left, real_inner_comm]
          change 0 < -inner ℝ (n i) w
          linarith
        · rw [inner_neg_right, inner_rot90_left, neg_neg, real_inner_comm]
          change 0 < inner ℝ (n i) w
          have hne : inner ℝ (n i) w ≠ 0 := right_ne_zero_of_mul (ne_of_gt (hw_pos i))
          exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have hw_norm_pos : 0 < ‖w‖ ^ 2 := by
        have hw0 : w ≠ 0 := fun h0 ↦ by
          have h := hJw_pos ⟨0, hk_pos⟩
          rw [h0, map_zero, inner_zero_left] at h
          exact lt_irrefl 0 h
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw0)
      let r : Fin k → ℝ := fun i ↦ inner ℝ w (z i) / inner ℝ (rot90 w) (z i)
      obtain ⟨i₀, _, hi₀_max⟩ :=
        Finset.exists_max_image Finset.univ r ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      have hz_cross : ∀ j : Fin k, j ≠ i₀ → 0 < σ j * inner ℝ (n j) (z i₀) := by
        intro j hji
        have hr_le : r j ≤ r i₀ := hi₀_max j (Finset.mem_univ j)
        have hdj : 0 < inner ℝ (rot90 w) (z j) := hJw_pos j
        have hdi : 0 < inner ℝ (rot90 w) (z i₀) := hJw_pos i₀
        have hmul_le : inner ℝ w (z j) * inner ℝ (rot90 w) (z i₀) ≤
            inner ℝ w (z i₀) * inner ℝ (rot90 w) (z j) :=
          (div_le_div_iff₀ hdj hdi).mp hr_le
        have hdet : ‖w‖ ^ 2 * inner ℝ (rot90 (z j)) (z i₀) ≤ 0 := by
          rw [← det_inner_rot90_identity w (z j) (z i₀)]
          linarith
        have hnonpos : inner ℝ (rot90 (z j)) (z i₀) ≤ 0 :=
          nonpos_of_mul_nonpos_right hdet hw_norm_pos
        have hne_rot : inner ℝ (rot90 (z j)) (z i₀) ≠ 0 := by
          have hcr_ji := (hcr_geom i₀ j (Ne.symm hji)).1
          dsimp [z]
          split_ifs
          · exact hcr_ji
          · rw [inner_neg_right, neg_eq_zero]; exact hcr_ji
          · rw [map_neg, inner_neg_left, neg_eq_zero]; exact hcr_ji
          · rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]; exact hcr_ji
        have hneg : inner ℝ (rot90 (z j)) (z i₀) < 0 := lt_of_le_of_ne hnonpos hne_rot
        have hwj := hw_pos j
        by_cases hlt : inner ℝ (n j) w < 0
        · have hzj : z j = u j := ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)
          rw [hzj] at hneg
          have hσj : σ j < 0 := by nlinarith
          have hnj : inner ℝ (n j) (z i₀) < 0 := hneg
          nlinarith
        · have hzj : z j = -u j := ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim)
          rw [hzj, map_neg, inner_neg_left] at hneg
          have hnj : 0 < inner ℝ (n j) (z i₀) := by linarith
          have hlt' : 0 < inner ℝ (n j) w :=
            lt_of_le_of_ne (not_lt.mp hlt) (right_ne_zero_of_mul (ne_of_gt hwj)).symm
          have hσj : 0 < σ j := by nlinarith
          nlinarith
      let p : EuclideanSpace ℝ (Fin 2) := if inner ℝ (n i₀) w < 0 then b i₀ else a i₀
      refine ⟨p, ?_, fun j ↦ ?_⟩
      · dsimp [p]
        split_ifs
        · exact hbP i₀
        · exact haP i₀
      · by_cases hji : j = i₀
        · subst hji
          have hwi0 := hw_pos j
          by_cases hlt : inner ℝ (n j) w < 0
          · have hp_eq : p = b j := ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)
            rw [hp_eq, inner_simRot_unit_midpoint_right ε (hab_ne j)]
            have hσj : σ j < 0 := by nlinarith
            have hneg_σ : 0 < -σ j := by linarith
            have hba := hnorm_ba j
            rw [show σ j * (-(ε / 2) * ‖b j - a j‖) =
              (-σ j) * ((ε / 2) * ‖b j - a j‖) by ring]
            positivity
          · have hp_eq : p = a j := ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim)
            rw [hp_eq, inner_simRot_unit_midpoint_left ε (hab_ne j)]
            have hlt' : 0 < inner ℝ (n j) w :=
              lt_of_le_of_ne (not_lt.mp hlt) (right_ne_zero_of_mul (ne_of_gt hwi0)).symm
            have hσj : 0 < σ j := by nlinarith
            have hba := hnorm_ba j
            positivity
        · have hzc := hz_cross j hji
          by_cases hlt : inner ℝ (n i₀) w < 0
          · have hp_eq : p = b i₀ := ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)
            have hzi0 : z i₀ = u i₀ := ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)
            rw [hzi0] at hzc
            rw [hp_eq]
            have hε_B' := hε_lt_B i₀ j (Ne.symm hji)
            dsimp [boundB] at hε_B'
            have hden : 0 < |inner ℝ (u j) (b i₀ - m j)| + 1 := by positivity
            have hmul : ε * (|inner ℝ (u j) (b i₀ - m j)| + 1) <
                |inner ℝ (n j) (b i₀ - m j)| := (lt_div_iff₀ hden).mp hε_B'
            have habs_lt : |ε * inner ℝ (u j) (b i₀ - m j)| <
                |inner ℝ (n j) (b i₀ - m j)| := by
              rw [abs_mul, abs_of_pos hε_pos]
              nlinarith
            have hsame1 : 0 < inner ℝ (n_ε j) (b i₀ - m j) * inner ℝ (n j) (b i₀ - m j) := by
              rw [inner_simRot_rot90_left]
              exact same_sign_sub_of_abs_lt habs_lt
            exact pos_mul_of_same_sign hsame1 (hcr_geom i₀ j (Ne.symm hji)).2.1 hzc
          · have hp_eq : p = a i₀ := ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim)
            have hzi0 : z i₀ = -u i₀ := ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim)
            rw [hzi0] at hzc
            rw [hp_eq]
            have hε_A' := hε_lt_A i₀ j (Ne.symm hji)
            dsimp [boundA] at hε_A'
            have hden : 0 < |inner ℝ (u j) (a i₀ - m j)| + 1 := by positivity
            have hmul : ε * (|inner ℝ (u j) (a i₀ - m j)| + 1) <
                |inner ℝ (n j) (a i₀ - m j)| := (lt_div_iff₀ hden).mp hε_A'
            have habs_lt : |ε * inner ℝ (u j) (a i₀ - m j)| <
                |inner ℝ (n j) (a i₀ - m j)| := by
              rw [abs_mul, abs_of_pos hε_pos]
              nlinarith
            have hsame1 : 0 < inner ℝ (n_ε j) (a i₀ - m j) * inner ℝ (n j) (a i₀ - m j) := by
              rw [inner_simRot_rot90_left]
              exact same_sign_sub_of_abs_lt habs_lt
            exact pos_mul_of_same_sign hsame1 (hcr_geom i₀ j (Ne.symm hji)).2.2 hzc

end

end PaperLib.EuclideanGeometry
