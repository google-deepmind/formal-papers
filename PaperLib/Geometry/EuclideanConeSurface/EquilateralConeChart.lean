module

public import PaperLib.Geometry.EuclideanConeSurface.EquilateralVertexChart

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Holomorphic Vertex-Cone Disk Embeddings for Equilateral Surfaces

Given a connected finite ribbon graph `M : PaperLib.RibbonGraph.{0}` without `1`- or `2`-sided faces
(`∀ f : M.Face, 3 ≤ M.faceDegree f`), this module constructs around every map vertex `v : M.Vertex`
an open complex disk `TauCeti.vertConeBall M v = Metric.ball (0 : ℂ) (vertConeRad M v)` and a
continuous injective conical-power embedding `TauCeti.equilateralVertEmbed` into
`TauCeti.EquilateralSurface M hconn` sending `0` to `vertexPoint v`.

In polar coordinates `z = ρ · exp(i φ)` (`0 < ρ < vertConeRad M v`), raising `z` to the power
`ω_v / (2π)` where `ω_v = equilateralVertexAngle M v` unfolds the disk into `m = M.vertexDegree v`
Euclidean corner sectors of angles `θ_{k_j} = (k_j - 2)π / k_j` (`k_j` the face degree of
`d_j = (M.rot ^ j) d_0`), each mapped into `EquilateralSurface M hconn` via
`equilateralSpokeEmbed (M.facePerm⁻¹ d_j) ∘ spokeRotFromNext k_j` (and agreeing along each boundary
ray `φ_j` with `equilateralEdgeEmbed d_j`).

## Main declarations

- `TauCeti.vertBaseDart`, `TauCeti.vertCycleDart`, `TauCeti.vertAngularOffset`,
  `TauCeti.vertConeRad`, `TauCeti.vertConeBall`.
- `TauCeti.equilateralVertEmbed`, `TauCeti.equilateralVertEmbed_zero`,
  `TauCeti.continuous_equilateralVertEmbed`, `TauCeti.equilateralVertEmbed_injective`.
- `TauCeti.spokeRotFromNext_mem_spokeDiamond_of_polar`,
  `TauCeti.equilateralVertEmbed_eventuallyEq_spoke`,
  `TauCeti.equilateralVertEmbed_eventuallyEq_edge`: local holomorphic branch factorizations of
  `equilateralVertEmbed` on open sectors and open rays around `0`.
-/

public section
open PaperLib
noncomputable section

open Complex Metric Real Set TopologicalSpace Topology unitInterval
open scoped Manifold

namespace TauCeti

open PaperLib
section VertConeEmbed

variable {M : RibbonGraph.{0}} (hconn : M.IsConnected)
  (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)

/-- Canonical base dart incident to vertex `v : M.Vertex`. -/
def vertBaseDart (M : RibbonGraph.{0}) (v : M.Vertex) : M.D := (M.vertexOf_surjective v).choose

@[simp]
theorem vertexOf_vertBaseDart (M : RibbonGraph.{0}) (v : M.Vertex) :
    M.vertexOf (vertBaseDart M v) = v := (M.vertexOf_surjective v).choose_spec

private theorem vertexOf_rot_pow (M : RibbonGraph.{0}) (j : ℕ) (d : M.D) :
    M.vertexOf ((M.rot ^ j) d) = M.vertexOf d := by
  induction j with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, M.vertexOf_rot, ih]

/-- The `j`-th dart incident to vertex `v : M.Vertex` in cyclic `M.rot` order. -/
def vertCycleDart (M : RibbonGraph.{0}) (v : M.Vertex) (j : Fin (M.vertexDegree v)) : M.D :=
  (M.rot ^ j.val) (vertBaseDart M v)

@[simp]
theorem vertexOf_vertCycleDart (M : RibbonGraph.{0}) (v : M.Vertex) (j : Fin (M.vertexDegree v)) :
    M.vertexOf (vertCycleDart M v j) = v := by
  rw [vertCycleDart, vertexOf_rot_pow, vertexOf_vertBaseDart]

theorem vertCycleDart_injective (M : RibbonGraph.{0}) (v : M.Vertex) :
    Function.Injective (vertCycleDart M v) := by
  intro j₁ j₂ h
  have hper : Function.minimalPeriod M.rot (vertBaseDart M v) = M.vertexDegree v := by
    rw [← M.vertexDegree_vertexOf_eq_minimalPeriod, vertexOf_vertBaseDart]
  have hiter : M.rot^[j₁.val] (vertBaseDart M v) = M.rot^[j₂.val] (vertBaseDart M v) := by
    simpa only [vertCycleDart, Equiv.Perm.coe_pow] using h
  exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (hper.symm ▸ j₁.isLt) (hper.symm ▸ j₂.isLt)).mp hiter)

private theorem exists_lt_minimalPeriod_of_sameCycle_rot {α : Type*} {g : Equiv.Perm α} {x y : α}
    (hp : 0 < Function.minimalPeriod g x) (hsc : g.SameCycle x y) :
    ∃ m < Function.minimalPeriod g x, (g ^ m) x = y := by
  obtain ⟨i, hi_eq⟩ := hsc; set p := Function.minimalPeriod g x
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  set r : ℤ := i % (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg i hpZ.ne'
  have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos i hpZ
  have h1 : (g ^ (p : ℤ)) x = x := by rw [zpow_natCast]; exact Function.iterate_minimalPeriod
  have hinv : (g ^ (-(p : ℤ))) x = x := by rw [zpow_neg, Equiv.Perm.inv_eq_iff_eq]; exact h1.symm
  have hper_zpow : ∀ q : ℤ, (g ^ ((p : ℤ) * q)) x = x := fun q ↦ by
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih => rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, h1, ih]
    | pred n ih => rw [mul_sub, mul_one, sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, hinv, ih]
  refine ⟨r.toNat, by omega, ?_⟩; rw [← hi_eq]
  have hdiv : i = r + (p : ℤ) * (i / (p : ℤ)) := by linarith [Int.mul_ediv_add_emod i (p : ℤ)]
  conv_rhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hper_zpow]
  rw [← zpow_natCast, Int.toNat_of_nonneg hr0]
theorem existsUnique_vertCycleDart (M : RibbonGraph.{0}) (d : M.D) :
    ∃! j : Fin (M.vertexDegree (M.vertexOf d)), vertCycleDart M (M.vertexOf d) j = d := by
  have hsc : M.rot.SameCycle (vertBaseDart M (M.vertexOf d)) d := by
    rw [← M.vertexOf_eq_vertexOf_iff, vertexOf_vertBaseDart]
  have hper : Function.minimalPeriod M.rot (vertBaseDart M (M.vertexOf d)) =
      M.vertexDegree (M.vertexOf d) := by
    rw [← M.vertexDegree_vertexOf_eq_minimalPeriod, vertexOf_vertBaseDart]
  obtain ⟨m, hm_lt, hm_eq⟩ := exists_lt_minimalPeriod_of_sameCycle_rot
    (hper.symm ▸ M.vertexDegree_pos (M.vertexOf d)) hsc
  exact ⟨⟨m, hper ▸ hm_lt⟩, hm_eq, fun j hj ↦
    vertCycleDart_injective M (M.vertexOf d) (hj.trans hm_eq.symm)⟩
private theorem finRotate_val_eq' {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (finRotate m j).val = if j.val + 1 < m then j.val + 1 else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  split_ifs with h
  · exact congrArg Fin.val (finRotate_of_lt (show j.val < n by omega))
  · rw [show j = Fin.last n from Fin.ext (by simp [Fin.val_last]; omega), finRotate_last]; rfl
theorem rot_vertCycleDart (M : RibbonGraph.{0}) (v : M.Vertex) (j : Fin (M.vertexDegree v)) :
    M.rot (vertCycleDart M v j) = vertCycleDart M v (finRotate (M.vertexDegree v) j) := by
  have hper : Function.minimalPeriod M.rot (vertBaseDart M v) = M.vertexDegree v := by
    rw [← M.vertexDegree_vertexOf_eq_minimalPeriod, vertexOf_vertBaseDart]
  rw [vertCycleDart, vertCycleDart, ← Equiv.Perm.mul_apply, ← pow_succ',
    finRotate_val_eq' (M.vertexDegree_pos v)]
  split_ifs with hlt
  · rfl
  · rw [pow_zero, Equiv.Perm.one_apply, show j.val + 1 = M.vertexDegree v by omega, ← hper]
    exact Function.iterate_minimalPeriod

/-- Ribbon-graph identity `M.edgeRev (M.facePerm⁻¹ d) = M.rot d`. -/
theorem edgeRev_facePerm_inv (M : RibbonGraph.{0}) (d : M.D) :
    M.edgeRev (M.facePerm⁻¹ d) = M.rot d := by
  rw [show M.facePerm⁻¹ = M.edgeRev * M.rot by rw [M.facePerm_def, inv_inv],
    Equiv.Perm.mul_apply, M.edgeRev_apply_apply]

/-- Euclidean corner angle `θ_{f(d_j)}` of the `j`-th face sector at vertex `v`. -/
def vertSectorAngle (M : RibbonGraph.{0}) (v : M.Vertex) (j : Fin (M.vertexDegree v)) : ℝ :=
  regularPolygonInteriorAngle (M.faceDegree (M.faceOf (vertCycleDart M v j)))

theorem vertSectorAngle_def (M : RibbonGraph.{0}) (v : M.Vertex) (j : Fin (M.vertexDegree v)) :
    vertSectorAngle M v j =
      regularPolygonInteriorAngle (M.faceDegree (M.faceOf (vertCycleDart M v j))) := by
  rfl
theorem vertSectorAngle_pos (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (v : M.Vertex) (j : Fin (M.vertexDegree v)) : 0 < vertSectorAngle M v j :=
  regularPolygonInteriorAngle_pos (hface _)
theorem vertSectorAngle_lt_pi (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (v : M.Vertex) (j : Fin (M.vertexDegree v)) : vertSectorAngle M v j < Real.pi := by
  have hk : 3 ≤ M.faceDegree (M.faceOf (vertCycleDart M v j)) := hface _
  have hk0 : (0 : ℝ) < (M.faceDegree (M.faceOf (vertCycleDart M v j)) : ℝ) := by
    exact_mod_cast (by omega : 0 < M.faceDegree (M.faceOf (vertCycleDart M v j)))
  rw [vertSectorAngle, regularPolygonInteriorAngle_def, div_lt_iff₀ hk0]; nlinarith [Real.pi_pos]

/-- Sum of `vertSectorAngle M v j` over `j : Fin (M.vertexDegree v)` equals
`equilateralVertexAngle M v`. -/
theorem sum_vertSectorAngle (M : RibbonGraph.{0}) (v : M.Vertex) :
    ∑ j : Fin (M.vertexDegree v), vertSectorAngle M v j = equilateralVertexAngle M v := by
  rw [equilateralVertexAngle_def]
  refine Finset.sum_bij (fun j _ ↦ vertCycleDart M v j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, vertexOf_vertCycleDart M v j⟩)
    (fun _ _ _ _ h ↦ vertCycleDart_injective M v h) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
  obtain rfl : M.vertexOf d = v := (Finset.mem_filter.mp hd).2
  obtain ⟨j, hj, -⟩ := existsUnique_vertCycleDart M d
  exact ⟨j, Finset.mem_univ j, hj⟩

/-- Cumulative Euclidean angle offset `Θ_j = ∑_{i < j} vertSectorAngle M v i` for `j ≤ m`. -/
def vertAngularOffset (M : RibbonGraph.{0}) (v : M.Vertex) (j : ℕ) : ℝ :=
  ∑ i : Fin (M.vertexDegree v), if i.val < j then vertSectorAngle M v i else 0
@[simp]
theorem vertAngularOffset_zero (M : RibbonGraph.{0}) (v : M.Vertex) :
    vertAngularOffset M v 0 = 0 := by simp [vertAngularOffset]
theorem vertAngularOffset_succ (M : RibbonGraph.{0}) (v : M.Vertex) (j : Fin (M.vertexDegree v)) :
    vertAngularOffset M v (j.val + 1) = vertAngularOffset M v j.val + vertSectorAngle M v j := by
  rw [show vertSectorAngle M v j =
      ∑ i : Fin (M.vertexDegree v), if i = j then vertSectorAngle M v i else 0 by simp,
    vertAngularOffset, vertAngularOffset, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have heq : (i.val < j.val + 1) ↔ (i.val < j.val) := by omega
    by_cases hlt : i.val < j.val
    · simp [hlt, heq.mpr hlt, hij]
    · simp [hlt, mt heq.mp hlt, hij]
theorem vertAngularOffset_full (M : RibbonGraph.{0}) (v : M.Vertex) :
    vertAngularOffset M v (M.vertexDegree v) = equilateralVertexAngle M v := by
  simp only [vertAngularOffset]
  have h : ∀ i : Fin (M.vertexDegree v),
      (if i.val < M.vertexDegree v then vertSectorAngle M v i else 0) = vertSectorAngle M v i :=
    fun i ↦ by simp [i.isLt]
  simp_rw [h]; exact sum_vertSectorAngle M v
theorem vertAngularOffset_strictMono (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f) (v : M.Vertex) :
    StrictMonoOn (vertAngularOffset M v) (Set.Iic (M.vertexDegree v)) := by
  have hstep : ∀ n < M.vertexDegree v,
      vertAngularOffset M v n < vertAngularOffset M v (n + 1) := fun n hn ↦ by
    linarith [vertAngularOffset_succ M v ⟨n, hn⟩, vertSectorAngle_pos hface v ⟨n, hn⟩]
  intro a ha b hb hab
  induction b with
  | zero => omega
  | succ m ih =>
    have hm_lt : m < M.vertexDegree v := by simp only [mem_Iic] at hb; omega
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · exact hstep a hm_lt
    · exact lt_trans (ih (Nat.le_of_lt hm_lt) hlt) (hstep m hm_lt)
theorem vertAngularOffset_nonneg (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (v : M.Vertex) {j : ℕ} (hj : j ≤ M.vertexDegree v) : 0 ≤ vertAngularOffset M v j := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hpos
  · simp
  · have hlt := vertAngularOffset_strictMono hface v (Nat.zero_le _) hj hpos
    rw [vertAngularOffset_zero] at hlt; exact hlt.le

/-- Radius `(1 / 4) ^ (2π / ω_v)` of the holomorphic cone disk around `v : M.Vertex`, ensuring
that `|z| ^ (ω_v / 2π) < 1 / 4`. -/
def vertConeRad (M : RibbonGraph.{0}) (v : M.Vertex) : ℝ :=
  (1 / 4 : ℝ) ^ (2 * Real.pi / equilateralVertexAngle M v)
theorem vertConeRad_pos (M : RibbonGraph.{0}) (v : M.Vertex) : 0 < vertConeRad M v :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Open complex disk `B(0, vertConeRad M v)` serving as the conical coordinate domain at `v`. -/
@[expose]
def vertConeBall (M : RibbonGraph.{0}) (v : M.Vertex) : Set ℂ :=
  Metric.ball (0 : ℂ) (vertConeRad M v)
theorem zero_mem_vertConeBall (M : RibbonGraph.{0}) (v : M.Vertex) : (0 : ℂ) ∈ vertConeBall M v :=
  Metric.mem_ball_self (vertConeRad_pos M v)
theorem rpow_norm_lt_quarter_of_mem_vertConeBall (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (v : M.Vertex) {z : ℂ} (hz : z ∈ vertConeBall M v) :
    ‖z‖ ^ (equilateralVertexAngle M v / (2 * Real.pi)) < 1 / 4 := by
  have hω : 0 < equilateralVertexAngle M v := equilateralVertexAngle_pos M hface v
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc ‖z‖ ^ (equilateralVertexAngle M v / (2 * Real.pi))
      < (vertConeRad M v) ^ (equilateralVertexAngle M v / (2 * Real.pi)) :=
        Real.rpow_lt_rpow (norm_nonneg z) (mem_ball_zero_iff.mp hz) (div_pos hω h2pi)
    _ = 1 / 4 := by
        rw [vertConeRad, ← Real.rpow_mul (by positivity),
          show (2 * Real.pi / equilateralVertexAngle M v) *
            (equilateralVertexAngle M v / (2 * Real.pi)) = 1 by field_simp [hω.ne', h2pi.ne'],
          Real.rpow_one]

/-- Key geometric inclusion: for every `k ≥ 3` and `ζ ∈ ℂ` in the open corner sector
`0 < ‖ζ‖ < 1 / 4` with `0 < ζ.im` and `0 < (exp(2πi / k) * ζ).im`,
`spokeRotFromNext k ζ = 1 + exp(2πi / k) * ζ` belongs to `spokeDiamond k`. -/
theorem spokeRotFromNext_mem_spokeDiamond_of_im_pos {k : ℕ} (hk : 3 ≤ k) {ζ : ℂ}
    (hnorm : ‖ζ‖ < 1 / 4) (him1 : 0 < ζ.im)
    (him2 : 0 < (Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * ζ).im) :
    spokeRotFromNext k ζ ∈ spokeDiamond k := by
  have hh2 : (1 / 2 : ℝ) < 2 * equilateralApothem k := half_lt_two_mul_equilateralApothem hk
  rw [mem_spokeDiamond_iff, spokeRotToNext_fromNext]
  set w := spokeRotFromNext k ζ
  have hw_eq : w = 1 + Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * ζ :=
    spokeRotFromNext_eq_one_add hk ζ
  have hrot_norm : ‖Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * ζ‖ < 1 / 4 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hnorm
  have hw_im : w.im = (Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * ζ).im := by
    rw [hw_eq, Complex.add_im, Complex.one_im, zero_add]
  have hw_re_gt : 3 / 4 < w.re := by
    have := neg_lt_of_abs_lt (lt_of_le_of_lt (Complex.abs_re_le_norm _) hrot_norm)
    rw [hw_eq, Complex.add_re, Complex.one_re]; linarith
  have hw_im_lt : w.im < 1 / 4 := by
    rw [hw_im]; exact lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_im_le_norm _)) hrot_norm
  have hζ_re_lt : ζ.re < 1 / 4 :=
    lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) hnorm
  have hζ_im_lt : ζ.im < 1 / 4 :=
    lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_im_le_norm _)) hnorm
  refine ⟨⟨by rw [hw_im]; exact him2, ?_⟩, ⟨him1, ?_⟩⟩
  · linarith [mul_lt_mul'' hh2 hw_re_gt (by positivity) (by positivity)]
  · linarith [mul_lt_mul'' hh2 (show 3 / 4 < 1 - ζ.re by linarith) (by positivity) (by positivity)]

/-- For `ζ = r * exp(i φ)` with `0 < r < 1/4` and `0 < φ < regularPolygonInteriorAngle k`,
both `ζ.im > 0` and `(exp(2πi/k) * ζ).im > 0`, so `spokeRotFromNext k ζ ∈ spokeDiamond k`. -/
theorem spokeRotFromNext_mem_spokeDiamond_of_polar {k : ℕ} (hk : 3 ≤ k) {r φ : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1 / 4) (hφ_pos : 0 < φ)
    (hφ_lt : φ < regularPolygonInteriorAngle k) :
    spokeRotFromNext k ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ∈ spokeDiamond k := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hθ_lt_pi : regularPolygonInteriorAngle k < Real.pi := by
    rw [regularPolygonInteriorAngle_def, div_lt_iff₀ hk0]; nlinarith [Real.pi_pos]
  have hθ_sum : regularPolygonInteriorAngle k + 2 * Real.pi / (k : ℝ) = Real.pi := by
    rw [regularPolygonInteriorAngle_def]; field_simp [hk0.ne']; ring
  set ζ : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  refine spokeRotFromNext_mem_spokeDiamond_of_im_pos hk (by
    dsimp only [ζ]; rw [norm_mul, Complex.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_lt) (by
    dsimp only [ζ]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hφ_pos (lt_trans hφ_lt hθ_lt_pi))) ?_
  have hmul : Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * ζ =
      (r : ℂ) * Complex.exp (((φ + 2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
    dsimp only [ζ]; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
    zero_mul, add_zero]
  exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi
    (by linarith [div_pos (mul_pos two_pos Real.pi_pos) hk0]) (by linarith))

/-- For `ζ` near the positive real segment `(0, 1/4)` — specifically `0 < ζ.re`, `‖ζ‖ < 1/4`,
and `|ζ.im| < (1 / 2) * ζ.re` — `ζ` belongs to `edgeDiamond M d` for every dart `d`. -/
theorem mem_edgeDiamond_of_small_cone (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (d : M.D) {ζ : ℂ} (hnorm : ‖ζ‖ < 1 / 4)
    (hre_pos : 0 < ζ.re) (him_abs : |ζ.im| < (1 / 2) * ζ.re) : ζ ∈ edgeDiamond M d := by
  have hp2 := half_lt_two_mul_equilateralApothem (hface (M.faceOf d))
  have hn2 := half_lt_two_mul_equilateralApothem (hface (M.faceOf (M.edgeRev d)))
  have hre_lt : ζ.re < 1 / 4 :=
    lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) hnorm
  have h1_sub : 3 / 4 < 1 - ζ.re := by linarith
  have habs := abs_lt.mp him_abs
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_lt_mul_of_pos_right hp2 hre_pos]
  · linarith [mul_lt_mul'' hp2 h1_sub (by positivity) (by positivity)]
  · linarith [mul_lt_mul_of_pos_right hn2 hre_pos]
  · linarith [mul_lt_mul'' hn2 h1_sub (by positivity) (by positivity)]
@[simp]
theorem faceOf_facePerm_symm (M : RibbonGraph.{0}) (d : M.D) :
    M.faceOf (M.facePerm.symm d) = M.faceOf d := by
  have hd_eq : M.facePerm (M.facePerm.symm d) = d := M.facePerm.apply_symm_apply d
  have h := M.faceOf_facePerm (M.facePerm.symm d); rw [hd_eq] at h; exact h.symm

theorem faceOf_facePerm_inv (M : RibbonGraph.{0}) (d : M.D) :
    M.faceOf (M.facePerm⁻¹ d) = M.faceOf d :=
  faceOf_facePerm_symm M d

/-- Agreement between `equilateralSpokeEmbed` (on the upper half `ζ.im > 0`) and
`equilateralEdgeEmbed d` whenever `ζ ∈ edgeDiamond M d` and
`spokeRotFromNext k ζ ∈ spokeDiamond k`. -/
theorem equilateralSpokeEmbed_fromNext_eq_edgeEmbed_pos (d : M.D) {ζ : ℂ}
    (him_pos : 0 < ζ.im)
    (hspoke : spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ ∈
      spokeDiamond (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))))
    (hedge : ζ ∈ edgeDiamond M d) :
    equilateralSpokeEmbed hconn hface (M.facePerm⁻¹ d) ⟨_, hspoke⟩ =
      equilateralEdgeEmbed hconn hface d ⟨ζ, hedge⟩ := by
  have hk : 3 ≤ M.faceDegree (M.faceOf d) := hface _
  have hface_inv : M.faceOf (M.facePerm⁻¹ d) = M.faceOf d := faceOf_facePerm_inv M d
  have hh : 0 < equilateralApothem (M.faceDegree (M.faceOf d)) := equilateralApothem_pos hk
  have hb1_pos : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d)) ζ) := by
    rw [(stdTriBary_wedgeToStd _ ζ).2.1]
    have : ζ.im / (2 * equilateralApothem (M.faceDegree (M.faceOf d))) < ζ.re :=
      (div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [hedge.1])
    linarith
  have ha0_neg : stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d))
      (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ)) < 0 := by
    have hrel := spokeRotToNext_bary1_eq_neg_bary0 hk
      (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ)
    rw [spokeRotToNext_fromNext] at hrel; linarith
  have hnot_left : ¬ (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ).im ≤
      2 * equilateralApothem (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))) *
        (1 - (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ).re) := by
    rw [hface_inv]; intro hle; rw [(stdTriBary_wedgeToStd _ _).1] at ha0_neg
    have : (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ).im /
        (2 * equilateralApothem (M.faceDegree (M.faceOf d))) ≤
        1 - (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ).re :=
      (div_le_iff₀ (mul_pos two_pos hh)).mpr (by linarith)
    linarith
  rw [equilateralSpokeEmbed_of_gt hconn hface _ _ (not_le.mp hnot_left),
    equilateralEdgeEmbed_of_im_nonneg hconn hface _ _ him_pos.le]
  have hz_eq : wedgeToStd (M.faceDegree (M.faceOf (M.facePerm⁻¹ d)))
      (spokeRotToNext (M.faceDegree (M.faceOf (M.facePerm⁻¹ d)))
        (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ)) =
      wedgeToStd (M.faceDegree (M.faceOf d)) ζ := by rw [hface_inv, spokeRotToNext_fromNext]
  exact congrArg₂ (equilateralQuotMk (hconn := hconn)) (M.facePerm.apply_symm_apply d)
    (Subtype.ext hz_eq)

/-- Symmetric agreement on the lower half `ζ'.im < 0` of `edgeDiamond M (M.rot d)`:
when `ζ' = exp(-i θ_k) * ζ` lies in `edgeDiamond M (M.rot d)` with `ζ'.im < 0`,
`1 - ζ' = spokeRotFromNext k ζ`, so `equilateralSpokeEmbed (M.facePerm⁻¹ d)` agrees with
`equilateralEdgeEmbed (M.rot d)`. -/
theorem equilateralSpokeEmbed_fromNext_eq_edgeEmbed_neg (d : M.D) {ζ : ℂ}
    (hspoke : spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ ∈
      spokeDiamond (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))))
    (hedge : Complex.exp (((-(regularPolygonInteriorAngle (M.faceDegree (M.faceOf d))) : ℝ) : ℂ) *
        Complex.I) * ζ ∈ edgeDiamond M (M.rot d))
    (him_neg : (Complex.exp
        (((-(regularPolygonInteriorAngle (M.faceDegree (M.faceOf d))) : ℝ) : ℂ) *
          Complex.I) * ζ).im < 0) :
    equilateralSpokeEmbed hconn hface (M.facePerm⁻¹ d) ⟨_, hspoke⟩ =
      equilateralEdgeEmbed hconn hface (M.rot d) ⟨_, hedge⟩ := by
  have hk : 3 ≤ M.faceDegree (M.faceOf d) := hface _
  have hedgerev_rot : M.edgeRev (M.rot d) = M.facePerm⁻¹ d := by
    rw [← edgeRev_facePerm_inv M d, M.edgeRev_apply_apply]
  set ζ' := Complex.exp (((-(regularPolygonInteriorAngle (M.faceDegree (M.faceOf d))) : ℝ) : ℂ) *
    Complex.I) * ζ
  have hone_sub : 1 - ζ' = spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ := by
    rw [spokeRotFromNext_eq_one_add hk]; dsimp only [ζ']
    have hneg_exp : -Complex.exp
        (((-(regularPolygonInteriorAngle (M.faceDegree (M.faceOf d))) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi / (M.faceDegree (M.faceOf d) : ℝ) : ℝ) : ℂ) * Complex.I) := by
      have hk0 : (M.faceDegree (M.faceOf d) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hang : -(regularPolygonInteriorAngle (M.faceDegree (M.faceOf d))) =
          2 * Real.pi / (M.faceDegree (M.faceOf d) : ℝ) - Real.pi := by
        rw [regularPolygonInteriorAngle_def]; field_simp [hk0]; ring
      rw [hang, show ((2 * Real.pi / (M.faceDegree (M.faceOf d) : ℝ) - Real.pi : ℝ) : ℂ) *
          Complex.I = ((2 * Real.pi / (M.faceDegree (M.faceOf d) : ℝ) : ℝ) : ℂ) * Complex.I -
            (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    linear_combination ζ * hneg_exp
  have hleft : (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ).im ≤
      2 * equilateralApothem (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))) *
        (1 - (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ).re) := by
    have h3 := hedge.2.2.1; rw [hedgerev_rot] at h3
    rw [show (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ).im = -ζ'.im by
        rw [← hone_sub, Complex.sub_im, Complex.one_im, zero_sub],
      show 1 - (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ).re = ζ'.re by
        rw [← hone_sub, Complex.sub_re, Complex.one_re]; ring]
    exact h3.le
  rw [equilateralSpokeEmbed_of_le hconn hface _ _ hleft,
    equilateralEdgeEmbed_of_im_neg hconn hface _ _ him_neg]
  have hz_eq : wedgeToStd (M.faceDegree (M.faceOf (M.facePerm⁻¹ d)))
      (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ) =
      wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev (M.rot d)))) (1 - ζ') := by
    rw [hedgerev_rot, hone_sub]
  exact congrArg₂ (equilateralQuotMk (hconn := hconn)) hedgerev_rot.symm (Subtype.ext hz_eq)

/-! ### Unfolded Angle & Unique Sector Decomposition -/

/-- Unfolded Euclidean angle `θ(z) ∈ [0, ω_v)` of a point `z ∈ ℂ`: maps `z.arg ∈ (-π, π]` via
`(ω_v / (2π)) * (if 0 ≤ z.arg then z.arg else z.arg + 2π)`. -/
def vertUnfoldedAngle (M : RibbonGraph.{0}) (v : M.Vertex) (z : ℂ) : ℝ :=
  (equilateralVertexAngle M v / (2 * Real.pi)) *
    (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi)
theorem vertUnfoldedAngle_bounds (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (v : M.Vertex) (z : ℂ) :
    0 ≤ vertUnfoldedAngle M v z ∧ vertUnfoldedAngle M v z < equilateralVertexAngle M v := by
  have hω : 0 < equilateralVertexAngle M v := equilateralVertexAngle_pos M hface v
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have harg_le : z.arg ≤ Real.pi := Complex.arg_le_pi z
  set α : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
  have hα0 : 0 ≤ α := by dsimp only [α]; split_ifs with h0 <;> linarith
  have hα_lt : α < 2 * Real.pi := by
    dsimp only [α]; split_ifs with h0 <;> linarith [Real.pi_pos]
  exact ⟨mul_nonneg (div_nonneg hω.le h2pi.le) hα0,
    by calc (equilateralVertexAngle M v / (2 * Real.pi)) * α
          < (equilateralVertexAngle M v / (2 * Real.pi)) * (2 * Real.pi) :=
            mul_lt_mul_of_pos_left hα_lt (div_pos hω h2pi)
        _ = equilateralVertexAngle M v := div_mul_cancel₀ _ h2pi.ne'⟩

/-- Every angle `θ ∈ [0, ω_v)` lies in a unique half-open cumulative sector
`[vertAngularOffset M v j.1, vertAngularOffset M v (j.1 + 1))`. -/
theorem existsUnique_vertSector (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (v : M.Vertex) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ_lt : θ < equilateralVertexAngle M v) :
    ∃! j : Fin (M.vertexDegree v),
      vertAngularOffset M v j.val ≤ θ ∧ θ < vertAngularOffset M v (j.val + 1) := by
  have hmono := vertAngularOffset_strictMono hface v
  have hfull : θ < vertAngularOffset M v (M.vertexDegree v) := by rwa [vertAngularOffset_full]
  have hex : ∃ j : Fin (M.vertexDegree v),
      vertAngularOffset M v j.val ≤ θ ∧ θ < vertAngularOffset M v (j.val + 1) := by
    by_contra hno; push Not at hno
    have hall : ∀ n ≤ M.vertexDegree v, vertAngularOffset M v n ≤ θ := fun n hn ↦ by
      induction n with
      | zero => simpa using hθ0
      | succ k ih => exact hno ⟨k, by omega⟩ (ih (by omega))
    linarith [hall (M.vertexDegree v) le_rfl]
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩; dsimp only at hj'
  have hle_step : ∀ {a b : Fin (M.vertexDegree v)}, a.val < b.val →
      vertAngularOffset M v (a.val + 1) ≤ vertAngularOffset M v b.val := fun {a b} hlt ↦ by
    rcases eq_or_lt_of_le (by omega : a.val + 1 ≤ b.val) with heq' | hlt'
    · rw [heq']
    · exact (hmono (by simp only [mem_Iic]; omega) (by simp only [mem_Iic]; omega) hlt').le
  rcases lt_trichotomy j'.val j.val with hlt | heq | hgt
  · linarith [hj.1, hj'.2, hle_step hlt]
  · exact Fin.ext heq
  · linarith [hj'.1, hj.2, hle_step hgt]

/-- For `0 < r < 1 / 4`, the real point `(r : ℂ)` belongs to `edgeDiamond M d` for every dart
`d`. -/
theorem ofReal_mem_edgeDiamond_of_lt_quarter (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (d : M.D) {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1 / 4) : (r : ℂ) ∈ edgeDiamond M d :=
  mem_edgeDiamond_of_small_cone hface d (by rw [Complex.norm_of_nonneg hr_pos.le]; exact hr_lt)
    (by simp [hr_pos]) (by simp [hr_pos])

/-- Evaluation of the `j`-th vertex sector at unfolded radius `r ∈ (0, 1/4)` and relative angle
`φ ∈ [0, vertSectorAngle M v j)`. -/
def equilateralVertSectorEval (hconn : M.IsConnected) (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (v : M.Vertex) (j : Fin (M.vertexDegree v)) {r φ : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1 / 4)
    (hφ0 : 0 ≤ φ) (hφ_lt : φ < vertSectorAngle M v j) : EquilateralSurface M hconn :=
  let d := vertCycleDart M v j
  if h0 : φ = 0 then
    equilateralEdgeEmbed hconn hface d ⟨(r : ℂ),
      ofReal_mem_edgeDiamond_of_lt_quarter hface d hr_pos hr_lt⟩
  else
    have hspoke : spokeRotFromNext (M.faceDegree (M.faceOf d))
        ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ∈
        spokeDiamond (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))) := by
      rw [faceOf_facePerm_inv]
      exact spokeRotFromNext_mem_spokeDiamond_of_polar (hface _) hr_pos hr_lt
        (lt_of_le_of_ne hφ0 (Ne.symm h0)) hφ_lt
    equilateralSpokeEmbed hconn hface (M.facePerm⁻¹ d) ⟨_, hspoke⟩
theorem equilateralVertSectorEval_zero (v : M.Vertex) (j : Fin (M.vertexDegree v))
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1 / 4) :
    equilateralVertSectorEval hconn hface v j hr_pos hr_lt le_rfl (vertSectorAngle_pos hface v j) =
      equilateralEdgeEmbed hconn hface (vertCycleDart M v j)
        ⟨(r : ℂ), ofReal_mem_edgeDiamond_of_lt_quarter hface _ hr_pos hr_lt⟩ := by
  unfold equilateralVertSectorEval; exact dite_eq_left rfl
theorem equilateralVertSectorEval_pos (v : M.Vertex) (j : Fin (M.vertexDegree v))
    {r φ : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1 / 4) (hφ_pos : 0 < φ)
    (hφ_lt : φ < vertSectorAngle M v j) :
    equilateralVertSectorEval hconn hface v j hr_pos hr_lt hφ_pos.le hφ_lt =
      equilateralSpokeEmbed hconn hface (M.facePerm⁻¹ (vertCycleDart M v j))
        ⟨spokeRotFromNext (M.faceDegree (M.faceOf (vertCycleDart M v j)))
            ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)),
          by rw [faceOf_facePerm_inv]
             exact spokeRotFromNext_mem_spokeDiamond_of_polar (hface _) hr_pos hr_lt
               hφ_pos hφ_lt⟩ := by
  unfold equilateralVertSectorEval; exact dite_eq_right hφ_pos.ne'
private theorem equilateralVertSectorEval_congr (v : M.Vertex)
    {j₁ j₂ : Fin (M.vertexDegree v)} (hj : j₁ = j₂)
    {r₁ r₂ φ₁ φ₂ : ℝ} (hr : r₁ = r₂) (hφ : φ₁ = φ₂)
    (hr1 : 0 < r₁) (hr1_lt : r₁ < 1 / 4) (hφ1_0 : 0 ≤ φ₁) (hφ1_lt : φ₁ < vertSectorAngle M v j₁)
    (hr2 : 0 < r₂) (hr2_lt : r₂ < 1 / 4) (hφ2_0 : 0 ≤ φ₂) (hφ2_lt : φ₂ < vertSectorAngle M v j₂) :
    equilateralVertSectorEval hconn hface v j₁ hr1 hr1_lt hφ1_0 hφ1_lt =
      equilateralVertSectorEval hconn hface v j₂ hr2 hr2_lt hφ2_0 hφ2_lt := by
  subst hj hr hφ; rfl

/-- Conical-power coordinate embedding `vertConeBall M v → EquilateralSurface M hconn` around map
vertex `v : M.Vertex`. Sends `0` to `vertexPoint v` and `z ≠ 0` to `equilateralVertSectorEval` on
the unique sector containing `vertUnfoldedAngle M v z.1`. -/
def equilateralVertEmbed (hconn : M.IsConnected) (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (v : M.Vertex) (z : vertConeBall M v) : EquilateralSurface M hconn :=
  if hz : z.val = 0 then vertexPoint (hconn := hconn) v
  else
    let hθ := vertUnfoldedAngle_bounds hface v z.val
    let j : Fin (M.vertexDegree v) := (existsUnique_vertSector hface v hθ.1 hθ.2).choose
    let hj := (existsUnique_vertSector hface v hθ.1 hθ.2).choose_spec.1
    have hφ_lt : vertUnfoldedAngle M v z.val -
        vertAngularOffset M v j.val < vertSectorAngle M v j := by
      have hsucc := vertAngularOffset_succ M v j; linarith [hj.2]
    equilateralVertSectorEval hconn hface v j (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)
      (rpow_norm_lt_quarter_of_mem_vertConeBall hface v z.property) (sub_nonneg.mpr hj.1) hφ_lt
@[simp]
theorem equilateralVertEmbed_zero (v : M.Vertex) :
    equilateralVertEmbed hconn hface v ⟨0, zero_mem_vertConeBall M v⟩ =
      vertexPoint (hconn := hconn) v := by simp [equilateralVertEmbed]

/-- Polar evaluation formula for `equilateralVertEmbed`: whenever
`vertUnfoldedAngle M v z.1 = vertAngularOffset M v j.1 + φ` with `φ ∈ [0, vertSectorAngle M v j)`,
`equilateralVertEmbed` evaluates via `equilateralVertSectorEval` at `(j, r, φ)`. -/
theorem equilateralVertEmbed_eq_of_unfoldedAngle (v : M.Vertex) (z : vertConeBall M v)
    (hz : z.val ≠ 0) (j : Fin (M.vertexDegree v)) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ_lt : φ < vertSectorAngle M v j)
    (hθ : vertUnfoldedAngle M v z.val = vertAngularOffset M v j.val + φ) :
    equilateralVertEmbed hconn hface v z =
      equilateralVertSectorEval hconn hface v j (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)
        (rpow_norm_lt_quarter_of_mem_vertConeBall hface v z.property) hφ0 hφ_lt := by
  have hb := vertUnfoldedAngle_bounds hface v z.val
  have hj_mem : vertAngularOffset M v j.val ≤ vertUnfoldedAngle M v z.val ∧
      vertUnfoldedAngle M v z.val < vertAngularOffset M v (j.val + 1) := by
    rw [hθ, vertAngularOffset_succ]; exact ⟨by linarith, by linarith⟩
  have hj_eq : (existsUnique_vertSector hface v hb.1 hb.2).choose = j :=
    (existsUnique_vertSector hface v hb.1 hb.2).choose_spec.2 j hj_mem |>.symm
  unfold equilateralVertEmbed; simp only [hz, ↓reduceDIte]
  exact equilateralVertSectorEval_congr hconn hface v hj_eq rfl (by rw [hj_eq]; linarith)
    _ _ _ _ _ _ _ _

/-- Rotated principal complex power `(z * exp(-i β)) ^ (ω_v / 2π)` as a holomorphic function on the
rotated slit plane `z * exp(-i β) ∈ slitPlane`. -/
def vertBranchPower (M : RibbonGraph.{0}) (v : M.Vertex) (β : ℝ) (z : ℂ) : ℂ :=
  (z * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) ^
    ((equilateralVertexAngle M v / (2 * Real.pi) : ℝ) : ℂ)
theorem vertBranchPower_def (M : RibbonGraph.{0}) (v : M.Vertex) (β : ℝ) (z : ℂ) :
    vertBranchPower M v β z = (z * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) ^
      ((equilateralVertexAngle M v / (2 * Real.pi) : ℝ) : ℂ) := by rfl
private theorem arg_mul_exp_ofReal_mul_I {r θ : ℝ} (hr : 0 < r)
    (hθ : -Real.pi < θ ∧ θ ≤ Real.pi) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
  rw [Complex.exp_mul_I]; exact Complex.arg_mul_cos_add_sin_mul_I hr hθ
private theorem arg_exp_ofReal_mul_I {θ : ℝ} (hθ : -Real.pi < θ ∧ θ ≤ Real.pi) :
    (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
  simpa using arg_mul_exp_ofReal_mul_I one_pos hθ
theorem vertUnfoldedAngle_of_polar_Ico (M : RibbonGraph.{0}) (v : M.Vertex)
    {z : ℂ} (hz : z ≠ 0) {α : ℝ} (hα0 : 0 ≤ α) (hα_lt : α < 2 * Real.pi)
    (hpol : z = (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) :
    vertUnfoldedAngle M v z = (equilateralVertexAngle M v / (2 * Real.pi)) * α := by
  unfold vertUnfoldedAngle; congr 1
  by_cases hle_pi : α ≤ Real.pi
  · have harg : z.arg = α := by
      rw [hpol]
      exact arg_mul_exp_ofReal_mul_I (norm_pos_iff.mpr hz) ⟨by linarith [Real.pi_pos], hle_pi⟩
    rw [harg]; simp [hα0]
  · push Not at hle_pi
    have hpol' : z = (‖z‖ : ℂ) * Complex.exp (((α - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hpol]
      congr 1
      rw [show ((α - 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (α : ℂ) * Complex.I - 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have harg : z.arg = α - 2 * Real.pi := by
      rw [hpol']
      exact arg_mul_exp_ofReal_mul_I (norm_pos_iff.mpr hz) ⟨by linarith, by linarith⟩
    rw [harg]; split_ifs with h0 <;> linarith
private theorem vertBranchPower_eq_polar (M : RibbonGraph.{0}) (v : M.Vertex) (β : ℝ)
    {z : ℂ} (hz : z ≠ 0) {δ : ℝ} (hδ_gt : -Real.pi < δ) (hδ_le : δ ≤ Real.pi)
    (hrot : z * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) =
      (‖z‖ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)) :
    vertBranchPower M v β z =
      ((‖z‖ ^ (equilateralVertexAngle M v / (2 * Real.pi)) : ℝ) : ℂ) *
        Complex.exp (((equilateralVertexAngle M v / (2 * Real.pi) * δ : ℝ) : ℂ) * Complex.I) := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw_ne : z * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero hz (Complex.exp_ne_zero _)
  have harg : (z * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)).arg = δ := by
    rw [hrot]; exact arg_mul_exp_ofReal_mul_I hnorm_pos ⟨hδ_gt, hδ_le⟩
  have hnorm_w : ‖z * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold vertBranchPower
  rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.log, hnorm_w, harg,
    show ((Real.log ‖z‖ : ℂ) + (δ : ℂ) * Complex.I) *
        ((equilateralVertexAngle M v / (2 * Real.pi) : ℝ) : ℂ) =
      ((Real.log ‖z‖ * (equilateralVertexAngle M v / (2 * Real.pi)) : ℝ) : ℂ) +
        ((equilateralVertexAngle M v / (2 * Real.pi) * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hnorm_pos]
private theorem norm_vertBranchPower (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (v : M.Vertex) (β : ℝ) (z : ℂ) :
    ‖vertBranchPower M v β z‖ = ‖z‖ ^ (equilateralVertexAngle M v / (2 * Real.pi)) := by
  have hexp_pos : 0 < equilateralVertexAngle M v / (2 * Real.pi) :=
    div_pos (equilateralVertexAngle_pos M hface v) (by positivity)
  unfold vertBranchPower
  have hnorm : ‖z * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hz : z = 0
  · subst hz
    simp only [zero_mul, norm_zero]
    rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hexp_pos.ne'), norm_zero,
      Real.zero_rpow hexp_pos.ne']
  · rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz (Complex.exp_ne_zero _)), Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.log_re, hnorm]
    rw [← Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
theorem analyticAt_vertBranchPower (M : RibbonGraph.{0}) (v : M.Vertex) (β : ℝ) {z : ℂ}
    (hslit : z * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    AnalyticAt ℂ (vertBranchPower M v β) z :=
  (analyticAt_id.mul analyticAt_const).cpow analyticAt_const hslit
private theorem eq_norm_mul_exp_unfoldedAngle (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (v : M.Vertex) (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp
      (((2 * Real.pi / equilateralVertexAngle M v * vertUnfoldedAngle M v z : ℝ) : ℂ) *
        Complex.I) := by
  have hω : 0 < equilateralVertexAngle M v := equilateralVertexAngle_pos M hface v
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show 2 * Real.pi / equilateralVertexAngle M v * vertUnfoldedAngle M v z =
      if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi by
        unfold vertUnfoldedAngle; field_simp [hω.ne', h2pi.ne']]
  split_ifs with h0
  · exact (Complex.norm_mul_exp_arg_mul_I z).symm
  · rw [show ((z.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (z.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
private theorem eventually_polar_near_ray {v : M.Vertex} {z₀ : vertConeBall M v} (hz₀ : z₀.val ≠ 0)
    {β ε : ℝ} (hε : 0 < ε)
    (hz₀_rot : z₀.val * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) = (‖z₀.val‖ : ℂ)) :
    ∀ᶠ z : vertConeBall M v in 𝓝 z₀,
      z.val ≠ 0 ∧ ∃ δ : ℝ, |δ| < ε ∧
        z.val * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) =
          (‖z.val‖ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I) ∧
        z.val = (‖z.val‖ : ℂ) * Complex.exp (((β + δ : ℝ) : ℂ) * Complex.I) := by
  let g : vertConeBall M v → ℂ := fun z ↦ z.val * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)
  have hg_cont : Continuous g := continuous_subtypeVal.mul continuous_const
  have hg_z₀_re : 0 < (g z₀).re := by dsimp only [g]; rw [hz₀_rot]; simp [norm_pos_iff.mpr hz₀]
  have hg_z₀_arg : (g z₀).arg = 0 := by
    dsimp only [g]; rw [hz₀_rot]; exact Complex.arg_ofReal_of_nonneg (norm_nonneg _)
  have hnear_re : ∀ᶠ z in 𝓝 z₀, 0 < (g z).re :=
    (Complex.continuous_re.comp hg_cont).continuousAt.eventually (isOpen_Ioi.mem_nhds hg_z₀_re)
  have hnear_arg : ∀ᶠ z in 𝓝 z₀, |(g z).arg| < ε := by
    have hcont : ContinuousAt (fun z : vertConeBall M v ↦ (g z).arg) z₀ :=
      (Complex.continuousAt_arg (Or.inl hg_z₀_re)).comp hg_cont.continuousAt
    filter_upwards [hcont.eventually (isOpen_Ioo.mem_nhds
      (show (g z₀).arg ∈ Set.Ioo (-ε) ε by rw [hg_z₀_arg]; exact ⟨by linarith, hε⟩))] with z hz
    exact abs_lt.mpr hz
  filter_upwards [hnear_re, hnear_arg] with z hz_re hz_arg
  have hgz_ne : g z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz_re; exact lt_irrefl 0 hz_re
  have hnorm_g : ‖g z‖ = ‖z.val‖ := by
    dsimp only [g]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hgz_pol : z.val * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) =
      (‖z.val‖ : ℂ) * Complex.exp (((g z).arg : ℂ) * Complex.I) := by
    have h1 := (Complex.norm_mul_exp_arg_mul_I (g z)).symm; rwa [hnorm_g] at h1
  have hz_pol : z.val = (‖z.val‖ : ℂ) * Complex.exp (((β + (g z).arg : ℝ) : ℂ) * Complex.I) := by
    have h1 := congrArg (· * Complex.exp ((β : ℂ) * Complex.I)) hgz_pol
    rw [mul_assoc, ← Complex.exp_add,
      show ((-β : ℝ) : ℂ) * Complex.I + (β : ℂ) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero, mul_one, mul_assoc, ← Complex.exp_add] at h1
    refine h1.trans (congrArg ((‖z.val‖ : ℂ) * Complex.exp ·) ?_)
    push_cast; ring
  exact ⟨fun h ↦ hgz_ne (by simp [g, h]), (g z).arg, hz_arg, hgz_pol, hz_pol⟩

/-- Open sector factorization of `equilateralVertEmbed`: if `z₀ ∈ vertConeBall M v` (`z₀ ≠ 0`) lies
strictly inside the `j`-th sector (`Θ_j < vertUnfoldedAngle M v z₀ < Θ_{j+1}`), then on a
neighborhood of `z₀`, `equilateralVertEmbed` agrees with
`equilateralSpokeEmbed (M.facePerm⁻¹ d_j) ∘ spokeRotFromNext k_j ∘ (exp(i φ₀) * vertBranchPower β)`
with `z₀ * exp(-i β) ∈ slitPlane`. -/
theorem equilateralVertEmbed_eventuallyEq_spoke (v : M.Vertex) (z₀ : vertConeBall M v)
    (hz₀ : z₀.val ≠ 0) (j : Fin (M.vertexDegree v))
    (hgt : vertAngularOffset M v j.val < vertUnfoldedAngle M v z₀.val)
    (hlt : vertUnfoldedAngle M v z₀.val < vertAngularOffset M v (j.val + 1)) :
    let ω := equilateralVertexAngle M v
    let β := 2 * Real.pi / ω * vertUnfoldedAngle M v z₀.val
    let φ₀ := vertUnfoldedAngle M v z₀.val - vertAngularOffset M v j.val
    let d := vertCycleDart M v j
    (∀ᶠ z : vertConeBall M v in 𝓝 z₀,
      ∃ hsp : spokeRotFromNext (M.faceDegree (M.faceOf d))
          (Complex.exp ((φ₀ : ℂ) * Complex.I) * vertBranchPower M v β z.val) ∈
          spokeDiamond (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))),
        equilateralVertEmbed hconn hface v z =
          equilateralSpokeEmbed hconn hface (M.facePerm⁻¹ d) ⟨_, hsp⟩) ∧
    (z₀.val * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane) := by
  intro ω β φ₀ d
  have hω : 0 < ω := equilateralVertexAngle_pos M hface v
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hφ₀_pos : 0 < φ₀ := sub_pos.mpr hgt
  have hφ₀_lt : φ₀ < vertSectorAngle M v j := by
    have hs := vertAngularOffset_succ M v j; dsimp only [φ₀]; linarith
  have hz₀_rot : z₀.val * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) = (‖z₀.val‖ : ℂ) := by
    conv_lhs => rw [eq_norm_mul_exp_unfoldedAngle hface v z₀.val]
    rw [mul_assoc, ← Complex.exp_add,
      show ((2 * Real.pi / ω * vertUnfoldedAngle M v z₀.val : ℝ) : ℂ) * Complex.I +
        ((-β : ℝ) : ℂ) * Complex.I = 0 by dsimp only [β, ω]; push_cast; ring,
      Complex.exp_zero, mul_one]
  refine ⟨?_, by rw [hz₀_rot]; exact Or.inl (by simp [norm_pos_iff.mpr hz₀])⟩
  have hβ_pos : 0 < β := mul_pos (div_pos h2pi hω)
    (lt_of_le_of_lt (vertAngularOffset_nonneg hface v (Nat.le_of_lt j.isLt)) hgt)
  have hβ_lt : β < 2 * Real.pi := by
    calc β = 2 * Real.pi / ω * vertUnfoldedAngle M v z₀.val := rfl
      _ < 2 * Real.pi / ω * ω :=
        mul_lt_mul_of_pos_left (vertUnfoldedAngle_bounds hface v z₀.val).2 (div_pos h2pi hω)
      _ = 2 * Real.pi := div_mul_cancel₀ _ hω.ne'
  set ε : ℝ := min (min (Real.pi / 2) (min β (2 * Real.pi - β)))
    (min (2 * Real.pi / ω * φ₀) (2 * Real.pi / ω * (vertSectorAngle M v j - φ₀)))
  have hε_pos : 0 < ε := lt_min (lt_min (by positivity) (lt_min hβ_pos (by linarith)))
    (lt_min (mul_pos (div_pos h2pi hω) hφ₀_pos) (mul_pos (div_pos h2pi hω) (by linarith)))
  filter_upwards [eventually_polar_near_ray hz₀ hε_pos hz₀_rot] with z
    ⟨hz_ne, δ, hδ_abs, hgz_pol, hz_pol⟩
  have hδ_lt_pi2 : |δ| < Real.pi / 2 :=
    lt_of_lt_of_le hδ_abs (le_trans (min_le_left _ _) (min_le_left _ _))
  have hβδ_pos : 0 < β + δ := by
    have h1 : |δ| < β := lt_of_lt_of_le hδ_abs
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    linarith [(abs_lt.mp h1).1]
  have hβδ_lt : β + δ < 2 * Real.pi := by
    have h1 : |δ| < 2 * Real.pi - β := lt_of_lt_of_le hδ_abs
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    linarith [(abs_lt.mp h1).2]
  set φ := φ₀ + ω / (2 * Real.pi) * δ
  have hθ_z : vertUnfoldedAngle M v z.val = vertAngularOffset M v j.val + φ := by
    rw [vertUnfoldedAngle_of_polar_Ico M v hz_ne hβδ_pos.le hβδ_lt hz_pol]
    have hβ_mul : ω / (2 * Real.pi) * β = vertUnfoldedAngle M v z₀.val := by
      dsimp only [β]; field_simp [hω.ne', h2pi.ne']
    dsimp only [φ, φ₀, ω] at hβ_mul ⊢
    linarith [mul_add (equilateralVertexAngle M v / (2 * Real.pi)) β δ]
  have hφ_pos : 0 < φ := by
    have h1 : |δ| < 2 * Real.pi / ω * φ₀ :=
      lt_of_lt_of_le hδ_abs (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 := mul_lt_mul_of_pos_left (abs_lt.mp h1).1 (div_pos hω h2pi)
    have hcan : ω / (2 * Real.pi) * -(2 * Real.pi / ω * φ₀) = -φ₀ := by
      field_simp [hω.ne', h2pi.ne']
    dsimp only [φ]; linarith
  have hφ_lt : φ < vertSectorAngle M v j := by
    have h1 : |δ| < 2 * Real.pi / ω * (vertSectorAngle M v j - φ₀) :=
      lt_of_lt_of_le hδ_abs (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 := mul_lt_mul_of_pos_left (abs_lt.mp h1).2 (div_pos hω h2pi)
    have hcan : ω / (2 * Real.pi) * (2 * Real.pi / ω * (vertSectorAngle M v j - φ₀)) =
        vertSectorAngle M v j - φ₀ := by field_simp [hω.ne', h2pi.ne']
    dsimp only [φ]; linarith
  have hpow : Complex.exp ((φ₀ : ℂ) * Complex.I) * vertBranchPower M v β z.val =
      ((‖z.val‖ ^ (ω / (2 * Real.pi)) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [vertBranchPower_eq_polar M v β hz_ne (by linarith [(abs_lt.mp hδ_lt_pi2).1, Real.pi_pos])
      (by linarith [(abs_lt.mp hδ_lt_pi2).2, Real.pi_pos]) hgz_pol,
      mul_left_comm, ← Complex.exp_add]
    congr 2; dsimp only [φ, ω]; push_cast; ring
  have hsp : spokeRotFromNext (M.faceDegree (M.faceOf d))
      (Complex.exp ((φ₀ : ℂ) * Complex.I) * vertBranchPower M v β z.val) ∈
      spokeDiamond (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))) := by
    rw [hpow, faceOf_facePerm_inv]
    exact spokeRotFromNext_mem_spokeDiamond_of_polar (hface _)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) _)
      (rpow_norm_lt_quarter_of_mem_vertConeBall hface v z.property) hφ_pos hφ_lt
  refine ⟨hsp, ?_⟩
  rw [equilateralVertEmbed_eq_of_unfoldedAngle hconn hface v z hz_ne j hφ_pos.le hφ_lt hθ_z]
  unfold equilateralVertSectorEval; simp only [hφ_pos.ne', ↓reduceDIte]
  congr 1; apply Subtype.ext; dsimp only; rw [hpow]

/-- Open ray factorization of `equilateralVertEmbed`: if `z₀ ∈ vertConeBall M v` (`z₀ ≠ 0`) lies
on the `j`-th boundary ray (`vertUnfoldedAngle M v z₀ = vertAngularOffset M v j.1`), then on a
neighborhood of `z₀`, `equilateralVertEmbed` agrees with
`equilateralEdgeEmbed (vertCycleDart M v j) ∘ vertBranchPower M v β` where
`β = (2π / ω_v) * vertAngularOffset M v j.1` (and `z₀ * exp(-i β) ∈ slitPlane`). -/
theorem equilateralVertEmbed_eventuallyEq_edge (v : M.Vertex) (z₀ : vertConeBall M v)
    (hz₀ : z₀.val ≠ 0) (j : Fin (M.vertexDegree v))
    (hray : vertUnfoldedAngle M v z₀.val = vertAngularOffset M v j.val) :
    let ω := equilateralVertexAngle M v
    let β := 2 * Real.pi / ω * vertAngularOffset M v j.val
    let d := vertCycleDart M v j
    (∀ᶠ z : vertConeBall M v in 𝓝 z₀,
      ∃ hed : vertBranchPower M v β z.val ∈ edgeDiamond M d,
        equilateralVertEmbed hconn hface v z =
          equilateralEdgeEmbed hconn hface d ⟨_, hed⟩) ∧
    (z₀.val * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane) := by
  intro ω β d
  have hω : 0 < ω := equilateralVertexAngle_pos M hface v
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm_pos : 0 < M.vertexDegree v := M.vertexDegree_pos v
  let j_prev : Fin (M.vertexDegree v) := (finRotate (M.vertexDegree v)).symm j
  have hrot_prev : M.rot (vertCycleDart M v j_prev) = d := by
    rw [rot_vertCycleDart]; dsimp only [j_prev, d]; rw [Equiv.apply_symm_apply]
  have hz₀_rot : z₀.val * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) = (‖z₀.val‖ : ℂ) := by
    conv_lhs => rw [eq_norm_mul_exp_unfoldedAngle hface v z₀.val, hray]
    rw [mul_assoc, ← Complex.exp_add,
      show ((2 * Real.pi / ω * vertAngularOffset M v j.val : ℝ) : ℂ) * Complex.I +
        ((-β : ℝ) : ℂ) * Complex.I = 0 by dsimp only [β, ω]; push_cast; ring,
      Complex.exp_zero, mul_one]
  refine ⟨?_, by rw [hz₀_rot]; exact Or.inl (by simp [norm_pos_iff.mpr hz₀])⟩
  set θ_min : ℝ := min (Real.pi / 12) (min (vertSectorAngle M v j) (vertSectorAngle M v j_prev))
  have hθ_min_pos : 0 < θ_min := lt_min (by positivity)
    (lt_min (vertSectorAngle_pos hface v j) (vertSectorAngle_pos hface v j_prev))
  set ε : ℝ := min (Real.pi / 2) (2 * Real.pi / ω * θ_min)
  have hε_pos : 0 < ε := lt_min (by positivity) (mul_pos (div_pos h2pi hω) hθ_min_pos)
  filter_upwards [eventually_polar_near_ray hz₀ hε_pos hz₀_rot] with z
    ⟨hz_ne, δ, hδ_abs, hgz_pol, hz_pol⟩
  have hδ_lt_pi2 : |δ| < Real.pi / 2 := lt_of_lt_of_le hδ_abs (min_le_left _ _)
  set r : ℝ := ‖z.val‖ ^ (ω / (2 * Real.pi))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) _
  have hr_lt : r < 1 / 4 := rpow_norm_lt_quarter_of_mem_vertConeBall hface v z.property
  set ψ : ℝ := ω / (2 * Real.pi) * δ
  have hψ_abs : |ψ| < θ_min := by
    have h1 : |δ| < 2 * Real.pi / ω * θ_min := lt_of_lt_of_le hδ_abs (min_le_right _ _)
    rw [show ψ = ω / (2 * Real.pi) * δ from rfl, abs_mul, abs_of_pos (div_pos hω h2pi)]
    have h2 := mul_lt_mul_of_pos_left h1 (div_pos hω h2pi)
    have hcan : ω / (2 * Real.pi) * (2 * Real.pi / ω * θ_min) = θ_min := by
      field_simp [hω.ne', h2pi.ne']
    linarith
  have hψ_pi12 : |ψ| < Real.pi / 12 := lt_of_lt_of_le hψ_abs (min_le_left _ _)
  have hψ_sec_j : |ψ| < vertSectorAngle M v j :=
    lt_of_lt_of_le hψ_abs (le_trans (min_le_right _ _) (min_le_left _ _))
  have hψ_sec_prev : |ψ| < vertSectorAngle M v j_prev :=
    lt_of_lt_of_le hψ_abs (le_trans (min_le_right _ _) (min_le_right _ _))
  set ζ := vertBranchPower M v β z.val
  have hζ_pol : ζ = (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) :=
    vertBranchPower_eq_polar M v β hz_ne (by linarith [(abs_lt.mp hδ_lt_pi2).1, Real.pi_pos])
      (by linarith [(abs_lt.mp hδ_lt_pi2).2, Real.pi_pos]) hgz_pol
  have hcos_pi6_gt : (3 / 4 : ℝ) < Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]
    have h94 : Real.sqrt (9 / 4) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 4) (by norm_num : (9 / 4 : ℝ) < 3)]
  have hcos_gt : (3 / 4 : ℝ) < Real.cos ψ := by
    have hcos_pi6 : Real.cos (Real.pi / 6) ≤ Real.cos ψ := by
      rw [← Real.cos_abs ψ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ψ) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    linarith
  have hsin_lt : |Real.sin ψ| < 3 / 8 := by
    have hsin_le : |Real.sin ψ| ≤ Real.sin (Real.pi / 12) := by
      have hab := abs_lt.mp hψ_pi12
      rw [abs_le]; constructor
      · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := -(Real.pi / 12)) (y := ψ)
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hab.1.le
        rwa [Real.sin_neg] at h1
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (x := ψ) (y := Real.pi / 12)
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hab.2.le
    have h2sin : Real.sin (Real.pi / 6) =
        2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) := by
      rw [show Real.pi / 6 = 2 * (Real.pi / 12) by ring, Real.sin_two_mul]
    have hcos12 : 3 / 4 < Real.cos (Real.pi / 12) :=
      lt_of_lt_of_le hcos_pi6_gt (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
    have hsin12_pos : 0 < Real.sin (Real.pi / 12) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rw [Real.sin_pi_div_six] at h2sin; nlinarith
  have hed : ζ ∈ edgeDiamond M d := by
    have hre : ζ.re = r * Real.cos ψ := by
      rw [hζ_pol, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        zero_mul, sub_zero]
    have him : ζ.im = r * Real.sin ψ := by
      rw [hζ_pol, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
        zero_mul, add_zero]
    refine mem_edgeDiamond_of_small_cone hface d
      (by rw [norm_vertBranchPower hface v β z.val]; exact hr_lt)
      (by rw [hre]; exact mul_pos hr_pos (by linarith)) ?_
    rw [him, hre, abs_mul, abs_of_pos hr_pos]; nlinarith
  refine ⟨hed, ?_⟩
  have hβ_nn : 0 ≤ β := mul_nonneg (div_nonneg h2pi.le hω.le)
    (vertAngularOffset_nonneg hface v (Nat.le_of_lt j.isLt))
  have hβ_lt_2pi : β < 2 * Real.pi := by
    have hlt_ω : vertAngularOffset M v j.val < ω := by
      have h1 := vertAngularOffset_strictMono hface v (by simp only [mem_Iic]; omega)
        (by simp only [mem_Iic, le_rfl]) j.isLt
      rwa [vertAngularOffset_full] at h1
    calc β = 2 * Real.pi / ω * vertAngularOffset M v j.val := rfl
      _ < 2 * Real.pi / ω * ω := mul_lt_mul_of_pos_left hlt_ω (div_pos h2pi hω)
      _ = 2 * Real.pi := div_mul_cancel₀ _ hω.ne'
  have hβ_eq_ω : ω / (2 * Real.pi) * β = vertAngularOffset M v j.val := by
    dsimp only [β]; field_simp [hω.ne', h2pi.ne']
  have hlin_βδ : 2 * Real.pi / ω * (vertAngularOffset M v j.val + ψ) = β + δ := by
    dsimp only [β, ψ]; field_simp [hω.ne', h2pi.ne']
  rcases lt_trichotomy ψ 0 with hψ_neg | hψ_zero | hψ_pos
  · set φ' := vertSectorAngle M v j_prev + ψ
    have hφ'_pos : 0 < φ' := by dsimp only [φ']; linarith [(abs_lt.mp hψ_sec_prev).1]
    have hφ'_lt : φ' < vertSectorAngle M v j_prev := by dsimp only [φ']; linarith
    have hδ_neg : δ < 0 := by
      by_contra hge; push Not at hge; linarith [mul_nonneg (div_nonneg hω.le h2pi.le) hge]
    have hθ_z : vertUnfoldedAngle M v z.val = vertAngularOffset M v j_prev.val + φ' := by
      by_cases hj0 : j.val = 0
      · have hjp_last : j_prev.val + 1 = M.vertexDegree v := by
          have hfr := finRotate_val_eq' hm_pos j_prev
          rw [show finRotate (M.vertexDegree v) j_prev = j from Equiv.apply_symm_apply _ _,
            hj0] at hfr
          split_ifs at hfr; omega
        have hβ0 : β = 0 := by dsimp only [β]; rw [hj0, vertAngularOffset_zero, mul_zero]
        have hpol_2pi : z.val = (‖z.val‖ : ℂ) *
            Complex.exp (((δ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
          conv_lhs => rw [hz_pol, hβ0, zero_add]
          congr 1
          rw [show ((δ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
              (δ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [vertUnfoldedAngle_of_polar_Ico M v hz_ne
          (by linarith [(abs_lt.mp hδ_lt_pi2).1, Real.pi_pos]) (by linarith) hpol_2pi]
        have hsucc := vertAngularOffset_succ M v j_prev
        rw [hjp_last, vertAngularOffset_full] at hsucc
        have hcan : ω / (2 * Real.pi) * (δ + 2 * Real.pi) = ψ + ω := by
          dsimp only [ψ]; field_simp [h2pi.ne']
        dsimp only [φ', ω] at hcan ⊢; linarith
      · have hjp_pred : j_prev.val + 1 = j.val := by
          have hfr := finRotate_val_eq' hm_pos j_prev
          rw [show finRotate (M.vertexDegree v) j_prev = j from Equiv.apply_symm_apply _ _] at hfr
          split_ifs at hfr <;> omega
        have hsucc := vertAngularOffset_succ M v j_prev; rw [hjp_pred] at hsucc
        have hβδ_pos : 0 < β + δ := by
          have hpos_sum : 0 < vertAngularOffset M v j.val + ψ := by
            linarith [vertAngularOffset_nonneg hface v (Nat.le_of_lt j_prev.isLt), hφ'_pos]
          linarith [mul_pos (div_pos h2pi hω) hpos_sum, hlin_βδ]
        rw [vertUnfoldedAngle_of_polar_Ico M v hz_ne hβδ_pos.le (by linarith) hz_pol]
        dsimp only [φ', ψ, ω] at hβ_eq_ω ⊢
        linarith [mul_add (equilateralVertexAngle M v / (2 * Real.pi)) β δ]
    rw [equilateralVertEmbed_eq_of_unfoldedAngle hconn hface v z hz_ne j_prev
      hφ'_pos.le hφ'_lt hθ_z]
    unfold equilateralVertSectorEval; simp only [hφ'_pos.ne', ↓reduceDIte]
    set d_prev := vertCycleDart M v j_prev
    set ζ_prev : ℂ := (r : ℂ) * Complex.exp ((φ' : ℂ) * Complex.I)
    have hrot_ζ : Complex.exp
        (((-(regularPolygonInteriorAngle (M.faceDegree (M.faceOf d_prev))) : ℝ) : ℂ) *
          Complex.I) * ζ_prev = ζ := by
      rw [hζ_pol]; dsimp only [ζ_prev, φ', vertSectorAngle, d_prev]
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have him_neg : (Complex.exp
        (((-(regularPolygonInteriorAngle (M.faceDegree (M.faceOf d_prev))) : ℝ) : ℂ) *
          Complex.I) * ζ_prev).im < 0 := by
      rw [hrot_ζ, hζ_pol, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
      have hsin_neg : Real.sin ψ < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -ψ)
          (by linarith [(abs_lt.mp hψ_pi12).1, Real.pi_pos])
        rw [Real.sin_neg] at this; linarith
      exact mul_neg_of_pos_of_neg hr_pos hsin_neg
    have hed_prev : Complex.exp
        (((-(regularPolygonInteriorAngle (M.faceDegree (M.faceOf d_prev))) : ℝ) : ℂ) *
          Complex.I) * ζ_prev ∈ edgeDiamond M (M.rot d_prev) := by rw [hrot_ζ, hrot_prev]; exact hed
    rw [equilateralSpokeEmbed_fromNext_eq_edgeEmbed_neg hconn hface d_prev (ζ := ζ_prev)
      (by rw [faceOf_facePerm_inv]
          exact spokeRotFromNext_mem_spokeDiamond_of_polar (hface _) hr_pos hr_lt hφ'_pos hφ'_lt)
      hed_prev him_neg]
    have hcast : ∀ (d₁ d₂ : M.D) (hd : d₁ = d₂) (w₁ w₂ : ℂ) (hw : w₁ = w₂)
        (h1 : w₁ ∈ edgeDiamond M d₁) (h2 : w₂ ∈ edgeDiamond M d₂),
        equilateralEdgeEmbed hconn hface d₁ ⟨w₁, h1⟩ =
          equilateralEdgeEmbed hconn hface d₂ ⟨w₂, h2⟩ := by rintro d₁ _ rfl w₁ _ rfl _ _; rfl
    exact hcast (M.rot d_prev) d hrot_prev _ ζ hrot_ζ hed_prev hed
  · have hδ0 : δ = 0 := (mul_eq_zero.mp hψ_zero).resolve_left (div_pos hω h2pi).ne'
    have hθ_z : vertUnfoldedAngle M v z.val = vertAngularOffset M v j.val + 0 := by
      rw [hδ0, add_zero] at hz_pol
      rw [vertUnfoldedAngle_of_polar_Ico M v hz_ne hβ_nn hβ_lt_2pi hz_pol, add_zero]
      exact hβ_eq_ω
    rw [equilateralVertEmbed_eq_of_unfoldedAngle hconn hface v z hz_ne j le_rfl
      (vertSectorAngle_pos hface v j) hθ_z]
    unfold equilateralVertSectorEval; simp only [↓reduceDIte]
    congr 1; apply Subtype.ext; dsimp only; rw [hζ_pol, hψ_zero]; simp [r, ω]
  · have hψ_lt : ψ < vertSectorAngle M v j := (abs_lt.mp hψ_sec_j).2
    have hδ_pos : 0 < δ := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg hω.le h2pi.le) hle]
    have hβδ_lt : β + δ < 2 * Real.pi := by
      have hsucc := vertAngularOffset_succ M v j
      have hle_ω : vertAngularOffset M v (j.val + 1) ≤ ω := by
        rcases eq_or_lt_of_le (by omega : j.val + 1 ≤ M.vertexDegree v) with heq | hlt
        · rw [heq, vertAngularOffset_full]
        · have h1 := vertAngularOffset_strictMono hface v (by simp only [mem_Iic]; omega)
            (by simp only [mem_Iic, le_rfl]) hlt
          rw [vertAngularOffset_full] at h1; exact h1.le
      have hlt_ω : vertAngularOffset M v j.val + ψ < ω := by linarith
      have := mul_lt_mul_of_pos_left hlt_ω (div_pos h2pi hω)
      have h2 : 2 * Real.pi / ω * ω = 2 * Real.pi := div_mul_cancel₀ _ hω.ne'
      linarith [hlin_βδ]
    have hθ_z : vertUnfoldedAngle M v z.val = vertAngularOffset M v j.val + ψ := by
      rw [vertUnfoldedAngle_of_polar_Ico M v hz_ne (by linarith) hβδ_lt hz_pol]
      dsimp only [ψ, ω] at hβ_eq_ω ⊢
      linarith [mul_add (equilateralVertexAngle M v / (2 * Real.pi)) β δ]
    rw [equilateralVertEmbed_eq_of_unfoldedAngle hconn hface v z hz_ne j hψ_pos.le hψ_lt hθ_z]
    unfold equilateralVertSectorEval; simp only [hψ_pos.ne', ↓reduceDIte]
    have him_pos : 0 < ζ.im := by
      rw [hζ_pol, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
        zero_mul, add_zero]
      exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hψ_pos
        (lt_trans hψ_lt (vertSectorAngle_lt_pi hface v j)))
    have hsp_ζ : spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ ∈
        spokeDiamond (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))) := by
      rw [hζ_pol, faceOf_facePerm_inv]
      exact spokeRotFromNext_mem_spokeDiamond_of_polar (hface _) hr_pos hr_lt hψ_pos hψ_lt
    rw [← equilateralSpokeEmbed_fromNext_eq_edgeEmbed_pos hconn hface d him_pos hsp_ζ hed]
    congr 1; apply Subtype.ext; dsimp only; rw [hζ_pol]
private theorem continuousAt_of_eventuallyEq_subtype {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {p : β → Prop} {f : α → γ}
    {g : {y : β // p y} → γ} {ψ : α → β} {a₀ : α}
    (hg : Continuous g) (hψ : ContinuousAt ψ a₀)
    (hev : ∀ᶠ a in 𝓝 a₀, ∃ hp : p (ψ a), f a = g ⟨ψ a, hp⟩) :
    ContinuousAt f a₀ := by
  obtain ⟨hp₀, hval₀⟩ := hev.self_of_nhds; rw [ContinuousAt, hval₀]; intro U hU
  have hpre : g ⁻¹' U ∈ 𝓝 (⟨ψ a₀, hp₀⟩ : {y : β // p y}) := hg.continuousAt.preimage_mem_nhds hU
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hpre
  obtain ⟨W, hW_nhds, hW_sub⟩ := hpre
  exact Filter.mem_map.mpr (by
    filter_upwards [hev, hψ.eventually hW_nhds] with a ⟨_, ha⟩ hWa
    rw [Set.mem_preimage, ha]; exact hW_sub hWa)
private theorem wedgeToStd_zero_eq {k : ℕ} (hk : 3 ≤ k) : wedgeToStd k 0 = stdTriV0.val := by
  have hb := stdTriBary_wedgeToStd k 0; have hv := stdTriBary_v0
  exact congrArg Subtype.val (stdTriangle_ext_bary
    (z := ⟨wedgeToStd k 0, (wedgeToStd_mem_stdTriangle_iff hk 0).mpr
      (by simp [(equilateralApothem_pos hk).le])⟩) (w := stdTriV0)
    (by simpa [hv.1] using hb.1) (by simpa [hv.2.1] using hb.2.1) (by simpa [hv.2.2] using hb.2.2))
private theorem wedgeToStd_one_eq {k : ℕ} (hk : 3 ≤ k) : wedgeToStd k 1 = stdTriV1.val := by
  have hb := stdTriBary_wedgeToStd k 1; have hv := stdTriBary_v1
  exact congrArg Subtype.val (stdTriangle_ext_bary
    (z := ⟨wedgeToStd k 1, (wedgeToStd_mem_stdTriangle_iff hk 1).mpr
      (by simp [(equilateralApothem_pos hk).le])⟩) (w := stdTriV1)
    (by simpa [hv.1] using hb.1) (by simpa [hv.2.1] using hb.2.1) (by simpa [hv.2.2] using hb.2.2))

/-- Continuity of `equilateralVertEmbed` on `vertConeBall M v`. -/
theorem continuous_equilateralVertEmbed (v : M.Vertex) :
    Continuous (equilateralVertEmbed hconn hface v) := by
  rw [continuous_iff_continuousAt]; intro z₀
  by_cases hz₀ : z₀.val = 0
  · have hz₀_eq : z₀ = ⟨0, zero_mem_vertConeBall M v⟩ := Subtype.ext hz₀
    subst hz₀_eq; rw [ContinuousAt, equilateralVertEmbed_zero]
    intro U hU; obtain ⟨V, hVU, hVopen, hvV⟩ := _root_.mem_nhds_iff.mp hU
    have hrad : ∀ j : Fin (M.vertexDegree v), ∃ δ > 0,
        (∀ (w : ℂ) (hw : wedgeToStd (M.faceDegree (M.faceOf (vertCycleDart M v j))) w ∈
            stdTriangle),
          ‖w‖ < δ → equilateralQuotMk (hconn := hconn) (vertCycleDart M v j) ⟨_, hw⟩ ∈ V) ∧
        (∀ (w : ℂ) (hw : wedgeToStd
            (M.faceDegree (M.faceOf (M.facePerm⁻¹ (vertCycleDart M v j)))) w ∈ stdTriangle),
          ‖w - 1‖ < δ → equilateralQuotMk (hconn := hconn)
            (M.facePerm⁻¹ (vertCycleDart M v j)) ⟨_, hw⟩ ∈ V) := by
      intro j
      set d := vertCycleDart M v j; set k := M.faceDegree (M.faceOf d)
      obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.mp
        (hVopen.preimage (continuous_equilateralQuotMk (hconn := hconn) d))
      obtain ⟨W₁, hW₁_open, hW₁_eq⟩ := isOpen_induced_iff.mp
        (hVopen.preimage (continuous_equilateralQuotMk (hconn := hconn) (M.facePerm⁻¹ d)))
      have hv0_W₀ : stdTriV0.val ∈ W₀ := show stdTriV0 ∈ Subtype.val ⁻¹' W₀ by
        rw [hW₀_eq, Set.mem_preimage, ← vertexPoint_vertexOf (hconn := hconn) d,
          vertexOf_vertCycleDart]; exact hvV
      have hv1_W₁ : stdTriV1.val ∈ W₁ := show stdTriV1 ∈ Subtype.val ⁻¹' W₁ by
        rw [hW₁_eq, Set.mem_preimage, equilateralQuotMk_stdTriV1, edgeRev_facePerm_inv,
          M.vertexOf_rot, vertexOf_vertCycleDart]; exact hvV
      obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp
        (hW₀_open.preimage (continuous_wedgeToStd k)) 0
        (by rw [Set.mem_preimage, wedgeToStd_zero_eq (hface _)]; exact hv0_W₀)
      obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp
        (hW₁_open.preimage (continuous_wedgeToStd (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))))) 1
        (by rw [Set.mem_preimage, wedgeToStd_one_eq (hface _)]; exact hv1_W₁)
      refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, fun w hw hwn ↦ ?_, fun w hw hwn ↦ ?_⟩
      · have hm : (⟨wedgeToStd k w, hw⟩ : stdTriangle) ∈ Subtype.val ⁻¹' W₀ :=
          hδ₀_sub (mem_ball_zero_iff.mpr (lt_of_lt_of_le hwn (min_le_left _ _)))
        rwa [hW₀_eq] at hm
      · have hm : (⟨wedgeToStd _ w, hw⟩ : stdTriangle) ∈ Subtype.val ⁻¹' W₁ :=
          hδ₁_sub (by simpa [Metric.mem_ball, Complex.dist_eq] using
            lt_of_lt_of_le hwn (min_le_right _ _))
        rwa [hW₁_eq] at hm
    choose δfun hδfun_pos hδfun_0 hδfun_1 using hrad
    have hfin_ne : (Finset.univ : Finset (Fin (M.vertexDegree v))).Nonempty :=
      ⟨⟨0, M.vertexDegree_pos v⟩, Finset.mem_univ _⟩
    set δ : ℝ := (Finset.univ : Finset (Fin (M.vertexDegree v))).inf' hfin_ne δfun
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hfin_ne).mpr fun j _ ↦ hδfun_pos j
    have hδ_le : ∀ j, δ ≤ δfun j := fun j ↦ Finset.inf'_le δfun (Finset.mem_univ j)
    have hω := equilateralVertexAngle_pos M hface v
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    set ρ : ℝ := (min δ (1 / 4)) ^ (2 * Real.pi / equilateralVertexAngle M v)
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (lt_min hδ_pos (by positivity)) _
    refine Filter.mem_map.mpr ?_
    filter_upwards [Metric.ball_mem_nhds (⟨0, zero_mem_vertConeBall M v⟩ : vertConeBall M v) hρ_pos]
      with z hz
    apply hVU
    by_cases hz0 : z.val = 0
    · rw [show z = ⟨0, zero_mem_vertConeBall M v⟩ from Subtype.ext hz0, equilateralVertEmbed_zero]
      exact hvV
    · have hz_norm_lt : ‖z.val‖ < ρ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Complex.dist_eq] using hz
      have hr_lt_δ : ‖z.val‖ ^ (equilateralVertexAngle M v / (2 * Real.pi)) < δ := by
        have hlt : ‖z.val‖ ^ (equilateralVertexAngle M v / (2 * Real.pi)) < min δ (1 / 4) := by
          calc ‖z.val‖ ^ (equilateralVertexAngle M v / (2 * Real.pi))
              < ρ ^ (equilateralVertexAngle M v / (2 * Real.pi)) :=
                Real.rpow_lt_rpow (norm_nonneg _) hz_norm_lt (div_pos hω h2pi)
            _ = min δ (1 / 4) := by
                rw [show ρ = (min δ (1 / 4)) ^ (2 * Real.pi / equilateralVertexAngle M v) from rfl,
                  ← Real.rpow_mul (lt_min hδ_pos (by positivity)).le,
                  show (2 * Real.pi / equilateralVertexAngle M v) *
                    (equilateralVertexAngle M v / (2 * Real.pi)) = 1 by
                      field_simp [hω.ne', h2pi.ne'],
                  Real.rpow_one]
        exact lt_of_lt_of_le hlt (min_le_left _ _)
      have hθ := vertUnfoldedAngle_bounds hface v z.val
      set j := (existsUnique_vertSector hface v hθ.1 hθ.2).choose
      have hj := (existsUnique_vertSector hface v hθ.1 hθ.2).choose_spec.1
      have hφ_lt : vertUnfoldedAngle M v z.val - vertAngularOffset M v j.val <
          vertSectorAngle M v j := by have := vertAngularOffset_succ M v j; linarith [hj.2]
      rw [equilateralVertEmbed_eq_of_unfoldedAngle hconn hface v z hz0 j (sub_nonneg.mpr hj.1) hφ_lt
        (by ring)]
      set d := vertCycleDart M v j; set r := ‖z.val‖ ^ (equilateralVertexAngle M v / (2 * Real.pi))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _
      set φ := vertUnfoldedAngle M v z.val - vertAngularOffset M v j.val
      change equilateralVertSectorEval hconn hface v j (r := r) (φ := φ) hr_pos
        (rpow_norm_lt_quarter_of_mem_vertConeBall hface v z.property)
            (sub_nonneg.mpr hj.1) hφ_lt ∈ V
      unfold equilateralVertSectorEval
      by_cases h0 : φ = 0
      · rw [dite_eq_left h0, equilateralEdgeEmbed_of_im_nonneg hconn hface _ _ (by simp)]
        exact hδfun_0 j (r : ℂ) _ (by
          rw [Complex.norm_of_nonneg hr_pos.le]; exact lt_of_lt_of_le hr_lt_δ (hδ_le j))
      · rw [dite_eq_right h0]
        set ζ : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
        set k := M.faceDegree (M.faceOf d)
        have hζ_norm : ‖ζ‖ = r := by
          dsimp only [ζ]
          rw [norm_mul, Complex.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        by_cases hleft : (spokeRotFromNext k ζ).im ≤
            2 * equilateralApothem (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))) *
              (1 - (spokeRotFromNext k ζ).re)
        · rw [equilateralSpokeEmbed_of_le hconn hface _ _ hleft]
          exact hδfun_1 j (spokeRotFromNext k ζ) _ (by
            rw [spokeRotFromNext_eq_one_add (hface _), add_sub_cancel_left, norm_mul,
              Complex.norm_exp_ofReal_mul_I, one_mul, hζ_norm]
            exact lt_of_lt_of_le hr_lt_δ (hδ_le j))
        · rw [equilateralSpokeEmbed_of_gt hconn hface _ _ (not_le.mp hleft)]
          have hfk : M.faceDegree (M.faceOf (M.facePerm⁻¹ d)) = k := by rw [faceOf_facePerm_inv]
          have hsp_mem : spokeRotFromNext k ζ ∈
              spokeDiamond (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))) := by
            rw [hfk]; exact spokeRotFromNext_mem_spokeDiamond_of_polar (hface _) hr_pos
              (rpow_norm_lt_quarter_of_mem_vertConeBall hface v z.property)
              (lt_of_le_of_ne (sub_nonneg.mpr hj.1) (Ne.symm h0)) hφ_lt
          have hmem_lhs := wedgeToStd_spokeRotToNext_mem_of_spokeDiamond_right (hface _) hsp_mem
            (le_of_lt (not_le.mp hleft))
          have hz_eq : wedgeToStd (M.faceDegree (M.faceOf (M.facePerm⁻¹ d)))
              (spokeRotToNext (M.faceDegree (M.faceOf (M.facePerm⁻¹ d)))
                (spokeRotFromNext k ζ)) = wedgeToStd k ζ := by rw [hfk, spokeRotToNext_fromNext]
          have hmem_rhs : wedgeToStd k ζ ∈ stdTriangle := hz_eq ▸ hmem_lhs
          have hval : equilateralQuotMk (hconn := hconn) (M.facePerm (M.facePerm⁻¹ d))
              ⟨_, hmem_lhs⟩ = equilateralQuotMk (hconn := hconn) d ⟨wedgeToStd k ζ, hmem_rhs⟩ :=
            congrArg₂ (equilateralQuotMk (hconn := hconn)) (M.facePerm.apply_symm_apply d)
              (Subtype.ext hz_eq)
          rw [hval]
          exact hδfun_0 j ζ _ (by rw [hζ_norm]; exact lt_of_lt_of_le hr_lt_δ (hδ_le j))
  · have hb := vertUnfoldedAngle_bounds hface v z₀.val
    set j := (existsUnique_vertSector hface v hb.1 hb.2).choose
    have hj := (existsUnique_vertSector hface v hb.1 hb.2).choose_spec.1
    rcases eq_or_lt_of_le hj.1 with hray | hgt
    · obtain ⟨hev, hslit⟩ := equilateralVertEmbed_eventuallyEq_edge hconn hface v z₀ hz₀ j hray.symm
      exact continuousAt_of_eventuallyEq_subtype
        (continuous_equilateralEdgeEmbed hconn hface (vertCycleDart M v j))
        ((analyticAt_vertBranchPower M v _ hslit).continuousAt.comp
          continuous_subtypeVal.continuousAt) hev
    · obtain ⟨hev, hslit⟩ := equilateralVertEmbed_eventuallyEq_spoke hconn hface v z₀ hz₀ j hgt hj.2
      exact continuousAt_of_eventuallyEq_subtype
        (continuous_equilateralSpokeEmbed hconn hface (M.facePerm⁻¹ (vertCycleDart M v j)))
        ((continuous_spokeRotFromNext _).continuousAt.comp
          (continuousAt_const.mul ((analyticAt_vertBranchPower M v _ hslit).continuousAt.comp
            continuous_subtypeVal.continuousAt))) hev
private theorem centerHeight_vertSectorEval_pos (v : M.Vertex)
    (j : Fin (M.vertexDegree v)) {r φ : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1 / 4)
    (hφ_pos : 0 < φ) (hφ_lt : φ < vertSectorAngle M v j) :
    0 < centerHeight (equilateralVertSectorEval hconn hface v j hr_pos hr_lt hφ_pos.le hφ_lt) := by
  unfold equilateralVertSectorEval; simp only [hφ_pos.ne', ↓reduceDIte]
  set d := vertCycleDart M v j; set ζ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  set sp := spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ
  have hsp_im : 0 < sp.im :=
    ((mem_spokeDiamond_iff _ _).mp
      (spokeRotFromNext_mem_spokeDiamond_of_polar (hface _) hr_pos hr_lt hφ_pos hφ_lt)).1.1
  have hζ_im : 0 < ζ.im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, add_zero]
    exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hφ_pos
      (lt_trans hφ_lt (vertSectorAngle_lt_pi hface v j)))
  by_cases hleft : sp.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))) *
      (1 - sp.re)
  · rw [equilateralSpokeEmbed_of_le hconn hface _ _ hleft,
      centerHeight_equilateralQuotMk, (stdTriBary_wedgeToStd _ _).2.2]
    exact div_pos hsp_im (equilateralApothem_pos (hface _))
  · rw [equilateralSpokeEmbed_of_gt hconn hface _ _ (not_le.mp hleft),
      centerHeight_equilateralQuotMk, (stdTriBary_wedgeToStd _ _).2.2]
    dsimp only; rw [faceOf_facePerm_inv, spokeRotToNext_fromNext]
    exact div_pos hζ_im (equilateralApothem_pos (hface _))
private theorem equilateralVertSectorEval_ne_vertexPoint (v : M.Vertex)
    (j : Fin (M.vertexDegree v)) {r φ : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1 / 4)
    (hφ0 : 0 ≤ φ) (hφ_lt : φ < vertSectorAngle M v j) (w : M.Vertex) :
    equilateralVertSectorEval hconn hface v j hr_pos hr_lt hφ0 hφ_lt ≠
      vertexPoint (hconn := hconn) w := by
  obtain ⟨dw, rfl⟩ := M.vertexOf_surjective w
  by_cases h0 : φ = 0
  · unfold equilateralVertSectorEval; simp only [h0, ↓reduceDIte, vertexPoint_vertexOf]
    rw [equilateralEdgeEmbed_of_im_nonneg hconn hface _ _ (by simp)]
    intro heq; rw [equilateralQuotMk_eq_iff] at heq
    set k := M.faceDegree (M.faceOf (vertCycleDart M v j))
    have hb := stdTriBary_wedgeToStd k (r : ℂ); have hv0 := stdTriBary_v0
    have ha : stdTriBary 0 (wedgeToStd k (r : ℂ)) = 1 - r := by simpa using hb.1
    have hb1 : stdTriBary 1 (wedgeToStd k (r : ℂ)) = r := by simpa using hb.2.1
    have hc0 : stdTriBary 2 (wedgeToStd k (r : ℂ)) = 0 := by simpa using hb.2.2
    rcases heq with ⟨h1, _, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, _, _, hcase⟩ | ⟨hpos, _, _, _⟩ |
        ⟨_, _, hpos, _⟩
    · linarith
    · rcases hv with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> linarith
    · rcases hcase with ⟨_, hz⟩ | ⟨_, h0', _⟩
      · have := congrArg (fun x : stdTriangle ↦ stdTriBary 0 x.val) hz; linarith
      · linarith
    · linarith
    · linarith
  · intro heq
    have hc := congrArg (centerHeight (M := M) (hconn := hconn)) heq
    rw [vertexPoint_vertexOf, centerHeight_equilateralQuotMk, stdTriBary_v0.2.2] at hc
    linarith [centerHeight_vertSectorEval_pos hconn hface v j hr_pos hr_lt
      (lt_of_le_of_ne hφ0 (Ne.symm h0)) hφ_lt]
private theorem equilateralVertSectorEval_small_bary {k : ℕ} (hk : 3 ≤ k) {ζ : ℂ}
    (hnorm : ‖ζ‖ < 1 / 4) (hsp : spokeRotFromNext k ζ ∈ spokeDiamond k) :
    0 < stdTriBary 0 (wedgeToStd k ζ) ∧
    0 < stdTriBary 2 (wedgeToStd k ζ) ∧ stdTriBary 2 (wedgeToStd k ζ) < 1 ∧
    0 < stdTriBary 1 (wedgeToStd k (spokeRotFromNext k ζ)) ∧
    0 < stdTriBary 2 (wedgeToStd k (spokeRotFromNext k ζ)) ∧
    stdTriBary 2 (wedgeToStd k (spokeRotFromNext k ζ)) < 1 := by
  have hh := equilateralApothem_pos hk; have hh2 := half_lt_two_mul_equilateralApothem hk
  have hsp' := (mem_spokeDiamond_iff k (spokeRotFromNext k ζ)).mp hsp
  rw [spokeRotToNext_fromNext] at hsp'
  have him_lt : ζ.im < 1 / 4 :=
    lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_im_le_norm _)) hnorm
  have hw_im_lt : (spokeRotFromNext k ζ).im < 1 / 4 := by
    rw [spokeRotFromNext_eq_one_add hk, Complex.add_im, Complex.one_im, zero_add]
    have hrot : ‖Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * ζ‖ < 1 / 4 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hnorm
    exact lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_im_le_norm _)) hrot
  have hbζ := stdTriBary_wedgeToStd k ζ; have hbw := stdTriBary_wedgeToStd k (spokeRotFromNext k ζ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbζ.1]; have : ζ.im / (2 * equilateralApothem k) < 1 - ζ.re :=
      (div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [hsp'.2.2]); linarith
  · rw [hbζ.2.2]; exact div_pos hsp'.2.1 hh
  · rw [hbζ.2.2, div_lt_one hh]; linarith
  · rw [hbw.2.1]; have : (spokeRotFromNext k ζ).im / (2 * equilateralApothem k) <
      (spokeRotFromNext k ζ).re := (div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [hsp'.1.2])
    linarith
  · rw [hbw.2.2]; exact div_pos hsp'.1.1 hh
  · rw [hbw.2.2, div_lt_one hh]; linarith
private theorem not_spokeRotFromNext_eq_small {k : ℕ} (hk : 3 ≤ k) {ζ₁ ζ₂ : ℂ}
    (h1 : ‖ζ₁‖ < 1 / 4) (h2 : ‖ζ₂‖ < 1 / 4) (heq : spokeRotFromNext k ζ₁ = ζ₂) : False := by
  have hnorm_sub : ‖spokeRotFromNext k ζ₁ - 1‖ < 1 / 4 := by
    rw [spokeRotFromNext_eq_one_add hk, add_sub_cancel_left, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]; exact h1
  have htri : (1 : ℝ) ≤ ‖spokeRotFromNext k ζ₁‖ + ‖spokeRotFromNext k ζ₁ - 1‖ := by
    simpa using norm_sub_le (spokeRotFromNext k ζ₁) (spokeRotFromNext k ζ₁ - 1)
  linarith [heq ▸ h2, hnorm_sub]

/-- Interior-dart equality from `baryEqv` whenever the first point has `0 < b0, b1, b2 < 1`. -/
private theorem eq_of_baryEqv_interior {x y : M.D × stdTriangle}
    (ha : 0 < stdTriBary 0 x.2.val) (hb : 0 < stdTriBary 1 x.2.val)
    (hc0 : 0 < stdTriBary 2 x.2.val) (hc1 : stdTriBary 2 x.2.val < 1)
    (h : baryEqv M x y) : x = y := by
  rcases h with ⟨h1, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, _, hsp⟩ | ⟨_, _, _, heq⟩
  · linarith
  · linarith
  · linarith
  · rcases hsp with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> linarith
  · exact heq
private theorem spokeRight_eq_quot (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    {d d' : M.D} {ζ : ℂ} {y : stdTriangle} (hnorm : ‖ζ‖ < 1 / 4)
    (hsp : spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ ∈
      spokeDiamond (M.faceDegree (M.faceOf d)))
    (hnotL : ¬ (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ).im ≤
      2 * equilateralApothem (M.faceDegree (M.faceOf (M.facePerm⁻¹ d))) *
        (1 - (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ).re))
    {hz : wedgeToStd (M.faceDegree (M.faceOf (M.facePerm⁻¹ d)))
        (spokeRotToNext (M.faceDegree (M.faceOf (M.facePerm⁻¹ d)))
          (spokeRotFromNext (M.faceDegree (M.faceOf d)) ζ)) ∈ stdTriangle}
    (heq : equilateralQuotMk (hconn := hconn) (M.facePerm (M.facePerm⁻¹ d)) ⟨_, hz⟩ =
      equilateralQuotMk (hconn := hconn) d' y) :
    d = d' ∧ wedgeToStd (M.faceDegree (M.faceOf d)) ζ = y.val := by
  set k := M.faceDegree (M.faceOf d)
  have hf : M.faceDegree (M.faceOf (M.facePerm⁻¹ d)) = k := by rw [faceOf_facePerm_inv]
  have hw_eq : wedgeToStd (M.faceDegree (M.faceOf (M.facePerm⁻¹ d)))
      (spokeRotToNext (M.faceDegree (M.faceOf (M.facePerm⁻¹ d)))
        (spokeRotFromNext k ζ)) = wedgeToStd k ζ := by rw [hf, spokeRotToNext_fromNext]
  have hb := equilateralVertSectorEval_small_bary (hface (M.faceOf d)) hnorm hsp
  have hb1_pos : 0 < stdTriBary 1 (wedgeToStd k ζ) := by
    have hrel := spokeRotToNext_bary1_eq_neg_bary0 (hface (M.faceOf d)) (spokeRotFromNext k ζ)
    rw [spokeRotToNext_fromNext] at hrel
    have ha0_neg : stdTriBary 0 (wedgeToStd k (spokeRotFromNext k ζ)) < 0 := by
      rw [(stdTriBary_wedgeToStd _ _).1]
      have hnotL' : ¬ (spokeRotFromNext k ζ).im ≤
          2 * equilateralApothem k * (1 - (spokeRotFromNext k ζ).re) := by rwa [hf] at hnotL
      have hdiv : 1 - (spokeRotFromNext k ζ).re <
          (spokeRotFromNext k ζ).im / (2 * equilateralApothem k) :=
        (lt_div_iff₀ (mul_pos two_pos (equilateralApothem_pos (hface _)))).mpr
          (by linarith [not_le.mp hnotL'])
      linarith
    linarith
  have hprod := eq_of_baryEqv_interior
    (x := (M.facePerm (M.facePerm⁻¹ d), ⟨_, hz⟩)) (y := (d', y))
    (by dsimp only; rw [hw_eq]; exact hb.1) (by dsimp only; rw [hw_eq]; exact hb1_pos)
    (by dsimp only; rw [hw_eq]; exact hb.2.1) (by dsimp only; rw [hw_eq]; exact hb.2.2.1)
    ((equilateralQuotMk_eq_iff (hconn := hconn)).mp heq)
  exact ⟨(M.facePerm.apply_symm_apply d).symm.trans (congrArg Prod.fst hprod),
    by have := congrArg (fun p : M.D × stdTriangle ↦ p.2.val) hprod; dsimp only at this
       rwa [hw_eq] at this⟩
private theorem equilateralVertSectorEval_injective (v : M.Vertex)
    {j₁ j₂ : Fin (M.vertexDegree v)} {r₁ r₂ φ₁ φ₂ : ℝ}
    (hr1_pos : 0 < r₁) (hr1_lt : r₁ < 1 / 4) (hφ1_0 : 0 ≤ φ₁)
    (hφ1_lt : φ₁ < vertSectorAngle M v j₁)
    (hr2_pos : 0 < r₂) (hr2_lt : r₂ < 1 / 4) (hφ2_0 : 0 ≤ φ₂)
    (hφ2_lt : φ₂ < vertSectorAngle M v j₂)
    (heq : equilateralVertSectorEval hconn hface v j₁ hr1_pos hr1_lt hφ1_0 hφ1_lt =
      equilateralVertSectorEval hconn hface v j₂ hr2_pos hr2_lt hφ2_0 hφ2_lt) :
    j₁ = j₂ ∧ r₁ = r₂ ∧ φ₁ = φ₂ := by
  set d₁ := vertCycleDart M v j₁; set d₂ := vertCycleDart M v j₂
  set k₁ := M.faceDegree (M.faceOf d₁); set k₂ := M.faceDegree (M.faceOf d₂)
  by_cases h01 : φ₁ = 0 <;> by_cases h02 : φ₂ = 0
  · unfold equilateralVertSectorEval at heq; simp only [h01, h02, ↓reduceDIte] at heq
    rw [equilateralEdgeEmbed_of_im_nonneg hconn hface _ _ (by simp),
      equilateralEdgeEmbed_of_im_nonneg hconn hface _ _ (by simp), equilateralQuotMk_eq_iff] at heq
    have hb1 := stdTriBary_wedgeToStd k₁ (r₁ : ℂ); have hb2 := stdTriBary_wedgeToStd k₂ (r₂ : ℂ)
    have ha1 : stdTriBary 0 (wedgeToStd k₁ (r₁ : ℂ)) = 1 - r₁ := by simpa using hb1.1
    have hb1' : stdTriBary 1 (wedgeToStd k₁ (r₁ : ℂ)) = r₁ := by simpa using hb1.2.1
    have hc1 : stdTriBary 2 (wedgeToStd k₁ (r₁ : ℂ)) = 0 := by simpa using hb1.2.2
    have ha2 : stdTriBary 0 (wedgeToStd k₂ (r₂ : ℂ)) = 1 - r₂ := by simpa using hb2.1
    have hb2' : stdTriBary 1 (wedgeToStd k₂ (r₂ : ℂ)) = r₂ := by simpa using hb2.2.1
    rcases heq with ⟨h1, _, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, _, _, hcase⟩ | ⟨hpos, _, _, _⟩ |
        ⟨_, _, hpos, _⟩
    · linarith
    · rcases hv with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> linarith
    · rcases hcase with ⟨hd, hz⟩ | ⟨_, h0', _⟩
      · exact ⟨vertCycleDart_injective M v hd,
          by have := congrArg (fun x : stdTriangle ↦ stdTriBary 1 x.val) hz; linarith,
          h01.trans h02.symm⟩
      · linarith
    · linarith
    · linarith
  · exfalso; have hc := congrArg (centerHeight (M := M) (hconn := hconn)) heq
    have hch1 : centerHeight
        (equilateralVertSectorEval hconn hface v j₁ hr1_pos hr1_lt hφ1_0 hφ1_lt) = 0 := by
      unfold equilateralVertSectorEval; simp only [h01, ↓reduceDIte]
      rw [equilateralEdgeEmbed_of_im_nonneg hconn hface _ _ (by simp),
        centerHeight_equilateralQuotMk]; simpa using (stdTriBary_wedgeToStd k₁ (r₁ : ℂ)).2.2
    linarith [hch1, centerHeight_vertSectorEval_pos hconn hface v j₂ hr2_pos hr2_lt
      (lt_of_le_of_ne hφ2_0 (Ne.symm h02)) hφ2_lt]
  · exfalso; have hc := congrArg (centerHeight (M := M) (hconn := hconn)) heq
    have hch2 : centerHeight
        (equilateralVertSectorEval hconn hface v j₂ hr2_pos hr2_lt hφ2_0 hφ2_lt) = 0 := by
      unfold equilateralVertSectorEval; simp only [h02, ↓reduceDIte]
      rw [equilateralEdgeEmbed_of_im_nonneg hconn hface _ _ (by simp),
        centerHeight_equilateralQuotMk]; simpa using (stdTriBary_wedgeToStd k₂ (r₂ : ℂ)).2.2
    linarith [hch2, centerHeight_vertSectorEval_pos hconn hface v j₁ hr1_pos hr1_lt
      (lt_of_le_of_ne hφ1_0 (Ne.symm h01)) hφ1_lt]
  · unfold equilateralVertSectorEval at heq; simp only [h01, h02, ↓reduceDIte] at heq
    have hφ1_pos : 0 < φ₁ := lt_of_le_of_ne hφ1_0 (Ne.symm h01)
    have hφ2_pos : 0 < φ₂ := lt_of_le_of_ne hφ2_0 (Ne.symm h02)
    set ζ₁ : ℂ := (r₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)
    set ζ₂ : ℂ := (r₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I)
    have hζ1_norm : ‖ζ₁‖ < 1 / 4 := by
      rw [norm_mul, Complex.norm_of_nonneg hr1_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1_lt
    have hζ2_norm : ‖ζ₂‖ < 1 / 4 := by
      rw [norm_mul, Complex.norm_of_nonneg hr2_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr2_lt
    have hsp1 := spokeRotFromNext_mem_spokeDiamond_of_polar (hface _) hr1_pos hr1_lt hφ1_pos hφ1_lt
    have hsp2 := spokeRotFromNext_mem_spokeDiamond_of_polar (hface _) hr2_pos hr2_lt hφ2_pos hφ2_lt
    have hd_eq : d₁ = d₂ := by
      have heq' := heq
      have hf1 : M.faceDegree (M.faceOf (M.facePerm⁻¹ d₁)) = k₁ := by rw [faceOf_facePerm_inv]
      have hf2 : M.faceDegree (M.faceOf (M.facePerm⁻¹ d₂)) = k₂ := by rw [faceOf_facePerm_inv]
      set sp1 := spokeRotFromNext k₁ ζ₁; set sp2 := spokeRotFromNext k₂ ζ₂
      by_cases hL1 : sp1.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf (M.facePerm⁻¹ d₁))) *
          (1 - sp1.re) <;>
        by_cases hL2 : sp2.im ≤ 2 * equilateralApothem (M.faceDegree (M.faceOf (M.facePerm⁻¹ d₂))) *
          (1 - sp2.re)
      · rw [equilateralSpokeEmbed_of_le hconn hface _ _ hL1,
          equilateralSpokeEmbed_of_le hconn hface _ _ hL2, equilateralQuotMk_eq_iff] at heq'
        have hb1 := equilateralVertSectorEval_small_bary (hface _) hζ1_norm hsp1
        have hb2 := equilateralVertSectorEval_small_bary (hface _) hζ2_norm hsp2
        have h1_b1 : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf (M.facePerm⁻¹ d₁)))
            (spokeRotFromNext k₁ ζ₁)) := by rw [hf1]; exact hb1.2.2.2.1
        have h1_c_pos : 0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf (M.facePerm⁻¹ d₁)))
            (spokeRotFromNext k₁ ζ₁)) := by rw [hf1]; exact hb1.2.2.2.2.1
        have h1_c_lt : stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf (M.facePerm⁻¹ d₁)))
            (spokeRotFromNext k₁ ζ₁)) < 1 := by rw [hf1]; exact hb1.2.2.2.2.2
        have h2_b1 : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf (M.facePerm⁻¹ d₂)))
            (spokeRotFromNext k₂ ζ₂)) := by rw [hf2]; exact hb2.2.2.2.1
        rcases heq' with ⟨h1, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, _, hsp⟩ | ⟨_, _, _, hprod⟩
        · linarith
        · linarith
        · linarith
        · rcases hsp with ⟨_, _, hd⟩ | ⟨hb0, _, _⟩ | ⟨_, hb0, _⟩ | ⟨hb0, _, _⟩
          · exact M.facePerm⁻¹.injective hd
          all_goals linarith
        · exact M.facePerm⁻¹.injective (congrArg Prod.fst hprod)
      · rw [equilateralSpokeEmbed_of_le hconn hface _ _ hL1,
          equilateralSpokeEmbed_of_gt hconn hface _ _ (not_le.mp hL2)] at heq'
        obtain ⟨hd', hz'⟩ := spokeRight_eq_quot hconn hface hζ2_norm hsp2 hL2 heq'.symm
        exfalso; dsimp only at hz'
        have hk_eq : k₁ = k₂ := by
          have hfa := congrArg M.faceOf hd'; rw [faceOf_facePerm_inv] at hfa
          exact (congrArg M.faceDegree hfa).symm
        rw [hf1, hk_eq] at hz'
        exact not_spokeRotFromNext_eq_small (hface _) hζ1_norm hζ2_norm (by
          have := congrArg (stdToWedge k₂) hz'.symm
          rwa [stdToWedge_wedgeToStd (hface _), stdToWedge_wedgeToStd (hface _)] at this)
      · rw [equilateralSpokeEmbed_of_gt hconn hface _ _ (not_le.mp hL1),
          equilateralSpokeEmbed_of_le hconn hface _ _ hL2] at heq'
        obtain ⟨hd', hz'⟩ := spokeRight_eq_quot hconn hface hζ1_norm hsp1 hL1 heq'
        exfalso; dsimp only at hz'
        have hk_eq : k₁ = k₂ := by
          have hfa := congrArg M.faceOf hd'; rw [faceOf_facePerm_inv] at hfa
          exact congrArg M.faceDegree hfa
        rw [hf2, ← hk_eq] at hz'
        exact not_spokeRotFromNext_eq_small (hface _) hζ2_norm hζ1_norm (by
          have := congrArg (stdToWedge k₁) hz'.symm
          rwa [stdToWedge_wedgeToStd (hface _), stdToWedge_wedgeToStd (hface _)] at this)
      · rw [equilateralSpokeEmbed_of_gt hconn hface _ _ (not_le.mp hL1),
          equilateralSpokeEmbed_of_gt hconn hface _ _ (not_le.mp hL2)] at heq'
        exact (spokeRight_eq_quot hconn hface hζ1_norm hsp1 hL1 heq').1.trans
          (M.facePerm.apply_symm_apply d₂)
    obtain rfl : j₁ = j₂ := vertCycleDart_injective M v hd_eq
    have hw_eq := equilateralSpokeEmbed_injective hconn hface (M.facePerm⁻¹ d₁) heq
    have hζ_eq : ζ₁ = ζ₂ := by
      have h1 := congrArg (spokeRotToNext k₁) (congrArg Subtype.val hw_eq)
      dsimp only at h1; rwa [spokeRotToNext_fromNext, spokeRotToNext_fromNext] at h1
    have hr_eq : r₁ = r₂ := by
      have h1 := congrArg norm hζ_eq; dsimp only [ζ₁, ζ₂] at h1
      rwa [norm_mul, Complex.norm_of_nonneg hr1_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one,
        norm_mul, Complex.norm_of_nonneg hr2_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    have hφ_eq : φ₁ = φ₂ := by
      have hexp : Complex.exp ((φ₁ : ℂ) * Complex.I) = Complex.exp ((φ₂ : ℂ) * Complex.I) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr1_pos.ne') (by
          dsimp only [ζ₁, ζ₂] at hζ_eq; rwa [← hr_eq] at hζ_eq)
      have harg1 := arg_exp_ofReal_mul_I (θ := φ₁)
        ⟨by linarith [Real.pi_pos], (lt_trans hφ1_lt (vertSectorAngle_lt_pi hface v j₁)).le⟩
      have harg2 := arg_exp_ofReal_mul_I (θ := φ₂)
        ⟨by linarith [Real.pi_pos], (lt_trans hφ2_lt (vertSectorAngle_lt_pi hface v j₁)).le⟩
      rw [← harg1, ← harg2, hexp]
    exact ⟨rfl, hr_eq, hφ_eq⟩
theorem equilateralVertEmbed_ne_vertexPoint_of_ne_zero (v w : M.Vertex)
    (z : vertConeBall M v) (hz : z.val ≠ 0) :
    equilateralVertEmbed hconn hface v z ≠ vertexPoint (hconn := hconn) w := by
  unfold equilateralVertEmbed; simp only [hz, ↓reduceDIte]
  exact equilateralVertSectorEval_ne_vertexPoint hconn hface v _ _ _ _ _ w

/-- Injectivity of `equilateralVertEmbed` on `vertConeBall M v`. -/
theorem equilateralVertEmbed_injective (v : M.Vertex) :
    Function.Injective (equilateralVertEmbed hconn hface v) := by
  intro z₁ z₂ heq
  by_cases hz1 : z₁.val = 0 <;> by_cases hz2 : z₂.val = 0
  · exact Subtype.ext (hz1.trans hz2.symm)
  · rw [show z₁ = ⟨0, zero_mem_vertConeBall M v⟩ from Subtype.ext hz1,
      equilateralVertEmbed_zero] at heq
    exact absurd heq.symm (equilateralVertEmbed_ne_vertexPoint_of_ne_zero hconn hface v v z₂ hz2)
  · rw [show z₂ = ⟨0, zero_mem_vertConeBall M v⟩ from Subtype.ext hz2,
      equilateralVertEmbed_zero] at heq
    exact absurd heq (equilateralVertEmbed_ne_vertexPoint_of_ne_zero hconn hface v v z₁ hz1)
  · unfold equilateralVertEmbed at heq; simp only [hz1, hz2, ↓reduceDIte] at heq
    obtain ⟨hj, hr, hφ⟩ := equilateralVertSectorEval_injective hconn hface v _ _ _ _ _ _ _ _ heq
    have hω := (equilateralVertexAngle_pos M hface v).ne'
    have hnorm_eq : ‖z₁.val‖ = ‖z₂.val‖ := by
      have h1 := congrArg (fun t : ℝ ↦ t ^ (2 * Real.pi / equilateralVertexAngle M v)) hr
      rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
        show (equilateralVertexAngle M v / (2 * Real.pi)) *
          (2 * Real.pi / equilateralVertexAngle M v) = 1 by field_simp [hω, Real.pi_ne_zero],
        Real.rpow_one, Real.rpow_one] at h1
    have hθ_eq : vertUnfoldedAngle M v z₁.val = vertUnfoldedAngle M v z₂.val := by
      rw [hj] at hφ; linarith
    exact Subtype.ext (by rw [eq_norm_mul_exp_unfoldedAngle hface v z₁.val,
      eq_norm_mul_exp_unfoldedAngle hface v z₂.val, hnorm_eq, hθ_eq])
end VertConeEmbed
end TauCeti
