module

public import PaperLib.Topology.PL.Interval
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Finite Interval Subdivisions and Piecewise Linear Interpolation

This module develops finite monotone subdivisions `IntervalSubdivision a b` of compact real
intervals `[a, b]` with `0 < n` cells, uniform subdivisions, mesh `max_i (t_{i+1} - t_i)`,
whole-line piecewise linear interpolation `IntervalSubdivision.piecewiseLinear`, and bridges to
`Order.IsIntervalSubdivision`, `Order.IsStrictIntervalSubdivision`, `TauCeti.polygonalInterp`,
`TauCeti.IsPiecewiseAffineOn`, `TauCeti.IsPLOn`, `TauCeti.IsPolygonalOnInterval`, and
`AbsolutelyContinuousOnInterval`.

## Main declarations

- `IntervalSubdivision`, `IntervalSubdivision.isIntervalSubdivision`,
  `IntervalSubdivision.isStrictIntervalSubdivision`,
  `IntervalSubdivision.ofIsIntervalSubdivision`, `IntervalSubdivision.uniform`,
  `IntervalSubdivision.mesh`, `IntervalSubdivision.cellIdx`, `IntervalSubdivision.piecewiseLinear`:
  finite monotone subdivisions of `[a, b]` with `0 < n` cells, bidirectional bridges to
  `Order.IsIntervalSubdivision` and `Order.IsStrictIntervalSubdivision`, uniform subdivisions,
  mesh `max_i (t_{i+1} - t_i)` (`mesh_uniform`, `tendsto_mesh_uniform`), canonical cell selector,
  and whole-line piecewise linear interpolation agreeing with `γ a` on `(-∞, a]`, `γ b` on
  `[b, ∞)`, and `AffineMap.lineMap` on each cell `[t_i, t_{i+1}]`.
- `IntervalSubdivision.piecewiseLinear_pts`, `IntervalSubdivision.piecewiseLinear_eq_lineMap`,
  `IntervalSubdivision.piecewiseLinear_eq_polygonalInterp`,
  `IntervalSubdivision.exists_eq_polygonalInterp`,
  `IntervalSubdivision.isPiecewiseAffineOn_piecewiseLinear`,
  `IntervalSubdivision.isPiecewiseAffineOn_piecewiseLinear_Icc`,
  `IntervalSubdivision.isPLOn_piecewiseLinear`,
  `IntervalSubdivision.isPLOn_piecewiseLinear_Icc`,
  `IntervalSubdivision.continuous_piecewiseLinear`,
  `IntervalSubdivision.piecewiseLinear_comp_continuousLinearMap`,
  `IntervalSubdivision.mapsTo_piecewiseLinear_of_convex`,
  `IntervalSubdivision.isPolygonalOnInterval_piecewiseLinear`,
  `IntervalSubdivision.absolutelyContinuousOnInterval_piecewiseLinear`: nodal agreement, bridges
  to `TauCeti.polygonalInterp`, `TauCeti.IsPiecewiseAffineOn`, and `TauCeti.IsPLOn`, global
  continuity on `ℝ`, linearity, convex invariance, and bridges to `TauCeti.IsPolygonalOnInterval`
  and `AbsolutelyContinuousOnInterval`.

## References

* Alexander Fominyh, *A method for finding a solution to the nonsmooth differential inclusion of
  a special structure*, arXiv:2305.01781 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

/-! ### Finite interval subdivisions and piecewise linear interpolation -/

/-- A finite subdivision of the closed real interval `[a, b]`, consisting of `n ≥ 1` subintervals
cut out by a monotone node family `pts : Fin (n + 1) → ℝ` with `pts 0 = a` and
`pts (Fin.last n) = b`. -/
@[ext]
structure IntervalSubdivision (a b : ℝ) where
  /-- Number of cells in the subdivision. -/
  n : ℕ
  /-- Every subdivision has at least one cell (`0 < n`). -/
  hn : 0 < n
  /-- Node family `t_0 ≤ t_1 ≤ … ≤ t_n` in `ℝ`. -/
  pts : Fin (n + 1) → ℝ
  /-- Monotonicity of the node family `pts`. -/
  monotone : Monotone pts
  /-- Left endpoint condition `pts 0 = a`. -/
  pts_zero : pts 0 = a
  /-- Right endpoint condition `pts (Fin.last n) = b`. -/
  pts_last : pts (Fin.last n) = b

namespace IntervalSubdivision

attribute [simp, grind =] pts_zero pts_last

section Structure
variable {a b : ℝ}

/-- Extensionality of `IntervalSubdivision a b` via equality of cell counts and cast node values. -/
theorem ext_of_pts {P Q : IntervalSubdivision a b} (hn : P.n = Q.n)
    (hpts : ∀ i : Fin (P.n + 1), P.pts i = Q.pts (i.cast (congrArg (· + 1) hn))) : P = Q := by
  cases P with | mk nP hnP ptsP monoP zP lP =>
  cases Q with | mk nQ hnQ ptsQ monoQ zQ lQ =>
  dsimp only at hn hpts; subst hn; congr; funext i; exact hpts i

/-- Every `P : IntervalSubdivision a b` induces `Order.IsIntervalSubdivision P.pts a b`. -/
theorem isIntervalSubdivision (P : IntervalSubdivision a b) :
    Order.IsIntervalSubdivision P.pts a b :=
  Order.isIntervalSubdivision_iff.mpr ⟨P.monotone, P.pts_zero, P.pts_last⟩

/-- When `StrictMono P.pts`, `P` induces `Order.IsStrictIntervalSubdivision P.pts a b`. -/
theorem isStrictIntervalSubdivision (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts) :
    Order.IsStrictIntervalSubdivision P.pts a b :=
  Order.isStrictIntervalSubdivision_iff.mpr ⟨hstrict, P.pts_zero, P.pts_last⟩

/-- Constructs an `IntervalSubdivision a b` from `0 < n` and
`Order.IsIntervalSubdivision pts a b`. -/
@[expose]
def ofIsIntervalSubdivision {n : ℕ} (hn : 0 < n) {pts : Fin (n + 1) → ℝ}
    (h : Order.IsIntervalSubdivision pts a b) : IntervalSubdivision a b where
  n := n
  hn := hn
  pts := pts
  monotone := h.monotone
  pts_zero := h.apply_zero
  pts_last := h.apply_last

/-- Explicit unfolding of `IntervalSubdivision.ofIsIntervalSubdivision`. -/
theorem ofIsIntervalSubdivision_def {n : ℕ} (hn : 0 < n) {pts : Fin (n + 1) → ℝ}
    (h : Order.IsIntervalSubdivision pts a b) :
    ofIsIntervalSubdivision hn h = ⟨n, hn, pts, h.monotone, h.apply_zero, h.apply_last⟩ := by
  rfl

/-- Cell count of `IntervalSubdivision.ofIsIntervalSubdivision`. -/
@[simp, grind =]
theorem ofIsIntervalSubdivision_n {n : ℕ} (hn : 0 < n) {pts : Fin (n + 1) → ℝ}
    (h : Order.IsIntervalSubdivision pts a b) :
    (ofIsIntervalSubdivision hn h).n = n := by rfl

/-- Node map of `IntervalSubdivision.ofIsIntervalSubdivision`. -/
@[simp, grind =]
theorem ofIsIntervalSubdivision_pts {n : ℕ} (hn : 0 < n) {pts : Fin (n + 1) → ℝ}
    (h : Order.IsIntervalSubdivision pts a b) :
    (ofIsIntervalSubdivision hn h).pts = pts := by rfl

/-- Reconstructing an `IntervalSubdivision` from `P.isIntervalSubdivision` recovers `P`. -/
@[simp, grind =]
theorem ofIsIntervalSubdivision_isIntervalSubdivision (P : IntervalSubdivision a b) :
    ofIsIntervalSubdivision P.hn P.isIntervalSubdivision = P := by
  cases P; rfl

/-- Existence of a finite subdivision of `[a, b]` implies `a ≤ b`. -/
theorem hab (P : IntervalSubdivision a b) : a ≤ b := P.isIntervalSubdivision.le

/-- Every node `P.pts i` of a subdivision of `[a, b]` lies in `Set.Icc a b`. -/
theorem pts_mem_Icc (P : IntervalSubdivision a b) (i : Fin (P.n + 1)) : P.pts i ∈ Icc a b :=
  P.isIntervalSubdivision.mem_Icc i

/-- Consecutive nodes of `P` satisfy `P.pts i.castSucc ≤ P.pts i.succ`. -/
theorem pts_castSucc_le_succ (P : IntervalSubdivision a b) (i : Fin P.n) :
    P.pts i.castSucc ≤ P.pts i.succ := P.isIntervalSubdivision.apply_castSucc_le_succ i

/-- Every subinterval length `P.pts i.succ - P.pts i.castSucc` is nonnegative. -/
theorem sub_nonneg_pts (P : IntervalSubdivision a b) (i : Fin P.n) :
    0 ≤ P.pts i.succ - P.pts i.castSucc := sub_nonneg.mpr (P.pts_castSucc_le_succ i)

/-- Every `x ∈ Set.Ioc a b` belongs to `(P.pts i.castSucc, P.pts i.succ]` for some `i : Fin P.n`. -/
theorem exists_pts_castSucc_lt_and_le_pts_succ (P : IntervalSubdivision a b) {x : ℝ}
    (hx : x ∈ Ioc a b) : ∃ i : Fin P.n, P.pts i.castSucc < x ∧ x ≤ P.pts i.succ :=
  (P.isIntervalSubdivision.existsUnique_mem_Ioc hx).exists

/-- The closed cells `[P.pts i.castSucc, P.pts i.succ]` of `P` cover `Set.Icc a b`. -/
theorem iUnion_Icc (P : IntervalSubdivision a b) :
    (⋃ i : Fin P.n, Icc (P.pts i.castSucc) (P.pts i.succ)) = Icc a b :=
  P.isIntervalSubdivision.iUnion_Icc_castSucc_succ P.hn

/-- Every `t ∈ Set.Icc a b` belongs to at least one closed cell `[P.pts i.castSucc, P.pts i.succ]`
of `P`. -/
theorem exists_mem_Icc (P : IntervalSubdivision a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ i : Fin P.n, t ∈ Icc (P.pts i.castSucc) (P.pts i.succ) :=
  mem_iUnion.mp (P.iUnion_Icc.symm ▸ ht)

/-- The uniform `n`-cell subdivision of `[a, b]` (`a ≤ b`, `0 < n`) with nodes
`a + i * ((b - a) / n)`. -/
@[expose]
noncomputable def uniform (hab : a ≤ b) (n : ℕ) (hn : 0 < n) : IntervalSubdivision a b where
  n := n
  hn := hn
  pts i := a + (i : ℝ) * ((b - a) / (n : ℝ))
  monotone i j hij := by
    have hstep : 0 ≤ (b - a) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hstep) a
  pts_zero := by simp
  pts_last := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [Fin.val_last, mul_div_cancel₀ _ hn0]

/-- Cell count of `IntervalSubdivision.uniform`. -/
@[simp] theorem uniform_n (hab : a ≤ b) (n : ℕ) (hn : 0 < n) : (uniform hab n hn).n = n := by rfl

/-- Evaluation of node `i` of `IntervalSubdivision.uniform`. -/
@[simp] theorem uniform_pts (hab : a ≤ b) (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) :
    (uniform hab n hn).pts i = a + (i : ℝ) * ((b - a) / (n : ℝ)) := by rfl

/-- When `a < b`, the nodes of `IntervalSubdivision.uniform` are strictly increasing. -/
theorem strictMono_uniform (hab : a < b) (n : ℕ) (hn : 0 < n) :
    StrictMono (uniform hab.le n hn).pts := fun i j hij ↦ by
  have hstep : 0 < (b - a) / (n : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hstep) a

/-- The mesh `max_{0 ≤ i < P.n} (P.pts i.succ - P.pts i.castSucc)` of a finite subdivision `P`. -/
def mesh (P : IntervalSubdivision a b) : ℝ :=
  have : Nonempty (Fin P.n) := ⟨⟨0, P.hn⟩⟩
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc

/-- Explicit unfolding of `IntervalSubdivision.mesh`. -/
theorem mesh_def (P : IntervalSubdivision a b) :
    P.mesh =
      let _ : Nonempty (Fin P.n) := ⟨⟨0, P.hn⟩⟩
      Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc := by rfl

/-- Every cell length `P.pts i.succ - P.pts i.castSucc` is bounded above by `P.mesh`. -/
theorem sub_le_mesh (P : IntervalSubdivision a b) (i : Fin P.n) :
    P.pts i.succ - P.pts i.castSucc ≤ P.mesh := by
  rw [mesh_def]
  exact Finset.le_sup' (fun j : Fin P.n ↦ P.pts j.succ - P.pts j.castSucc) (Finset.mem_univ i)

/-- Upper-bound characterization of `P.mesh ≤ c`. -/
theorem mesh_le_iff (P : IntervalSubdivision a b) {c : ℝ} :
    P.mesh ≤ c ↔ ∀ i : Fin P.n, P.pts i.succ - P.pts i.castSucc ≤ c := by
  rw [mesh_def]; simp

/-- The mesh of any finite subdivision `P` is nonnegative. -/
theorem mesh_nonneg (P : IntervalSubdivision a b) : 0 ≤ P.mesh :=
  (P.sub_nonneg_pts ⟨0, P.hn⟩).trans (P.sub_le_mesh ⟨0, P.hn⟩)

/-- The mesh of `IntervalSubdivision.uniform hab n hn` equals `(b - a) / n`. -/
@[simp, grind =]
theorem mesh_uniform (hab : a ≤ b) (n : ℕ) (hn : 0 < n) :
    (uniform hab n hn).mesh = (b - a) / (n : ℝ) := by
  have hcell : ∀ i : Fin n,
      (uniform hab n hn).pts i.succ - (uniform hab n hn).pts i.castSucc = (b - a) / (n : ℝ) := by
    intro i
    simp only [uniform_pts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  exact le_antisymm ((mesh_le_iff _).mpr fun i ↦ (hcell i).le)
    ((hcell ⟨0, hn⟩).symm.trans_le ((uniform hab n hn).sub_le_mesh ⟨0, hn⟩))

/-- The meshes of the uniform `(k + 1)`-cell subdivisions of `[a, b]` converge to `0` as `k → ∞`. -/
theorem tendsto_mesh_uniform (hab : a ≤ b) :
    Tendsto (fun k : ℕ ↦ (uniform hab (k + 1) (Nat.succ_pos k)).mesh) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [mesh_uniform, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_zero] using
    (tendsto_const_nhds (x := b - a)).mul hinv

/-- Canonical cell index `i : Fin P.n` selecting the least closed cell containing `t` when
`t ∈ Set.Icc a b` (and `⟨0, P.hn⟩` otherwise). -/
noncomputable def cellIdx (P : IntervalSubdivision a b) (t : ℝ) : Fin P.n :=
  let S := Finset.univ.filter fun i : Fin P.n ↦ P.pts i.castSucc ≤ t ∧ t ≤ P.pts i.succ
  if h : S.Nonempty then S.min' h else ⟨0, P.hn⟩

/-- Explicit unfolding of `IntervalSubdivision.cellIdx`. -/
theorem cellIdx_def (P : IntervalSubdivision a b) (t : ℝ) :
    P.cellIdx t =
      let S := Finset.univ.filter fun i : Fin P.n ↦ P.pts i.castSucc ≤ t ∧ t ≤ P.pts i.succ
      if h : S.Nonempty then S.min' h else ⟨0, P.hn⟩ := by rfl

/-- When `t ∈ Set.Icc a b`, `t` lies in the cell indexed by `P.cellIdx t`. -/
theorem mem_Icc_cellIdx (P : IntervalSubdivision a b) {t : ℝ} (ht : t ∈ Icc a b) :
    t ∈ Icc (P.pts (P.cellIdx t).castSucc) (P.pts (P.cellIdx t).succ) := by
  obtain ⟨i, hi⟩ := P.exists_mem_Icc ht
  let S := Finset.univ.filter fun j : Fin P.n ↦ P.pts j.castSucc ≤ t ∧ t ≤ P.pts j.succ
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hmem := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have heq : P.cellIdx t = S.min' hS := by simp only [cellIdx_def, S, hS, ↓reduceDIte]
  rwa [heq]

/-- Normalized cell parameter `(t - t_i) / (t_{i+1} - t_i)` lies in `[0, 1]` on cell `i`. -/
theorem subintervalRatio_mem_Icc (P : IntervalSubdivision a b) (i : Fin P.n) {t : ℝ}
    (ht : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) :
    (t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc) ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
  · simp [heq]
  · exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt).le,
      (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ht.2 _)⟩

end Structure

section Algebraic
variable {a b : ℝ} {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The piecewise linear interpolant `γ^P : ℝ → E` of `γ : ℝ → E` over a finite subdivision `P` of
`[a, b]`, equal to `γ a` for `t ≤ a`, `γ b` for `b ≤ t`, and affine interpolation along `P.pts` on
each cell `[P.pts i.castSucc, P.pts i.succ]`. -/
noncomputable def piecewiseLinear (P : IntervalSubdivision a b) (γ : ℝ → E) (t : ℝ) : E :=
  if t ≤ a then γ a
  else if b ≤ t then γ b
  else
    let i := P.cellIdx t
    AffineMap.lineMap (γ (P.pts i.castSucc)) (γ (P.pts i.succ))
      ((t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc))

/-- Explicit unfolding of `IntervalSubdivision.piecewiseLinear`. -/
theorem piecewiseLinear_def (P : IntervalSubdivision a b) (γ : ℝ → E) (t : ℝ) :
    P.piecewiseLinear γ t =
      if t ≤ a then γ a
      else if b ≤ t then γ b
      else
        let i := P.cellIdx t
        AffineMap.lineMap (γ (P.pts i.castSucc)) (γ (P.pts i.succ))
          ((t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) := by rfl

/-- On `(-∞, a]`, `P.piecewiseLinear γ` is constantly equal to `γ a`. -/
theorem piecewiseLinear_of_le_left (P : IntervalSubdivision a b) (γ : ℝ → E) {t : ℝ}
    (ht : t ≤ a) : P.piecewiseLinear γ t = γ a := by simp [piecewiseLinear_def, ht]

/-- For `t < a`, `P.piecewiseLinear γ t` equals `γ a`. -/
@[simp, grind =] theorem piecewiseLinear_of_lt_left (P : IntervalSubdivision a b) (γ : ℝ → E)
    {t : ℝ} (ht : t < a) : P.piecewiseLinear γ t = γ a := P.piecewiseLinear_of_le_left γ ht.le

/-- On `[b, ∞)`, `P.piecewiseLinear γ` is constantly equal to `γ b`. -/
theorem piecewiseLinear_of_right_le (P : IntervalSubdivision a b) (γ : ℝ → E) {t : ℝ}
    (ht : b ≤ t) : P.piecewiseLinear γ t = γ b := by
  rw [piecewiseLinear_def]
  split_ifs with hta
  · exact congrArg γ (le_antisymm P.hab (ht.trans hta))
  · rfl

/-- For `b < t`, `P.piecewiseLinear γ t` equals `γ b`. -/
@[simp, grind =] theorem piecewiseLinear_of_lt_right (P : IntervalSubdivision a b) (γ : ℝ → E)
    {t : ℝ} (ht : b < t) : P.piecewiseLinear γ t = γ b := P.piecewiseLinear_of_right_le γ ht.le

/-- At the left endpoint `a`, `P.piecewiseLinear γ a` equals `γ a`. -/
@[simp, grind =] theorem piecewiseLinear_left (P : IntervalSubdivision a b) (γ : ℝ → E) :
    P.piecewiseLinear γ a = γ a := P.piecewiseLinear_of_le_left γ le_rfl

/-- At the right endpoint `b`, `P.piecewiseLinear γ b` equals `γ b`. -/
@[simp, grind =] theorem piecewiseLinear_right (P : IntervalSubdivision a b) (γ : ℝ → E) :
    P.piecewiseLinear γ b = γ b := P.piecewiseLinear_of_right_le γ le_rfl

private lemma lineMap_pts_succ (P : IntervalSubdivision a b) (γ : ℝ → E) (i : Fin P.n) :
    AffineMap.lineMap (γ (P.pts i.castSucc)) (γ (P.pts i.succ))
        ((P.pts i.succ - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) =
      γ (P.pts i.succ) := by
  rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
  · rw [heq, AffineMap.lineMap_same, AffineMap.const_apply]
  · rw [div_self (sub_pos.mpr hlt).ne', AffineMap.lineMap_apply_one]

private lemma lineMap_subinterval_eq_of_mem_Icc (P : IntervalSubdivision a b) (γ : ℝ → E)
    {i j : Fin P.n} {t : ℝ} (hi : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ))
    (hj : t ∈ Icc (P.pts j.castSucc) (P.pts j.succ)) :
    AffineMap.lineMap (γ (P.pts i.castSucc)) (γ (P.pts i.succ))
        ((t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) =
      AffineMap.lineMap (γ (P.pts j.castSucc)) (γ (P.pts j.succ))
        ((t - P.pts j.castSucc) / (P.pts j.succ - P.pts j.castSucc)) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hpts : P.pts i.succ ≤ P.pts j.castSucc := P.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    have hti : t = P.pts i.succ := le_antisymm hi.2 (hpts.trans hj.1)
    have htj : t = P.pts j.castSucc := le_antisymm (hi.2.trans hpts) hj.1
    rw [hti, P.lineMap_pts_succ γ i, hti.symm.trans htj, sub_self, zero_div,
      AffineMap.lineMap_apply_zero]
  · rfl
  · have hpts : P.pts j.succ ≤ P.pts i.castSucc := P.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    have htj : t = P.pts j.succ := le_antisymm hj.2 (hpts.trans hi.1)
    have hti : t = P.pts i.castSucc := le_antisymm (hj.2.trans hpts) hi.1
    rw [hti, sub_self, zero_div, AffineMap.lineMap_apply_zero, hti.symm.trans htj,
      P.lineMap_pts_succ γ j]

/-- On every closed cell `[P.pts i.castSucc, P.pts i.succ]` (degenerate or nondegenerate),
`P.piecewiseLinear γ t` agrees with `AffineMap.lineMap` between `γ (P.pts i.castSucc)` and
`γ (P.pts i.succ)`. -/
theorem piecewiseLinear_eq_lineMap (P : IntervalSubdivision a b) (γ : ℝ → E) (i : Fin P.n) {t : ℝ}
    (ht : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) :
    P.piecewiseLinear γ t =
      AffineMap.lineMap (γ (P.pts i.castSucc)) (γ (P.pts i.succ))
        ((t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) := by
  rw [piecewiseLinear_def]
  split_ifs with hta hbt
  · have hti : t = P.pts i.castSucc := le_antisymm (hta.trans (P.pts_mem_Icc i.castSucc).1) ht.1
    have ha_eq : a = P.pts i.castSucc := le_antisymm (P.pts_mem_Icc i.castSucc).1 (hti ▸ hta)
    rw [congrArg γ ha_eq, hti, sub_self, zero_div, AffineMap.lineMap_apply_zero]
  · have hti : t = P.pts i.succ := le_antisymm ht.2 ((P.pts_mem_Icc i.succ).2.trans hbt)
    have hb_eq : b = P.pts i.succ := le_antisymm (hbt.trans hti.le) (P.pts_mem_Icc i.succ).2
    rw [congrArg γ hb_eq, hti, P.lineMap_pts_succ γ i]
  · exact P.lineMap_subinterval_eq_of_mem_Icc γ
      (P.mem_Icc_cellIdx ⟨(not_le.mp hta).le, (not_le.mp hbt).le⟩) ht

/-- At every node `P.pts j` of `P`, `P.piecewiseLinear γ` agrees with `γ`. -/
@[simp, grind =]
theorem piecewiseLinear_pts (P : IntervalSubdivision a b) (γ : ℝ → E) (j : Fin (P.n + 1)) :
    P.piecewiseLinear γ (P.pts j) = γ (P.pts j) := by
  induction j using Fin.cases with
  | zero => simp
  | succ i =>
    rw [P.piecewiseLinear_eq_lineMap γ i ⟨P.pts_castSucc_le_succ i, le_rfl⟩,
      P.lineMap_pts_succ γ i]

/-- Clamping `t` onto `[a, b]` via `Set.projIcc a b P.hab` leaves `P.piecewiseLinear γ`
invariant. -/
@[simp]
theorem piecewiseLinear_projIcc (P : IntervalSubdivision a b) (γ : ℝ → E) (t : ℝ) :
    P.piecewiseLinear γ (projIcc a b P.hab t) = P.piecewiseLinear γ t := by
  rcases le_or_gt t a with hta | hat
  · rw [projIcc_of_le_left P.hab hta, P.piecewiseLinear_left, P.piecewiseLinear_of_le_left γ hta]
  · rcases le_or_gt b t with hbt | htb
    · rw [projIcc_of_right_le P.hab hbt, P.piecewiseLinear_right,
        P.piecewiseLinear_of_right_le γ hbt]
    · rw [projIcc_of_mem P.hab ⟨hat.le, htb.le⟩]

/-- `P.piecewiseLinear` preserves constant curves. -/
@[simp]
theorem piecewiseLinear_const (P : IntervalSubdivision a b) (v : E) :
    P.piecewiseLinear (fun _ ↦ v) = fun _ ↦ v := by
  funext t; rw [piecewiseLinear_def]; split_ifs <;> simp

/-- `P.piecewiseLinear` commutes with every `ℝ`-linear map `L : E →ₗ[ℝ] F` on all of `ℝ`. -/
theorem piecewiseLinear_comp_linearMap (P : IntervalSubdivision a b) (L : E →ₗ[ℝ] F) (γ : ℝ → E) :
    P.piecewiseLinear (L ∘ γ) = L ∘ P.piecewiseLinear γ := by
  funext t; simp only [Function.comp_apply, piecewiseLinear_def]
  split_ifs <;> [rfl; rfl; simp [AffineMap.lineMap_apply_module]]

/-- `P.piecewiseLinear` is additive in `γ`. -/
theorem piecewiseLinear_add (P : IntervalSubdivision a b) (γ₁ γ₂ : ℝ → E) :
    P.piecewiseLinear (γ₁ + γ₂) = P.piecewiseLinear γ₁ + P.piecewiseLinear γ₂ := by
  funext t; simp only [Pi.add_apply, piecewiseLinear_def]
  split_ifs
  · rfl
  · rfl
  · simp only [AffineMap.lineMap_apply_module, smul_add]; abel

/-- `P.piecewiseLinear` is `ℝ`-homogeneous in `γ`. -/
theorem piecewiseLinear_smul (P : IntervalSubdivision a b) (c : ℝ) (γ : ℝ → E) :
    P.piecewiseLinear (c • γ) = c • P.piecewiseLinear γ := by
  funext t; simp only [Pi.smul_apply, piecewiseLinear_def]
  split_ifs <;> [rfl; rfl; simp only [AffineMap.lineMap_apply_module, smul_add, smul_comm c]]

/-- `P.piecewiseLinear` commutes with negation. -/
theorem piecewiseLinear_neg (P : IntervalSubdivision a b) (γ : ℝ → E) :
    P.piecewiseLinear (-γ) = -P.piecewiseLinear γ := by
  simpa only [neg_one_smul] using P.piecewiseLinear_smul (-1 : ℝ) γ

/-- `P.piecewiseLinear` is compatible with subtraction. -/
theorem piecewiseLinear_sub (P : IntervalSubdivision a b) (γ₁ γ₂ : ℝ → E) :
    P.piecewiseLinear (γ₁ - γ₂) = P.piecewiseLinear γ₁ - P.piecewiseLinear γ₂ := by
  rw [sub_eq_add_neg, P.piecewiseLinear_add, P.piecewiseLinear_neg, ← sub_eq_add_neg]

/-- If `U ⊆ E` is convex and `MapsTo γ (Set.Icc a b) U`, then `P.piecewiseLinear γ` maps all of `ℝ`
(and in particular `Set.Icc a b`) into `U`. -/
theorem range_piecewiseLinear_subset_of_convex (P : IntervalSubdivision a b) {γ : ℝ → E} {U : Set E}
    (hU : Convex ℝ U) (hγ : MapsTo γ (Icc a b) U) : range (P.piecewiseLinear γ) ⊆ U := by
  rintro _ ⟨t, rfl⟩
  rw [← P.piecewiseLinear_projIcc]
  obtain ⟨i, hi⟩ := P.exists_mem_Icc (projIcc a b P.hab t).property
  rw [P.piecewiseLinear_eq_lineMap γ i hi]
  exact hU.lineMap_mem (hγ (P.pts_mem_Icc i.castSucc)) (hγ (P.pts_mem_Icc i.succ))
    (P.subintervalRatio_mem_Icc i hi)

/-- Convex subsets containing `γ(Set.Icc a b)` are preserved on `Set.Icc a b` by
`P.piecewiseLinear γ`. -/
theorem mapsTo_piecewiseLinear_of_convex (P : IntervalSubdivision a b) {γ : ℝ → E} {U : Set E}
    (hU : Convex ℝ U) (hγ : MapsTo γ (Icc a b) U) : MapsTo (P.piecewiseLinear γ) (Icc a b) U :=
  fun t _ ↦ P.range_piecewiseLinear_subset_of_convex hU hγ ⟨t, rfl⟩

/-- The global range of `P.piecewiseLinear γ` lies in the convex hull of `γ '' Set.Icc a b`. -/
theorem range_piecewiseLinear_subset_convexHull (P : IntervalSubdivision a b) (γ : ℝ → E) :
    range (P.piecewiseLinear γ) ⊆ convexHull ℝ (γ '' Icc a b) :=
  P.range_piecewiseLinear_subset_of_convex (convex_convexHull ℝ _)
    ((mapsTo_image γ (Icc a b)).mono_right (subset_convexHull ℝ _))

/-- When `StrictMono P.pts`, `P.piecewiseLinear γ` satisfies `TauCeti.IsPolygonalOnInterval` on
`[a, b]`. -/
theorem isPolygonalOnInterval_piecewiseLinear (P : IntervalSubdivision a b)
    (hstrict : StrictMono P.pts) (γ : ℝ → E) :
    TauCeti.IsPolygonalOnInterval (P.piecewiseLinear γ) a b :=
  ⟨P.n, P.hn, P.pts, hstrict, P.pts_zero, P.pts_last, fun i t ht ↦ by
    rw [P.piecewiseLinear_eq_lineMap γ i ht, P.piecewiseLinear_pts, P.piecewiseLinear_pts,
      AffineMap.lineMap_apply_module', add_comm]⟩

/-- For `a < b` and `0 < n`, the piecewise linear interpolant over `IntervalSubdivision.uniform`
satisfies `TauCeti.IsPolygonalOnInterval` on `[a, b]`. -/
theorem isPolygonalOnInterval_uniform_piecewiseLinear (hab : a < b) (n : ℕ) (hn : 0 < n)
    (γ : ℝ → E) : TauCeti.IsPolygonalOnInterval ((uniform hab.le n hn).piecewiseLinear γ) a b :=
  (uniform hab.le n hn).isPolygonalOnInterval_piecewiseLinear (strictMono_uniform hab n hn) γ

end Algebraic

section ContinuousLinear
variable {a b : ℝ} {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- `P.piecewiseLinear` commutes with every continuous `ℝ`-linear map `L : E →L[ℝ] F`. -/
theorem piecewiseLinear_comp_continuousLinearMap (P : IntervalSubdivision a b) (L : E →L[ℝ] F)
    (γ : ℝ → E) : P.piecewiseLinear (L ∘ γ) = L ∘ P.piecewiseLinear γ :=
  P.piecewiseLinear_comp_linearMap L.toLinearMap γ

end ContinuousLinear

section PiecewiseAffine
variable {a b : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- For any strict interval subdivision `pts : Fin (m + 2) → ℝ` of `[a, b]`, the piecewise linear
interpolant over `ofIsIntervalSubdivision (Nat.succ_pos m) h.isIntervalSubdivision` coincides on
all of `ℝ` with `TauCeti.polygonalInterp pts (fun j ↦ γ (pts j))`. -/
theorem piecewiseLinear_eq_polygonalInterp [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {m : ℕ} {pts : Fin (m + 2) → ℝ} (h : Order.IsStrictIntervalSubdivision pts a b)
    (γ : ℝ → E) :
    (ofIsIntervalSubdivision (Nat.succ_pos m) h.isIntervalSubdivision).piecewiseLinear γ =
      TauCeti.polygonalInterp pts (fun j ↦ γ (pts j)) := by
  funext t
  rcases le_or_gt t a with hta | hat
  · have ht0 : t ≤ pts 0 := h.isIntervalSubdivision.apply_zero.symm ▸ hta
    rw [piecewiseLinear_of_le_left _ γ hta, TauCeti.polygonalInterp_of_le_first _ ht0,
      h.isIntervalSubdivision.apply_zero]
  · rcases le_or_gt b t with hbt | htb
    · have htl : pts (Fin.last (m + 1)) ≤ t := h.isIntervalSubdivision.apply_last.symm ▸ hbt
      rw [piecewiseLinear_of_right_le _ γ hbt,
        TauCeti.polygonalInterp_of_last_le h.strictMono _ htl, h.isIntervalSubdivision.apply_last]
    · have htIcc : t ∈ Icc a b := ⟨hat.le, htb.le⟩
      rw [← h.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos m)] at htIcc
      obtain ⟨k, hk⟩ := mem_iUnion.mp htIcc
      have h1 : (ofIsIntervalSubdivision (Nat.succ_pos m) h.isIntervalSubdivision).piecewiseLinear
          γ t = AffineMap.lineMap (γ (pts k.castSucc)) (γ (pts k.succ))
          ((t - pts k.castSucc) / (pts k.succ - pts k.castSucc)) :=
        piecewiseLinear_eq_lineMap
          (ofIsIntervalSubdivision (Nat.succ_pos m) h.isIntervalSubdivision) γ k hk
      rw [h1, TauCeti.polygonalInterp_eq_secantAffineMap h.strictMono _ k hk,
        TauCeti.secantAffineMap_apply, AffineMap.lineMap_apply_module', div_eq_inv_mul, add_comm]

/-- When `StrictMono P.pts`, `P.piecewiseLinear γ` coincides on all of `ℝ` with
`TauCeti.polygonalInterp` along a strict interval subdivision of `[a, b]`. -/
theorem exists_eq_polygonalInterp [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts) (γ : ℝ → E) :
    ∃ (m : ℕ) (pts : Fin (m + 2) → ℝ), Order.IsStrictIntervalSubdivision pts a b ∧
      P.piecewiseLinear γ = TauCeti.polygonalInterp pts (fun j ↦ γ (pts j)) := by
  cases P with | mk n hn pts mono z l =>
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hs : Order.IsStrictIntervalSubdivision pts a b :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hstrict, z, l⟩
  exact ⟨m, pts, hs, piecewiseLinear_eq_polygonalInterp hs γ⟩

/-- For every finite subdivision `P` of `[a, b]` and map `γ : ℝ → E` into a topological `ℝ`-vector
space, `P.piecewiseLinear γ` is globally piecewise affine on `ℝ`. -/
theorem isPiecewiseAffineOn_piecewiseLinear [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (P : IntervalSubdivision a b) (γ : ℝ → E) :
    TauCeti.IsPiecewiseAffineOn (P.piecewiseLinear γ) univ := by
  cases P with | mk n hn pts mono z l =>
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let P₀ : IntervalSubdivision a b := ⟨m + 1, hn, pts, mono, z, l⟩
  let ι := Bool ⊕ Fin (m + 1)
  let C : ι → Set ℝ := Sum.elim (fun c ↦ cond c (Iic a) (Ici b))
    (fun k ↦ Icc (pts k.castSucc) (pts k.succ))
  let A : ι → (ℝ →ᴬ[ℝ] E) := Sum.elim
    (fun c ↦ cond c (ContinuousAffineMap.const ℝ ℝ (γ a)) (ContinuousAffineMap.const ℝ ℝ (γ b)))
    (fun k ↦ TauCeti.secantAffineMap pts (fun j ↦ γ (pts j)) k)
  refine TauCeti.isPiecewiseAffineOn_of_finite (C := C) (A := A) ?_ ?_ ?_
  · rintro ((_ | _) | k)
    · exact TauCeti.isConvexPolyhedron_Ici b
    · exact TauCeti.isConvexPolyhedron_Iic a
    · exact TauCeti.isConvexPolyhedron_Icc _ _
  · intro t _
    rcases le_or_gt t a with hta | hat
    · exact mem_iUnion.mpr ⟨Sum.inl true, hta⟩
    · rcases le_or_gt t b with htb | hbt
      · obtain ⟨k, hk⟩ := P₀.exists_mem_Icc ⟨hat.le, htb⟩
        exact mem_iUnion.mpr ⟨Sum.inr k, hk⟩
      · exact mem_iUnion.mpr ⟨Sum.inl false, hbt.le⟩
  · rintro ((_ | _) | k) t ⟨-, ht⟩
    · exact P₀.piecewiseLinear_of_right_le γ ht
    · exact P₀.piecewiseLinear_of_le_left γ ht
    · dsimp only [A, Sum.elim_inr]
      rw [P₀.piecewiseLinear_eq_lineMap γ k ht, TauCeti.secantAffineMap_apply,
        AffineMap.lineMap_apply_module', div_eq_inv_mul, add_comm]

/-- For every finite subdivision `P` of `[a, b]` and map `γ : ℝ → E` into a topological `ℝ`-vector
space, `P.piecewiseLinear γ` is piecewise affine on `Set.Icc a b`. -/
theorem isPiecewiseAffineOn_piecewiseLinear_Icc [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (P : IntervalSubdivision a b) (γ : ℝ → E) :
    TauCeti.IsPiecewiseAffineOn (P.piecewiseLinear γ) (Icc a b) :=
  (P.isPiecewiseAffineOn_piecewiseLinear γ).mono (subset_univ _)

/-- For every finite subdivision `P` of `[a, b]`, map `γ : ℝ → E` into a topological `ℝ`-vector
space, and subset `s ⊆ ℝ`, `P.piecewiseLinear γ` is piecewise linear on `s`. -/
theorem isPLOn_piecewiseLinear [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (P : IntervalSubdivision a b) (γ : ℝ → E) (s : Set ℝ) :
    TauCeti.IsPLOn (P.piecewiseLinear γ) s :=
  (P.isPiecewiseAffineOn_piecewiseLinear γ).isPLOn.mono (subset_univ s)

/-- For every finite subdivision `P` of `[a, b]` and map `γ : ℝ → E` into a topological `ℝ`-vector
space, `P.piecewiseLinear γ` is piecewise linear on `Set.Icc a b`. -/
theorem isPLOn_piecewiseLinear_Icc [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (P : IntervalSubdivision a b) (γ : ℝ → E) :
    TauCeti.IsPLOn (P.piecewiseLinear γ) (Icc a b) :=
  P.isPLOn_piecewiseLinear γ (Icc a b)

/-- For every finite subdivision `P` of `[a, b]` and map `γ : ℝ → E` into a topological `ℝ`-vector
space, `P.piecewiseLinear γ` is globally continuous on `ℝ`. -/
theorem continuous_piecewiseLinear [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (P : IntervalSubdivision a b) (γ : ℝ → E) : Continuous (P.piecewiseLinear γ) :=
  continuousOn_univ.mp (P.isPiecewiseAffineOn_piecewiseLinear γ).continuousOn

/-- For every finite subdivision `P` of `[a, b]` and map `γ : ℝ → E` into a topological `ℝ`-vector
space, `P.piecewiseLinear γ` is continuous on `Set.Icc a b`. -/
theorem continuousOn_piecewiseLinear [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (P : IntervalSubdivision a b) (γ : ℝ → E) : ContinuousOn (P.piecewiseLinear γ) (Icc a b) :=
  (P.continuous_piecewiseLinear γ).continuousOn

end PiecewiseAffine

section Analytic
variable {a b : ℝ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every piecewise linear interpolant `P.piecewiseLinear γ` (even with repeated nodes in `P`) is
absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_piecewiseLinear (P : IntervalSubdivision a b) (γ : ℝ → E) :
    AbsolutelyContinuousOnInterval (P.piecewiseLinear γ) a b := by
  have hcell : ∀ i : Fin P.n,
      AbsolutelyContinuousOnInterval (P.piecewiseLinear γ) (P.pts i.castSucc) (P.pts i.succ) := by
    intro i
    rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
    · rw [heq]
    · let Δ := P.pts i.succ - P.pts i.castSucc
      let d := γ (P.pts i.succ) - γ (P.pts i.castSucc)
      refine (TauCeti.absolutelyContinuousOnInterval_add_smul
        (γ (P.pts i.castSucc) - (P.pts i.castSucc / Δ) • d) (Δ⁻¹ • d) _ _).congr fun t ht ↦ ?_
      rw [uIcc_of_le hlt.le] at ht
      rw [P.piecewiseLinear_eq_lineMap γ i ht, AffineMap.lineMap_apply_module']
      dsimp only [Δ, d]; rw [← mul_smul, ← div_eq_mul_inv, sub_div, sub_smul]; abel
  simpa only [P.pts_zero, P.pts_last] using AbsolutelyContinuousOnInterval.of_subdivision hcell

end Analytic

end IntervalSubdivision

end
