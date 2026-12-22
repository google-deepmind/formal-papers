module

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# One-Dimensional Broken Polynomial Spaces and Weighted Polynomial Gram Positivity

Reusable mathematical infrastructure for one-dimensional discontinuous Galerkin (DG)
discretizations: strictly monotone interval meshes, geometrically graded meshes, broken polynomial
spaces with left/right cell traces and piecewise evaluation, weighted polynomial Gram positivity
and finite-dimensional Riesz representation (including uniform and spherical `r^2` weights), and
endpoint/orthogonality normalization of shifted Legendre polynomials.

## Main declarations

* **Interval meshes, geometric grading, and broken polynomial spaces**:
  `IsIntervalMesh`, `meshCell`, `meshOpenCell`, `meshHalfOpenCell`, `meshStep`, `geomMesh`,
  `IsBrokenPoly`, `cellLeftTrace`, `cellRightTrace`, `evalBrokenPoly`, with telescoping cell
  lengths (`sum_meshStep`), interval integral splitting (`integral_eq_sum_meshCell`), geometric
  mesh steps (`geomMesh_zero`, `meshStep_geomMesh`, `isIntervalMesh_geomMesh`), broken-space
  algebraic closure, open-cell and endpoint evaluation (`evalBrokenPoly_eq_eval_of_mem_Ioo`,
  `evalBrokenPoly_left_trace`, `evalBrokenPoly_left_zero`, `evalBrokenPoly_right_last`), and
  cell quadrature identities (`integral_evalBrokenPoly_mul_eq`,
  `integral_evalBrokenPoly_mul_eq_of_mem_meshCell`, `intervalIntegrable_evalBrokenPoly_mul`,
  `integral_evalBrokenPoly_mul_eq_sum`).
* **Weighted polynomial Gram positivity and Riesz solvability**:
  `eq_zero_of_integral_sq_mul_weight_eq_zero`, `existsUnique_degreeLE_integral_mul_weight_eq`,
  with specializations to unit weight `w(r) = 1` (`eq_zero_of_integral_sq_eq_zero`,
  `existsUnique_degreeLE_integral_mul_eq`) and spherical radial weight `w(r) = r^2` on
  `0 ≤ a < b` (`eq_zero_of_integral_sq_mul_r_sq_eq_zero`,
  `existsUnique_degreeLE_integral_mul_r_sq_eq`).
* **Shifted Legendre normalization and affine scaling**:
  `eval_zero_shiftedLegendreReal`, `eval_one_shiftedLegendreReal`,
  `integral_shiftedLegendreReal_sq`, `scaledShiftedLegendre`, `eval_scaledShiftedLegendre`,
  `eval_left_scaledShiftedLegendre`, `eval_right_scaledShiftedLegendre`,
  `natDegree_scaledShiftedLegendre_le`, `scaledShiftedLegendre_mem_degreeLE`,
  `integral_scaledShiftedLegendre_sq`, `integral_scaledShiftedLegendre_mul_eq_zero_of_ne`,
  `integral_scaledShiftedLegendre_mul_eq_zero_of_mem_degreeLE`.

## References

* Weijie Zhang, Yulong Xing, Eirik Endeve, *Energy conserving and well-balanced discontinuous
  Galerkin methods for the Euler-Poisson equations in spherical symmetry*, arXiv:2205.04448
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace NumericalAnalysis.DiscontinuousGalerkin

/-! ### Polynomial calculus helpers -/

private theorem poly_eval_continuous (p : ℝ[X]) : Continuous fun r : ℝ ↦ p.eval r :=
  continuous_iff_continuousAt.mpr fun r ↦ (p.hasDerivAt r).continuousAt

/-! ### 1D interval meshes, geometric grading, and broken polynomial spaces -/

section IntervalMesh

/-- Predicate stating that `x : Fin (N + 1) → ℝ` is a strictly increasing 1D interval mesh
`x_0 < x_1 < ⋯ < x_N`. -/
def IsIntervalMesh {N : ℕ} (x : Fin (N + 1) → ℝ) : Prop :=
  StrictMono x

theorem isIntervalMesh_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    IsIntervalMesh x = StrictMono x := rfl

@[simp, grind =]
theorem isIntervalMesh_iff {N : ℕ} (x : Fin (N + 1) → ℝ) :
    IsIntervalMesh x ↔ StrictMono x := Iff.rfl

/-- Every cell of an interval mesh satisfies `x_j < x_{j+1}`. -/
theorem IsIntervalMesh.lt_succ {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (j : Fin N) : x j.castSucc < x j.succ :=
  hx Fin.castSucc_lt_succ

/-- Every cell of an interval mesh satisfies `x_j ≤ x_{j+1}`. -/
theorem IsIntervalMesh.le_succ {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (j : Fin N) : x j.castSucc ≤ x j.succ :=
  (hx.lt_succ j).le

/-- Every interval mesh is monotone. -/
theorem IsIntervalMesh.monotone {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) :
    Monotone x :=
  StrictMono.monotone hx

/-- Every interval mesh has pairwise distinct vertices. -/
theorem IsIntervalMesh.injective {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) :
    Function.Injective x :=
  StrictMono.injective hx

/-- If an interval mesh starts at `x 0 = 0`, then every mesh vertex is nonnegative. -/
theorem IsIntervalMesh.zero_le_of_zero_eq_zero {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (h0 : x 0 = 0) (k : Fin (N + 1)) : 0 ≤ x k := by
  rw [← h0]
  exact hx.monotone (Fin.zero_le k)

/-- The `j`-th closed mesh cell `[x_j, x_{j+1}]`. -/
def meshCell {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin N) : Set ℝ :=
  Set.Icc (x j.castSucc) (x j.succ)

theorem meshCell_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    meshCell x = fun j ↦ Set.Icc (x j.castSucc) (x j.succ) := rfl

@[simp, grind =]
theorem meshCell_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin N) :
    meshCell x j = Set.Icc (x j.castSucc) (x j.succ) := rfl

/-- The `j`-th open mesh cell `(x_j, x_{j+1})`. -/
def meshOpenCell {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin N) : Set ℝ :=
  Set.Ioo (x j.castSucc) (x j.succ)

theorem meshOpenCell_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    meshOpenCell x = fun j ↦ Set.Ioo (x j.castSucc) (x j.succ) := rfl

@[simp, grind =]
theorem meshOpenCell_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin N) :
    meshOpenCell x j = Set.Ioo (x j.castSucc) (x j.succ) := rfl

/-- The half-open cell partition element associated with cell `j`: `[x_j, x_{j+1})` for non-final
cells `j + 1 < N` and `[x_{N-1}, x_N]` on the final cell `j + 1 = N`. -/
def meshHalfOpenCell {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin N) : Set ℝ :=
  if (j : ℕ) + 1 = N then Set.Icc (x j.castSucc) (x j.succ)
  else Set.Ico (x j.castSucc) (x j.succ)

theorem meshHalfOpenCell_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    meshHalfOpenCell x = fun j : Fin N ↦
      if (j : ℕ) + 1 = N then Set.Icc (x j.castSucc) (x j.succ)
      else Set.Ico (x j.castSucc) (x j.succ) := rfl

@[grind =]
theorem meshHalfOpenCell_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin N) :
    meshHalfOpenCell x j =
      if (j : ℕ) + 1 = N then Set.Icc (x j.castSucc) (x j.succ)
      else Set.Ico (x j.castSucc) (x j.succ) := rfl

/-- Every open cell is contained in its corresponding partition cell `meshHalfOpenCell`. -/
theorem meshOpenCell_subset_meshHalfOpenCell {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin N) :
    meshOpenCell x j ⊆ meshHalfOpenCell x j := by
  rw [meshOpenCell_apply, meshHalfOpenCell_apply]
  split_ifs
  · exact Set.Ioo_subset_Icc_self
  · exact Set.Ioo_subset_Ico_self

/-- Every partition cell `meshHalfOpenCell` is contained in its closed cell `meshCell`. -/
theorem meshHalfOpenCell_subset_meshCell {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin N) :
    meshHalfOpenCell x j ⊆ meshCell x j := by
  rw [meshHalfOpenCell_apply, meshCell_apply]
  split_ifs
  · exact le_rfl
  · exact Set.Ico_subset_Icc_self

/-- The length `Δx_j = x_{j+1} - x_j` of the `j`-th mesh cell. -/
def meshStep {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin N) : ℝ :=
  x j.succ - x j.castSucc

theorem meshStep_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    meshStep x = fun j ↦ x j.succ - x j.castSucc := rfl

@[simp, grind =]
theorem meshStep_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin N) :
    meshStep x j = x j.succ - x j.castSucc := rfl

/-- On an interval mesh, every cell length `meshStep x j` is strictly positive. -/
theorem IsIntervalMesh.meshStep_pos {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (j : Fin N) : 0 < meshStep x j :=
  sub_pos.mpr (hx.lt_succ j)

/-- Telescoping sum of 1D mesh cell lengths: `∑ j, (x_{j+1} - x_j) = x_N - x_0`. -/
theorem sum_meshStep {N : ℕ} (x : Fin (N + 1) → ℝ) :
    (∑ j : Fin N, meshStep x j) = x (Fin.last N) - x 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (x ∘ Fin.castSucc)
    simp only [meshStep_apply, Function.comp_apply, Fin.castSucc_zero] at hprev ⊢
    have hcast : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hcast]
    rw [hprev]
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hlast]
    ring

/-- Interval integral additivity across the cells of a 1D interval mesh: for every interval
integrable function `f` on `[x_0, x_N]`,
`∫ r in x 0..x (Fin.last N), f r = ∑ j : Fin N, ∫ r in x j.castSucc..x j.succ, f r`. -/
theorem integral_eq_sum_meshCell {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f MeasureTheory.volume (x 0) (x (Fin.last N))) :
    (∫ r in x 0..x (Fin.last N), f r) = ∑ j : Fin N, ∫ r in x j.castSucc..x j.succ, f r := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hx0_le : x 0 ≤ x (Fin.last n).castSucc := hx.monotone (Fin.zero_le _)
    have hlast_le : x (Fin.last n).castSucc ≤ x (Fin.last (n + 1)) :=
      hx.monotone (Fin.le_last _)
    have hf1 : IntervalIntegrable f MeasureTheory.volume (x 0) (x (Fin.last n).castSucc) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le hx0_le, Set.uIcc_of_le (hx0_le.trans hlast_le)]
        exact Set.Icc_subset_Icc_right hlast_le)
    have hf2 : IntervalIntegrable f MeasureTheory.volume
        (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le hlast_le, Set.uIcc_of_le (hx0_le.trans hlast_le)]
        exact Set.Icc_subset_Icc_left hx0_le)
    rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2, Fin.sum_univ_castSucc]
    have hx' : IsIntervalMesh (x ∘ Fin.castSucc) := hx.comp Fin.strictMono_castSucc
    have hih := ih hx' (by simpa using hf1)
    simp only [Function.comp_apply, Fin.castSucc_zero] at hih
    have hcast : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hcast]
    rw [hih]
    rfl

/-- Geometrically graded 1D mesh with initial coordinate `x₀`, initial step `Δr₁`, and grading
ratio `a`: `x_k = x₀ + ∑_{j < k} a^j Δr₁`. -/
def geomMesh (x₀ Δr₁ a : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  x₀ + ∑ j : Fin N, if (j : ℕ) < (k : ℕ) then a ^ (j : ℕ) * Δr₁ else 0

theorem geomMesh_def (x₀ Δr₁ a : ℝ) (N : ℕ) :
    geomMesh x₀ Δr₁ a N =
      fun k : Fin (N + 1) ↦
        x₀ + ∑ j : Fin N, if (j : ℕ) < (k : ℕ) then a ^ (j : ℕ) * Δr₁ else 0 := rfl

@[grind =]
theorem geomMesh_apply (x₀ Δr₁ a : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    geomMesh x₀ Δr₁ a N k =
      x₀ + ∑ j : Fin N, if (j : ℕ) < (k : ℕ) then a ^ (j : ℕ) * Δr₁ else 0 := rfl

/-- The initial vertex of `geomMesh` is `x₀`. -/
@[simp, grind =]
theorem geomMesh_zero (x₀ Δr₁ a : ℝ) (N : ℕ) : geomMesh x₀ Δr₁ a N 0 = x₀ := by
  simp [geomMesh_apply]

/-- The `j`-th cell length of `geomMesh x₀ Δr₁ a N` equals `a ^ j * Δr₁`. -/
@[grind =]
theorem meshStep_geomMesh (x₀ Δr₁ a : ℝ) (N : ℕ) (j : Fin N) :
    meshStep (geomMesh x₀ Δr₁ a N) j = a ^ (j : ℕ) * Δr₁ := by
  rw [meshStep_apply, geomMesh_apply, geomMesh_apply, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans
    ?_
  · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hi : (i : ℕ) < (j : ℕ)
    · have hi1 : (i : ℕ) < (j : ℕ) + 1 := Nat.lt_succ_of_lt hi
      rw [ite_eq_left_of_eq_true _ _ (eq_true hi1), ite_eq_left_of_eq_true _ _ (eq_true hi),
        sub_self]
    · have hnot : ¬ (i : ℕ) < (j : ℕ) + 1 := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), ite_eq_right_of_eq_false _ _ (eq_false hi),
        sub_self]
  · simp [Fin.val_succ, Fin.val_castSucc]

/-- For `Δr₁ > 0` and `a > 0`, `geomMesh x₀ Δr₁ a N` is a strictly increasing interval mesh. -/
theorem isIntervalMesh_geomMesh (x₀ : ℝ) {Δr₁ a : ℝ} (hΔ : 0 < Δr₁) (ha : 0 < a) (N : ℕ) :
    IsIntervalMesh (geomMesh x₀ Δr₁ a N) := by
  rw [isIntervalMesh_iff]
  intro k₁ k₂ hk
  simp only [geomMesh_apply, add_lt_add_iff_left]
  have hk_val : (k₁ : ℕ) < (k₂ : ℕ) := hk
  let j₀ : Fin N := ⟨k₁.val, by omega⟩
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · split_ifs with h1 h2
    · exact le_rfl
    · omega
    · positivity
    · exact le_rfl
  · have hj1 : ¬ (j₀ : ℕ) < (k₁ : ℕ) := Nat.lt_irrefl _
    have hj2 : (j₀ : ℕ) < (k₂ : ℕ) := hk_val
    simp only [hj1, hj2, ↓reduceIte]
    positivity

/-- Predicate stating that `v : Fin N → ℝ[X]` lies in the scalar broken polynomial space
`V_h^k = ∏_{j=0}^{N-1} ℙ_k` of cellwise degree at most `k`. -/
def IsBrokenPoly {N : ℕ} (k : ℕ) (v : Fin N → ℝ[X]) : Prop :=
  ∀ j : Fin N, v j ∈ Polynomial.degreeLE ℝ k

theorem isBrokenPoly_def {N : ℕ} (k : ℕ) (v : Fin N → ℝ[X]) :
    IsBrokenPoly k v = ∀ j : Fin N, v j ∈ Polynomial.degreeLE ℝ k := rfl

@[simp, grind =]
theorem isBrokenPoly_iff {N : ℕ} (k : ℕ) (v : Fin N → ℝ[X]) :
    IsBrokenPoly k v ↔ ∀ j : Fin N, v j ∈ Polynomial.degreeLE ℝ k := Iff.rfl

/-- Every cell polynomial of a broken polynomial of degree `≤ k` has `natDegree ≤ k`. -/
theorem IsBrokenPoly.natDegree_le {N k : ℕ} {v : Fin N → ℝ[X]} (hv : IsBrokenPoly k v)
    (j : Fin N) : (v j).natDegree ≤ k :=
  Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp (hv j))

/-- Degree monotonicity of broken polynomial spaces. -/
theorem IsBrokenPoly.mono {N k₁ k₂ : ℕ} {v : Fin N → ℝ[X]} (hk : k₁ ≤ k₂)
    (hv : IsBrokenPoly k₁ v) : IsBrokenPoly k₂ v := fun j ↦
  Polynomial.mem_degreeLE.mpr
    ((Polynomial.mem_degreeLE.mp (hv j)).trans (WithBot.coe_le_coe.mpr hk))

/-- The zero tuple belongs to `IsBrokenPoly k`. -/
theorem IsBrokenPoly.zero {N k : ℕ} : IsBrokenPoly (N := N) k 0 := fun _ ↦
  Submodule.zero_mem _

/-- `IsBrokenPoly k` is closed under addition. -/
theorem IsBrokenPoly.add {N k : ℕ} {v w : Fin N → ℝ[X]} (hv : IsBrokenPoly k v)
    (hw : IsBrokenPoly k w) : IsBrokenPoly k (v + w) := fun j ↦
  Submodule.add_mem _ (hv j) (hw j)

/-- `IsBrokenPoly k` is closed under subtraction. -/
theorem IsBrokenPoly.sub {N k : ℕ} {v w : Fin N → ℝ[X]} (hv : IsBrokenPoly k v)
    (hw : IsBrokenPoly k w) : IsBrokenPoly k (v - w) := fun j ↦
  Submodule.sub_mem _ (hv j) (hw j)

/-- `IsBrokenPoly k` is closed under negation. -/
theorem IsBrokenPoly.neg {N k : ℕ} {v : Fin N → ℝ[X]} (hv : IsBrokenPoly k v) :
    IsBrokenPoly k (-v) := fun j ↦
  Submodule.neg_mem _ (hv j)

/-- `IsBrokenPoly k` is closed under real scalar multiplication. -/
theorem IsBrokenPoly.smul {N k : ℕ} (c : ℝ) {v : Fin N → ℝ[X]} (hv : IsBrokenPoly k v) :
    IsBrokenPoly k (c • v) := fun j ↦
  Submodule.smul_mem _ c (hv j)

/-- Every piecewise constant polynomial tuple belongs to `IsBrokenPoly k` for any `k : ℕ`. -/
theorem IsBrokenPoly.const {N : ℕ} (k : ℕ) (c : Fin N → ℝ) :
    IsBrokenPoly k (fun j ↦ Polynomial.C (c j)) := fun _ ↦
  Polynomial.mem_degreeLE.mpr
    (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le k)))

/-- Interior trace `v_j(x_j^+)` at the left endpoint of cell `j`. -/
noncomputable def cellLeftTrace {N : ℕ} (x : Fin (N + 1) → ℝ) (v : Fin N → ℝ[X]) (j : Fin N) :
    ℝ :=
  (v j).eval (x j.castSucc)

theorem cellLeftTrace_def {N : ℕ} (x : Fin (N + 1) → ℝ) (v : Fin N → ℝ[X]) :
    cellLeftTrace x v = fun j ↦ (v j).eval (x j.castSucc) := rfl

@[simp, grind =]
theorem cellLeftTrace_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (v : Fin N → ℝ[X]) (j : Fin N) :
    cellLeftTrace x v j = (v j).eval (x j.castSucc) := rfl

/-- Interior trace `v_j(x_{j+1}^-)` at the right endpoint of cell `j`. -/
noncomputable def cellRightTrace {N : ℕ} (x : Fin (N + 1) → ℝ) (v : Fin N → ℝ[X]) (j : Fin N) :
    ℝ :=
  (v j).eval (x j.succ)

theorem cellRightTrace_def {N : ℕ} (x : Fin (N + 1) → ℝ) (v : Fin N → ℝ[X]) :
    cellRightTrace x v = fun j ↦ (v j).eval (x j.succ) := rfl

@[simp, grind =]
theorem cellRightTrace_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (v : Fin N → ℝ[X]) (j : Fin N) :
    cellRightTrace x v j = (v j).eval (x j.succ) := rfl

/-- Piecewise evaluation of a broken polynomial tuple `v : Fin N → ℝ[X]` on `[x_0, x_N]`, using
half-open cells `[x_j, x_{j+1})` for `j + 1 < N`, the closed final cell `[x_{N-1}, x_N]` for
`j + 1 = N`, and `0` outside `[x_0, x_N]`. -/
noncomputable def evalBrokenPoly {N : ℕ} (x : Fin (N + 1) → ℝ) (v : Fin N → ℝ[X]) (r : ℝ) : ℝ :=
  ∑ j : Fin N, (meshHalfOpenCell x j).indicator (fun τ ↦ (v j).eval τ) r

theorem evalBrokenPoly_def {N : ℕ} (x : Fin (N + 1) → ℝ) (v : Fin N → ℝ[X]) :
    evalBrokenPoly x v =
      fun r ↦ ∑ j : Fin N, (meshHalfOpenCell x j).indicator (fun τ ↦ (v j).eval τ) r := rfl

@[grind =]
theorem evalBrokenPoly_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (v : Fin N → ℝ[X]) (r : ℝ) :
    evalBrokenPoly x v r =
      ∑ j : Fin N, (meshHalfOpenCell x j).indicator (fun τ ↦ (v j).eval τ) r := rfl

private theorem disjoint_meshHalfOpenCell_of_lt {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {i j : Fin N} (hij : i < j) {r : ℝ}
    (hi : r ∈ meshHalfOpenCell x i) (hj : r ∈ meshHalfOpenCell x j) : False := by
  have hi_not_last : (i : ℕ) + 1 ≠ N := by
    have := j.isLt; have : (i : ℕ) < (j : ℕ) := hij; omega
  rw [meshHalfOpenCell_apply, ite_eq_right_of_eq_false _ _ (eq_false hi_not_last),
    Set.mem_Ico] at hi
  have hj_cc := meshHalfOpenCell_subset_meshCell x j hj
  rw [meshCell_apply, Set.mem_Icc] at hj_cc
  have hle : x i.succ ≤ x j.castSucc := hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)
  linarith [hi.2, hj_cc.1]

/-- On the `j`-th half-open partition cell `meshHalfOpenCell x j` of an interval mesh `x`,
`evalBrokenPoly x v r` coincides with `(v j).eval r`. -/
theorem evalBrokenPoly_eq_eval_of_mem_meshHalfOpenCell {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (v : Fin N → ℝ[X]) {j : Fin N} {r : ℝ}
    (hr : r ∈ meshHalfOpenCell x j) :
    evalBrokenPoly x v r = (v j).eval r := by
  rw [evalBrokenPoly_apply]
  refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans
    (Set.indicator_of_mem hr _)
  refine Set.indicator_of_notMem (fun hi ↦ ?_) _
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_meshHalfOpenCell_of_lt hx hlt hi hr
  · exact disjoint_meshHalfOpenCell_of_lt hx hgt hr hi

/-- On the open cell `meshOpenCell x j = (x_j, x_{j+1})` of an interval mesh `x`,
`evalBrokenPoly x v r` equals `(v j).eval r`. -/
theorem evalBrokenPoly_eq_eval_of_mem_Ioo {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (v : Fin N → ℝ[X]) {j : Fin N} {r : ℝ} (hr : r ∈ meshOpenCell x j) :
    evalBrokenPoly x v r = (v j).eval r :=
  evalBrokenPoly_eq_eval_of_mem_meshHalfOpenCell hx v (meshOpenCell_subset_meshHalfOpenCell x j hr)

/-- At every left cell vertex `x_j` of an interval mesh `x`, `evalBrokenPoly x v (x_j)` evaluates
to the left trace `(v j).eval (x j.castSucc)`. -/
theorem evalBrokenPoly_left_trace {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (v : Fin N → ℝ[X]) (j : Fin N) :
    evalBrokenPoly x v (x j.castSucc) = cellLeftTrace x v j := by
  refine evalBrokenPoly_eq_eval_of_mem_meshHalfOpenCell hx v ?_
  rw [meshHalfOpenCell_apply]
  split_ifs
  · exact Set.left_mem_Icc.mpr (hx.le_succ j)
  · exact Set.left_mem_Ico.mpr (hx.lt_succ j)

/-- At the left domain boundary `x_0` (`0 < N`), `evalBrokenPoly x v (x_0)` equals
`(v ⟨0, hN⟩).eval (x 0)`. -/
theorem evalBrokenPoly_left_zero {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (v : Fin N → ℝ[X]) :
    evalBrokenPoly x v (x ⟨0, Nat.succ_pos N⟩) = (v ⟨0, hN⟩).eval (x ⟨0, Nat.succ_pos N⟩) :=
  evalBrokenPoly_left_trace hx v ⟨0, hN⟩

/-- At the right domain boundary `x_N` (`0 < N`), `evalBrokenPoly x v (x_N)` equals
`(v ⟨N - 1, _⟩).eval (x (Fin.last N))`. -/
theorem evalBrokenPoly_right_last {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (v : Fin N → ℝ[X]) :
    evalBrokenPoly x v (x (Fin.last N)) =
      (v ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩).eval (x (Fin.last N)) := by
  let jLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hsucc : jLast.succ = Fin.last N := Fin.ext (by simp [jLast]; omega)
  rw [← hsucc]
  refine evalBrokenPoly_eq_eval_of_mem_meshHalfOpenCell hx v ?_
  have hcond : (jLast : ℕ) + 1 = N := by simp [jLast]; omega
  rw [meshHalfOpenCell_apply, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  exact Set.right_mem_Icc.mpr (hx.le_succ jLast)

/-- On any cell `[x_j, x_{j+1}]` of an interval mesh `x`, integrating `evalBrokenPoly x v r * g r`
agrees with integrating `(v j).eval r * g r`. -/
theorem integral_evalBrokenPoly_mul_eq {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (v : Fin N → ℝ[X]) (g : ℝ → ℝ) (j : Fin N) :
    (∫ r in x j.castSucc..x j.succ, evalBrokenPoly x v r * g r) =
      ∫ r in x j.castSucc..x j.succ, (v j).eval r * g r :=
  intervalIntegral.integral_congr_Ioo_of_le (hx.le_succ j) fun r hr ↦ by
    rw [evalBrokenPoly_eq_eval_of_mem_Ioo hx v hr]

/-- Partial-cell integral identity: for every `r ∈ meshCell x j`, integrating
`evalBrokenPoly x v τ * g τ` on `x_j..r` agrees with integrating `(v j).eval τ * g τ`. -/
theorem integral_evalBrokenPoly_mul_eq_of_mem_meshCell {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (v : Fin N → ℝ[X]) (g : ℝ → ℝ) {j : Fin N} {r : ℝ}
    (hr : r ∈ meshCell x j) :
    (∫ τ in x j.castSucc..r, evalBrokenPoly x v τ * g τ) =
      ∫ τ in x j.castSucc..r, (v j).eval τ * g τ := by
  rw [meshCell_apply, Set.mem_Icc] at hr
  exact intervalIntegral.integral_congr_Ioo_of_le hr.1 fun τ hτ ↦ by
    have hτ_open : τ ∈ meshOpenCell x j := ⟨hτ.1, lt_of_lt_of_le hτ.2 hr.2⟩
    rw [evalBrokenPoly_eq_eval_of_mem_Ioo hx v hτ_open]

/-- If `g` is continuous on `meshCell x j`, then `r ↦ evalBrokenPoly x v r * g r` is interval
integrable on `x_j..x_{j+1}`. -/
theorem intervalIntegrable_evalBrokenPoly_mul {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (v : Fin N → ℝ[X]) {g : ℝ → ℝ} {j : Fin N}
    (hg : ContinuousOn g (meshCell x j)) :
    IntervalIntegrable (fun r ↦ evalBrokenPoly x v r * g r) MeasureTheory.volume
      (x j.castSucc) (x j.succ) := by
  have hpoly : IntervalIntegrable (fun r ↦ (v j).eval r * g r) MeasureTheory.volume
      (x j.castSucc) (x j.succ) :=
    ((poly_eval_continuous (v j)).continuousOn.mul hg).intervalIntegrable_of_Icc (hx.le_succ j)
  refine hpoly.congr_ae ?_
  change ∀ᵐ r ∂MeasureTheory.volume.restrict (Set.uIoc (x j.castSucc) (x j.succ)),
    (v j).eval r * g r = evalBrokenPoly x v r * g r
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [MeasureTheory.volume.ae_ne (x j.succ)] with r hr_ne hr_mem
  rw [Set.uIoc_of_le (hx.le_succ j), Set.mem_Ioc] at hr_mem
  have hr_open : r ∈ meshOpenCell x j := ⟨hr_mem.1, lt_of_le_of_ne hr_mem.2 hr_ne⟩
  rw [evalBrokenPoly_eq_eval_of_mem_Ioo hx v hr_open]

/-- Global broken-space integral splitting: if `g` is continuous on `[x_0, x_N]`, then
`∫ r in x 0..x (Fin.last N), evalBrokenPoly x v r * g r =
∑ j, ∫ r in x_j..x_{j+1}, v_j(r) * g(r)`. -/
theorem integral_evalBrokenPoly_mul_eq_sum {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (v : Fin N → ℝ[X]) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (x 0) (x (Fin.last N)))) :
    (∫ r in x 0..x (Fin.last N), evalBrokenPoly x v r * g r) =
      ∑ j : Fin N, ∫ r in x j.castSucc..x j.succ, (v j).eval r * g r := by
  have hint_all : ∀ k : Fin (N + 1),
      IntervalIntegrable (fun r ↦ evalBrokenPoly x v r * g r) MeasureTheory.volume (x 0) (x k) := by
    intro k
    induction k using Fin.induction with
    | zero => exact IntervalIntegrable.refl
    | succ j ih =>
      have hg_cell : ContinuousOn g (meshCell x j) :=
        hg.mono (Set.Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _)))
      exact ih.trans (intervalIntegrable_evalBrokenPoly_mul hx v hg_cell)
  rw [integral_eq_sum_meshCell hx (hint_all (Fin.last N))]
  exact Finset.sum_congr rfl fun j _ ↦ integral_evalBrokenPoly_mul_eq hx v g j

end IntervalMesh

/-! ### Weighted polynomial Gram positivity and Riesz representation -/

section WeightedGramRiesz

/-- **Weighted polynomial Gram positivity**: if `a < b`, `w` is continuous on `[a, b]` and strictly
positive on `(a, b)`, and `∫ r in a..b, p.eval r ^ 2 * w r = 0`, then `p = 0`. -/
theorem eq_zero_of_integral_sq_mul_weight_eq_zero {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc a b)) (hw_pos : ∀ r ∈ Set.Ioo a b, 0 < w r)
    {p : ℝ[X]} (hint : (∫ r in a..b, p.eval r ^ 2 * w r) = 0) : p = 0 := by
  by_contra hp0
  have hw_nonneg : ∀ r ∈ Set.Icc a b, 0 ≤ w r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with hre | hra
    · by_contra hneg
      push Not at hneg
      have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
      have hneg_a : w a < 0 := hre ▸ hneg
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousWithinAt_iff.mp (hw_cont a ha_mem) (-w a) (by linarith)
      set r₀ := min ((a + b) / 2) (a + δ / 2)
      have hr₀_oo : r₀ ∈ Set.Ioo a b :=
        ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
      have hdist : dist r₀ a < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr₀_oo.1)]
        linarith [min_le_right ((a + b) / 2) (a + δ / 2)]
      have hlt := abs_lt.mp (hδ (Set.Ioo_subset_Icc_self hr₀_oo) hdist)
      linarith [hw_pos r₀ hr₀_oo, hlt.2]
    · rcases eq_or_lt_of_le hr.2 with hre | hrb
      · by_contra hneg
        push Not at hneg
        have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab.le
        have hneg_b : w b < 0 := hre.symm ▸ hneg
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          Metric.continuousWithinAt_iff.mp (hw_cont b hb_mem) (-w b) (by linarith)
        set r₀ := max ((a + b) / 2) (b - δ / 2)
        have hr₀_oo : r₀ ∈ Set.Ioo a b :=
          ⟨(le_max_left _ _).trans_lt' (by linarith), max_lt (by linarith) (by linarith)⟩
        have hdist : dist r₀ b < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr₀_oo.2)]
          linarith [le_max_right ((a + b) / 2) (b - δ / 2)]
        have hlt := abs_lt.mp (hδ (Set.Ioo_subset_Icc_self hr₀_oo) hdist)
        linarith [hw_pos r₀ hr₀_oo, hlt.2]
      · exact (hw_pos r ⟨hra, hrb⟩).le
  have hex_nz : ∃ c ∈ Set.Ioo a b, p.eval c ≠ 0 := by
    by_contra hall
    push Not at hall
    let pts : Fin (p.natDegree + 1) → ℝ :=
      fun i ↦ a + ((i : ℝ) + 1) / ((p.natDegree : ℝ) + 2) * (b - a)
    have hpts_mono : StrictMono pts := fun i j hij ↦ by
      have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      have hden : (0 : ℝ) < (p.natDegree : ℝ) + 2 := by positivity
      have hba : 0 < b - a := sub_pos.mpr hab
      dsimp only [pts]
      gcongr
    have hpts_mem : ∀ i, pts i ∈ Set.Ioo a b := fun i ↦ by
      have hden : (0 : ℝ) < (p.natDegree : ℝ) + 2 := by positivity
      have hba : 0 < b - a := sub_pos.mpr hab
      have hi_lt : (i : ℝ) + 1 < (p.natDegree : ℝ) + 2 := by
        exact_mod_cast Nat.add_lt_add_right i.isLt 1
      have hfrac_pos : 0 < ((i : ℝ) + 1) / ((p.natDegree : ℝ) + 2) := by positivity
      have hfrac_lt : ((i : ℝ) + 1) / ((p.natDegree : ℝ) + 2) < 1 := (div_lt_one hden).mpr hi_lt
      exact ⟨by dsimp only [pts]; nlinarith, by dsimp only [pts]; nlinarith⟩
    have hcard : p.natDegree < Fintype.card (Fin (p.natDegree + 1)) := by
      rw [Fintype.card_fin]; omega
    exact hp0 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hpts_mono.injective
      (fun i ↦ hall (pts i) (hpts_mem i)) hcard)
  obtain ⟨c, hc_oo, hpc⟩ := hex_nz
  have hcont_prod : ContinuousOn (fun r ↦ p.eval r ^ 2 * w r) (Set.Icc a b) :=
    ((poly_eval_continuous p).pow 2).continuousOn.mul hw_cont
  have hpos_int : 0 < ∫ r in a..b, p.eval r ^ 2 * w r := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := a) (b := b) hab continuousOn_const hcont_prod
      (fun r hr ↦ mul_nonneg (sq_nonneg _) (hw_nonneg r (Set.Ioc_subset_Icc_self hr)))
      ⟨c, Set.Ioo_subset_Icc_self hc_oo, mul_pos (sq_pos_of_ne_zero hpc) (hw_pos c hc_oo)⟩
  linarith

/-- **Weighted finite-dimensional Riesz representation on `Polynomial.degreeLE ℝ k`**: for `a < b`,
every continuous weight `w` strictly positive on `(a, b)` induces a nonsingular Gram pairing on
`Polynomial.degreeLE ℝ k`, so every linear functional `L : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ` is
uniquely represented by `q ↦ ∫ r in a..b, p.eval r * q.eval r * w r`. -/
theorem existsUnique_degreeLE_integral_mul_weight_eq {a b : ℝ} (hab : a < b) (k : ℕ)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Icc a b))
    (hw_pos : ∀ r ∈ Set.Ioo a b, 0 < w r)
    (L : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ) :
    ∃! p : ℝ[X], p ∈ Polynomial.degreeLE ℝ k ∧
      ∀ (q : ℝ[X]) (hq : q ∈ Polynomial.degreeLE ℝ k),
        (∫ r in a..b, p.eval r * q.eval r * w r) = L ⟨q, hq⟩ := by
  let V := Polynomial.degreeLE ℝ k
  have heq_sub : Polynomial.degreeLT ℝ (k + 1) = V := Polynomial.degreeLT_succ_eq_degreeLE
  let bV : Module.Basis (Fin (k + 1)) ℝ V :=
    (Polynomial.degreeLT.basis ℝ (k + 1)).map (LinearEquiv.ofEq _ _ heq_sub)
  have hint_pair : ∀ p q : ℝ[X],
      IntervalIntegrable (fun r ↦ p.eval r * q.eval r * w r) MeasureTheory.volume a b := fun p q ↦
    (((poly_eval_continuous p).mul (poly_eval_continuous q)).continuousOn.mul
      hw_cont).intervalIntegrable_of_Icc hab.le
  let gramRow (p : V) : V →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ ∫ r in a..b, (p : ℝ[X]).eval r * (q : ℝ[X]).eval r * w r
      map_add' := fun q₁ q₂ ↦ by
        have hfun : ∀ r, (p : ℝ[X]).eval r * ((q₁ + q₂ : V) : ℝ[X]).eval r * w r =
            (p : ℝ[X]).eval r * (q₁ : ℝ[X]).eval r * w r +
              (p : ℝ[X]).eval r * (q₂ : ℝ[X]).eval r * w r := fun r ↦ by
          simp only [Submodule.coe_add, Polynomial.eval_add]; ring
        simp_rw [hfun]
        exact intervalIntegral.integral_add (hint_pair p q₁) (hint_pair p q₂)
      map_smul' := fun c q ↦ by
        have hfun : ∀ r, (p : ℝ[X]).eval r * ((c • q : V) : ℝ[X]).eval r * w r =
            c * ((p : ℝ[X]).eval r * (q : ℝ[X]).eval r * w r) := fun r ↦ by
          simp only [SetLike.val_smul, Polynomial.eval_smul, smul_eq_mul]; ring
        simp_rw [hfun, intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  let Φ : V →ₗ[ℝ] (V →ₗ[ℝ] ℝ) :=
    { toFun := gramRow
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun q ↦ by
        change (∫ r in a..b, ((p₁ + p₂ : V) : ℝ[X]).eval r * (q : ℝ[X]).eval r * w r) = _
        have hfun : ∀ r, ((p₁ + p₂ : V) : ℝ[X]).eval r * (q : ℝ[X]).eval r * w r =
            (p₁ : ℝ[X]).eval r * (q : ℝ[X]).eval r * w r +
              (p₂ : ℝ[X]).eval r * (q : ℝ[X]).eval r * w r := fun r ↦ by
          simp only [Submodule.coe_add, Polynomial.eval_add]; ring
        simp_rw [hfun]
        exact intervalIntegral.integral_add (hint_pair p₁ q) (hint_pair p₂ q)
      map_smul' := fun c p ↦ LinearMap.ext fun q ↦ by
        change (∫ r in a..b, ((c • p : V) : ℝ[X]).eval r * (q : ℝ[X]).eval r * w r) =
          c • (∫ r in a..b, (p : ℝ[X]).eval r * (q : ℝ[X]).eval r * w r)
        have hfun : ∀ r, ((c • p : V) : ℝ[X]).eval r * (q : ℝ[X]).eval r * w r =
            c * ((p : ℝ[X]).eval r * (q : ℝ[X]).eval r * w r) := fun r ↦ by
          simp only [SetLike.val_smul, Polynomial.eval_smul, smul_eq_mul]; ring
        simp_rw [hfun, intervalIntegral.integral_const_mul, smul_eq_mul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    have hdiag : (Φ p) p = 0 := by rw [LinearMap.mem_ker.mp hp]; rfl
    change (∫ r in a..b, (p : ℝ[X]).eval r * (p : ℝ[X]).eval r * w r) = 0 at hdiag
    have hsq : (∫ r in a..b, (p : ℝ[X]).eval r ^ 2 * w r) = 0 := by
      simpa only [sq] using hdiag
    exact Subtype.ext (eq_zero_of_integral_sq_mul_weight_eq_zero hab hw_cont hw_pos hsq)
  let evalBasis : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    LinearEquiv.symm (bV.constr ℝ)
  let T : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    evalBasis.toLinearMap ∘ₗ Φ ∘ₗ bV.equivFun.symm.toLinearMap
  have hT_inj : Function.Injective T :=
    evalBasis.injective.comp (hΦ_inj.comp bV.equivFun.symm.injective)
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨hΦ_inj, fun L' ↦ ?_⟩
    obtain ⟨c, hc⟩ := hT_surj (evalBasis L')
    exact ⟨bV.equivFun.symm c, evalBasis.injective hc⟩
  obtain ⟨pv, hpv_eq, hpv_uniq⟩ := hΦ_bij.existsUnique L
  refine ⟨pv.val, ⟨pv.property, fun q hq ↦ ?_⟩, fun p' ⟨hp'_mem, hp'_eq⟩ ↦ ?_⟩
  · exact LinearMap.congr_fun hpv_eq ⟨q, hq⟩
  · have hp' : Φ ⟨p', hp'_mem⟩ = L := LinearMap.ext fun q ↦ hp'_eq q.val q.property
    exact congrArg Subtype.val (hpv_uniq ⟨p', hp'_mem⟩ hp')

/-- Unweighted polynomial `L^2([a, b])` Gram positivity (`w(r) = 1`, `a < b`). -/
theorem eq_zero_of_integral_sq_eq_zero {a b : ℝ} (hab : a < b) {p : ℝ[X]}
    (hint : (∫ r in a..b, p.eval r ^ 2) = 0) : p = 0 :=
  eq_zero_of_integral_sq_mul_weight_eq_zero hab (w := fun _ ↦ 1) continuousOn_const
    (fun _ _ ↦ zero_lt_one) (by simpa using hint)

/-- Unweighted Riesz representation on `Polynomial.degreeLE ℝ k` over `[a, b]` (`a < b`). -/
theorem existsUnique_degreeLE_integral_mul_eq {a b : ℝ} (hab : a < b) (k : ℕ)
    (L : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ) :
    ∃! p : ℝ[X], p ∈ Polynomial.degreeLE ℝ k ∧
      ∀ (q : ℝ[X]) (hq : q ∈ Polynomial.degreeLE ℝ k),
        (∫ r in a..b, p.eval r * q.eval r) = L ⟨q, hq⟩ := by
  simpa using existsUnique_degreeLE_integral_mul_weight_eq hab k (w := fun _ ↦ 1)
    continuousOn_const (fun _ _ ↦ zero_lt_one) L

/-- Spherically weighted polynomial Gram positivity (`w(r) = r^2` on `[a, b]` with `0 ≤ a < b`). -/
theorem eq_zero_of_integral_sq_mul_r_sq_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {p : ℝ[X]}
    (hint : (∫ r in a..b, p.eval r ^ 2 * r ^ 2) = 0) : p = 0 :=
  eq_zero_of_integral_sq_mul_weight_eq_zero hab (continuousOn_id.pow 2)
    (fun _ hr ↦ sq_pos_of_pos (lt_of_le_of_lt ha hr.1)) hint

/-- Spherically weighted Riesz representation (`w(r) = r^2` on `[a, b]` with `0 ≤ a < b`). -/
theorem existsUnique_degreeLE_integral_mul_r_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℕ)
    (L : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ) :
    ∃! p : ℝ[X], p ∈ Polynomial.degreeLE ℝ k ∧
      ∀ (q : ℝ[X]) (hq : q ∈ Polynomial.degreeLE ℝ k),
        (∫ r in a..b, p.eval r * q.eval r * r ^ 2) = L ⟨q, hq⟩ :=
  existsUnique_degreeLE_integral_mul_weight_eq hab k (continuousOn_id.pow 2)
    (fun _ hr ↦ sq_pos_of_pos (lt_of_le_of_lt ha hr.1)) L

end WeightedGramRiesz

/-! ### Shifted Legendre endpoint values, `L^2` normalization, and affine scaling -/

section ShiftedLegendreNorm

/-- At `x = 0`, `Quadrature.shiftedLegendreReal m` evaluates to `1` for every `m : ℕ`. -/
@[simp, grind =]
theorem eval_zero_shiftedLegendreReal (m : ℕ) :
    (Quadrature.shiftedLegendreReal m).eval 0 = 1 := by
  rw [Quadrature.shiftedLegendreReal_def, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
  simp

/-- At `x = 1`, `Quadrature.shiftedLegendreReal m` evaluates to `(-1) ^ m` for every `m : ℕ`. -/
@[simp, grind =]
theorem eval_one_shiftedLegendreReal (m : ℕ) :
    (Quadrature.shiftedLegendreReal m).eval 1 = (-1) ^ m := by
  have hsymm := Polynomial.shiftedLegendre_eval_symm m (1 : ℝ)
  have haeval : ∀ t : ℝ, Polynomial.aeval t (Polynomial.shiftedLegendre m) =
      (Quadrature.shiftedLegendreReal m).eval t := fun t ↦ by
    rw [Quadrature.shiftedLegendreReal_def, Polynomial.aeval_def, Polynomial.eval_map]
    rfl
  rw [haeval 1, sub_self, haeval 0, eval_zero_shiftedLegendreReal, mul_one] at hsymm
  exact hsymm

private theorem exists_mul_eq_iterate_derivative_rodrigues :
    ∀ (k a b : ℕ), k ≤ a → k ≤ b →
      ∃ r : ℝ[X], Polynomial.derivative^[k] (Polynomial.X ^ a * (1 - Polynomial.X) ^ b) =
        Polynomial.X ^ (a - k) * (1 - Polynomial.X) ^ (b - k) * r
  | 0, _, _, _, _ => ⟨1, by simp⟩
  | k + 1, a, b, ha, hb => by
    obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_rodrigues k a b
      (Nat.le_of_succ_le ha) (Nat.le_of_succ_le hb)
    have hak : a - k = (a - (k + 1)) + 1 := by omega
    have hbk : b - k = (b - (k + 1)) + 1 := by omega
    set u : ℕ := a - (k + 1)
    set v : ℕ := b - (k + 1)
    let r' : ℝ[X] :=
      (Polynomial.C ((u + 1 : ℕ) : ℝ) * (1 - Polynomial.X) -
          Polynomial.C ((v + 1 : ℕ) : ℝ) * Polynomial.X) * r +
        Polynomial.X * (1 - Polynomial.X) * r.derivative
    refine ⟨r', ?_⟩
    rw [Function.iterate_succ_apply', hr, hak, hbk]
    dsimp only [r']
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, mul_one, mul_neg,
      Nat.add_sub_cancel, Polynomial.C_eq_natCast]
    ring

private theorem integral_rodrigues_ibp (m : ℕ) :
    ∀ k ≤ m, ∀ q : ℝ[X],
      (∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[m] (Polynomial.X ^ m * (1 - Polynomial.X) ^ m)).eval x *
            q.eval x) =
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[m - k] (Polynomial.X ^ m * (1 - Polynomial.X) ^ m)).eval x *
            (Polynomial.derivative^[k] q).eval x
  | 0, _, q => by simp
  | k + 1, hk, q => by
    rw [integral_rodrigues_ibp m k (Nat.le_of_succ_le hk) q]
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    have hlt : m - (k + 1) < m := by omega
    obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_rodrigues (m - (k + 1)) m m hlt.le hlt.le
    have hpos : m - (m - (k + 1)) ≠ 0 := by omega
    let u : ℝ[X] := Polynomial.derivative^[m - (k + 1)] (Polynomial.X ^ m * (1 - Polynomial.X) ^ m)
    let v : ℝ[X] := Polynomial.derivative^[k] q
    have hu0 : u.eval 0 = 0 := by simp [u, hr, zero_pow hpos]
    have hu1 : u.eval 1 = 0 := by simp [u, hr, zero_pow hpos]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := fun x ↦ v.eval x) (u' := fun x ↦ v.derivative.eval x)
      (v := fun x ↦ u.eval x) (v' := fun x ↦ u.derivative.eval x)
      (fun x _ ↦ v.hasDerivAt x) (fun x _ ↦ u.hasDerivAt x)
      ((poly_eval_continuous v.derivative).intervalIntegrable _ _)
      ((poly_eval_continuous u.derivative).intervalIntegrable _ _)
    simp only [hu0, hu1, mul_zero, sub_self, zero_sub] at hibp
    have hstep : (∫ x in (0 : ℝ)..1, u.derivative.eval x * v.eval x) =
        -∫ x in (0 : ℝ)..1, u.eval x * v.derivative.eval x := by
      calc ∫ x in (0 : ℝ)..1, u.derivative.eval x * v.eval x
          = ∫ x in (0 : ℝ)..1, v.eval x * u.derivative.eval x := by simp_rw [mul_comm]
        _ = -∫ x in (0 : ℝ)..1, v.derivative.eval x * u.eval x := hibp
        _ = -∫ x in (0 : ℝ)..1, u.eval x * v.derivative.eval x := by simp_rw [mul_comm]
    rw [hsub, Function.iterate_succ_apply']
    change (-1 : ℝ) ^ k * (∫ x in (0 : ℝ)..1, u.derivative.eval x * v.eval x) = _
    rw [hstep, ← Function.iterate_succ_apply' Polynomial.derivative k q]
    ring

private theorem factorial_mul_beta_unit_integral :
    ∀ (k m : ℕ),
      (((m + k + 1).factorial : ℝ) * ∫ x in (0 : ℝ)..1, x ^ m * (1 - x) ^ k) =
        (m.factorial : ℝ) * (k.factorial : ℝ)
  | 0, m => by
    have hftc : (∫ x in (0 : ℝ)..1, x ^ m) = ((m : ℝ) + 1)⁻¹ := by
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ t ^ (m + 1) / ((m : ℝ) + 1)) (x ^ m) x :=
        fun x ↦ by
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          convert (hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1) using 1
          push_cast; field_simp [hm1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        ((continuous_pow m).intervalIntegrable _ _)]
      simp
    simp only [pow_zero, mul_one, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, hftc]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
  | k + 1, m => by
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    let u : ℝ → ℝ := fun x ↦ x ^ (m + 1) / ((m : ℝ) + 1)
    let v : ℝ → ℝ := fun x ↦ (1 - x) ^ (k + 1)
    have hu' : ∀ x : ℝ, HasDerivAt u (x ^ m) x := fun x ↦ by
      convert (hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1) using 1
      push_cast; field_simp [hm1]
    have hv' : ∀ x : ℝ, HasDerivAt v (-(((k : ℝ) + 1) * (1 - x) ^ k)) x := fun x ↦ by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using ((hasDerivAt_id x).const_sub (1 : ℝ))
      convert hsub.pow (k + 1) using 1
      push_cast; ring
    have hv'_int : IntervalIntegrable (fun x ↦ -(((k : ℝ) + 1) * (1 - x) ^ k))
        MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := v) (u' := fun x ↦ -(((k : ℝ) + 1) * (1 - x) ^ k))
      (v := u) (v' := fun x ↦ x ^ m)
      (fun x _ ↦ hv' x) (fun x _ ↦ hu' x)
      hv'_int ((continuous_pow m).intervalIntegrable _ _)
    have hbdry : v 1 * u 1 - v 0 * u 0 = 0 := by simp [u, v]
    rw [hbdry, zero_sub] at hibp
    have hrec : (∫ x in (0 : ℝ)..1, x ^ m * (1 - x) ^ (k + 1)) =
        ((k : ℝ) + 1) / ((m : ℝ) + 1) * ∫ x in (0 : ℝ)..1, x ^ (m + 1) * (1 - x) ^ k := by
      calc ∫ x in (0 : ℝ)..1, x ^ m * (1 - x) ^ (k + 1)
          = ∫ x in (0 : ℝ)..1, v x * x ^ m := by simp_rw [v, mul_comm]
        _ = -∫ x in (0 : ℝ)..1, -(((k : ℝ) + 1) * (1 - x) ^ k) * u x := hibp
        _ = ((k : ℝ) + 1) / ((m : ℝ) + 1) * ∫ x in (0 : ℝ)..1, x ^ (m + 1) * (1 - x) ^ k := by
            rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun x _ ↦ ?_
            dsimp only [u]; ring
    have hih := factorial_mul_beta_unit_integral k (m + 1)
    have hidx : m + 1 + k + 1 = m + (k + 1) + 1 := by omega
    rw [hidx] at hih
    rw [hrec]
    calc ((m + (k + 1) + 1).factorial : ℝ) *
            (((k : ℝ) + 1) / ((m : ℝ) + 1) * ∫ x in (0 : ℝ)..1, x ^ (m + 1) * (1 - x) ^ k)
        = (((k : ℝ) + 1) / ((m : ℝ) + 1)) *
            (((m + (k + 1) + 1).factorial : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (m + 1) * (1 - x) ^ k) := by
          ring
      _ = (((k : ℝ) + 1) / ((m : ℝ) + 1)) * (((m + 1).factorial : ℝ) * (k.factorial : ℝ)) := by
          rw [hih]
      _ = (m.factorial : ℝ) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ m, Nat.factorial_succ k]
          push_cast
          field_simp [hm1]

/-- **Exact `L^2([0, 1])` norm of shifted Legendre polynomials**: for every `m : ℕ`,
`∫ x in 0..1, (Quadrature.shiftedLegendreReal m).eval x ^ 2 = 1 / (2 * m + 1)`. -/
theorem integral_shiftedLegendreReal_sq (m : ℕ) :
    (∫ x in (0 : ℝ)..1, (Quadrature.shiftedLegendreReal m).eval x ^ 2) =
      1 / (2 * (m : ℝ) + 1) := by
  let P := Quadrature.shiftedLegendreReal m
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2m1_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hderiv_P : Polynomial.derivative^[m] P =
      Polynomial.C ((-1 : ℝ) ^ m * (m.factorial : ℝ) * ((2 * m).choose m : ℝ)) := by
    ext j
    rw [Polynomial.coeff_iterate_derivative]
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [zero_add, Nat.descFactorial_self, Quadrature.shiftedLegendreReal_def, P,
        Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre, Nat.choose_self, two_mul,
        Polynomial.coeff_C_zero, nsmul_eq_mul]
      norm_num
      ring
    · have hgt : P.natDegree < j + m := by
        rw [Quadrature.natDegree_shiftedLegendreReal]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_C_of_ne_zero hj,
        smul_zero]
  have hrod : (m.factorial : ℝ) * (∫ x in (0 : ℝ)..1, P.eval x ^ 2) =
      (m.factorial : ℝ) * (((2 * m).choose m : ℝ) * ∫ x in (0 : ℝ)..1, x ^ m * (1 - x) ^ m) := by
    rw [← intervalIntegral.integral_const_mul]
    have hfun : ∀ x : ℝ, (m.factorial : ℝ) * P.eval x ^ 2 =
        (Polynomial.derivative^[m] (Polynomial.X ^ m * (1 - Polynomial.X) ^ m)).eval x *
          P.eval x := fun x ↦ by
      have hx := congrArg (Polynomial.eval x) (Quadrature.factorial_mul_shiftedLegendreReal_eq m)
      simp only [Polynomial.eval_mul, Polynomial.eval_C] at hx
      rw [sq, ← mul_assoc, hx]
    simp_rw [hfun]
    rw [integral_rodrigues_ibp m m le_rfl P, Nat.sub_self, Function.iterate_zero_apply, hderiv_P]
    simp only [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one]
    have hconst : ∀ x : ℝ,
        x ^ m * (1 - x) ^ m * ((-1 : ℝ) ^ m * (m.factorial : ℝ) * ((2 * m).choose m : ℝ)) =
          ((-1 : ℝ) ^ m * (m.factorial : ℝ) * ((2 * m).choose m : ℝ)) * (x ^ m * (1 - x) ^ m) :=
      fun _ ↦ mul_comm _ _
    simp_rw [hconst, intervalIntegral.integral_const_mul]
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc (-1 : ℝ) ^ m *
            (((-1 : ℝ) ^ m * (m.factorial : ℝ) * ((2 * m).choose m : ℝ)) *
              ∫ x in (0 : ℝ)..1, x ^ m * (1 - x) ^ m)
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (m.factorial : ℝ) *
            (((2 * m).choose m : ℝ) * ∫ x in (0 : ℝ)..1, x ^ m * (1 - x) ^ m) := by ring
      _ = (m.factorial : ℝ) *
            (((2 * m).choose m : ℝ) * ∫ x in (0 : ℝ)..1, x ^ m * (1 - x) ^ m) := by
          rw [hsign, one_mul]
  have hint_eq := mul_left_cancel₀ hfac_ne hrod
  have hbeta := factorial_mul_beta_unit_integral m m
  rw [← two_mul] at hbeta
  have hchoose_nat : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m two_pos)
    rwa [show 2 * m - m = m by omega] at h
  have hchoose : ((2 * m).choose m : ℝ) * ((m.factorial : ℝ) * (m.factorial : ℝ)) =
      ((2 * m).factorial : ℝ) := by
    exact_mod_cast (by linarith [hchoose_nat] :
      (2 * m).choose m * (m.factorial * m.factorial) = (2 * m).factorial)
  have hprod : ((2 * m + 1).factorial : ℝ) * (∫ x in (0 : ℝ)..1, P.eval x ^ 2) =
      ((2 * m).factorial : ℝ) := by
    rw [hint_eq, ← mul_assoc, mul_comm ((2 * m + 1).factorial : ℝ), mul_assoc, hbeta, hchoose]
  rw [Nat.factorial_succ (2 * m), Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] at hprod
  have h2m_fac_ne : ((2 * m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  have hmain : (2 * (m : ℝ) + 1) * (∫ x in (0 : ℝ)..1, P.eval x ^ 2) = 1 :=
    mul_left_cancel₀ h2m_fac_ne (by linarith [hprod])
  exact eq_div_of_mul_eq h2m1_ne (by linarith [hmain])

/-- The `m`-th shifted Legendre polynomial affinely mapped to `[a, b]` via
`X ↦ (X - a) / (b - a)`. -/
noncomputable def scaledShiftedLegendre (m : ℕ) (a b : ℝ) : ℝ[X] :=
  (Quadrature.shiftedLegendreReal m).comp
    (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a))

theorem scaledShiftedLegendre_def (m : ℕ) (a b : ℝ) :
    scaledShiftedLegendre m a b =
      (Quadrature.shiftedLegendreReal m).comp
        (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)) := rfl

@[simp, grind =]
theorem eval_scaledShiftedLegendre (m : ℕ) (a b r : ℝ) :
    (scaledShiftedLegendre m a b).eval r =
      (Quadrature.shiftedLegendreReal m).eval ((b - a)⁻¹ * (r - a)) := by
  simp [scaledShiftedLegendre_def, Polynomial.eval_comp]

/-- At the left endpoint `a`, `scaledShiftedLegendre m a b` evaluates to `1`. -/
@[grind =]
theorem eval_left_scaledShiftedLegendre (m : ℕ) (a b : ℝ) :
    (scaledShiftedLegendre m a b).eval a = 1 := by
  simp [eval_scaledShiftedLegendre]

/-- For `a ≠ b`, at the right endpoint `b`, `scaledShiftedLegendre m a b` evaluates to
`(-1) ^ m`. -/
theorem eval_right_scaledShiftedLegendre (m : ℕ) {a b : ℝ} (hab : a ≠ b) :
    (scaledShiftedLegendre m a b).eval b = (-1) ^ m := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [eval_scaledShiftedLegendre, inv_mul_cancel₀ hba, eval_one_shiftedLegendreReal]

/-- The degree of `scaledShiftedLegendre m a b` is at most `m`. -/
theorem natDegree_scaledShiftedLegendre_le (m : ℕ) (a b : ℝ) :
    (scaledShiftedLegendre m a b).natDegree ≤ m := by
  rw [scaledShiftedLegendre_def]
  refine Polynomial.natDegree_comp_le.trans ?_
  rw [Quadrature.natDegree_shiftedLegendreReal]
  have hlin : (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)).natDegree ≤ 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have hsub : (Polynomial.X - Polynomial.C a).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    simp
  exact (Nat.mul_le_mul_left m hlin).trans (by simp)

/-- For `m ≤ k`, `scaledShiftedLegendre m a b` belongs to `Polynomial.degreeLE ℝ k`. -/
theorem scaledShiftedLegendre_mem_degreeLE {m k : ℕ} (hm : m ≤ k) (a b : ℝ) :
    scaledShiftedLegendre m a b ∈ Polynomial.degreeLE ℝ k :=
  Polynomial.mem_degreeLE.mpr
    (Polynomial.degree_le_of_natDegree_le ((natDegree_scaledShiftedLegendre_le m a b).trans hm))

/-- `L^2([a, b])` norm of `scaledShiftedLegendre m a b` for `a < b`:
`∫ r in a..b, (scaledShiftedLegendre m a b).eval r ^ 2 = (b - a) / (2 * m + 1)`. -/
theorem integral_scaledShiftedLegendre_sq (m : ℕ) {a b : ℝ} (hab : a < b) :
    (∫ r in a..b, (scaledShiftedLegendre m a b).eval r ^ 2) = (b - a) / (2 * (m : ℝ) + 1) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hcov := intervalIntegral.smul_integral_comp_add_mul
    (f := fun r ↦ (scaledShiftedLegendre m a b).eval r ^ 2) (a := (0 : ℝ)) (b := 1) (b - a) a
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at hcov
  rw [← hcov]
  have hfun : ∀ s : ℝ, (scaledShiftedLegendre m a b).eval (a + (b - a) * s) ^ 2 =
      (Quadrature.shiftedLegendreReal m).eval s ^ 2 := fun s ↦ by
    rw [eval_scaledShiftedLegendre, add_sub_cancel_left, inv_mul_cancel_left₀ hba]
  simp_rw [hfun, integral_shiftedLegendreReal_sq, mul_one_div]

/-- Orthogonality of `scaledShiftedLegendre m a b` on `[a, b]` (`a < b`) against every polynomial
`ψ` with `ψ ∈ Polynomial.degreeLE ℝ d` when `d < m`. -/
theorem integral_scaledShiftedLegendre_mul_eq_zero_of_mem_degreeLE {m d : ℕ} (hdm : d < m)
    {a b : ℝ} (hab : a < b) {ψ : ℝ[X]} (hψ : ψ ∈ Polynomial.degreeLE ℝ d) :
    (∫ r in a..b, (scaledShiftedLegendre m a b).eval r * ψ.eval r) = 0 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hcov := intervalIntegral.smul_integral_comp_add_mul
    (f := fun r ↦ (scaledShiftedLegendre m a b).eval r * ψ.eval r) (a := (0 : ℝ)) (b := 1)
    (b - a) a
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at hcov
  rw [← hcov]
  let q : ℝ[X] := ψ.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)
  have hq_deg : q.natDegree < m := by
    have hlin : (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    have hψ_deg : ψ.natDegree ≤ d :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hψ)
    calc q.natDegree ≤ ψ.natDegree * 1 :=
          Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin)
      _ ≤ d := by omega
      _ < m := hdm
  have hfun : ∀ s : ℝ,
      (scaledShiftedLegendre m a b).eval (a + (b - a) * s) * ψ.eval (a + (b - a) * s) =
        (Quadrature.shiftedLegendreReal m).eval s * q.eval s := fun s ↦ by
    simp [q, eval_scaledShiftedLegendre, Polynomial.eval_comp, add_sub_cancel_left,
      inv_mul_cancel_left₀ hba]
  simp_rw [hfun]
  rw [Quadrature.integral_shiftedLegendreReal_mul_eq_zero hq_deg, mul_zero]

/-- Pairwise orthogonality of `scaledShiftedLegendre` modes on `[a, b]` (`a < b`) for `m ≠ n`. -/
theorem integral_scaledShiftedLegendre_mul_eq_zero_of_ne {m n : ℕ} (hmn : m ≠ n)
    {a b : ℝ} (hab : a < b) :
    (∫ r in a..b, (scaledShiftedLegendre m a b).eval r * (scaledShiftedLegendre n a b).eval r) =
      0 := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · simpa [mul_comm] using integral_scaledShiftedLegendre_mul_eq_zero_of_mem_degreeLE hlt hab
      (scaledShiftedLegendre_mem_degreeLE le_rfl a b)
  · exact integral_scaledShiftedLegendre_mul_eq_zero_of_mem_degreeLE hgt hab
      (scaledShiftedLegendre_mem_degreeLE le_rfl a b)

end ShiftedLegendreNorm

end NumericalAnalysis.DiscontinuousGalerkin
