module

public import PaperLib.NumericalAnalysis.AnisotropicLagrange.Domain
public import PaperLib.NumericalAnalysis.AnisotropicLagrange.OneDim

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# 2D Tensor-Product Meshes on `[0, 1]²` and Conforming `Q_k` Spaces

Two-dimensional `N × N` tensor-product meshes on `[0, 1]²`, cellwise Bochner set-integral
splittings, piecewise continuous / `C^1` / `Q_k` spaces, and the homogeneous Dirichlet conforming
finite element space `V^N`. (The global nodal basis and global Lagrange interpolant `v^I` live in
`PaperLib.NumericalAnalysis.AnisotropicLagrange.GlobalBasis`.)

## Main declarations

* `FiniteElement.AnisotropicLagrange.TensorMesh`, `TensorMesh.hx`, `TensorMesh.hy`,
  `TensorMesh.subnodeX`, `TensorMesh.subnodeY`, `TensorMesh.rect`, `TensorMesh.openRect`,
  `TensorMesh.subRect`, `TensorMesh.swap`, `TensorMesh.reflectXMesh`, `TensorMesh.reflectYMesh`,
  `TensorMesh.IsRegular`, `TensorMesh.uniformMesh`, `TensorMesh.isRegular_uniformMesh`.
* Cellwise and strip set-integral splitting: `TensorMesh.IsRegular.subRect_eq_biUnion_rect`,
  `TensorMesh.IsRegular.unitSquareClosed_eq_biUnion_rect`, `TensorMesh.IsRegular.aeDisjoint_rect`,
  `TensorMesh.IsRegular.setIntegral_subRect_eq_sum`,
  `TensorMesh.IsRegular.l2InnerOn_subRect_eq_sum`,
  `TensorMesh.IsRegular.l2NormSqOn_subRect_eq_sum`,
  `TensorMesh.IsRegular.h1SeminormSqOn_subRect_eq_sum`,
  `TensorMesh.IsRegular.energyNormSqOn_subRect_eq_sum`,
  `TensorMesh.IsRegular.setIntegral_unitSquareOpen_eq_sum`,
  `TensorMesh.IsRegular.l2Inner_eq_sum_cells`,
  `TensorMesh.IsRegular.l2NormSq_eq_sum_cells`,
  `TensorMesh.IsRegular.h1SeminormSq_eq_sum_cells`,
  `TensorMesh.IsRegular.energyNormSq_eq_sum_cells`,
  `TensorMesh.IsRegular.l2NormSq_eq_subRect_add_compl`,
  `TensorMesh.IsRegular.setIntegral_unitSquareOpen_eq_stripX_split`,
  `TensorMesh.IsRegular.setIntegral_unitSquareOpen_eq_corner_split`,
  `TensorMesh.IsRegular.setIntegral_unitSquareOpen_eq_four_stripsX`.
* Piecewise spaces and `V^N`: `VanishesOnBoundary`, `TensorMesh.IsPiecewiseContinuous`,
  `TensorMesh.IsPiecewiseC1`, `MemPolyQkOn`, `TensorMesh.IsPiecewiseQk`,
  `TensorMesh.MemFiniteElementSpace`, `TensorMesh.finiteElementSubmodule`,
  `TensorMesh.energyNorm_add_le_of_isPiecewiseC1`.

## References

* Jin Zhang, Yanhui Lv, *Finite element method for singularly perturbed problems with two
  parameters on a Bakhvalov-type mesh in 2D*, arXiv:2011.12718 (2020) (source licensed under CC
  BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace FiniteElement.AnisotropicLagrange

/-! ### 1. General 2D Tensor-Product Meshes and Regularity -/

/-- A 2D tensor-product mesh on `[0, 1]²` with `N` subintervals along each axis, specified by
node coordinate sequences `x, y : ℕ → ℝ`. -/
@[ext]
structure TensorMesh where
  /-- Number of subintervals in each coordinate direction. -/
  N : ℕ
  /-- Grid node coordinates along the `x`-axis (`x 0, …, x N`). -/
  x : ℕ → ℝ
  /-- Grid node coordinates along the `y`-axis (`y 0, …, y N`). -/
  y : ℕ → ℝ

namespace TensorMesh

section MeshBasics

variable (T : TensorMesh)

/-- Horizontal mesh step size `h_{x,i} = x_{i+1} - x_i`. -/
def hx (i : ℕ) : ℝ := T.x (i + 1) - T.x i

theorem hx_def (i : ℕ) : T.hx i = T.x (i + 1) - T.x i := rfl

/-- Vertical mesh step size `h_{y,j} = y_{j+1} - y_j`. -/
def hy (j : ℕ) : ℝ := T.y (j + 1) - T.y j

theorem hy_def (j : ℕ) : T.hy j = T.y (j + 1) - T.y j := rfl

/-- Equispaced degree-`k` horizontal subnode `x_i + (s / k) * h_{x,i}`. -/
def subnodeX (k i s : ℕ) : ℝ := T.x i + ((s : ℝ) / (k : ℝ)) * T.hx i

theorem subnodeX_def (k i s : ℕ) : T.subnodeX k i s = T.x i + ((s : ℝ) / (k : ℝ)) * T.hx i := rfl

/-- Equispaced degree-`k` vertical subnode `y_j + (t / k) * h_{y,j}`. -/
def subnodeY (k j t : ℕ) : ℝ := T.y j + ((t : ℝ) / (k : ℝ)) * T.hy j

theorem subnodeY_def (k j t : ℕ) : T.subnodeY k j t = T.y j + ((t : ℝ) / (k : ℝ)) * T.hy j := rfl

/-- Closed mesh cell `[x_i, x_{i+1}] × [y_j, y_{j+1}]`. -/
def rect (i j : ℕ) : Set (ℝ × ℝ) := Set.Icc (T.x i) (T.x (i + 1)) ×ˢ Set.Icc (T.y j) (T.y (j + 1))

theorem rect_def (i j : ℕ) :
    T.rect i j = Set.Icc (T.x i) (T.x (i + 1)) ×ˢ Set.Icc (T.y j) (T.y (j + 1)) := rfl

/-- Open mesh cell `(x_i, x_{i+1}) × (y_j, y_{j+1})`. -/
def openRect (i j : ℕ) : Set (ℝ × ℝ) :=
  Set.Ioo (T.x i) (T.x (i + 1)) ×ˢ Set.Ioo (T.y j) (T.y (j + 1))

theorem openRect_def (i j : ℕ) :
    T.openRect i j = Set.Ioo (T.x i) (T.x (i + 1)) ×ˢ Set.Ioo (T.y j) (T.y (j + 1)) := rfl

/-- Closed union rectangle `[x_{i₁}, x_{i₂}] × [y_{j₁}, y_{j₂}]` bounded by mesh lines. -/
def subRect (i₁ i₂ j₁ j₂ : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (T.x i₁) (T.x i₂) ×ˢ Set.Icc (T.y j₁) (T.y j₂)

theorem subRect_def (i₁ i₂ j₁ j₂ : ℕ) :
    T.subRect i₁ i₂ j₁ j₂ = Set.Icc (T.x i₁) (T.x i₂) ×ˢ Set.Icc (T.y j₁) (T.y j₂) := rfl

/-- Coordinate-swapped tensor mesh `(T.y, T.x)`. -/
def swap : TensorMesh := ⟨T.N, T.y, T.x⟩

theorem swap_def : T.swap = ⟨T.N, T.y, T.x⟩ := rfl

/-- Reflected tensor mesh in the `x`-coordinate (`x'_i = 1 - x_{N - i}`). -/
def reflectXMesh : TensorMesh := ⟨T.N, fun i ↦ 1 - T.x (T.N - i), T.y⟩

theorem reflectXMesh_def : T.reflectXMesh = ⟨T.N, fun i ↦ 1 - T.x (T.N - i), T.y⟩ := rfl

/-- Reflected tensor mesh in the `y`-coordinate (`y'_j = 1 - y_{N - j}`). -/
def reflectYMesh : TensorMesh := ⟨T.N, T.x, fun j ↦ 1 - T.y (T.N - j)⟩

theorem reflectYMesh_def : T.reflectYMesh = ⟨T.N, T.x, fun j ↦ 1 - T.y (T.N - j)⟩ := rfl

@[simp, grind =] theorem swap_N : T.swap.N = T.N := rfl

@[simp, grind =] theorem swap_x : T.swap.x = T.y := rfl

@[simp, grind =] theorem swap_y : T.swap.y = T.x := rfl

@[simp, grind =] theorem swap_swap : T.swap.swap = T := rfl

@[simp, grind =] theorem reflectXMesh_N : T.reflectXMesh.N = T.N := rfl

@[simp, grind =] theorem reflectYMesh_N : T.reflectYMesh.N = T.N := rfl

@[simp, grind =] theorem subnodeX_zero (k i : ℕ) : T.subnodeX k i 0 = T.x i := by
  simp [subnodeX_def]

@[simp, grind =] theorem subnodeY_zero (k j : ℕ) : T.subnodeY k j 0 = T.y j := by
  simp [subnodeY_def]

@[simp, grind =] theorem subnodeX_self {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    T.subnodeX k i k = T.x (i + 1) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [subnodeX_def, div_self hk0, one_mul, hx_def, add_sub_cancel]

@[simp, grind =] theorem subnodeY_self {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    T.subnodeY k j k = T.y (j + 1) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [subnodeY_def, div_self hk0, one_mul, hy_def, add_sub_cancel]

theorem rect_eq_rectSet (i j : ℕ) :
    T.rect i j = rectSet (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1)) := by
  rw [rect_def, rectSet_def]

theorem openRect_eq_openRectSet (i j : ℕ) :
    T.openRect i j = openRectSet (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1)) := by
  rw [openRect_def, openRectSet_def]

theorem subRect_eq_rectSet (i₁ i₂ j₁ j₂ : ℕ) :
    T.subRect i₁ i₂ j₁ j₂ = rectSet (T.x i₁) (T.x i₂) (T.y j₁) (T.y j₂) := by
  rw [subRect_def, rectSet_def]

theorem measurableSet_rect (i j : ℕ) : MeasurableSet (T.rect i j) := by
  rw [rect_eq_rectSet]; exact measurableSet_rectSet _ _ _ _

theorem isCompact_rect (i j : ℕ) : IsCompact (T.rect i j) := by
  rw [rect_eq_rectSet]; exact isCompact_rectSet _ _ _ _

theorem isClosed_rect (i j : ℕ) : IsClosed (T.rect i j) := (T.isCompact_rect i j).isClosed

theorem measurableSet_subRect (i₁ i₂ j₁ j₂ : ℕ) : MeasurableSet (T.subRect i₁ i₂ j₁ j₂) := by
  rw [subRect_eq_rectSet]; exact measurableSet_rectSet _ _ _ _

theorem rect_ae_eq_openRect (i j : ℕ) : T.rect i j =ᵐ[volume] T.openRect i j := by
  rw [rect_eq_rectSet, openRect_eq_openRectSet]; exact rectSet_ae_eq_openRectSet _ _ _ _

/-- A tensor-product mesh `T` is regular on `[0, 1]²` when `0 < T.N`, the coordinate sequences
`T.x` and `T.y` are strictly increasing on `Set.Iic T.N`, and `0, 1` are the mesh endpoints. -/
def IsRegular (T : TensorMesh) : Prop :=
  0 < T.N ∧ StrictMonoOn T.x (Set.Iic T.N) ∧ StrictMonoOn T.y (Set.Iic T.N) ∧
    T.x 0 = 0 ∧ T.x T.N = 1 ∧ T.y 0 = 0 ∧ T.y T.N = 1

theorem isRegular_iff :
    T.IsRegular ↔
      0 < T.N ∧ StrictMonoOn T.x (Set.Iic T.N) ∧ StrictMonoOn T.y (Set.Iic T.N) ∧
        T.x 0 = 0 ∧ T.x T.N = 1 ∧ T.y 0 = 0 ∧ T.y T.N = 1 := Iff.rfl

@[grind =] theorem isRegular_swap_iff : T.swap.IsRegular ↔ T.IsRegular := by
  simp only [isRegular_iff, swap_N, swap_x, swap_y]; tauto

/-- Uniform `N × N` tensor-product mesh on `[0, 1]²`. -/
def uniformMesh (N : ℕ) : TensorMesh :=
  ⟨N, fun i ↦ (i : ℝ) / (N : ℝ), fun j ↦ (j : ℝ) / (N : ℝ)⟩

theorem uniformMesh_def (N : ℕ) :
    uniformMesh N = ⟨N, fun i ↦ (i : ℝ) / (N : ℝ), fun j ↦ (j : ℝ) / (N : ℝ)⟩ := rfl

/-- For `0 < N`, `uniformMesh N` is a regular tensor-product mesh. -/
theorem isRegular_uniformMesh {N : ℕ} (hN : 0 < N) : (uniformMesh N).IsRegular := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsm : StrictMonoOn (fun i : ℕ ↦ (i : ℝ) / (N : ℝ)) (Set.Iic N) :=
    fun _ _ _ _ hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hNr
  rw [uniformMesh_def, isRegular_iff]
  refine ⟨hN, hsm, hsm, ?_, ?_, ?_, ?_⟩ <;> simp [hNr.ne']

end MeshBasics

section RegularProperties

variable {T : TensorMesh}

theorem IsRegular.pos (hT : T.IsRegular) : 0 < T.N := hT.1

theorem IsRegular.hx_pos (hT : T.IsRegular) {i : ℕ} (hi : i < T.N) : 0 < T.hx i :=
  sub_pos.mpr (hT.2.1 (Nat.le_of_lt hi) hi (Nat.lt_succ_self i))

theorem IsRegular.hy_pos (hT : T.IsRegular) {j : ℕ} (hj : j < T.N) : 0 < T.hy j :=
  sub_pos.mpr (hT.2.2.1 (Nat.le_of_lt hj) hj (Nat.lt_succ_self j))

theorem IsRegular.x_le_x (hT : T.IsRegular) {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (hi₂ : i₂ ≤ T.N) :
    T.x i₁ ≤ T.x i₂ :=
  hT.2.1.monotoneOn (h12.trans hi₂) hi₂ h12

theorem IsRegular.y_le_y (hT : T.IsRegular) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (hj₂ : j₂ ≤ T.N) :
    T.y j₁ ≤ T.y j₂ :=
  hT.2.2.1.monotoneOn (h12.trans hj₂) hj₂ h12

theorem IsRegular.x_lt_x (hT : T.IsRegular) {i₁ i₂ : ℕ} (h12 : i₁ < i₂) (hi₂ : i₂ ≤ T.N) :
    T.x i₁ < T.x i₂ :=
  hT.2.1 (h12.le.trans hi₂) hi₂ h12

theorem IsRegular.y_lt_y (hT : T.IsRegular) {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (hj₂ : j₂ ≤ T.N) :
    T.y j₁ < T.y j₂ :=
  hT.2.2.1 (h12.le.trans hj₂) hj₂ h12

theorem IsRegular.x_mem_Icc (hT : T.IsRegular) {i : ℕ} (hi : i ≤ T.N) :
    T.x i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hT.2.2.2.1 ▸ hT.x_le_x (Nat.zero_le i) hi, hT.2.2.2.2.1 ▸ hT.x_le_x hi le_rfl⟩

theorem IsRegular.y_mem_Icc (hT : T.IsRegular) {j : ℕ} (hj : j ≤ T.N) :
    T.y j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hT.2.2.2.2.2.1 ▸ hT.y_le_y (Nat.zero_le j) hj, hT.2.2.2.2.2.2 ▸ hT.y_le_y hj le_rfl⟩

theorem IsRegular.rect_subset_unitSquareClosed (hT : T.IsRegular) {i j : ℕ}
    (hi : i < T.N) (hj : j < T.N) : T.rect i j ⊆ unitSquareClosed := by
  have hx0 := (hT.x_mem_Icc hi.le).1; have hx1 := (hT.x_mem_Icc hi).2
  have hy0 := (hT.y_mem_Icc hj.le).1; have hy1 := (hT.y_mem_Icc hj).2
  intro p hp
  rw [T.rect_eq_rectSet, mem_rectSet_iff] at hp
  rw [mem_unitSquareClosed_iff]
  exact ⟨hx0.trans hp.1, hp.2.1.trans hx1, hy0.trans hp.2.2.1, hp.2.2.2.trans hy1⟩

theorem IsRegular.subRect_subset_unitSquareClosed (hT : T.IsRegular) {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ ≤ T.N) (hi₂ : i₂ ≤ T.N) (hj₁ : j₁ ≤ T.N) (hj₂ : j₂ ≤ T.N) :
    T.subRect i₁ i₂ j₁ j₂ ⊆ unitSquareClosed := by
  have hx0 := (hT.x_mem_Icc hi₁).1; have hx1 := (hT.x_mem_Icc hi₂).2
  have hy0 := (hT.y_mem_Icc hj₁).1; have hy1 := (hT.y_mem_Icc hj₂).2
  intro p hp
  rw [T.subRect_eq_rectSet, mem_rectSet_iff] at hp
  rw [mem_unitSquareClosed_iff]
  exact ⟨hx0.trans hp.1, hp.2.1.trans hx1, hy0.trans hp.2.2.1, hp.2.2.2.trans hy1⟩

theorem IsRegular.sum_hx_eq_one (hT : T.IsRegular) : ∑ i ∈ Finset.range T.N, T.hx i = 1 := by
  simp only [hx_def, Finset.sum_range_sub, hT.2.2.2.1, hT.2.2.2.2.1, sub_zero]

theorem IsRegular.sum_hy_eq_one (hT : T.IsRegular) : ∑ j ∈ Finset.range T.N, T.hy j = 1 := by
  simp only [hy_def, Finset.sum_range_sub, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2, sub_zero]

theorem IsRegular.subnodeX_mem_Icc (hT : T.IsRegular) {k i s : ℕ} (hi : i < T.N) (hs : s ≤ k) :
    T.subnodeX k i s ∈ Set.Icc (0 : ℝ) 1 := by
  have hx0 := (hT.x_mem_Icc hi.le).1; have hx1 := (hT.x_mem_Icc hi).2
  have hxh := (hT.hx_pos hi).le
  rw [subnodeX_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : s = 0 := by omega
    subst this; simp [hx0, (hT.x_mem_Icc hi.le).2]
  · have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hq0 : 0 ≤ (s : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg s) hkr.le
    have hq1 : (s : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkr).mpr (Nat.cast_le.mpr hs)
    rw [hx_def] at *; exact ⟨by nlinarith, by nlinarith⟩

theorem IsRegular.subnodeY_mem_Icc (hT : T.IsRegular) {k j t : ℕ} (hj : j < T.N) (ht : t ≤ k) :
    T.subnodeY k j t ∈ Set.Icc (0 : ℝ) 1 := by
  have hswap : T.swap.IsRegular := (isRegular_swap_iff T).mpr hT
  simpa [swap_x, swap_y, subnodeX_def, subnodeY_def, hx_def, hy_def] using
    hswap.subnodeX_mem_Icc hj ht

theorem IsRegular.reflectXMesh (hT : T.IsRegular) : T.reflectXMesh.IsRegular := by
  rw [reflectXMesh_def, isRegular_iff]
  refine ⟨hT.pos, fun i₁ hi₁ i₂ hi₂ h12 ↦ ?_, hT.2.2.1, ?_, ?_, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2⟩
  · have hi1N : i₁ ≤ T.N := hi₁
    have hi2N : i₂ ≤ T.N := hi₂
    have hlt : T.x (T.N - i₂) < T.x (T.N - i₁) := hT.x_lt_x (by omega) (by omega)
    linarith
  · simp [hT.2.2.2.2.1]
  · simp [hT.2.2.2.1]

theorem IsRegular.reflectYMesh (hT : T.IsRegular) : T.reflectYMesh.IsRegular := by
  rw [reflectYMesh_def, isRegular_iff]
  refine ⟨hT.pos, hT.2.1, fun j₁ hj₁ j₂ hj₂ h12 ↦ ?_, hT.2.2.2.1, hT.2.2.2.2.1, ?_, ?_⟩
  · have hj1N : j₁ ≤ T.N := hj₁
    have hj2N : j₂ ≤ T.N := hj₂
    have hlt : T.y (T.N - j₂) < T.y (T.N - j₁) := hT.y_lt_y (by omega) (by omega)
    linarith
  · simp [hT.2.2.2.2.2.2]
  · simp [hT.2.2.2.2.2.1]

end RegularProperties

/-! ### 2. Cellwise Domain Decomposition and Set-Integral Splitting -/

section CellwiseSplitting

private lemma mono_of_succ_le {f : ℕ → ℝ} {a b : ℕ}
    (hf : ∀ i ∈ Finset.Ico a b, f i ≤ f (i + 1)) {u v : ℕ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) : f u ≤ f v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hstep := ih (by omega) (by omega)
    exact hstep.trans (hf (u + d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))

/-- Partition of a closed 1D interval `[f a, f b]` (`a < b`) into the union of adjacent
subintervals `[f i, f (i + 1)]` for a nondecreasing sequence `f` on `[a, b]`. -/
lemma Icc_eq_biUnion_Icc {f : ℕ → ℝ} {a b : ℕ} (hab : a < b)
    (hf : ∀ i ∈ Finset.Ico a b, f i ≤ f (i + 1)) :
    Set.Icc (f a) (f b) = ⋃ i ∈ Finset.Ico a b, Set.Icc (f i) (f (i + 1)) := by
  ext x
  simp only [Set.mem_Icc, Set.mem_iUnion, Finset.mem_Ico]
  constructor
  · rintro ⟨hax, hxb⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab.le
    induction d generalizing a with
    | zero => omega
    | succ d ih =>
      rcases d with _ | d
      · refine ⟨a, ⟨le_rfl, by omega⟩, hax, ?_⟩
        rw [show a + 1 = b by omega]; exact hxb
      · by_cases hxmid : x ≤ f (a + 1)
        · exact ⟨a, ⟨le_rfl, hab⟩, hax, hxmid⟩
        · have hxge : f (a + 1) ≤ x := (not_le.mp hxmid).le
          have hf' : ∀ i ∈ Finset.Ico (a + 1) b, f i ≤ f (i + 1) :=
            fun i hi ↦ hf i (Finset.mem_Ico.mpr ⟨by linarith [(Finset.mem_Ico.mp hi).1],
              (Finset.mem_Ico.mp hi).2⟩)
          obtain ⟨i, hi, hix1, hix2⟩ := ih (by omega) hf' hxge (by omega)
          exact ⟨i, ⟨by omega, hi.2⟩, hix1, hix2⟩
  · rintro ⟨i, ⟨hai, hib⟩, hix1, hix2⟩
    exact ⟨(mono_of_succ_le hf le_rfl hai hib.le).trans hix1,
      hix2.trans (mono_of_succ_le hf (by omega) hib le_rfl)⟩

/-- Decomposition of `T.subRect i₁ i₂ j₁ j₂` (`i₁ < i₂ ≤ T.N`, `j₁ < j₂ ≤ T.N`) into the
finite union of closed mesh cells `T.rect m n`. -/
theorem IsRegular.subRect_eq_biUnion_rect {T : TensorMesh} (hT : T.IsRegular)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ < i₂) (hi₂ : i₂ ≤ T.N) (hj : j₁ < j₂) (hj₂ : j₂ ≤ T.N) :
    T.subRect i₁ i₂ j₁ j₂ =
      ⋃ q ∈ Finset.Ico i₁ i₂ ×ˢ Finset.Ico j₁ j₂, T.rect q.1 q.2 := by
  have hx : Set.Icc (T.x i₁) (T.x i₂) =
      ⋃ m ∈ Finset.Ico i₁ i₂, Set.Icc (T.x m) (T.x (m + 1)) :=
    Icc_eq_biUnion_Icc hi fun m hm ↦ by
      have := hT.hx_pos ((Finset.mem_Ico.mp hm).2.trans_le hi₂)
      linarith [T.hx_def m]
  have hy : Set.Icc (T.y j₁) (T.y j₂) =
      ⋃ n ∈ Finset.Ico j₁ j₂, Set.Icc (T.y n) (T.y (n + 1)) :=
    Icc_eq_biUnion_Icc hj fun n hn ↦ by
      have := hT.hy_pos ((Finset.mem_Ico.mp hn).2.trans_le hj₂)
      linarith [T.hy_def n]
  ext ⟨x, y⟩
  simp only [subRect_def, rect_def, Set.mem_prod, Set.mem_iUnion, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨hx0, hy0⟩
    have hx' : x ∈ ⋃ m ∈ Finset.Ico i₁ i₂, Set.Icc (T.x m) (T.x (m + 1)) := hx ▸ hx0
    have hy' : y ∈ ⋃ n ∈ Finset.Ico j₁ j₂, Set.Icc (T.y n) (T.y (n + 1)) := hy ▸ hy0
    simp only [Set.mem_iUnion] at hx' hy'
    rcases hx' with ⟨m, hm, hxm⟩; rcases hy' with ⟨n, hn, hyn⟩
    exact ⟨m, n, ⟨hm, hn⟩, hxm, hyn⟩
  · rintro ⟨m, n, ⟨hm, hn⟩, hxm, hyn⟩
    refine ⟨?_, ?_⟩
    · rw [hx]; exact Set.mem_iUnion₂.mpr ⟨m, hm, hxm⟩
    · rw [hy]; exact Set.mem_iUnion₂.mpr ⟨n, hn, hyn⟩

/-- Decomposition of `unitSquareClosed` into the union of all `T.rect m n` (`m, n < T.N`). -/
theorem IsRegular.unitSquareClosed_eq_biUnion_rect {T : TensorMesh} (hT : T.IsRegular) :
    unitSquareClosed =
      ⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.rect q.1 q.2 := by
  have hsub : T.subRect 0 T.N 0 T.N = unitSquareClosed := by
    rw [T.subRect_eq_rectSet, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2,
      rectSet_zero_one]
  rw [← hsub, hT.subRect_eq_biUnion_rect hT.pos le_rfl hT.pos le_rfl]
  simp only [Finset.range_eq_Ico]

/-- Distinct mesh cells `T.rect m₁ n₁` and `T.rect m₂ n₂` (`m₁, m₂, n₁, n₂ < T.N`) are
almost-everywhere disjoint under planar Lebesgue measure. -/
theorem IsRegular.aeDisjoint_rect {T : TensorMesh} (hT : T.IsRegular)
    {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : m₁ < T.N) (hn₁ : n₁ < T.N) (hm₂ : m₂ < T.N) (hn₂ : n₂ < T.N)
    (hne : (m₁, n₁) ≠ (m₂, n₂)) : AEDisjoint volume (T.rect m₁ n₁) (T.rect m₂ n₂) := by
  rw [T.rect_eq_rectSet, T.rect_eq_rectSet]
  rcases ne_or_eq m₁ m₂ with hm | rfl
  · rcases lt_or_gt_of_ne hm with hlt | hlt
    · exact aeDisjoint_rectSet_of_right_le_left (hT.x_le_x hlt hm₂.le)
    · exact (aeDisjoint_rectSet_of_right_le_left (hT.x_le_x hlt hm₁.le)).symm
  · have hn : n₁ ≠ n₂ := fun h ↦ hne (congrArg (m₁, ·) h)
    have hdis : AEDisjoint volume
        (rectSet (T.y n₁) (T.y (n₁ + 1)) (T.x m₁) (T.x (m₁ + 1)))
        (rectSet (T.y n₂) (T.y (n₂ + 1)) (T.x m₁) (T.x (m₁ + 1))) := by
      rcases lt_or_gt_of_ne hn with hlt | hlt
      · exact aeDisjoint_rectSet_of_right_le_left (hT.y_le_y hlt hn₂.le)
      · exact (aeDisjoint_rectSet_of_right_le_left (hT.y_le_y hlt hn₁.le)).symm
    have hmp := Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hqmp : QuasiMeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := by
      rw [Measure.volume_eq_prod]; exact hmp.quasiMeasurePreserving
    simpa [preimage_swap_rectSet] using hdis.preimage hqmp

private lemma setIntegral_biUnion_rect_finset {T : TensorMesh} (hT : T.IsRegular)
    (S : Finset (ℕ × ℕ)) (hS : ∀ q ∈ S, q.1 < T.N ∧ q.2 < T.N)
    {f : ℝ × ℝ → ℝ} (hf : ∀ q ∈ S, IntegrableOn f (T.rect q.1 q.2)) :
    (∫ p in ⋃ q ∈ S, T.rect q.1 q.2, f p) = ∑ q ∈ S, ∫ p in T.rect q.1 q.2, f p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha' := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ q ∈ S, q.1 < T.N ∧ q.2 < T.N :=
      fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hfS : ∀ q ∈ S, IntegrableOn f (T.rect q.1 q.2) :=
      fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)
    have hintS : IntegrableOn f (⋃ q ∈ S, T.rect q.1 q.2) :=
      integrableOn_finset_iUnion.mpr hfS
    have hdisj : AEDisjoint volume (T.rect a.1 a.2) (⋃ q ∈ S, T.rect q.1 q.2) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      refine measure_biUnion_null_iff S.countable_toSet |>.mpr fun q hq ↦ ?_
      have hq' := hS' q hq
      have hne : (a.1, a.2) ≠ (q.1, q.2) := fun heq ↦ ha (by
        have : a = q := Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
        exact this ▸ hq)
      exact (hT.aeDisjoint_rect ha'.1 ha'.2 hq'.1 hq'.2 hne).eq
    have hmeas : MeasurableSet (⋃ q ∈ S, T.rect q.1 q.2) :=
      Finset.measurableSet_biUnion S fun q _ ↦ T.measurableSet_rect q.1 q.2
    rw [Finset.set_biUnion_insert,
      setIntegral_union₀ hdisj hmeas.nullMeasurableSet (hf a (Finset.mem_insert_self a S)) hintS,
      Finset.sum_insert ha, ih hS' hfS]

/-- Cellwise splitting of a Bochner set integral over `T.subRect i₁ i₂ j₁ j₂`. -/
theorem IsRegular.setIntegral_subRect_eq_sum {T : TensorMesh} (hT : T.IsRegular)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hi₂ : i₂ ≤ T.N) (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ T.N)
    {f : ℝ × ℝ → ℝ}
    (hf : ∀ m ∈ Finset.Ico i₁ i₂, ∀ n ∈ Finset.Ico j₁ j₂, IntegrableOn f (T.rect m n)) :
    (∫ p in T.subRect i₁ i₂ j₁ j₂, f p) =
      ∑ m ∈ Finset.Ico i₁ i₂, ∑ n ∈ Finset.Ico j₁ j₂, ∫ p in T.rect m n, f p := by
  by_cases hlt : i₁ < i₂ ∧ j₁ < j₂
  · rw [hT.subRect_eq_biUnion_rect hlt.1 hi₂ hlt.2 hj₂,
      setIntegral_biUnion_rect_finset hT (Finset.Ico i₁ i₂ ×ˢ Finset.Ico j₁ j₂)
        (fun q hq ↦ ⟨(Finset.mem_Ico.mp (Finset.mem_product.mp hq).1).2.trans_le hi₂,
          (Finset.mem_Ico.mp (Finset.mem_product.mp hq).2).2.trans_le hj₂⟩)
        (fun q hq ↦ hf q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2),
      Finset.sum_product]
  · have hzero : volume (T.subRect i₁ i₂ j₁ j₂) = 0 := by
      rw [T.subRect_def, Measure.volume_eq_prod, Measure.prod_prod]
      rcases not_and_or.mp hlt with hxi | hyj
      · have : i₁ = i₂ := Nat.le_antisymm hi (not_lt.mp hxi)
        subst this; simp
      · have : j₁ = j₂ := Nat.le_antisymm hj (not_lt.mp hyj)
        subst this; simp
    have hsum0 : ∑ m ∈ Finset.Ico i₁ i₂, ∑ n ∈ Finset.Ico j₁ j₂, ∫ p in T.rect m n, f p = 0 := by
      rcases not_and_or.mp hlt with hxi | hyj
      · have : i₁ = i₂ := Nat.le_antisymm hi (not_lt.mp hxi)
        subst this; simp
      · have : j₁ = j₂ := Nat.le_antisymm hj (not_lt.mp hyj)
        subst this; simp
    rw [setIntegral_measure_zero f hzero, hsum0]

/-- Cellwise splitting of `l2InnerOn (T.subRect i₁ i₂ j₁ j₂) u v`. -/
theorem IsRegular.l2InnerOn_subRect_eq_sum {T : TensorMesh} (hT : T.IsRegular)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hi₂ : i₂ ≤ T.N) (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ T.N)
    {u v : ℝ × ℝ → ℝ}
    (huv : ∀ m ∈ Finset.Ico i₁ i₂, ∀ n ∈ Finset.Ico j₁ j₂,
      IntegrableOn (fun p ↦ u p * v p) (T.rect m n)) :
    l2InnerOn (T.subRect i₁ i₂ j₁ j₂) u v =
      ∑ m ∈ Finset.Ico i₁ i₂, ∑ n ∈ Finset.Ico j₁ j₂, l2InnerOn (T.rect m n) u v :=
  hT.setIntegral_subRect_eq_sum hi hi₂ hj hj₂ huv

/-- Cellwise splitting of `l2NormSqOn (T.subRect i₁ i₂ j₁ j₂) u`. -/
theorem IsRegular.l2NormSqOn_subRect_eq_sum {T : TensorMesh} (hT : T.IsRegular)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hi₂ : i₂ ≤ T.N) (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ T.N)
    {u : ℝ × ℝ → ℝ}
    (hu : ∀ m ∈ Finset.Ico i₁ i₂, ∀ n ∈ Finset.Ico j₁ j₂,
      IntegrableOn (fun p ↦ u p ^ 2) (T.rect m n)) :
    l2NormSqOn (T.subRect i₁ i₂ j₁ j₂) u =
      ∑ m ∈ Finset.Ico i₁ i₂, ∑ n ∈ Finset.Ico j₁ j₂, l2NormSqOn (T.rect m n) u :=
  hT.setIntegral_subRect_eq_sum hi hi₂ hj hj₂ hu

/-- Cellwise splitting of `h1SeminormSqOn (T.subRect i₁ i₂ j₁ j₂) u`. -/
theorem IsRegular.h1SeminormSqOn_subRect_eq_sum {T : TensorMesh} (hT : T.IsRegular)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hi₂ : i₂ ≤ T.N) (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ T.N)
    {u : ℝ × ℝ → ℝ}
    (hux : ∀ m ∈ Finset.Ico i₁ i₂, ∀ n ∈ Finset.Ico j₁ j₂,
      IntegrableOn (fun p ↦ partialDerivX u p ^ 2) (T.rect m n))
    (huy : ∀ m ∈ Finset.Ico i₁ i₂, ∀ n ∈ Finset.Ico j₁ j₂,
      IntegrableOn (fun p ↦ partialDerivY u p ^ 2) (T.rect m n)) :
    h1SeminormSqOn (T.subRect i₁ i₂ j₁ j₂) u =
      ∑ m ∈ Finset.Ico i₁ i₂, ∑ n ∈ Finset.Ico j₁ j₂, h1SeminormSqOn (T.rect m n) u := by
  simp only [h1SeminormSqOn_def]
  rw [hT.l2NormSqOn_subRect_eq_sum hi hi₂ hj hj₂ hux,
    hT.l2NormSqOn_subRect_eq_sum hi hi₂ hj hj₂ huy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ (Finset.sum_add_distrib).symm

/-- Cellwise splitting of `energyNormSqOn ε (T.subRect i₁ i₂ j₁ j₂) u`. -/
theorem IsRegular.energyNormSqOn_subRect_eq_sum {T : TensorMesh} (hT : T.IsRegular)
    (ε : ℝ) {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hi₂ : i₂ ≤ T.N) (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ T.N)
    {u : ℝ × ℝ → ℝ}
    (hu : ∀ m ∈ Finset.Ico i₁ i₂, ∀ n ∈ Finset.Ico j₁ j₂,
      IntegrableOn (fun p ↦ u p ^ 2) (T.rect m n))
    (hux : ∀ m ∈ Finset.Ico i₁ i₂, ∀ n ∈ Finset.Ico j₁ j₂,
      IntegrableOn (fun p ↦ partialDerivX u p ^ 2) (T.rect m n))
    (huy : ∀ m ∈ Finset.Ico i₁ i₂, ∀ n ∈ Finset.Ico j₁ j₂,
      IntegrableOn (fun p ↦ partialDerivY u p ^ 2) (T.rect m n)) :
    energyNormSqOn ε (T.subRect i₁ i₂ j₁ j₂) u =
      ∑ m ∈ Finset.Ico i₁ i₂, ∑ n ∈ Finset.Ico j₁ j₂, energyNormSqOn ε (T.rect m n) u := by
  simp only [energyNormSqOn_def]
  rw [hT.h1SeminormSqOn_subRect_eq_sum hi hi₂ hj hj₂ hux huy,
    hT.l2NormSqOn_subRect_eq_sum hi hi₂ hj hj₂ hu, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Cellwise splitting of a Bochner set integral over `unitSquareOpen`. -/
theorem IsRegular.setIntegral_unitSquareOpen_eq_sum {T : TensorMesh} (hT : T.IsRegular)
    {f : ℝ × ℝ → ℝ}
    (hf : ∀ m < T.N, ∀ n < T.N, IntegrableOn f (T.rect m n)) :
    (∫ p in unitSquareOpen, f p) =
      ∑ m ∈ Finset.range T.N, ∑ n ∈ Finset.range T.N, ∫ p in T.rect m n, f p := by
  have hsub : T.subRect 0 T.N 0 T.N = unitSquareClosed := by
    rw [T.subRect_eq_rectSet, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2,
      rectSet_zero_one]
  rw [setIntegral_congr_set unitSquareOpen_ae_eq_unitSquareClosed, ← hsub]
  simp only [Finset.range_eq_Ico]
  exact hT.setIntegral_subRect_eq_sum (Nat.zero_le _) le_rfl (Nat.zero_le _) le_rfl
    fun m hm n hn ↦ hf m (Finset.mem_Ico.mp hm).2 n (Finset.mem_Ico.mp hn).2

/-- Cellwise splitting of `l2Inner u v` over all mesh cells `T.rect m n`. -/
theorem IsRegular.l2Inner_eq_sum_cells {T : TensorMesh} (hT : T.IsRegular) {u v : ℝ × ℝ → ℝ}
    (huv : ∀ m < T.N, ∀ n < T.N, IntegrableOn (fun p ↦ u p * v p) (T.rect m n)) :
    l2Inner u v = ∑ m ∈ Finset.range T.N, ∑ n ∈ Finset.range T.N, l2InnerOn (T.rect m n) u v :=
  hT.setIntegral_unitSquareOpen_eq_sum huv

/-- Cellwise splitting of `l2NormSq u` over all mesh cells `T.rect m n`. -/
theorem IsRegular.l2NormSq_eq_sum_cells {T : TensorMesh} (hT : T.IsRegular) {u : ℝ × ℝ → ℝ}
    (hu : ∀ m < T.N, ∀ n < T.N, IntegrableOn (fun p ↦ u p ^ 2) (T.rect m n)) :
    l2NormSq u = ∑ m ∈ Finset.range T.N, ∑ n ∈ Finset.range T.N, l2NormSqOn (T.rect m n) u :=
  hT.setIntegral_unitSquareOpen_eq_sum hu

/-- Cellwise splitting of `h1SeminormSq u` over all mesh cells `T.rect m n`. -/
theorem IsRegular.h1SeminormSq_eq_sum_cells {T : TensorMesh} (hT : T.IsRegular) {u : ℝ × ℝ → ℝ}
    (hux : ∀ m < T.N, ∀ n < T.N, IntegrableOn (fun p ↦ partialDerivX u p ^ 2) (T.rect m n))
    (huy : ∀ m < T.N, ∀ n < T.N, IntegrableOn (fun p ↦ partialDerivY u p ^ 2) (T.rect m n)) :
    h1SeminormSq u =
      ∑ m ∈ Finset.range T.N, ∑ n ∈ Finset.range T.N, h1SeminormSqOn (T.rect m n) u := by
  simp only [h1SeminormSq_def, h1SeminormSqOn_def]
  rw [show l2NormSqOn unitSquareOpen (partialDerivX u) = l2NormSq (partialDerivX u) from rfl,
    show l2NormSqOn unitSquareOpen (partialDerivY u) = l2NormSq (partialDerivY u) from rfl,
    hT.l2NormSq_eq_sum_cells hux, hT.l2NormSq_eq_sum_cells huy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ (Finset.sum_add_distrib).symm

/-- Cellwise splitting of `energyNormSq ε u` over all mesh cells `T.rect m n`. -/
theorem IsRegular.energyNormSq_eq_sum_cells {T : TensorMesh} (hT : T.IsRegular) (ε : ℝ)
    {u : ℝ × ℝ → ℝ}
    (hu : ∀ m < T.N, ∀ n < T.N, IntegrableOn (fun p ↦ u p ^ 2) (T.rect m n))
    (hux : ∀ m < T.N, ∀ n < T.N, IntegrableOn (fun p ↦ partialDerivX u p ^ 2) (T.rect m n))
    (huy : ∀ m < T.N, ∀ n < T.N, IntegrableOn (fun p ↦ partialDerivY u p ^ 2) (T.rect m n)) :
    energyNormSq ε u =
      ∑ m ∈ Finset.range T.N, ∑ n ∈ Finset.range T.N, energyNormSqOn ε (T.rect m n) u := by
  simp only [energyNormSq_def, energyNormSqOn_def]
  rw [show h1SeminormSqOn unitSquareOpen u = h1SeminormSq u from rfl,
    show l2NormSqOn unitSquareOpen u = l2NormSq u from rfl,
    hT.h1SeminormSq_eq_sum_cells hux huy, hT.l2NormSq_eq_sum_cells hu,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Decomposition of `l2NormSq u` into `T.subRect i₁ i₂ j₁ j₂` and its complement in
`unitSquareOpen`. -/
theorem IsRegular.l2NormSq_eq_subRect_add_compl {T : TensorMesh} (hT : T.IsRegular)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hi₂ : i₂ ≤ T.N) (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ T.N)
    {u : ℝ × ℝ → ℝ} (hu : IntegrableOn (fun p ↦ u p ^ 2) unitSquareOpen) :
    l2NormSq u = l2NormSqOn (T.subRect i₁ i₂ j₁ j₂) u +
      l2NormSqOn (unitSquareOpen \ T.subRect i₁ i₂ j₁ j₂) u := by
  have hsub : T.subRect i₁ i₂ j₁ j₂ ⊆ unitSquareClosed :=
    hT.subRect_subset_unitSquareClosed (hi.trans hi₂) hi₂ (hj.trans hj₂) hj₂
  have hsub_ae : T.subRect i₁ i₂ j₁ j₂ ≤ᵐ[volume] unitSquareOpen :=
    (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty])).trans
      unitSquareOpen_ae_eq_unitSquareClosed.symm.subset
  have hsplit := integral_inter_add_sdiff (μ := volume) (s := unitSquareOpen)
    (T.measurableSet_subRect i₁ i₂ j₁ j₂) hu
  have hinter : unitSquareOpen ∩ T.subRect i₁ i₂ j₁ j₂ =ᵐ[volume] T.subRect i₁ i₂ j₁ j₂ := by
    refine Filter.EventuallySubset.antisymm (ae_subset.mpr ?_) ?_
    · rw [Set.sdiff_eq_empty.mpr Set.inter_subset_right, measure_empty]
    · exact ae_subset.mpr (by
        have h : T.subRect i₁ i₂ j₁ j₂ \ (unitSquareOpen ∩ T.subRect i₁ i₂ j₁ j₂) ⊆
            T.subRect i₁ i₂ j₁ j₂ \ unitSquareOpen := fun p hp ↦ ⟨hp.1, fun ho ↦ hp.2 ⟨ho, hp.1⟩⟩
        exact measure_mono_null h (ae_subset.mp hsub_ae))
  rw [l2NormSq_def, l2NormSqOn_def, ← hsplit, l2NormSqOn_def, l2NormSqOn_def,
    setIntegral_congr_set hinter]

/-- Horizontal two-strip splitting of `∫ p in unitSquareOpen, f p` at mesh line `T.x i₀`. -/
theorem IsRegular.setIntegral_unitSquareOpen_eq_stripX_split {T : TensorMesh} (hT : T.IsRegular)
    {i₀ : ℕ} (hi₀ : i₀ ≤ T.N) {f : ℝ × ℝ → ℝ}
    (hf : ∀ m < T.N, ∀ n < T.N, IntegrableOn f (T.rect m n)) :
    (∫ p in unitSquareOpen, f p) =
      (∫ p in T.subRect 0 i₀ 0 T.N, f p) + (∫ p in T.subRect i₀ T.N 0 T.N, f p) := by
  rw [hT.setIntegral_unitSquareOpen_eq_sum hf,
    hT.setIntegral_subRect_eq_sum (Nat.zero_le _) hi₀ (Nat.zero_le _) le_rfl
      (fun m hm n hn ↦ hf m ((Finset.mem_Ico.mp hm).2.trans_le hi₀) n (Finset.mem_Ico.mp hn).2),
    hT.setIntegral_subRect_eq_sum hi₀ le_rfl (Nat.zero_le _) le_rfl
      (fun m hm n hn ↦ hf m (Finset.mem_Ico.mp hm).2 n (Finset.mem_Ico.mp hn).2)]
  simp only [Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le i₀) hi₀]

/-- Three-piece corner splitting of `∫ p in unitSquareOpen, f p` at `(i₀, j₀)`:
`[0, x_{i₀}] × [0, y_{j₀}]` + `[0, x_{i₀}] × [y_{j₀}, 1]` + `[x_{i₀}, 1] × [0, 1]`. -/
theorem IsRegular.setIntegral_unitSquareOpen_eq_corner_split {T : TensorMesh} (hT : T.IsRegular)
    {i₀ j₀ : ℕ} (hi₀ : i₀ ≤ T.N) (hj₀ : j₀ ≤ T.N) {f : ℝ × ℝ → ℝ}
    (hf : ∀ m < T.N, ∀ n < T.N, IntegrableOn f (T.rect m n)) :
    (∫ p in unitSquareOpen, f p) =
      (∫ p in T.subRect 0 i₀ 0 j₀, f p) + (∫ p in T.subRect 0 i₀ j₀ T.N, f p) +
        (∫ p in T.subRect i₀ T.N 0 T.N, f p) := by
  rw [hT.setIntegral_unitSquareOpen_eq_stripX_split hi₀ hf,
    hT.setIntegral_subRect_eq_sum (Nat.zero_le _) hi₀ (Nat.zero_le _) le_rfl
      (fun m hm n hn ↦ hf m ((Finset.mem_Ico.mp hm).2.trans_le hi₀) n (Finset.mem_Ico.mp hn).2),
    hT.setIntegral_subRect_eq_sum (Nat.zero_le _) hi₀ (Nat.zero_le _) hj₀
      (fun m hm n hn ↦ hf m ((Finset.mem_Ico.mp hm).2.trans_le hi₀) n
        ((Finset.mem_Ico.mp hn).2.trans_le hj₀)),
    hT.setIntegral_subRect_eq_sum (Nat.zero_le _) hi₀ hj₀ le_rfl
      (fun m hm n hn ↦ hf m ((Finset.mem_Ico.mp hm).2.trans_le hi₀) n (Finset.mem_Ico.mp hn).2),
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact (Finset.sum_Ico_consecutive _ (Nat.zero_le j₀) hj₀).symm

/-- Four-strip `x`-direction splitting of `∫ p in unitSquareOpen, f p` at `0 ≤ i₁ ≤ i₂ ≤ i₃ ≤ T.N`.
-/
theorem IsRegular.setIntegral_unitSquareOpen_eq_four_stripsX {T : TensorMesh} (hT : T.IsRegular)
    {i₁ i₂ i₃ : ℕ} (h1 : i₁ ≤ i₂) (h2 : i₂ ≤ i₃) (h3 : i₃ ≤ T.N) {f : ℝ × ℝ → ℝ}
    (hf : ∀ m < T.N, ∀ n < T.N, IntegrableOn f (T.rect m n)) :
    (∫ p in unitSquareOpen, f p) =
      (∫ p in T.subRect 0 i₁ 0 T.N, f p) + (∫ p in T.subRect i₁ i₂ 0 T.N, f p) +
        (∫ p in T.subRect i₂ i₃ 0 T.N, f p) + (∫ p in T.subRect i₃ T.N 0 T.N, f p) := by
  let S : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Ico 0 T.N, ∫ p in T.rect m n, f p
  rw [hT.setIntegral_unitSquareOpen_eq_sum hf,
    hT.setIntegral_subRect_eq_sum (Nat.zero_le _) (h1.trans (h2.trans h3)) (Nat.zero_le _) le_rfl
      (fun m hm n hn ↦ hf m ((Finset.mem_Ico.mp hm).2.trans_le (h1.trans (h2.trans h3)))
        n (Finset.mem_Ico.mp hn).2),
    hT.setIntegral_subRect_eq_sum h1 (h2.trans h3) (Nat.zero_le _) le_rfl
      (fun m hm n hn ↦ hf m ((Finset.mem_Ico.mp hm).2.trans_le (h2.trans h3))
        n (Finset.mem_Ico.mp hn).2),
    hT.setIntegral_subRect_eq_sum h2 h3 (Nat.zero_le _) le_rfl
      (fun m hm n hn ↦ hf m ((Finset.mem_Ico.mp hm).2.trans_le h3)
        n (Finset.mem_Ico.mp hn).2),
    hT.setIntegral_subRect_eq_sum h3 le_rfl (Nat.zero_le _) le_rfl
      (fun m hm n hn ↦ hf m (Finset.mem_Ico.mp hm).2 n (Finset.mem_Ico.mp hn).2)]
  simp only [Finset.range_eq_Ico]
  change ∑ m ∈ Finset.Ico 0 T.N, S m =
    ((∑ m ∈ Finset.Ico 0 i₁, S m + ∑ m ∈ Finset.Ico i₁ i₂, S m) +
      ∑ m ∈ Finset.Ico i₂ i₃, S m) + ∑ m ∈ Finset.Ico i₃ T.N, S m
  rw [Finset.sum_Ico_consecutive S (Nat.zero_le i₁) h1,
    Finset.sum_Ico_consecutive S (Nat.zero_le i₂) h2,
    Finset.sum_Ico_consecutive S (Nat.zero_le i₃) h3]

end CellwiseSplitting

end TensorMesh

/-! ### 3. Piecewise Function Spaces and Conforming Finite Element Space $V^N$ -/

section PiecewiseSpaces

/-- Homogeneous Dirichlet boundary condition: `u` vanishes everywhere on `unitSquareBoundary`. -/
def VanishesOnBoundary (u : ℝ × ℝ → ℝ) : Prop := ∀ p ∈ unitSquareBoundary, u p = 0

theorem vanishesOnBoundary_iff (u : ℝ × ℝ → ℝ) :
    VanishesOnBoundary u ↔ ∀ p ∈ unitSquareBoundary, u p = 0 := Iff.rfl

theorem vanishesOnBoundary_zero : VanishesOnBoundary 0 := fun _ _ ↦ rfl

theorem VanishesOnBoundary.add {u v : ℝ × ℝ → ℝ} (hu : VanishesOnBoundary u)
    (hv : VanishesOnBoundary v) : VanishesOnBoundary (u + v) :=
  fun p hp ↦ by simp [hu p hp, hv p hp]

theorem VanishesOnBoundary.sub {u v : ℝ × ℝ → ℝ} (hu : VanishesOnBoundary u)
    (hv : VanishesOnBoundary v) : VanishesOnBoundary (u - v) :=
  fun p hp ↦ by simp [hu p hp, hv p hp]

theorem VanishesOnBoundary.neg {u : ℝ × ℝ → ℝ} (hu : VanishesOnBoundary u) :
    VanishesOnBoundary (-u) := fun p hp ↦ by simp [hu p hp]

theorem VanishesOnBoundary.const_mul (c : ℝ) {u : ℝ × ℝ → ℝ} (hu : VanishesOnBoundary u) :
    VanishesOnBoundary (fun p ↦ c * u p) := fun p hp ↦ by simp [hu p hp]

namespace TensorMesh

/-- `u : ℝ × ℝ → ℝ` is continuous on every closed cell `T.rect m n` (`m, n < T.N`). -/
def IsPiecewiseContinuous (T : TensorMesh) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ m < T.N, ∀ n < T.N, ContinuousOn u (T.rect m n)

/-- `u : ℝ × ℝ → ℝ` is globally continuous on `unitSquareClosed` and admits a global `C^1`
extension on every closed cell `T.rect m n` (`m, n < T.N`). -/
def IsPiecewiseC1 (T : TensorMesh) (u : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn u unitSquareClosed ∧
    ∀ m < T.N, ∀ n < T.N, HasC1ExtensionOn (T.rect m n) u

theorem isPiecewiseC1_iff (T : TensorMesh) (u : ℝ × ℝ → ℝ) :
    T.IsPiecewiseC1 u ↔
      ContinuousOn u unitSquareClosed ∧
        ∀ m < T.N, ∀ n < T.N, HasC1ExtensionOn (T.rect m n) u :=
  Iff.rfl

theorem IsPiecewiseC1.continuousOn_unitSquareClosed {T : TensorMesh} {u : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseC1 u) : ContinuousOn u unitSquareClosed := hu.1

theorem IsPiecewiseC1.isPiecewiseContinuous {T : TensorMesh} (hT : T.IsRegular)
    {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) : T.IsPiecewiseContinuous u :=
  fun _m hm _n hn ↦ hu.1.mono (hT.rect_subset_unitSquareClosed hm hn)

theorem isPiecewiseC1_zero (T : TensorMesh) : T.IsPiecewiseC1 0 :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ HasC1ExtensionOn.of_contDiff contDiff_const⟩

theorem IsPiecewiseC1.of_contDiff {T : TensorMesh} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    T.IsPiecewiseC1 u :=
  ⟨hu.continuous.continuousOn, fun _ _ _ _ ↦ HasC1ExtensionOn.of_contDiff hu⟩

theorem IsPiecewiseC1.add {T : TensorMesh} {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u)
    (hv : T.IsPiecewiseC1 v) : T.IsPiecewiseC1 (u + v) :=
  ⟨hu.1.add hv.1, fun m hm n hn ↦ (hu.2 m hm n hn).add (hv.2 m hm n hn)⟩

theorem IsPiecewiseC1.sub {T : TensorMesh} {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u)
    (hv : T.IsPiecewiseC1 v) : T.IsPiecewiseC1 (u - v) :=
  ⟨hu.1.sub hv.1, fun m hm n hn ↦ (hu.2 m hm n hn).sub (hv.2 m hm n hn)⟩

theorem IsPiecewiseC1.neg {T : TensorMesh} {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) :
    T.IsPiecewiseC1 (-u) :=
  ⟨hu.1.neg, fun m hm n hn ↦ (hu.2 m hm n hn).neg⟩

theorem IsPiecewiseC1.const_mul {T : TensorMesh} (c : ℝ) {u : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseC1 u) : T.IsPiecewiseC1 (fun p ↦ c * u p) :=
  ⟨continuousOn_const.mul hu.1, fun m hm n hn ↦ (hu.2 m hm n hn).const_mul c⟩

theorem IsPiecewiseC1.mul {T : TensorMesh} {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u)
    (hv : T.IsPiecewiseC1 v) : T.IsPiecewiseC1 (u * v) :=
  ⟨hu.1.mul hv.1, fun m hm n hn ↦ (hu.2 m hm n hn).mul (hv.2 m hm n hn)⟩

theorem IsPiecewiseC1.integrableOn_sq_rect {T : TensorMesh} (hT : T.IsRegular)
    {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) {m n : ℕ} (hm : m < T.N) (hn : n < T.N) :
    IntegrableOn (fun p ↦ u p ^ 2) (T.rect m n) :=
  ((hu.1.mono (hT.rect_subset_unitSquareClosed hm hn)).pow 2).integrableOn_compact
    (T.isCompact_rect m n)

theorem IsPiecewiseC1.integrableOn_sq_unitSquareOpen {T : TensorMesh} {u : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseC1 u) : IntegrableOn (fun p ↦ u p ^ 2) unitSquareOpen :=
  ((hu.1.pow 2).integrableOn_compact isCompact_unitSquareClosed).mono_set
    unitSquareOpen_subset_unitSquareClosed

theorem IsPiecewiseC1.integrableOn_partialDerivX_sq_rect {T : TensorMesh}
    {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) {m n : ℕ} (hm : m < T.N) (hn : n < T.N) :
    IntegrableOn (fun p ↦ partialDerivX u p ^ 2) (T.rect m n) := by
  rcases hu.2 m hm n hn with ⟨g, hg, hEq⟩
  have hg_int : IntegrableOn (fun p ↦ partialDerivX g p ^ 2) (T.openRect m n) :=
    ((((contDiff_partialDerivX (m := 0) hg).continuous.pow 2).continuousOn).integrableOn_compact
      (T.isCompact_rect m n)).mono_set (by
        rw [T.openRect_eq_openRectSet, T.rect_eq_rectSet]
        exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have heq_open : Set.EqOn (fun p ↦ partialDerivX g p ^ 2) (fun p ↦ partialDerivX u p ^ 2)
      (T.openRect m n) := fun p hp ↦ by
    rw [T.openRect_eq_openRectSet] at hp
    rw [T.rect_eq_rectSet] at hEq
    exact congrArg (· ^ 2) (partialDerivX_eq_of_hasC1ExtensionOn hEq hp).symm
  exact (hg_int.congr_fun heq_open (by
    rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _)).mono_set_ae
    (T.rect_ae_eq_openRect m n).subset

theorem IsPiecewiseC1.integrableOn_partialDerivY_sq_rect {T : TensorMesh}
    {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) {m n : ℕ} (hm : m < T.N) (hn : n < T.N) :
    IntegrableOn (fun p ↦ partialDerivY u p ^ 2) (T.rect m n) := by
  rcases hu.2 m hm n hn with ⟨g, hg, hEq⟩
  have hg_int : IntegrableOn (fun p ↦ partialDerivY g p ^ 2) (T.openRect m n) :=
    ((((contDiff_partialDerivY (m := 0) hg).continuous.pow 2).continuousOn).integrableOn_compact
      (T.isCompact_rect m n)).mono_set (by
        rw [T.openRect_eq_openRectSet, T.rect_eq_rectSet]
        exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have heq_open : Set.EqOn (fun p ↦ partialDerivY g p ^ 2) (fun p ↦ partialDerivY u p ^ 2)
      (T.openRect m n) := fun p hp ↦ by
    rw [T.openRect_eq_openRectSet] at hp
    rw [T.rect_eq_rectSet] at hEq
    exact congrArg (· ^ 2) (partialDerivY_eq_of_hasC1ExtensionOn hEq hp).symm
  exact (hg_int.congr_fun heq_open (by
    rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _)).mono_set_ae
    (T.rect_ae_eq_openRect m n).subset

theorem IsPiecewiseC1.integrableOn_partialDerivX_sq_unitSquareOpen {T : TensorMesh}
    (hT : T.IsRegular) {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) :
    IntegrableOn (fun p ↦ partialDerivX u p ^ 2) unitSquareOpen := by
  have hunion : IntegrableOn (fun p ↦ partialDerivX u p ^ 2)
      (⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.rect q.1 q.2) :=
    integrableOn_finset_iUnion.mpr fun q hq ↦
      hu.integrableOn_partialDerivX_sq_rect (Finset.mem_range.mp (Finset.mem_product.mp hq).1)
        (Finset.mem_range.mp (Finset.mem_product.mp hq).2)
  rw [← hT.unitSquareClosed_eq_biUnion_rect] at hunion
  exact hunion.mono_set unitSquareOpen_subset_unitSquareClosed

theorem IsPiecewiseC1.integrableOn_partialDerivY_sq_unitSquareOpen {T : TensorMesh}
    (hT : T.IsRegular) {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) :
    IntegrableOn (fun p ↦ partialDerivY u p ^ 2) unitSquareOpen := by
  have hunion : IntegrableOn (fun p ↦ partialDerivY u p ^ 2)
      (⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.rect q.1 q.2) :=
    integrableOn_finset_iUnion.mpr fun q hq ↦
      hu.integrableOn_partialDerivY_sq_rect (Finset.mem_range.mp (Finset.mem_product.mp hq).1)
        (Finset.mem_range.mp (Finset.mem_product.mp hq).2)
  rw [← hT.unitSquareClosed_eq_biUnion_rect] at hunion
  exact hunion.mono_set unitSquareOpen_subset_unitSquareClosed

/-- Minkowski triangle inequality for `energyNorm ε` on `T.IsPiecewiseC1` functions (`0 ≤ ε`). -/
theorem energyNorm_add_le_of_isPiecewiseC1 {T : TensorMesh} (hT : T.IsRegular)
    {ε : ℝ} (hε : 0 ≤ ε) {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v) :
    energyNorm ε (u + v) ≤ energyNorm ε u + energyNorm ε v := by
  have hsub_union :
      (⋃ q ∈ (Finset.range T.N ×ˢ Finset.range T.N : Finset (ℕ × ℕ)), T.rect q.1 q.2) \
      (⋃ q ∈ (Finset.range T.N ×ˢ Finset.range T.N : Finset (ℕ × ℕ)), T.openRect q.1 q.2) ⊆
      ⋃ q ∈ (Finset.range T.N ×ˢ Finset.range T.N : Finset (ℕ × ℕ)),
        (T.rect q.1 q.2 \ T.openRect q.1 q.2) := by
    intro p ⟨hp1, hp2⟩
    simp only [Set.mem_iUnion, exists_prop] at hp1 hp2 ⊢
    rcases hp1 with ⟨q, hq, hpq⟩
    exact ⟨q, hq, hpq, fun ho ↦ hp2 ⟨q, hq, ho⟩⟩
  have hdiff0 : volume ((⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.rect q.1 q.2) \
      (⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.openRect q.1 q.2)) = 0 := by
    refine measure_mono_null hsub_union ?_
    refine (measure_biUnion_null_iff (Finset.range T.N ×ˢ Finset.range T.N).countable_toSet).mpr
      fun q _ ↦ ?_
    exact ae_subset.mp (T.rect_ae_eq_openRect q.1 q.2).subset
  have hae_open_cells : ∀ᵐ p ∂volume.restrict unitSquareOpen,
      ∃ m < T.N, ∃ n < T.N, p ∈ T.openRect m n := by
    rw [ae_restrict_iff' measurableSet_unitSquareOpen]
    have hnot : ∀ᵐ p ∂volume, p ∈ unitSquareClosed →
        p ∈ ⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.openRect q.1 q.2 := by
      have h0 : volume (unitSquareClosed \
          (⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.openRect q.1 q.2)) = 0 := by
        rwa [hT.unitSquareClosed_eq_biUnion_rect]
      filter_upwards [compl_mem_ae_iff.mpr h0] with p hp hpc
      by_contra hnot
      exact hp ⟨hpc, hnot⟩
    filter_upwards [hnot] with p hp hpo
    have hp' := hp (unitSquareOpen_subset_unitSquareClosed hpo)
    simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_range, exists_prop,
      Prod.exists] at hp'
    rcases hp' with ⟨m, n, ⟨hm, hn⟩, hpmn⟩
    exact ⟨m, hm, n, hn, hpmn⟩
  have hdx : ∀ᵐ p ∂volume.restrict unitSquareOpen,
      DifferentiableAt ℝ (fun s ↦ u (s, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ v (s, p.2)) p.1 := by
    filter_upwards [hae_open_cells] with p ⟨m, hm, n, hn, hpmn⟩
    rcases hu.2 m hm n hn with ⟨gu, hgu, hEqu⟩
    rcases hv.2 m hm n hn with ⟨gv, hgv, hEqv⟩
    rw [T.openRect_eq_openRectSet, mem_openRectSet_iff] at hpmn
    refine ⟨?_, ?_⟩
    · have heq : (fun s ↦ u (s, p.2)) =ᶠ[nhds p.1] (fun s ↦ gu (s, p.2)) := by
        filter_upwards [Ioo_mem_nhds hpmn.1 hpmn.2.1] with s hs
        exact hEqu (by
          rw [T.rect_eq_rectSet, mem_rectSet_iff]
          exact ⟨hs.1.le, hs.2.le, hpmn.2.2.1.le, hpmn.2.2.2.le⟩)
      exact (((hgu.differentiable one_ne_zero).comp
        (differentiable_id.prodMk (differentiable_const p.2))) p.1).congr_of_eventuallyEq heq
    · have heq : (fun s ↦ v (s, p.2)) =ᶠ[nhds p.1] (fun s ↦ gv (s, p.2)) := by
        filter_upwards [Ioo_mem_nhds hpmn.1 hpmn.2.1] with s hs
        exact hEqv (by
          rw [T.rect_eq_rectSet, mem_rectSet_iff]
          exact ⟨hs.1.le, hs.2.le, hpmn.2.2.1.le, hpmn.2.2.2.le⟩)
      exact (((hgv.differentiable one_ne_zero).comp
        (differentiable_id.prodMk (differentiable_const p.2))) p.1).congr_of_eventuallyEq heq
  have hdy : ∀ᵐ p ∂volume.restrict unitSquareOpen,
      DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2 ∧
        DifferentiableAt ℝ (fun t ↦ v (p.1, t)) p.2 := by
    filter_upwards [hae_open_cells] with p ⟨m, hm, n, hn, hpmn⟩
    rcases hu.2 m hm n hn with ⟨gu, hgu, hEqu⟩
    rcases hv.2 m hm n hn with ⟨gv, hgv, hEqv⟩
    rw [T.openRect_eq_openRectSet, mem_openRectSet_iff] at hpmn
    refine ⟨?_, ?_⟩
    · have heq : (fun t ↦ u (p.1, t)) =ᶠ[nhds p.2] (fun t ↦ gu (p.1, t)) := by
        filter_upwards [Ioo_mem_nhds hpmn.2.2.1 hpmn.2.2.2] with t ht
        exact hEqu (by
          rw [T.rect_eq_rectSet, mem_rectSet_iff]
          exact ⟨hpmn.1.le, hpmn.2.1.le, ht.1.le, ht.2.le⟩)
      exact (((hgu.differentiable one_ne_zero).comp
        ((differentiable_const p.1).prodMk differentiable_id)) p.2).congr_of_eventuallyEq heq
    · have heq : (fun t ↦ v (p.1, t)) =ᶠ[nhds p.2] (fun t ↦ gv (p.1, t)) := by
        filter_upwards [Ioo_mem_nhds hpmn.2.2.1 hpmn.2.2.2] with t ht
        exact hEqv (by
          rw [T.rect_eq_rectSet, mem_rectSet_iff]
          exact ⟨hpmn.1.le, hpmn.2.1.le, ht.1.le, ht.2.le⟩)
      exact (((hgv.differentiable one_ne_zero).comp
        ((differentiable_const p.1).prodMk differentiable_id)) p.2).congr_of_eventuallyEq heq
  exact energyNormOn_add_le hε hu.integrableOn_sq_unitSquareOpen
    hv.integrableOn_sq_unitSquareOpen (hu.integrableOn_partialDerivX_sq_unitSquareOpen hT)
    (hu.integrableOn_partialDerivY_sq_unitSquareOpen hT)
    (hv.integrableOn_partialDerivX_sq_unitSquareOpen hT)
    (hv.integrableOn_partialDerivY_sq_unitSquareOpen hT) hdx hdy

end TensorMesh

section PolynomialSpaces

/-- Bivariate tensor-product polynomial membership of coordinate degree at most `k` on `s`. -/
def MemPolyQkOn (k : ℕ) (s : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ) : Prop :=
  ∃ c : Fin (k + 1) → Fin (k + 1) → ℝ, ∀ p ∈ s,
    v p = ∑ m : Fin (k + 1), ∑ n : Fin (k + 1), c m n * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ)

theorem memPolyQkOn_iff (k : ℕ) (s : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ) :
    MemPolyQkOn k s v ↔ ∃ c : Fin (k + 1) → Fin (k + 1) → ℝ, ∀ p ∈ s,
      v p = ∑ m : Fin (k + 1), ∑ n : Fin (k + 1), c m n * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ) :=
  Iff.rfl

theorem memPolyQkOn_zero (k : ℕ) (s : Set (ℝ × ℝ)) : MemPolyQkOn k s 0 :=
  ⟨0, fun _ _ ↦ by simp⟩

theorem MemPolyQkOn.add {k : ℕ} {s : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
    (hu : MemPolyQkOn k s u) (hv : MemPolyQkOn k s v) : MemPolyQkOn k s (u + v) := by
  rcases hu with ⟨cu, hcu⟩; rcases hv with ⟨cv, hcv⟩
  refine ⟨fun m n ↦ cu m n + cv m n, fun p hp ↦ ?_⟩
  simp only [Pi.add_apply, hcu p hp, hcv p hp, add_mul, Finset.sum_add_distrib]

theorem MemPolyQkOn.sub {k : ℕ} {s : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
    (hu : MemPolyQkOn k s u) (hv : MemPolyQkOn k s v) : MemPolyQkOn k s (u - v) := by
  rcases hu with ⟨cu, hcu⟩; rcases hv with ⟨cv, hcv⟩
  refine ⟨fun m n ↦ cu m n - cv m n, fun p hp ↦ ?_⟩
  simp only [Pi.sub_apply, hcu p hp, hcv p hp, sub_mul, Finset.sum_sub_distrib]

theorem MemPolyQkOn.neg {k : ℕ} {s : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hu : MemPolyQkOn k s u) : MemPolyQkOn k s (-u) := by
  rcases hu with ⟨c, hc⟩
  refine ⟨fun m n ↦ -c m n, fun p hp ↦ ?_⟩
  simp only [Pi.neg_apply, hc p hp, neg_mul, Finset.sum_neg_distrib]

theorem MemPolyQkOn.const_mul {k : ℕ} {s : Set (ℝ × ℝ)} (a : ℝ) {u : ℝ × ℝ → ℝ}
    (hu : MemPolyQkOn k s u) : MemPolyQkOn k s (fun p ↦ a * u p) := by
  rcases hu with ⟨c, hc⟩
  refine ⟨fun m n ↦ a * c m n, fun p hp ↦ ?_⟩
  simp only [hc p hp, Finset.mul_sum, mul_assoc]

theorem MemPolyQkOn.finset_sum {ι : Type*} (S : Finset ι) {k : ℕ} {s : Set (ℝ × ℝ)}
    {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i ∈ S, MemPolyQkOn k s (f i)) :
    MemPolyQkOn k s (fun p ↦ ∑ i ∈ S, f i p) := by
  classical
  have hf_all : ∃ c : ι → Fin (k + 1) → Fin (k + 1) → ℝ, ∀ i ∈ S, ∀ p ∈ s,
      f i p = ∑ m : Fin (k + 1), ∑ n : Fin (k + 1), c i m n * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ) := by
    choose c hc using fun i (hi : i ∈ S) ↦ hf i hi
    exact ⟨fun i ↦ if hi : i ∈ S then c i hi else 0, fun i hi p hp ↦ by
      simp only [dite_eq_left hi]; exact hc i hi p hp⟩
  rcases hf_all with ⟨c, hc⟩
  refine ⟨fun m n ↦ ∑ i ∈ S, c i m n, fun p hp ↦ ?_⟩
  calc ∑ i ∈ S, f i p
      = ∑ i ∈ S, ∑ m : Fin (k + 1), ∑ n : Fin (k + 1),
          c i m n * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ) :=
        Finset.sum_congr rfl fun i hi ↦ hc i hi p hp
    _ = ∑ m : Fin (k + 1), ∑ n : Fin (k + 1),
          (∑ i ∈ S, c i m n) * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [Finset.sum_mul]

theorem MemPolyQkOn.sepProd_poly (k : ℕ) (s : Set (ℝ × ℝ)) (P Q : Polynomial ℝ)
    (hP : P ∈ Polynomial.degreeLE ℝ k) (hQ : Q ∈ Polynomial.degreeLE ℝ k) :
    MemPolyQkOn k s (fun p ↦ P.eval p.1 * Q.eval p.2) := by
  have hPn : P.natDegree < k + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP))
  have hQn : Q.natDegree < k + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hQ))
  refine ⟨fun m n ↦ P.coeff (m : ℕ) * Q.coeff (n : ℕ), fun p _ ↦ ?_⟩
  change P.eval p.1 * Q.eval p.2 = _
  rw [Polynomial.eval_eq_sum_range' hPn p.1, Polynomial.eval_eq_sum_range' hQn p.2,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

theorem MemPolyQkOn.hasC1ExtensionOn {k : ℕ} {s : Set (ℝ × ℝ)} {v : ℝ × ℝ → ℝ}
    (hv : MemPolyQkOn k s v) : HasC1ExtensionOn s v := by
  rcases hv with ⟨c, hc⟩
  refine ⟨fun p ↦ ∑ m : Fin (k + 1), ∑ n : Fin (k + 1),
      c m n * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ), ?_, hc⟩
  refine ContDiff.sum fun m _ ↦ ContDiff.sum fun n _ ↦ ?_
  exact ((contDiff_const.mul (contDiff_fst.pow (m : ℕ))).mul (contDiff_snd.pow (n : ℕ)))

theorem MemPolyQkOn.mono {k : ℕ} {s t : Set (ℝ × ℝ)} (hst : s ⊆ t) {v : ℝ × ℝ → ℝ}
    (hv : MemPolyQkOn k t v) : MemPolyQkOn k s v := by
  rcases hv with ⟨c, hc⟩; exact ⟨c, fun p hp ↦ hc p (hst hp)⟩

end PolynomialSpaces

namespace TensorMesh

/-- `u : ℝ × ℝ → ℝ` belongs to the global `C^0`-conforming piecewise `Q_k` space on `T`. -/
def IsPiecewiseQk (T : TensorMesh) (k : ℕ) (u : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn u unitSquareClosed ∧ ∀ m < T.N, ∀ n < T.N, MemPolyQkOn k (T.rect m n) u

theorem isPiecewiseQk_iff (T : TensorMesh) (k : ℕ) (u : ℝ × ℝ → ℝ) :
    T.IsPiecewiseQk k u ↔
      ContinuousOn u unitSquareClosed ∧ ∀ m < T.N, ∀ n < T.N, MemPolyQkOn k (T.rect m n) u :=
  Iff.rfl

theorem IsPiecewiseQk.isPiecewiseC1 {T : TensorMesh} {k : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseQk k u) : T.IsPiecewiseC1 u :=
  ⟨hu.1, fun m hm n hn ↦ (hu.2 m hm n hn).hasC1ExtensionOn⟩

theorem isPiecewiseQk_zero (T : TensorMesh) (k : ℕ) : T.IsPiecewiseQk k 0 :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ memPolyQkOn_zero k _⟩

theorem IsPiecewiseQk.add {T : TensorMesh} {k : ℕ} {u v : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseQk k u) (hv : T.IsPiecewiseQk k v) : T.IsPiecewiseQk k (u + v) :=
  ⟨hu.1.add hv.1, fun m hm n hn ↦ (hu.2 m hm n hn).add (hv.2 m hm n hn)⟩

theorem IsPiecewiseQk.sub {T : TensorMesh} {k : ℕ} {u v : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseQk k u) (hv : T.IsPiecewiseQk k v) : T.IsPiecewiseQk k (u - v) :=
  ⟨hu.1.sub hv.1, fun m hm n hn ↦ (hu.2 m hm n hn).sub (hv.2 m hm n hn)⟩

theorem IsPiecewiseQk.neg {T : TensorMesh} {k : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseQk k u) : T.IsPiecewiseQk k (-u) :=
  ⟨hu.1.neg, fun m hm n hn ↦ (hu.2 m hm n hn).neg⟩

theorem IsPiecewiseQk.const_mul {T : TensorMesh} {k : ℕ} (c : ℝ) {u : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseQk k u) : T.IsPiecewiseQk k (fun p ↦ c * u p) :=
  ⟨continuousOn_const.mul hu.1, fun m hm n hn ↦ (hu.2 m hm n hn).const_mul c⟩

theorem IsPiecewiseQk.finset_sum {ι : Type*} (S : Finset ι) {T : TensorMesh} {k : ℕ}
    {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i ∈ S, T.IsPiecewiseQk k (f i)) :
    T.IsPiecewiseQk k (fun p ↦ ∑ i ∈ S, f i p) :=
  ⟨continuousOn_finsetSum S fun i hi ↦ (hf i hi).1,
    fun m hm n hn ↦ MemPolyQkOn.finset_sum S fun i hi ↦ (hf i hi).2 m hm n hn⟩

/-- Membership in the homogeneous Dirichlet finite element space `V^N`: globally continuous
piecewise `Q_k` functions vanishing on `unitSquareBoundary`. -/
def MemFiniteElementSpace (T : TensorMesh) (k : ℕ) (w : ℝ × ℝ → ℝ) : Prop :=
  T.IsPiecewiseQk k w ∧ VanishesOnBoundary w

@[simp, grind =] theorem memFiniteElementSpace_iff (T : TensorMesh) (k : ℕ) (w : ℝ × ℝ → ℝ) :
    T.MemFiniteElementSpace k w ↔ T.IsPiecewiseQk k w ∧ VanishesOnBoundary w := Iff.rfl

theorem MemFiniteElementSpace.isPiecewiseQk {T : TensorMesh} {k : ℕ} {w : ℝ × ℝ → ℝ}
    (hw : T.MemFiniteElementSpace k w) : T.IsPiecewiseQk k w := hw.1

theorem MemFiniteElementSpace.isPiecewiseC1 {T : TensorMesh} {k : ℕ} {w : ℝ × ℝ → ℝ}
    (hw : T.MemFiniteElementSpace k w) : T.IsPiecewiseC1 w := hw.1.isPiecewiseC1

theorem MemFiniteElementSpace.vanishesOnBoundary {T : TensorMesh} {k : ℕ} {w : ℝ × ℝ → ℝ}
    (hw : T.MemFiniteElementSpace k w) : VanishesOnBoundary w := hw.2

theorem memFiniteElementSpace_zero (T : TensorMesh) (k : ℕ) : T.MemFiniteElementSpace k 0 :=
  ⟨T.isPiecewiseQk_zero k, vanishesOnBoundary_zero⟩

theorem MemFiniteElementSpace.add {T : TensorMesh} {k : ℕ} {u v : ℝ × ℝ → ℝ}
    (hu : T.MemFiniteElementSpace k u) (hv : T.MemFiniteElementSpace k v) :
    T.MemFiniteElementSpace k (u + v) :=
  ⟨hu.1.add hv.1, hu.2.add hv.2⟩

theorem MemFiniteElementSpace.sub {T : TensorMesh} {k : ℕ} {u v : ℝ × ℝ → ℝ}
    (hu : T.MemFiniteElementSpace k u) (hv : T.MemFiniteElementSpace k v) :
    T.MemFiniteElementSpace k (u - v) :=
  ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩

theorem MemFiniteElementSpace.neg {T : TensorMesh} {k : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : T.MemFiniteElementSpace k u) : T.MemFiniteElementSpace k (-u) :=
  ⟨hu.1.neg, hu.2.neg⟩

theorem MemFiniteElementSpace.const_mul {T : TensorMesh} {k : ℕ} (c : ℝ) {u : ℝ × ℝ → ℝ}
    (hu : T.MemFiniteElementSpace k u) : T.MemFiniteElementSpace k (fun p ↦ c * u p) :=
  ⟨hu.1.const_mul c, hu.2.const_mul c⟩

/-- The finite element space `V^N` bundled as a real `Submodule ℝ (ℝ × ℝ → ℝ)`. -/
def finiteElementSubmodule (T : TensorMesh) (k : ℕ) : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {w | T.MemFiniteElementSpace k w}
  zero_mem' := T.memFiniteElementSpace_zero k
  add_mem' ha hb := ha.add hb
  smul_mem' c _ hx := hx.const_mul c

@[simp, grind =] theorem mem_finiteElementSubmodule_iff (T : TensorMesh) (k : ℕ)
    (w : ℝ × ℝ → ℝ) : w ∈ T.finiteElementSubmodule k ↔ T.MemFiniteElementSpace k w := Iff.rfl

end TensorMesh

end PiecewiseSpaces

end FiniteElement.AnisotropicLagrange
