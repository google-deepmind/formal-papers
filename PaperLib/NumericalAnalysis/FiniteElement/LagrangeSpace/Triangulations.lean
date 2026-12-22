module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.LagrangeSpace.Simplicial

import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Concrete Quasi-Uniform Shape-Regular Hyperrectangle Triangulations

Constructs explicit families of conforming, quasi-uniform, shape-regular simplicial triangulations
on bounded open hyperrectangles `FiniteElement.openBox a b` in one and two dimensions under
standard Lean axioms:

1. **1D uniform subinterval triangulation**: `FiniteElement.uniformIntervalTriangulation`
   partitioning `(a 0, b 0)` into $N$ equal 1-simplices, together with exact mesh size
   $(b_0 - a_0) / N$ and quasi-uniform shape regularity (`1, 1, 1 / 2`) in
   `FiniteElement.isQuasiUniformShapeRegular_uniformIntervalTriangulation`.
2. **2D uniform rectangular triangulation**: `FiniteElement.uniformRectangleTriangulation` pushing
   forward the Kuhn triangulation of $(0, 1)^2$ via `FiniteElement.boxAffineMap a b`, together with
   quasi-uniform shape regularity independent of $N$ in
   `FiniteElement.isQuasiUniformShapeRegular_uniformRectangleTriangulation`.

## References

* Arushi Arushi, Naresh Kumar, *A High-Order Conformal FEM for Multidimensional Nonlinear
  Collisional Breakage Equations: Analysis and Computation*, arXiv:2604.10613 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace

namespace FiniteElement

/-! ### Concrete Quasi-Uniform Shape-Regular Triangulations in 1D and 2D -/

section ConcreteTriangulations

private lemma closure_openBox_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    closure (openBox a b : Set (EuclideanSpace ℝ (Fin d))) =
      {x | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) := PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)
  have he : ∀ x : EuclideanSpace ℝ (Fin d), e x = x.ofLp := fun _ ↦ rfl
  have h1 : (openBox a b : Set (EuclideanSpace ℝ (Fin d))) =
      e ⁻¹' Set.univ.pi fun i ↦ Ioo (a i) (b i) := by
    ext x; simp [he, mem_openBox_iff, mem_Ioo]
  have h2 : {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i ≤ b i} =
      e ⁻¹' Set.univ.pi fun i ↦ Icc (a i) (b i) := by
    ext x; simp only [he, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, Set.mem_ofPred_eq]
  rw [h1, h2, ← Homeomorph.preimage_closure, closure_pi_set]
  congr 1; ext y; simp [closure_Ioo (hab _).ne]

private lemma dist_euclidean1 (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Finset.univ_unique, Fin.default_eq_zero, Real.sqrt_sq_eq_abs]

private def uniformIntervalCell {a b : Fin 1 → ℝ} (hab : a 0 < b 0) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin N) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1 where
  points := ![WithLp.toLp 2 (fun _ : Fin 1 ↦ a 0 + (i.val : ℝ) / (N : ℝ) * (b 0 - a 0)),
    WithLp.toLp 2 (fun _ : Fin 1 ↦ a 0 + ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) * (b 0 - a 0))]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 2),
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 2))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    fin_cases j
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hg
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hdiff : (a 0 + ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) * (b 0 - a 0)) -
        (a 0 + (i.val : ℝ) / (N : ℝ) * (b 0 - a 0)) = (b 0 - a 0) / (N : ℝ) := by
      push_cast; field_simp [hNpos.ne']; ring
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
      vsub_eq_sub, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, PiLp.zero_apply] at h0
    rw [hdiff] at h0
    exact (mul_eq_zero.mp h0).resolve_right (div_pos (sub_pos.mpr hab) hNpos).ne'

private lemma mem_uniformIntervalCell_closedInterior_iff {a b : Fin 1 → ℝ} (hab : a 0 < b 0)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ (uniformIntervalCell hab hN i).closedInterior ↔
      a 0 + (i.val : ℝ) / (N : ℝ) * (b 0 - a 0) ≤ x 0 ∧
        x 0 ≤ a 0 + ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) * (b 0 - a 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let xL : ℝ := a 0 + (i.val : ℝ) / (N : ℝ) * (b 0 - a 0)
  let xR : ℝ := a 0 + ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) * (b 0 - a 0)
  have hpos : 0 < xR - xL := by
    have : xR - xL = (b 0 - a 0) / (N : ℝ) := by
      dsimp [xL, xR]; push_cast; field_simp [hNpos.ne']; ring
    rw [this]; exact div_pos (sub_pos.mpr hab) hNpos
  have hb0 : simplexBaryCoord (uniformIntervalCell hab hN i) 0 x = (xR - x 0) / (xR - xL) := by
    let t := (x 0 - xL) / (xR - xL); let w : Fin 2 → ℝ := ![1 - t, t]
    have hw_sum : ∑ k : Fin 2, w k = 1 := by simp [w, Fin.sum_univ_two]
    have hw_comb : Finset.univ.affineCombination ℝ (uniformIntervalCell hab hN i).points w = x := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw_sum, Fin.sum_univ_two]
      ext k; fin_cases k
      simp only [w, uniformIntervalCell, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (1 - t) * xL + t * xR = x 0; dsimp [t]; field_simp [hpos.ne']; ring
    have hcoord := simplexBaryCoord_affineCombination (uniformIntervalCell hab hN i) hw_sum 0
    rw [hw_comb] at hcoord; rw [hcoord]
    simp only [w, Matrix.cons_val_zero]; dsimp [t]; field_simp [hpos.ne']; ring
  have hb1 : simplexBaryCoord (uniformIntervalCell hab hN i) 1 x = (x 0 - xL) / (xR - xL) := by
    have hsum := sum_simplexBaryCoord (uniformIntervalCell hab hN i) x
    rw [Fin.sum_univ_two, hb0] at hsum
    have : 1 - (xR - x 0) / (xR - xL) = (x 0 - xL) / (xR - xL) := by field_simp [hpos.ne']; ring
    linarith
  rw [mem_closedInterior_iff_simplexBaryCoord_nonneg, Fin.forall_fin_two, hb0, hb1,
    div_nonneg_iff, div_nonneg_iff]
  exact ⟨fun ⟨hA, hB⟩ ↦ by rcases hA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hB with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Or.inl ⟨by linarith, hpos.le⟩, Or.inl ⟨by linarith, hpos.le⟩⟩⟩

/-- Concrete uniform `N`-subinterval conforming simplicial triangulation of `openBox a b` in 1D. -/
def uniformIntervalTriangulation {a b : Fin 1 → ℝ} (hab : a 0 < b 0) {N : ℕ} (hN : 1 ≤ N) :
    SimplicialTriangulation 1 (openBox a b) where
  cells := by classical exact Finset.univ.image (uniformIntervalCell hab hN)
  nonempty_cells := by
    classical
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hN⟩)⟩
  cover := by
    classical
    rw [closure_openBox_eq (fun i : Fin 1 ↦ by fin_cases i; exact hab)]
    ext x
    simp only [mem_ofPred_eq, Fin.forall_fin_one, mem_iUnion, exists_prop, Finset.mem_image,
      Finset.mem_univ, true_and]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hba : 0 < b 0 - a 0 := sub_pos.mpr hab
    constructor
    · intro ⟨hax, hxb⟩
      let t := (x 0 - a 0) / (b 0 - a 0)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hba.le
      have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith)
      by_cases ht_eq : t = 1
      · let i : Fin N := ⟨N - 1, by omega⟩
        refine ⟨_, ⟨i, rfl⟩, (mem_uniformIntervalCell_closedInterior_iff hab hN i x).mpr ?_⟩
        have hx0 : x 0 = b 0 := by linarith [(div_eq_one_iff_eq hba.ne').mp ht_eq]
        have hcast : ((i.val + 1 : ℕ) : ℝ) = (N : ℝ) := by
          change ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ); exact_mod_cast Nat.sub_add_cancel hN
        have hle1 : (i.val : ℝ) / (N : ℝ) ≤ 1 :=
            (div_le_one hNpos).mpr (by exact_mod_cast i.isLt.le)
        rw [hx0, hcast, div_self hNpos.ne', one_mul]; exact ⟨by nlinarith, by linarith⟩
      · have hmul_nn : 0 ≤ t * (N : ℝ) := mul_nonneg ht0 hNpos.le
        let i : Fin N := ⟨Nat.floor (t * (N : ℝ)),
          Nat.cast_lt (α := ℝ).mp <|
            (Nat.floor_le hmul_nn).trans_lt (by nlinarith [lt_of_le_of_ne ht1 ht_eq])⟩
        refine ⟨_, ⟨i, rfl⟩, (mem_uniformIntervalCell_closedInterior_iff hab hN i x).mpr ?_⟩
        have h1 : (i.val : ℝ) / (N : ℝ) ≤ t := (div_le_iff₀ hNpos).mpr (Nat.floor_le hmul_nn)
        have h2 : t ≤ ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) := by
          rw [le_div_iff₀ hNpos]; push_cast; exact (Nat.lt_floor_add_one _).le
        have hx_eq : x 0 = a 0 + t * (b 0 - a 0) := by dsimp [t]; field_simp [hba.ne']; ring
        rw [hx_eq]; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨_, ⟨i, rfl⟩, hx⟩
      rw [mem_uniformIntervalCell_closedInterior_iff] at hx
      have h0 : 0 ≤ (i.val : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNpos.le
      have h1 : ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
          (div_le_one hNpos).mpr (by exact_mod_cast i.isLt)
      exact ⟨by nlinarith, by nlinarith⟩
  pairwise_disjoint_interior := by
    classical
    rintro S₁ h₁ S₂ h₂ hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h₂
    have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg _ h)
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hba : 0 < b 0 - a 0 := sub_pos.mpr hab
    have hopen : ∀ (i : Fin N), x ∈ interior (uniformIntervalCell hab hN i).closedInterior →
        a 0 + (i.val : ℝ) / (N : ℝ) * (b 0 - a 0) < x 0 ∧
          x 0 < a 0 + ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) * (b 0 - a 0) := fun i hxi ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxi)
      have hxl : (WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 - δ / 2) ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_euclidean1]
        change |x 0 - δ / 2 - x 0| < δ
        rw [show x 0 - δ / 2 - x 0 = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]; linarith
      have hxr : (WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 + δ / 2) ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_euclidean1]
        change |x 0 + δ / 2 - x 0| < δ
        rw [show x 0 + δ / 2 - x 0 = δ / 2 by ring, abs_of_pos (half_pos hδ)]; linarith
      have hl := ((mem_uniformIntervalCell_closedInterior_iff hab hN i _).mp (hball hxl)).1
      have hr := ((mem_uniformIntervalCell_closedInterior_iff hab hN i _).mp (hball hxr)).2
      change _ ≤ x 0 - δ / 2 at hl; change x 0 + δ / 2 ≤ _ at hr
      exact ⟨by linarith, by linarith⟩
    obtain ⟨l₁, u₁⟩ := hopen i₁ hx₁; obtain ⟨l₂, u₂⟩ := hopen i₂ hx₂
    have h1 : (i₁.val : ℝ) < ((i₂.val + 1 : ℕ) : ℝ) :=
      (div_lt_div_iff_of_pos_right hNpos).mp (by nlinarith)
    have h2 : (i₂.val : ℝ) < ((i₁.val + 1 : ℕ) : ℝ) :=
      (div_lt_div_iff_of_pos_right hNpos).mp (by nlinarith)
    have hnat1 : i₁.val < i₂.val + 1 := by exact_mod_cast h1
    have hnat2 : i₂.val < i₁.val + 1 := by exact_mod_cast h2
    exact hi (Fin.ext (by omega))
  conforming := by
    classical
    intro S₁ h₁ S₂ h₂ x ⟨hx₁, hx₂⟩
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h₂
    rcases eq_or_ne i₁ i₂ with rfl | hne
    · rw [inter_self, (uniformIntervalCell hab hN i₁).convexHull_eq_closedInterior]; exact hx₁
    · rw [mem_uniformIntervalCell_closedInterior_iff] at hx₁ hx₂
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hba : 0 < b 0 - a 0 := sub_pos.mpr hab
      have h1 : (i₁.val : ℝ) ≤ ((i₂.val + 1 : ℕ) : ℝ) :=
        (div_le_div_iff_of_pos_right hNpos).mp (by nlinarith)
      have h2 : (i₂.val : ℝ) ≤ ((i₁.val + 1 : ℕ) : ℝ) :=
        (div_le_div_iff_of_pos_right hNpos).mp (by nlinarith)
      have hnat1 : i₁.val ≤ i₂.val + 1 := by exact_mod_cast h1
      have hnat2 : i₂.val ≤ i₁.val + 1 := by exact_mod_cast h2
      have hcases : i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val := by
        have : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h); omega
      rcases hcases with h12 | h21
      · have hcast : ((i₁.val + 1 : ℕ) : ℝ) = (i₂.val : ℝ) := by exact_mod_cast h12
        have hxeq : x = (uniformIntervalCell hab hN i₁).points 1 := by
          ext k; fin_cases k
          change x 0 = a 0 + ((i₁.val + 1 : ℕ) : ℝ) / (N : ℝ) * (b 0 - a 0)
          linarith [hcast ▸ hx₂.1, hx₁.2]
        refine subset_convexHull ℝ _ ⟨⟨1, hxeq.symm⟩, ⟨0, ?_⟩⟩
        rw [hxeq]; ext k; fin_cases k
        change a 0 + (i₂.val : ℝ) / (N : ℝ) * (b 0 - a 0) =
          a 0 + ((i₁.val + 1 : ℕ) : ℝ) / (N : ℝ) * (b 0 - a 0)
        rw [hcast]
      · have hcast : ((i₂.val + 1 : ℕ) : ℝ) = (i₁.val : ℝ) := by exact_mod_cast h21
        have hxeq : x = (uniformIntervalCell hab hN i₁).points 0 := by
          ext k; fin_cases k
          change x 0 = a 0 + (i₁.val : ℝ) / (N : ℝ) * (b 0 - a 0)
          linarith [hcast ▸ hx₂.2, hx₁.1]
        refine subset_convexHull ℝ _ ⟨⟨0, hxeq.symm⟩, ⟨1, ?_⟩⟩
        rw [hxeq]; ext k; fin_cases k
        change a 0 + ((i₂.val + 1 : ℕ) : ℝ) / (N : ℝ) * (b 0 - a 0) =
          a 0 + (i₁.val : ℝ) / (N : ℝ) * (b 0 - a 0)
        rw [hcast]

/-- Exact mesh size and quasi-uniform shape regularity of `uniformIntervalTriangulation`. -/
theorem isQuasiUniformShapeRegular_uniformIntervalTriangulation
    {a b : Fin 1 → ℝ} (hab : a 0 < b 0) {N : ℕ} (hN : 1 ≤ N) :
    (uniformIntervalTriangulation hab hN).meshSize = (b 0 - a 0) / (N : ℝ) ∧
      (uniformIntervalTriangulation hab hN).IsQuasiUniformShapeRegular 1 1 (1 / 2) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep : 0 < (b 0 - a 0) / (N : ℝ) := div_pos (sub_pos.mpr hab) hNpos
  have hdiam : ∀ i : Fin N,
      Metric.diam (uniformIntervalCell hab hN i).closedInterior = (b 0 - a 0) / (N : ℝ) := by
    intro i; apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le hstep.le fun x hx y hy ↦ ?_
      rw [mem_uniformIntervalCell_closedInterior_iff] at hx hy; rw [dist_euclidean1]
      have hdiff : ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) * (b 0 - a 0) -
          (i.val : ℝ) / (N : ℝ) * (b 0 - a 0) = (b 0 - a 0) / (N : ℝ) := by
        push_cast; field_simp [hNpos.ne']; ring
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hbdd : Bornology.IsBounded (uniformIntervalCell hab hN i).closedInterior := by
        rw [← (uniformIntervalCell hab hN i).convexHull_eq_closedInterior]
        exact ((Set.finite_range _).isCompact_convexHull ℝ).isBounded
      have hd := Metric.dist_le_diam_of_mem hbdd
        ((uniformIntervalCell hab hN i).point_mem_closedInterior 0)
        ((uniformIntervalCell hab hN i).point_mem_closedInterior 1)
      rw [dist_euclidean1] at hd
      have hdiff : a 0 + (i.val : ℝ) / (N : ℝ) * (b 0 - a 0) -
          (a 0 + ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) * (b 0 - a 0)) = -((b 0 - a 0) / (N : ℝ)) := by
        push_cast; field_simp [hNpos.ne']; ring
      change |a 0 + (i.val : ℝ) / (N : ℝ) * (b 0 - a 0) -
          (a 0 + ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) * (b 0 - a 0))| ≤ _ at hd
      rwa [hdiff, abs_neg, abs_of_pos hstep] at hd
  have hmesh : (uniformIntervalTriangulation hab hN).meshSize = (b 0 - a 0) / (N : ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [SimplicialTriangulation.meshSize_def]
      refine Finset.sup'_le _ _ fun S hS ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      rw [SimplicialTriangulation.elemDiam_apply]
      exact (hdiam i).le
    · have hle := (uniformIntervalTriangulation hab hN).le_meshSize
        (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hN⟩ : Fin N)))
      rwa [SimplicialTriangulation.elemDiam_apply, hdiam ⟨0, hN⟩] at hle
  refine ⟨hmesh, ?_⟩
  rw [SimplicialTriangulation.isQuasiUniformShapeRegular_iff]
  refine ⟨by norm_num, le_rfl, by norm_num, fun S hS ↦ ?_, fun S hS ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS; simp [hmesh, hdiam i]
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    refine ⟨WithLp.toLp 2 (fun _ ↦ a 0 + ((i.val : ℝ) + 1 / 2) / (N : ℝ) * (b 0 - a 0)),
      interior_maximal (fun x hx ↦ ?_) Metric.isOpen_ball⟩
    rw [Metric.mem_ball, hmesh, dist_euclidean1] at hx
    obtain ⟨h1, h2⟩ := abs_lt.mp hx
    rw [mem_uniformIntervalCell_closedInterior_iff]
    have hl : a 0 + (i.val : ℝ) / (N : ℝ) * (b 0 - a 0) =
        a 0 + ((i.val : ℝ) + 1 / 2) / (N : ℝ) * (b 0 - a 0) - 1 / 2 * ((b 0 - a 0) / (N : ℝ)) := by
      field_simp [hNpos.ne']; ring
    have hr : a 0 + ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) * (b 0 - a 0) =
        a 0 + ((i.val : ℝ) + 1 / 2) / (N : ℝ) * (b 0 - a 0) + 1 / 2 * ((b 0 - a 0) / (N : ℝ)) := by
      push_cast; field_simp [hNpos.ne']; ring
    change _ < x 0 - (a 0 + ((i.val : ℝ) + 1 / 2) / (N : ℝ) * (b 0 - a 0)) at h1
    change x 0 - (a 0 + ((i.val : ℝ) + 1 / 2) / (N : ℝ) * (b 0 - a 0)) < _ at h2
    exact ⟨by linarith, by linarith⟩

private lemma boxAffineMap_injective {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    Function.Injective ((boxAffineMap a b).toAffineMap : EuclideanSpace ℝ (Fin d) → _) :=
  fun _ _ h ↦ by simpa [boxAffineMapInv_comp_boxAffineMap] using congrArg (boxAffineMapInv hab) h

/-- Concrete uniform `2 * N ^ 2`-triangle conforming triangulation of `openBox a b` in 2D,
obtained by pushing forward `TaylorHood.uniformTriMesh N` via `boxAffineMap a b`. -/
def uniformRectangleTriangulation {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) {N : ℕ} (hN : 1 ≤ N) :
    SimplicialTriangulation 2 (openBox a b) :=
  let φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := (boxAffineMap a b).toAffineMap
  let hφ_inj : Function.Injective φ := boxAffineMap_injective hab
  let hHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := boxAffineMap a b, invFun := boxAffineMapInv hab
      left_inv := boxAffineMapInv_comp_boxAffineMap hab
      right_inv := boxAffineMap_comp_boxAffineMapInv hab
      continuous_toFun := (boxAffineMap a b).continuous
      continuous_invFun := (boxAffineMapInv hab).continuous }
  have himg_open : hHomeo '' TaylorHood.unitSquareOpen =
      (openBox a b : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hunit : (TaylorHood.unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))) =
        (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _) := by
      ext x; simp [TaylorHood.mem_unitSquareOpen_iff, mem_openBox_iff, Fin.forall_fin_two, mem_Ioo]
    rw [hunit]; ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact mapsTo_boxAffineMap hab hx
    · intro hy; refine ⟨boxAffineMapInv hab y, ?_, boxAffineMap_comp_boxAffineMapInv hab y⟩
      rw [← preimage_boxAffineMap_openBox hab, Set.mem_preimage,
        boxAffineMap_comp_boxAffineMapInv hab y]; exact hy
  have hconf0 := TaylorHood.isConformingTriangulation2D_uniformTriMesh N hN
  { cells := by classical exact (TaylorHood.uniformTriMesh N hN).image fun S ↦ S.map φ hφ_inj
    nonempty_cells := by
      classical
      obtain ⟨S, hS⟩ := TaylorHood.uniformTriMesh_nonempty N hN
      exact ⟨_, Finset.mem_image_of_mem _ hS⟩
    cover := by
      classical
      rw [← himg_open, ← hHomeo.image_closure, ← hconf0.1, Set.image_iUnion₂]
      ext y; simp only [mem_iUnion, exists_prop, Finset.mem_image]; constructor
      · rintro ⟨S, hS, hy⟩
        exact ⟨S.map φ hφ_inj, ⟨S, hS, rfl⟩, by rw [Affine.Simplex.closedInterior_map]; exact hy⟩
      · rintro ⟨_, ⟨S, hS, rfl⟩, hy⟩
        rw [Affine.Simplex.closedInterior_map] at hy; exact ⟨S, hS, hy⟩
    pairwise_disjoint_interior := by
      classical
      rintro S₁ h₁ S₂ h₂ hne
      obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp h₂
      have hTne : T₁ ≠ T₂ := fun h ↦ hne (congrArg (fun S : Affine.Triangle ℝ _ ↦ S.map φ hφ_inj) h)
      rw [Affine.Simplex.closedInterior_map, Affine.Simplex.closedInterior_map]
      change Disjoint (interior (hHomeo '' T₁.closedInterior))
        (interior (hHomeo '' T₂.closedInterior))
      rw [← hHomeo.image_interior, ← hHomeo.image_interior]
      exact (Set.disjoint_image_iff hHomeo.injective).mpr (hconf0.2.1 T₁ hT₁ T₂ hT₂ hTne)
    conforming := by
      classical
      intro S₁ h₁ S₂ h₂
      obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp h₂
      rw [Affine.Simplex.closedInterior_map, Affine.Simplex.closedInterior_map]
      have hsub : T₁.closedInterior ∩ T₂.closedInterior ⊆
          convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points) := by
        rcases eq_or_ne T₁ T₂ with rfl | hTne
        · rw [inter_self, inter_self, T₁.convexHull_eq_closedInterior]
        · rcases hconf0.2.2 T₁ hT₁ T₂ hT₂ hTne with hemp | ⟨i, j, hp, hset⟩ |
              ⟨i₁, i₂, j₁, j₂, _, _, hp₁, hp₂, hset⟩
          · rw [hemp]; exact empty_subset _
          · rw [hset, singleton_subset_iff]
            exact subset_convexHull ℝ _ ⟨⟨i, rfl⟩, ⟨j, hp.symm⟩⟩
          · rw [hset, ← convexHull_pair]
            refine convexHull_mono ?_
            rintro z (rfl | rfl) <;>
              [exact ⟨⟨i₁, rfl⟩, ⟨j₁, hp₁.symm⟩⟩; exact ⟨⟨i₂, rfl⟩, ⟨j₂, hp₂.symm⟩⟩]
      rw [← Set.image_inter hφ_inj]
      calc φ '' (T₁.closedInterior ∩ T₂.closedInterior)
        _ ⊆ φ '' convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points) := Set.image_mono hsub
        _ = convexHull ℝ (φ '' (Set.range T₁.points ∩ Set.range T₂.points)) :=
            AffineMap.image_convexHull φ _
        _ = convexHull ℝ (Set.range (T₁.map φ hφ_inj).points ∩
              Set.range (T₂.map φ hφ_inj).points) := by
            rw [Set.image_inter hφ_inj]; congr 1; ext z; simp [Affine.Simplex.map_points] }

private lemma boxAffineMap_dist_bounds {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    min (b 0 - a 0) (b 1 - a 1) * dist x y ≤ dist (boxAffineMap a b x) (boxAffineMap a b y) ∧
      dist (boxAffineMap a b x) (boxAffineMap a b y) ≤ max (b 0 - a 0) (b 1 - a 1) * dist x y := by
  let sMin := min (b 0 - a 0) (b 1 - a 1); let sMax := max (b 0 - a 0) (b 1 - a 1)
  have hsMin : 0 < sMin := lt_min (sub_pos.mpr (hab 0)) (sub_pos.mpr (hab 1))
  have hsMax : 0 < sMax := hsMin.trans_le min_le_max
  have hcoord : ∀ i, boxAffineMap a b x i - boxAffineMap a b y i = (b i - a i) * (x i - y i) :=
    fun i ↦ by rw [boxAffineMap_apply, boxAffineMap_apply]; ring
  constructor
  · have hsq : (sMin * dist x y) ^ 2 ≤ dist (boxAffineMap a b x) (boxAffineMap a b y) ^ 2 := by
      rw [mul_pow, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hbi : sMin ≤ b i - a i := by
        fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hcoord i, mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hbi) (sq_nonneg _)
    nlinarith [dist_nonneg (x := boxAffineMap a b x) (y := boxAffineMap a b y),
      mul_nonneg hsMin.le (dist_nonneg (x := x) (y := y))]
  · have hsq : dist (boxAffineMap a b x) (boxAffineMap a b y) ^ 2 ≤ (sMax * dist x y) ^ 2 := by
      rw [mul_pow, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hbi : b i - a i ≤ sMax := by
        fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
      have hbi0 : 0 ≤ b i - a i := sub_nonneg.mpr (hab i).le
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hcoord i, mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hbi) (sq_nonneg _)
    nlinarith [dist_nonneg (x := boxAffineMap a b x) (y := boxAffineMap a b y),
      mul_nonneg hsMax.le (dist_nonneg (x := x) (y := y))]

/-- Quasi-uniform shape regularity of `uniformRectangleTriangulation hab hN` with constants
independent of `N`. -/
theorem isQuasiUniformShapeRegular_uniformRectangleTriangulation
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) :
    ∃ γ₁ γ₂ c_reg : ℝ, ∀ {N : ℕ} (hN : 1 ≤ N),
      (uniformRectangleTriangulation hab hN).IsQuasiUniformShapeRegular γ₁ γ₂ c_reg := by
  classical
  let sMin : ℝ := min (b 0 - a 0) (b 1 - a 1)
  let sMax : ℝ := max (b 0 - a 0) (b 1 - a 1)
  have hsMin_pos : 0 < sMin := lt_min (sub_pos.mpr (hab 0)) (sub_pos.mpr (hab 1))
  have hsMax_pos : 0 < sMax := lt_of_lt_of_le hsMin_pos min_le_max
  let γ₁ : ℝ := sMin / sMax; let c_reg : ℝ := sMin / (6 * Real.sqrt 2 * sMax)
  refine ⟨γ₁, 1, c_reg, fun {N} hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hγ1_pos : 0 < γ₁ := div_pos hsMin_pos hsMax_pos
  have hcreg_pos : 0 < c_reg := by positivity
  let φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := (boxAffineMap a b).toAffineMap
  let hφ_inj : Function.Injective φ := boxAffineMap_injective hab
  have hdiam_bounds : ∀ T ∈ TaylorHood.uniformTriMesh N hN,
      sMin * (Real.sqrt 2 / (N : ℝ)) ≤ Metric.diam (T.map φ hφ_inj).closedInterior ∧
        Metric.diam (T.map φ hφ_inj).closedInterior ≤ sMax * (Real.sqrt 2 / (N : ℝ)) := by
    intro T hT
    have hTdiam : Metric.diam T.closedInterior = Real.sqrt 2 / (N : ℝ) := by
      obtain ⟨i, j, rfl | rfl⟩ := (TaylorHood.mem_uniformTriMesh_iff hN).mp hT
      · exact TaylorHood.diam_lowerTri_closedInterior N hN i j
      · exact TaylorHood.diam_upperTri_closedInterior N hN i j
    have hTbdd : Bornology.IsBounded T.closedInterior := by
      rw [← T.convexHull_eq_closedInterior]
      exact ((Set.finite_range T.points).isCompact_convexHull ℝ).isBounded
    have hφbdd : Bornology.IsBounded (T.map φ hφ_inj).closedInterior := by
      rw [← (T.map φ hφ_inj).convexHull_eq_closedInterior]
      exact ((Set.finite_range _).isCompact_convexHull ℝ).isBounded
    rw [Affine.Simplex.closedInterior_map]; refine ⟨?_, ?_⟩
    · rw [← hTdiam]
      have hle : Metric.diam T.closedInterior ≤ (sMin)⁻¹ * Metric.diam (φ '' T.closedInterior) := by
        refine Metric.diam_le_of_forall_dist_le
          (mul_nonneg (inv_nonneg.mpr hsMin_pos.le) Metric.diam_nonneg) fun x hx y hy ↦ ?_
        rw [le_inv_mul_iff₀ hsMin_pos]
        exact (boxAffineMap_dist_bounds hab x y).1.trans (Metric.dist_le_diam_of_mem
          (by rwa [← Affine.Simplex.closedInterior_map])
          (Set.mem_image_of_mem φ hx) (Set.mem_image_of_mem φ hy))
      have := mul_le_mul_of_nonneg_left hle hsMin_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hsMin_pos.ne', one_mul] at this
    · refine Metric.diam_le_of_forall_dist_le
        (mul_nonneg hsMax_pos.le (div_nonneg (Real.sqrt_nonneg _) hNpos.le)) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (boxAffineMap_dist_bounds hab x y).2.trans (mul_le_mul_of_nonneg_left
        ((Metric.dist_le_diam_of_mem hTbdd hx hy).trans hTdiam.le) hsMax_pos.le)
  have hmesh_ub : (uniformRectangleTriangulation hab hN).meshSize ≤
      sMax * (Real.sqrt 2 / (N : ℝ)) := by
    rw [SimplicialTriangulation.meshSize_def]
    refine Finset.sup'_le _ _ fun S hS ↦ ?_
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    rw [SimplicialTriangulation.elemDiam_apply]
    exact (hdiam_bounds T hT).2
  have hball_step : ∀ (c₀ y : EuclideanSpace ℝ (Fin 2)),
      y ∈ Metric.ball (φ c₀) (c_reg * (uniformRectangleTriangulation hab hN).meshSize) →
      |boxAffineMapInv hab y 0 - c₀ 0| < 1 / (6 * (N : ℝ)) ∧
        |boxAffineMapInv hab y 1 - c₀ 1| < 1 / (6 * (N : ℝ)) := by
    intro c₀ y hy
    let x := boxAffineMapInv hab y
    rw [Metric.mem_ball, ← boxAffineMap_comp_boxAffineMapInv hab y] at hy
    have h2 : c_reg * (uniformRectangleTriangulation hab hN).meshSize ≤
        sMin * (1 / (6 * (N : ℝ))) :=
      (mul_le_mul_of_nonneg_left hmesh_ub hcreg_pos.le).trans_eq <| by
        dsimp [c_reg]
        field_simp [hsMax_pos.ne', hNpos.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    have hdx : dist x c₀ < 1 / (6 * (N : ℝ)) :=
      (mul_lt_mul_iff_right₀ hsMin_pos).mp
        (((boxAffineMap_dist_bounds hab x c₀).1.trans_lt hy).trans_le h2)
    exact ⟨by simpa only [x, PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x - c₀) 0).trans_lt (by rwa [← dist_eq_norm]),
      by simpa only [x, PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x - c₀) 1).trans_lt (by rwa [← dist_eq_norm])⟩
  rw [SimplicialTriangulation.isQuasiUniformShapeRegular_iff]
  refine ⟨hγ1_pos, (div_le_one hsMax_pos).mpr min_le_max, hcreg_pos, fun S hS ↦ ⟨?_, ?_⟩,
    fun S hS ↦ ?_⟩
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    rw [SimplicialTriangulation.elemDiam_apply]
    calc γ₁ * (uniformRectangleTriangulation hab hN).meshSize
      _ ≤ γ₁ * (sMax * (Real.sqrt 2 / (N : ℝ))) := mul_le_mul_of_nonneg_left hmesh_ub hγ1_pos.le
      _ = sMin * (Real.sqrt 2 / (N : ℝ)) := by dsimp [γ₁]; field_simp [hsMax_pos.ne']
      _ ≤ Metric.diam (T.map φ hφ_inj).closedInterior := (hdiam_bounds T hT).1
  · rw [one_mul]; exact (uniformRectangleTriangulation hab hN).le_meshSize hS
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    have hinvN : 0 < 1 / (N : ℝ) := div_pos one_pos hNpos
    have hstep1 : 1 / (6 * (N : ℝ)) = (1 / 6 : ℝ) * (1 / (N : ℝ)) := by ring
    obtain ⟨i, j, rfl | rfl⟩ := (TaylorHood.mem_uniformTriMesh_iff hN).mp hT
    · let c₀ : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 ![((i : ℝ) + 2 / 3) / (N : ℝ), ((j : ℝ) + 1 / 3) / (N : ℝ)]
      refine ⟨φ c₀, interior_maximal (fun y hy ↦ ?_) Metric.isOpen_ball⟩
      rw [Affine.Simplex.closedInterior_map]
      refine ⟨boxAffineMapInv hab y, ?_, boxAffineMap_comp_boxAffineMapInv hab y⟩
      obtain ⟨hc0, hc1⟩ := hball_step c₀ y hy
      obtain ⟨h0l, h0u⟩ := abs_lt.mp hc0; obtain ⟨h1l, h1u⟩ := abs_lt.mp hc1
      simp only [c₀, Matrix.cons_val_zero, Matrix.cons_val_one] at h0l h0u h1l h1u
      rw [TaylorHood.mem_lowerTri_closedInterior_iff hN i j]
      have hs0 : ((i : ℝ) + 2 / 3) / (N : ℝ) = (i : ℝ) / N + (2 / 3) * (1 / N) := by ring
      have hs1 : ((j : ℝ) + 1 / 3) / (N : ℝ) = (j : ℝ) / N + (1 / 3) * (1 / N) := by ring
      have hsi : ((i : ℝ) + 1) / (N : ℝ) = (i : ℝ) / N + 1 / N := add_div _ _ _
      have hsj : ((j : ℝ) + 1) / (N : ℝ) = (j : ℝ) / N + 1 / N := add_div _ _ _
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · let c₀ : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 ![((i : ℝ) + 1 / 3) / (N : ℝ), ((j : ℝ) + 2 / 3) / (N : ℝ)]
      refine ⟨φ c₀, interior_maximal (fun y hy ↦ ?_) Metric.isOpen_ball⟩
      rw [Affine.Simplex.closedInterior_map]
      refine ⟨boxAffineMapInv hab y, ?_, boxAffineMap_comp_boxAffineMapInv hab y⟩
      obtain ⟨hc0, hc1⟩ := hball_step c₀ y hy
      obtain ⟨h0l, h0u⟩ := abs_lt.mp hc0; obtain ⟨h1l, h1u⟩ := abs_lt.mp hc1
      simp only [c₀, Matrix.cons_val_zero, Matrix.cons_val_one] at h0l h0u h1l h1u
      rw [TaylorHood.mem_upperTri_closedInterior_iff hN i j]
      have hs0 : ((i : ℝ) + 1 / 3) / (N : ℝ) = (i : ℝ) / N + (1 / 3) * (1 / N) := by ring
      have hs1 : ((j : ℝ) + 2 / 3) / (N : ℝ) = (j : ℝ) / N + (2 / 3) * (1 / N) := by ring
      have hsi : ((i : ℝ) + 1) / (N : ℝ) = (i : ℝ) / N + 1 / N := add_div _ _ _
      have hsj : ((j : ℝ) + 1) / (N : ℝ) = (j : ℝ) / N + 1 / N := add_div _ _ _
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ConcreteTriangulations

end FiniteElement

end
