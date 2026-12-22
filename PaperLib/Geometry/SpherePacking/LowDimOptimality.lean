module

public import PaperLib.Geometry.SpherePacking.ClosePackingLattice
public import PaperLib.Geometry.SpherePacking.DensestLattice
public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski

import PaperLib.Geometry.SpherePacking.TruncatedVoronoi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Low-Dimensional Lattice Sphere-Packing Optimality and Hermite Bounds ($n = 2, 3$)

This module defines the lattice center density `ZLattice.centerDensity` in
`EuclideanSpace ℝ (Fin n)` and establishes unconditional lattice sphere-packing optimality and
sharp Hermite bounds in dimensions $2$ and $3$ (Thue's planar theorem via
`EuclideanGeometry.latticePackingDensity_two_eq` and Gauss's three-dimensional theorem via
Lagrange–Gauss two-dimensional reduction on an adapted triangular lattice basis), together with
exact density and `ZLattice.IsDensestLattice` evaluations for the planar hexagonal lattice $A_2$
and the three-dimensional octahedral / face-centered cubic lattices and strict-suboptimality
witnesses for $\mathbb{Z}^2$ and $\mathbb{Z}^3$.

## Main declarations

- **Center density**: `ZLattice.centerDensity`, `ZLattice.centerDensity_def`,
  `ZLattice.centerDensity_bot_of_pos`, `ZLattice.centerDensity_bot_succ`,
  `ZLattice.centerDensity_nonneg`, `ZLattice.centerDensity_pos`,
  `ZLattice.canonicalPackingDensity_eq_centerDensity_mul`, `ZLattice.AreSimilar.centerDensity_eq`,
  `ZLattice.canonicalPackingDensity_le_iff_centerDensity_le`,
  `ZLattice.isDensestLattice_iff_forall_centerDensity_le`.
- **Two-dimensional optimality (Thue)**: `ZLattice.hermite_two_le`,
  `ZLattice.centerDensity_le_fin_two`, `ZLattice.canonicalPackingDensity_le_fin_two`,
  `EuclideanGeometry.planarHexColLattice_coe`, `ZLattice.minNorm_planarHexColLattice`,
  `ZLattice.covolume_planarHexColLattice`, `ZLattice.centerDensity_planarHexColLattice`,
  `ZLattice.canonicalPackingDensity_planarHexColLattice`,
  `ZLattice.isDensestLattice_planarHexColLattice`, `ZLattice.isDensestLattice_fin_two_iff`,
  `ZLattice.centerDensity_span_basisFun_two`, `ZLattice.not_isDensestLattice_span_basisFun_two`.
- **Three-dimensional optimality (Gauss)**: `ZLattice.hermite_three_le`,
  `ZLattice.centerDensity_le_fin_three`, `ZLattice.canonicalPackingDensity_le_fin_three`,
  `EuclideanGeometry.octahedralPackingColLattice_coe`, `EuclideanGeometry.fccHexColLattice_coe`,
  `ZLattice.minNorm_octahedralPackingColLattice`, `ZLattice.covolume_octahedralPackingColLattice`,
  `ZLattice.centerDensity_octahedralPackingColLattice`,
  `ZLattice.canonicalPackingDensity_octahedralPackingColLattice`,
  `ZLattice.isDensestLattice_octahedralPackingColLattice`,
  `ZLattice.areSimilar_fccHexColLattice_octahedral`, `ZLattice.minNorm_fccHexColLattice`,
  `ZLattice.covolume_fccHexColLattice`, `ZLattice.centerDensity_fccHexColLattice`,
  `ZLattice.canonicalPackingDensity_fccHexColLattice`, `ZLattice.isDensestLattice_fccHexColLattice`,
  `ZLattice.isDensestLattice_fin_three_iff`, `ZLattice.centerDensity_span_basisFun_three`,
  `ZLattice.not_isDensestLattice_span_basisFun_three`.

## References

* Trajano Pires da Nóbrega Neto, Antonio Aparecido de Andrade, Jéfferson Luiz Rocha Bastos,
  Robson Ricardo de Araujo, José Carmelo Interlando, *Algebraic Lattices Arising from Congruence
  Submodules in Subfields of $p$-th Cyclotomic Fields*, arXiv:2608.17056 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open EuclideanGeometry MeasureTheory Metric Module Set Submodule
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

private lemma nontrivial_euclid {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h
    simp at h0⟩

private lemma volume_real_unitBall_pos (n : ℕ) :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one))
    measure_ball_lt_top.ne

private lemma volume_real_unitBall_fin_two :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
  simp [ENNReal.toReal_ofReal Real.pi_nonneg]

private lemma volume_real_unitBall_fin_three :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 / 3 * Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-! ### Center density of a lattice in $\mathbb{R}^n$ -/

section CenterDensity

/-- Center density $\delta(L) = (\mathrm{minNorm}(L) / 2)^n / \mathrm{covolume}(L)$ of a
lattice $L \le \mathbb{R}^n$. -/
def centerDensity {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (minNorm L / 2) ^ n / covolume L

/-- Unfolding identity for `ZLattice.centerDensity`. -/
theorem centerDensity_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    centerDensity L = (minNorm L / 2) ^ n / covolume L := rfl

/-- On $\bot \le \mathbb{R}^n$ ($n > 0$), `centerDensity` vanishes. -/
theorem centerDensity_bot_of_pos {n : ℕ} (hn : 0 < n) :
    centerDensity (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [centerDensity_def, minNorm_bot, zero_div, zero_pow hn.ne', zero_div]

/-- On $\bot \le \mathbb{R}^{n+1}$, `centerDensity` vanishes. -/
@[simp, grind =]
theorem centerDensity_bot_succ (n : ℕ) :
    centerDensity (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1)))) = 0 :=
  centerDensity_bot_of_pos (Nat.succ_pos n)

/-- `centerDensity L` is nonnegative for every $L \le \mathbb{R}^n$. -/
theorem centerDensity_nonneg {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ centerDensity L :=
  div_nonneg (pow_nonneg (div_nonneg (minNorm_nonneg L) zero_le_two) n) ENNReal.toReal_nonneg

/-- `centerDensity L` is strictly positive for a discrete full-rank lattice ($n > 0$). -/
theorem centerDensity_pos {n : ℕ} (hn : 0 < n) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] : 0 < centerDensity L :=
  have := nontrivial_euclid hn
  div_pos (pow_pos (half_pos (minNorm_pos L)) n) (covolume_pos L volume)

/-- Relation `canonicalPackingDensity L = centerDensity L * vol(B_n)` for $n > 0$. -/
theorem canonicalPackingDensity_eq_centerDensity_mul {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    canonicalPackingDensity L =
      centerDensity L * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [canonicalPackingDensity_eq_mul_volume_unitBall hn L, centerDensity_def, div_mul_eq_mul_div]

/-- Lattice similarity preserves `centerDensity` for $n > 0$. -/
theorem AreSimilar.centerDensity_eq {n : ℕ} (hn : 0 < n)
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (h : AreSimilar L₁ L₂) : centerDensity L₁ = centerDensity L₂ := by
  have hcan := h.canonicalPackingDensity_eq hn
  rw [canonicalPackingDensity_eq_centerDensity_mul hn L₁,
    canonicalPackingDensity_eq_centerDensity_mul hn L₂] at hcan
  exact mul_right_cancel₀ (volume_real_unitBall_pos n).ne' hcan

/-- Comparison of `canonicalPackingDensity` reduces to `centerDensity` ($n > 0$). -/
theorem canonicalPackingDensity_le_iff_centerDensity_le {n : ℕ} (hn : 0 < n)
    (L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    canonicalPackingDensity L₁ ≤ canonicalPackingDensity L₂ ↔
      centerDensity L₁ ≤ centerDensity L₂ := by
  rw [canonicalPackingDensity_eq_centerDensity_mul hn L₁,
    canonicalPackingDensity_eq_centerDensity_mul hn L₂]
  exact mul_le_mul_iff_left₀ (volume_real_unitBall_pos n)

/-- A discrete full-rank lattice $L_0 \le \mathbb{R}^n$ ($n > 0$) is densest iff it maximizes
`centerDensity` over all discrete full-rank lattices in $\mathbb{R}^n$. -/
theorem isDensestLattice_iff_forall_centerDensity_le {n : ℕ} (hn : 0 < n)
    (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L₀] [IsZLattice ℝ L₀] :
    IsDensestLattice L₀ ↔
      ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L],
        centerDensity L ≤ centerDensity L₀ := by
  rw [isDensestLattice_iff]
  exact forall₃_congr fun L _ _ ↦ canonicalPackingDensity_le_iff_centerDensity_le hn L L₀

end CenterDensity

/-! ### Two-dimensional optimality (Thue) and the planar hexagonal lattice $A_2$ -/

section DimensionTwo

/-- **Hermite's inequality in dimension $2$ ($\gamma_2^2 = 4/3$)**: every discrete full-rank lattice
$L \le \mathbb{R}^2$ satisfies $3\,\mathrm{minNorm}(L)^4 \le 4\,\mathrm{covolume}(L)^2$. -/
theorem hermite_two_le (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    3 * minNorm L ^ 4 ≤ 4 * covolume L ^ 2 := by
  have := nontrivial_euclid (n := 2) (by decide)
  have hm_pos : 0 < minNorm L := minNorm_pos L
  have hcov_pos : 0 < covolume L := covolume_pos L volume
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ L) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  let b : Basis (Fin 2) ℤ L := (Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq hcard)
  let e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b.ofZLatticeBasis ℝ L
  let r : ℝ := 2 / minNorm L
  have hr : 0 < r := by positivity
  let v : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    e.unitsSMul fun _ ↦ Units.mk0 r hr.ne'
  have hv_pack : IsSpherePacking 1
      (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [isSpherePacking_iff]
    refine ⟨one_pos, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨zx, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    obtain ⟨zy, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
    let x₀ : EuclideanSpace ℝ (Fin 2) := ∑ i, zx i • e i
    let y₀ : EuclideanSpace ℝ (Fin 2) := ∑ i, zy i • e i
    have hdiff_eq : (∑ i, zx i • v i) - (∑ i, zy i • v i) = r • (x₀ - y₀) := by
      simp only [x₀, y₀, v, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
        ← Int.cast_smul_eq_zsmul ℝ, smul_sub, Finset.smul_sum, smul_comm r]
    have hx₀ : x₀ ∈ L := L.sum_mem fun i _ ↦ L.smul_mem (zx i) (by
      simp [e, Basis.ofZLatticeBasis_apply])
    have hy₀ : y₀ ∈ L := L.sum_mem fun i _ ↦ L.smul_mem (zy i) (by
      simp [e, Basis.ofZLatticeBasis_apply])
    have hxy₀ : x₀ - y₀ ≠ 0 := fun h0 ↦ hxy (sub_eq_zero.mp (by rw [hdiff_eq, h0, smul_zero]))
    have hmin := minNorm_le_norm (L.sub_mem hx₀ hy₀) hxy₀
    rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg hr.le]
    calc 2 * 1 = r * minNorm L := by dsimp only [r]; field_simp [hm_pos.ne']
      _ ≤ r * ‖x₀ - y₀‖ := mul_le_mul_of_nonneg_left hmin hr.le
  have hdens := unitBall_div_fundamentalDomain_le_latticePackingDensity v hv_pack
  rw [latticePackingDensity_two_eq, volume_real_unitBall_fin_two,
    volume_real_zspan_fundamentalDomain_smul e hr,
    ← covolume_eq_measure_fundamentalDomain L volume (isAddFundamentalDomain b volume)] at hdens
  have hdiv : Real.pi / (r ^ 2 * covolume L) ≤ Real.pi / (2 * Real.sqrt 3) := hdens
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hden_le : 2 * Real.sqrt 3 ≤ r ^ 2 * covolume L := by
    have hmul : Real.pi * (2 * Real.sqrt 3) ≤ Real.pi * (r ^ 2 * covolume L) :=
      (div_le_div_iff₀ (mul_pos (pow_pos hr 2) hcov_pos) (by positivity)).mp hdiv
    exact le_of_mul_le_mul_left hmul Real.pi_pos
  have hlin : Real.sqrt 3 * minNorm L ^ 2 ≤ 2 * covolume L := by
    have hr_sq : r ^ 2 * covolume L = 4 * covolume L / minNorm L ^ 2 := by
      dsimp only [r]; field_simp [hm_pos.ne']; ring
    rw [hr_sq, le_div_iff₀ (pow_pos hm_pos 2)] at hden_le
    linarith
  have hsq : (Real.sqrt 3 * minNorm L ^ 2) ^ 2 ≤ (2 * covolume L) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin 2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Every discrete full-rank lattice $L \le \mathbb{R}^2$ has center density at most
$1 / (2\sqrt{3})$. -/
theorem centerDensity_le_fin_two (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    centerDensity L ≤ 1 / (2 * Real.sqrt 3) := by
  have hcov_pos : 0 < covolume L := covolume_pos L volume
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt 3 * minNorm L ^ 2) ^ 2 ≤ (2 * covolume L) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_pow]
    norm_num
    exact hermite_two_le L
  have hprod_nn : 0 ≤ Real.sqrt 3 * minNorm L ^ 2 := by positivity
  have hlin : Real.sqrt 3 * minNorm L ^ 2 ≤ 2 * covolume L := by
    nlinarith [minNorm_nonneg L]
  rw [centerDensity_def,
    show (minNorm L / 2) ^ 2 / covolume L volume = minNorm L ^ 2 / (4 * covolume L volume) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Every discrete full-rank lattice $L \le \mathbb{R}^2$ has canonical packing density at most
$\pi / (2\sqrt{3})$. -/
theorem canonicalPackingDensity_le_fin_two (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    canonicalPackingDensity L ≤ Real.pi / (2 * Real.sqrt 3) := by
  rw [canonicalPackingDensity_eq_centerDensity_mul (by decide) L, volume_real_unitBall_fin_two]
  calc centerDensity L * Real.pi ≤ (1 / (2 * Real.sqrt 3)) * Real.pi :=
        mul_le_mul_of_nonneg_right (centerDensity_le_fin_two L) Real.pi_pos.le
    _ = Real.pi / (2 * Real.sqrt 3) := by ring

end DimensionTwo
end ZLattice

namespace EuclideanGeometry

/-- The underlying point set of `planarHexMatrix.euclideanColLattice` equals `planarHexLattice`. -/
theorem planarHexColLattice_coe :
    (planarHexMatrix.euclideanColLattice : Set (EuclideanSpace ℝ (Fin 2))) = planarHexLattice := by
  ext x
  simp only [SetLike.mem_coe, Matrix.mem_euclideanColLattice_iff, mem_planarHexLattice_iff,
    euclideanLatticePoint_def]

end EuclideanGeometry

namespace ZLattice
section DimensionTwo

private lemma minNorm_eq_two_of_colLattice {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (hd : 0 < d)
    (hpack : IsSpherePacking 1 (B.euclideanColLattice : Set (EuclideanSpace ℝ (Fin d))))
    {j₀ : Fin d} (hj₀ : ‖WithLp.toLp 2 (B.col j₀)‖ = 2) :
    minNorm B.euclideanColLattice = 2 := by
  have := nontrivial_euclid hd
  have hdt := Matrix.discreteTopology_euclideanColLattice hB
  have hlat := @Matrix.isZLattice_euclideanColLattice d B hB hdt
  refine le_antisymm ?_ ((le_minNorm_iff B.euclideanColLattice).mpr fun v hvL hv0 ↦ ?_)
  · have hmem : WithLp.toLp 2 (B.col j₀) ∈ B.euclideanColLattice :=
      Matrix.euclideanColLattice_def B ▸ Submodule.subset_span ⟨j₀, rfl⟩
    have hne : WithLp.toLp 2 (B.col j₀) ≠ 0 := fun h0 ↦ by simp [h0] at hj₀
    exact hj₀ ▸ minNorm_le_norm hmem hne
  · have hd2 := hpack.dist_le hvL B.euclideanColLattice.zero_mem hv0
    rwa [dist_zero_right, mul_one] at hd2

/-- Minimal nonzero norm of `planarHexMatrix.euclideanColLattice` is `2`. -/
@[simp, grind =]
theorem minNorm_planarHexColLattice : minNorm planarHexMatrix.euclideanColLattice = 2 := by
  refine minNorm_eq_two_of_colLattice det_planarHexMatrix_ne_zero (by decide)
    (planarHexColLattice_coe.symm ▸ isSpherePacking_planarHexLattice) (j₀ := 0) ?_
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by norm_num), Fin.sum_univ_two, planarHexMatrix_def]
  norm_num

/-- Covolume of `planarHexMatrix.euclideanColLattice` is `2 * √3`. -/
@[simp, grind =]
theorem covolume_planarHexColLattice :
    covolume planarHexMatrix.euclideanColLattice = 2 * Real.sqrt 3 := by
  rw [Matrix.covolume_euclideanColLattice det_planarHexMatrix_ne_zero, Matrix.det_fin_two,
    planarHexMatrix_def]
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  simp only [Matrix.of_apply]
  rw [show (2 : ℝ) * Real.sqrt 3 - 1 * 0 = 2 * Real.sqrt 3 by ring, abs_of_pos (by positivity)]

/-- Center density of `planarHexMatrix.euclideanColLattice` is `1 / (2 * √3)`. -/
@[simp, grind =]
theorem centerDensity_planarHexColLattice :
    centerDensity planarHexMatrix.euclideanColLattice = 1 / (2 * Real.sqrt 3) := by
  rw [centerDensity_def, minNorm_planarHexColLattice, covolume_planarHexColLattice]
  norm_num

/-- Canonical packing density of `planarHexMatrix.euclideanColLattice` is `π / (2 * √3)`. -/
@[simp, grind =]
theorem canonicalPackingDensity_planarHexColLattice :
    canonicalPackingDensity planarHexMatrix.euclideanColLattice = Real.pi / (2 * Real.sqrt 3) := by
  have := Matrix.discreteTopology_euclideanColLattice det_planarHexMatrix_ne_zero
  have := Matrix.isZLattice_euclideanColLattice det_planarHexMatrix_ne_zero
  rw [canonicalPackingDensity_eq_centerDensity_mul (by decide), centerDensity_planarHexColLattice,
    volume_real_unitBall_fin_two]
  ring

/-- The planar hexagonal lattice `planarHexMatrix.euclideanColLattice` is a densest lattice in
$\mathbb{R}^2$. -/
theorem isDensestLattice_planarHexColLattice :
    IsDensestLattice planarHexMatrix.euclideanColLattice := by
  rw [isDensestLattice_iff]
  intro L _ _
  rw [canonicalPackingDensity_planarHexColLattice]
  exact canonicalPackingDensity_le_fin_two L

/-- A discrete full-rank lattice $L \le \mathbb{R}^2$ is densest iff its center density equals
$1 / (2\sqrt{3})$. -/
theorem isDensestLattice_fin_two_iff (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    IsDensestLattice L ↔ centerDensity L = 1 / (2 * Real.sqrt 3) := by
  have := Matrix.discreteTopology_euclideanColLattice det_planarHexMatrix_ne_zero
  have := Matrix.isZLattice_euclideanColLattice det_planarHexMatrix_ne_zero
  rw [isDensestLattice_iff_forall_centerDensity_le (by decide) L]
  refine ⟨fun h ↦ le_antisymm (centerDensity_le_fin_two L) ?_, fun heq M _ _ ↦ ?_⟩
  · simpa [centerDensity_planarHexColLattice] using h planarHexMatrix.euclideanColLattice
  · exact (centerDensity_le_fin_two M).trans_eq heq.symm

/-- Standard $\mathbb{Z}^2 \le \mathbb{R}^2$ has center density `1 / 4`. -/
theorem centerDensity_span_basisFun_two :
    centerDensity (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))) = 1 / 4 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ (Set.range b)
  have hUni := isUnimodular_span_orthonormalBasis b
  have : DiscreteTopology L := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨hUni.span_eq_top⟩
  rw [centerDensity_def, minNorm_span_orthonormalBasis b, hUni.covolume_eq_one]
  norm_num

/-- Standard $\mathbb{Z}^2 \le \mathbb{R}^2$ is strictly suboptimal (not a densest lattice). -/
theorem not_isDensestLattice_span_basisFun_two :
    ¬ IsDensestLattice (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ (Set.range b)
  have hUni := isUnimodular_span_orthonormalBasis b
  have : DiscreteTopology L := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨hUni.span_eq_top⟩
  rw [isDensestLattice_fin_two_iff L, centerDensity_span_basisFun_two]
  intro heq
  have h23 : 2 * Real.sqrt 3 = 4 := by
    have hinv := congrArg (·⁻¹) heq
    simpa [one_div] using hinv.symm
  have hsq : (2 * Real.sqrt 3) ^ 2 = 16 := by rw [h23]; norm_num
  have h12 : (2 * Real.sqrt 3) ^ 2 = 12 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith

end DimensionTwo

/-! ### Three-dimensional optimality (Gauss) and the octahedral / FCC lattices -/

section DimensionThree

private lemma hermite_three_ratio_bound {x y P Q a t : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2)
    (hP_lb : 1 - x ^ 2 ≤ P) (hQ_lb : 1 - y ^ 2 ≤ Q) (hPQ : P ≤ Q)
    (ha0 : 0 ≤ a) (haP : 2 * a ≤ P)
    (ht_eq : t = (x - y) ^ 2 ∨ t = (1 - x - y) ^ 2)
    (hsum_lb : 1 - t ≤ P + Q - 2 * a) :
    1 / 2 ≤ P * Q - a ^ 2 := by
  have hP_three4 : 3 / 4 ≤ P := by nlinarith
  rcases le_or_gt (5 / 6) P with hP56 | hP56
  · have hQ56 : 5 / 6 ≤ Q := hP56.trans hPQ
    have h4a : 4 * a ^ 2 ≤ P ^ 2 := by nlinarith
    have hPQ' : P ^ 2 ≤ P * Q := by rw [sq]; exact mul_le_mul_of_nonneg_left hPQ (by linarith)
    nlinarith [sq_nonneg (P - 5 / 6)]
  · rcases lt_or_ge (1 - t) Q with hQC | hQC
    · have hx25 : 2 / 5 < x := by
        by_contra hle; push Not at hle
        nlinarith [sq_nonneg x]
      have hQ78 : 7 / 8 ≤ Q := by
        rcases le_or_gt y (1 / 3) with hy13 | hy13
        · nlinarith [sq_nonneg y]
        · have ht_le : t ≤ 1 / 8 := by
            rcases ht_eq with rfl | rfl
            · have hxy_le : x - y ≤ 1 / 6 := by linarith
              have hyx_le : y - x ≤ 1 / 10 := by linarith
              have habs : |x - y| ≤ 1 / 6 := abs_le.mpr ⟨by linarith, hxy_le⟩
              nlinarith [sq_abs (x - y), abs_nonneg (x - y)]
            · have h1xy0 : 0 ≤ 1 - x - y := by linarith
              have h1xy1 : 1 - x - y ≤ 4 / 15 := by linarith
              nlinarith
          linarith
      have h4a : 4 * a ^ 2 ≤ P ^ 2 := by nlinarith
      have hPQ78 : P * (7 / 8 : ℝ) ≤ P * Q := mul_le_mul_of_nonneg_left hQ78 (by linarith)
      have h56p : 0 ≤ (5 / 6 - P) * P := mul_nonneg (by linarith) (by linarith)
      linarith
    · let C := 1 - t
      let P₀ := 1 - x ^ 2
      let Q₀ := 1 - y ^ 2
      have hC_eq : C = 1 - t := rfl
      have hQ0_le_Q : Q₀ ≤ Q := hQ_lb
      have hP0_le_P : P₀ ≤ P := hP_lb
      have hQ0_nonneg : 0 ≤ Q₀ := by nlinarith
      have hP_nonneg : 0 ≤ P := by linarith
      have h2a_le : 2 * a ≤ P + Q - C := by linarith
      have h4a_sq : 4 * a ^ 2 ≤ (P + Q - C) ^ 2 := by nlinarith
      have hstepQ :
          4 * P * Q₀ - (P + Q₀ - C) ^ 2 ≤ 4 * P * Q - (P + Q - C) ^ 2 := by
        have hfac :
            (4 * P * Q - (P + Q - C) ^ 2) - (4 * P * Q₀ - (P + Q₀ - C) ^ 2) =
              (Q - Q₀) * (2 * P + (C - Q) + (C - Q₀)) := by ring
        have hpos : 0 ≤ (Q - Q₀) * (2 * P + (C - Q) + (C - Q₀)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hstepP :
          4 * P₀ * Q₀ - (P₀ + Q₀ - C) ^ 2 ≤ 4 * P * Q₀ - (P + Q₀ - C) ^ 2 := by
        have hPC : P ≤ C := hPQ.trans hQC
        have hfac :
            (4 * P * Q₀ - (P + Q₀ - C) ^ 2) - (4 * P₀ * Q₀ - (P₀ + Q₀ - C) ^ 2) =
              (P - P₀) * (2 * Q₀ + (C - P) + (C - P₀)) := by ring
        have hpos : 0 ≤ (P - P₀) * (2 * Q₀ + (C - P) + (C - P₀)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hbase : 2 ≤ 4 * P₀ * Q₀ - (P₀ + Q₀ - C) ^ 2 := by
        rcases ht_eq with rfl | rfl
        · have hid :
              4 * P₀ * Q₀ - (P₀ + Q₀ - C) ^ 2 - 2 =
                4 * ((1 / 2 - x) * x + (1 / 2 - y) * y + (1 / 2 - x) * (1 / 2 - y)) := by
            dsimp only [P₀, Q₀, C]; ring
          have h1 : 0 ≤ (1 / 2 - x) * x := mul_nonneg (by linarith) hx0
          have h2 : 0 ≤ (1 / 2 - y) * y := mul_nonneg (by linarith) hy0
          have h3 : 0 ≤ (1 / 2 - x) * (1 / 2 - y) := mul_nonneg (by linarith) (by linarith)
          linarith
        · have htx : (1 - x - y) ^ 2 ≤ x ^ 2 := by
            have : P₀ ≤ C := hP0_le_P.trans (hPQ.trans hQC)
            dsimp only [P₀, C] at this; linarith
          have h2xy : 1 ≤ 2 * x + y := by
            have h0 : 0 ≤ 1 - x - y := by linarith
            nlinarith
          let u := 1 / 2 - x
          let v := 1 / 2 - y
          have hu0 : 0 ≤ u := by dsimp only [u]; linarith
          have hv0 : 0 ≤ v := by dsimp only [v]; linarith
          have huv : u + v ≤ 1 / 2 := by dsimp only [u, v]; linarith
          have hid :
              4 * P₀ * Q₀ - (P₀ + Q₀ - C) ^ 2 - 2 =
                2 * ((u + v) * (1 - 2 * (u + v)) + 4 * u * v * (1 - u - v)) := by
            dsimp only [P₀, Q₀, C, u, v]; ring
          have h1 : 0 ≤ (u + v) * (1 - 2 * (u + v)) := mul_nonneg (by linarith) (by linarith)
          have h2 : 0 ≤ 4 * u * v * (1 - u - v) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0) hv0) (by linarith)
          linarith
      linarith

private lemma exists_lattice_basis_from_minVector
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ e : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      e 0 = minVector L ∧ ∀ i, e i ∈ L := by
  have := nontrivial_euclid (n := 3) (by decide)
  let v₁ := minVector L
  have hv₁_mem : v₁ ∈ L := minVector_mem L
  have hv₁_ne : v₁ ≠ 0 := minVector_ne_zero L
  have hspan_top : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ :=
    IsZLattice.span_top (K := ℝ) (L := L)
  have hw₂ : ∃ w₂ ∈ L, w₂ ∉ Submodule.span ℝ ({v₁} : Set (EuclideanSpace ℝ (Fin 3))) := by
    by_contra hsub; push Not at hsub
    have hle : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin 3))) ≤
        Submodule.span ℝ ({v₁} : Set (EuclideanSpace ℝ (Fin 3))) :=
      Submodule.span_le.mpr fun w hw ↦ hsub w hw
    rw [hspan_top, top_le_iff] at hle
    have hfin : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) =
        Module.finrank ℝ (Submodule.span ℝ ({v₁} : Set (EuclideanSpace ℝ (Fin 3)))) := by rw [hle]
    have hle1 : Module.finrank ℝ (Submodule.span ℝ ({v₁} : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    rw [finrank_top, finrank_euclideanSpace_fin] at hfin; omega
  obtain ⟨w₂, hw₂_mem, hw₂_not⟩ := hw₂
  have hw₃ : ∃ w₃ ∈ L, w₃ ∉ Submodule.span ℝ ({v₁, w₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
    by_contra hsub; push Not at hsub
    have hle : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin 3))) ≤
        Submodule.span ℝ ({v₁, w₂} : Set (EuclideanSpace ℝ (Fin 3))) :=
      Submodule.span_le.mpr fun w hw ↦ hsub w hw
    rw [hspan_top, top_le_iff] at hle
    have hfin : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) =
        Module.finrank ℝ (Submodule.span ℝ ({v₁, w₂} : Set (EuclideanSpace ℝ (Fin 3)))) := by
      rw [hle]
    have hle2 :
        Module.finrank ℝ (Submodule.span ℝ ({v₁, w₂} : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2 :=
      (finrank_span_le_card _).trans (by simpa using Finset.card_le_two)
    rw [finrank_top, finrank_euclideanSpace_fin] at hfin; omega
  obtain ⟨w₃, hw₃_mem, hw₃_not⟩ := hw₃
  let vecs : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![v₁, w₂, w₃]
  have hli : LinearIndependent ℝ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v₁ + c 1 • w₂ + c 2 • w₃ = 0 := by
      simpa [Fin.sum_univ_three, vecs, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      by_contra hc2_ne
      have hmem : w₃ ∈ Submodule.span ℝ ({v₁, w₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
        have hw3_eq : w₃ = (-(c 0 / c 2)) • v₁ + (-(c 1 / c 2)) • w₂ := by
          have hs : c 2 • w₃ = -(c 0 • v₁ + c 1 • w₂) := eq_neg_of_add_eq_zero_right hsum
          calc w₃ = (c 2)⁻¹ • (c 2 • w₃) := (inv_smul_smul₀ hc2_ne w₃).symm
            _ = (c 2)⁻¹ • -(c 0 • v₁ + c 1 • w₂) := by rw [hs]
            _ = (-(c 0 / c 2)) • v₁ + (-(c 1 / c 2)) • w₂ := by
              simp only [div_eq_inv_mul, smul_neg, smul_add, smul_smul, neg_smul, neg_add_rev]
              rw [add_comm]
        rw [hw3_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert v₁ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem v₁ rfl)))
      exact hw₃_not hmem
    rw [hc2, zero_smul, add_zero] at hsum
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      have hmem : w₂ ∈ Submodule.span ℝ ({v₁} : Set (EuclideanSpace ℝ (Fin 3))) := by
        have hw2_eq : w₂ = (-(c 0 / c 1)) • v₁ := by
          have hs : c 1 • w₂ = -(c 0 • v₁) := eq_neg_of_add_eq_zero_right hsum
          calc w₂ = (c 1)⁻¹ • (c 1 • w₂) := (inv_smul_smul₀ hc1_ne w₂).symm
            _ = (c 1)⁻¹ • -(c 0 • v₁) := by rw [hs]
            _ = (-(c 0 / c 1)) • v₁ := by
              rw [smul_neg, smul_smul, div_eq_inv_mul, neg_smul]
        rw [hw2_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact hw₂_not hmem
    rw [hc1, zero_smul, add_zero] at hsum
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv₁_ne
    intro i; fin_cases i <;> assumption
  let e := basisOfLinearIndependentOfCardEqFinrank' vecs hli (by simp)
  have he_coe : (e : Fin 3 → EuclideanSpace ℝ (Fin 3)) = vecs :=
    coe_basisOfLinearIndependentOfCardEqFinrank' vecs hli (by simp)
  refine ⟨e, ?_, fun i ↦ ?_⟩
  · simpa [vecs] using congrFun he_coe 0
  · fin_cases i
    · simpa [vecs, congrFun he_coe 0] using hv₁_mem
    · simpa [vecs, congrFun he_coe 1] using hw₂_mem
    · simpa [vecs, congrFun he_coe 2] using hw₃_mem

private lemma basis_triangular_zero_eq
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (he0 : e 0 = minVector L)
    (b : Basis (Fin 3) ℤ L)
    (hb0 : (∀ i : Fin 3, 0 < i → e.repr (b 0 : EuclideanSpace ℝ (Fin 3)) i = 0) ∧
      ((b 0 : EuclideanSpace ℝ (Fin 3)) = e 0 ∨
        ∀ i : Fin 3, |e.repr (b 0 : EuclideanSpace ℝ (Fin 3)) i| ≤ 1 / 2)) :
    (b 0 : EuclideanSpace ℝ (Fin 3)) = minVector L := by
  have := nontrivial_euclid (n := 3) (by decide)
  rcases hb0.2 with heq | hbd
  · exact heq.trans he0
  · exfalso
    have hsum : (b 0 : EuclideanSpace ℝ (Fin 3)) =
        e.repr (b 0 : EuclideanSpace ℝ (Fin 3)) 0 • minVector L := by
      conv_lhs => rw [← e.sum_repr (b 0 : EuclideanSpace ℝ (Fin 3))]
      rw [Fin.sum_univ_three, hb0.1 1 (by decide), hb0.1 2 (by decide), zero_smul, zero_smul,
        add_zero, add_zero, he0]
    have hnorm : ‖(b 0 : EuclideanSpace ℝ (Fin 3))‖ < minNorm L := by
      rw [hsum, norm_smul, Real.norm_eq_abs, norm_minVector L]
      have hm_pos : 0 < minNorm L := minNorm_pos L
      have habs : |e.repr (b 0 : EuclideanSpace ℝ (Fin 3)) 0| ≤ 1 / 2 := hbd 0
      nlinarith
    have hb_ne : (b 0 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h0 ↦
      b.ne_zero 0 (Subtype.ext h0)
    exact hnorm.not_ge (minNorm_le_norm (b 0).property hb_ne)

private noncomputable def orthoProj (v₁ w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  w - (⟪w, v₁⟫ / ‖v₁‖ ^ 2) • v₁

private lemma orthoProj_def (v₁ w : EuclideanSpace ℝ (Fin 3)) :
    orthoProj v₁ w = w - (⟪w, v₁⟫ / ‖v₁‖ ^ 2) • v₁ := rfl

private lemma orthoProj_zero (v₁ : EuclideanSpace ℝ (Fin 3)) : orthoProj v₁ 0 = 0 := by
  simp [orthoProj_def]

private lemma orthoProj_add (v₁ u w : EuclideanSpace ℝ (Fin 3)) :
    orthoProj v₁ (u + w) = orthoProj v₁ u + orthoProj v₁ w := by
  simp only [orthoProj_def, inner_add_left, add_div, add_smul]; abel

private lemma orthoProj_sub (v₁ u w : EuclideanSpace ℝ (Fin 3)) :
    orthoProj v₁ (u - w) = orthoProj v₁ u - orthoProj v₁ w := by
  simp only [orthoProj_def, inner_sub_left, sub_div, sub_smul]; abel

private lemma orthoProj_neg (v₁ u : EuclideanSpace ℝ (Fin 3)) :
    orthoProj v₁ (-u) = -orthoProj v₁ u := by
  simp only [orthoProj_def, inner_neg_left, neg_div, neg_smul]; abel

private lemma orthoProj_zsmul (v₁ : EuclideanSpace ℝ (Fin 3)) (k : ℤ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    orthoProj v₁ (k • u) = (k : ℝ) • orthoProj v₁ u := by
  simp only [orthoProj_def, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, mul_div_assoc,
    smul_sub, smul_smul]

private lemma orthoProj_self {v₁ : EuclideanSpace ℝ (Fin 3)} (hm : ‖v₁‖ ^ 2 ≠ 0) :
    orthoProj v₁ v₁ = 0 := by
  simp only [orthoProj_def, real_inner_self_eq_norm_sq, div_self hm, one_smul, sub_self]

private lemma orthoProj_inner {v₁ : EuclideanSpace ℝ (Fin 3)} (hm : ‖v₁‖ ^ 2 ≠ 0)
    (w : EuclideanSpace ℝ (Fin 3)) : ⟪orthoProj v₁ w, v₁⟫ = 0 := by
  simp only [orthoProj_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hm, sub_self]

private lemma norm_sq_eq_orthoProj_add {v₁ w : EuclideanSpace ℝ (Fin 3)} (hm : ‖v₁‖ ^ 2 ≠ 0)
    (r : ℝ) (hr : ⟪w, v₁⟫ = r * ‖v₁‖ ^ 2) :
    ‖w‖ ^ 2 = ‖orthoProj v₁ w‖ ^ 2 + r ^ 2 * ‖v₁‖ ^ 2 := by
  have hw_eq : w = orthoProj v₁ w + r • v₁ := by
    rw [orthoProj_def, hr, mul_div_cancel_right₀ r hm]; abel
  have hq_orth : ⟪orthoProj v₁ w, v₁⟫ = 0 := orthoProj_inner hm w
  conv_lhs => rw [hw_eq]
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, hq_orth]
  ring

private lemma covolume_sq_eq_proj_det
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 3) ℤ L) {v₁ : EuclideanSpace ℝ (Fin 3)}
    (hb0 : (b 0 : EuclideanSpace ℝ (Fin 3)) = v₁) (hm : ‖v₁‖ ^ 2 ≠ 0) :
    covolume L ^ 2 =
      ‖v₁‖ ^ 2 * (‖orthoProj v₁ (b 1 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 *
          ‖orthoProj v₁ (b 2 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 -
        ⟪orthoProj v₁ (b 1 : EuclideanSpace ℝ (Fin 3)),
          orthoProj v₁ (b 2 : EuclideanSpace ℝ (Fin 3))⟫ ^ 2) := by
  rw [covolume_sq_eq_det_gram L b, Matrix.det_fin_three]
  let p₂ := orthoProj v₁ (b 1 : EuclideanSpace ℝ (Fin 3))
  let p₃ := orthoProj v₁ (b 2 : EuclideanSpace ℝ (Fin 3))
  let c₂ : ℝ := ⟪(b 1 : EuclideanSpace ℝ (Fin 3)), v₁⟫ / ‖v₁‖ ^ 2
  let c₃ : ℝ := ⟪(b 2 : EuclideanSpace ℝ (Fin 3)), v₁⟫ / ‖v₁‖ ^ 2
  have hb1 : (b 1 : EuclideanSpace ℝ (Fin 3)) = p₂ + c₂ • v₁ := by
    dsimp only [p₂, c₂, orthoProj]; abel
  have hb2 : (b 2 : EuclideanSpace ℝ (Fin 3)) = p₃ + c₃ • v₁ := by
    dsimp only [p₃, c₃, orthoProj]; abel
  have hp1 : ⟪p₂, v₁⟫ = 0 := orthoProj_inner hm _
  have hp2 : ⟪p₃, v₁⟫ = 0 := orthoProj_inner hm _
  have hp1' : ⟪v₁, p₂⟫ = 0 := by rw [real_inner_comm, hp1]
  have hp2' : ⟪v₁, p₃⟫ = 0 := by rw [real_inner_comm, hp2]
  simp only [Matrix.gram_apply, hb0]
  rw [real_inner_self_eq_norm_sq v₁]
  have g01 : ⟪v₁, (b 1 : EuclideanSpace ℝ (Fin 3))⟫ = c₂ * ‖v₁‖ ^ 2 := by
    rw [hb1, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp1', zero_add]
  have g02 : ⟪v₁, (b 2 : EuclideanSpace ℝ (Fin 3))⟫ = c₃ * ‖v₁‖ ^ 2 := by
    rw [hb2, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp2', zero_add]
  have g10 : ⟪(b 1 : EuclideanSpace ℝ (Fin 3)), v₁⟫ = c₂ * ‖v₁‖ ^ 2 := by rw [real_inner_comm, g01]
  have g20 : ⟪(b 2 : EuclideanSpace ℝ (Fin 3)), v₁⟫ = c₃ * ‖v₁‖ ^ 2 := by rw [real_inner_comm, g02]
  have g11 : ⟪(b 1 : EuclideanSpace ℝ (Fin 3)), (b 1 : EuclideanSpace ℝ (Fin 3))⟫ =
      ‖p₂‖ ^ 2 + c₂ ^ 2 * ‖v₁‖ ^ 2 := by
    rw [hb1, real_inner_self_eq_norm_sq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_smul_right, hp1]; ring
  have g22 : ⟪(b 2 : EuclideanSpace ℝ (Fin 3)), (b 2 : EuclideanSpace ℝ (Fin 3))⟫ =
      ‖p₃‖ ^ 2 + c₃ ^ 2 * ‖v₁‖ ^ 2 := by
    rw [hb2, real_inner_self_eq_norm_sq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_smul_right, hp2]; ring
  have g12 : ⟪(b 1 : EuclideanSpace ℝ (Fin 3)), (b 2 : EuclideanSpace ℝ (Fin 3))⟫ =
      ⟪p₂, p₃⟫ + c₂ * c₃ * ‖v₁‖ ^ 2 := by
    conv_lhs => rw [hb1, hb2]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right, hp1, mul_zero,
      add_zero, real_inner_smul_left, hp2', mul_zero, zero_add, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have g21 : ⟪(b 2 : EuclideanSpace ℝ (Fin 3)), (b 1 : EuclideanSpace ℝ (Fin 3))⟫ =
      ⟪p₂, p₃⟫ + c₂ * c₃ * ‖v₁‖ ^ 2 := by
    rw [real_inner_comm, g12]
  rw [g01, g02, g10, g20, g11, g22, g12, g21]
  change _ = ‖v₁‖ ^ 2 * (‖p₂‖ ^ 2 * ‖p₃‖ ^ 2 - ⟪p₂, p₃⟫ ^ 2)
  ring

private lemma proj_comb_norm_sq_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p₂ p₃ : E) (a b : ℝ) :
    ‖p₂‖ ^ 2 * ‖a • p₂ + b • p₃‖ ^ 2 =
      (a * ‖p₂‖ ^ 2 + b * ⟪p₂, p₃⟫) ^ 2 +
        b ^ 2 * (‖p₂‖ ^ 2 * ‖p₃‖ ^ 2 - ⟪p₂, p₃⟫ ^ 2) := by
  have hnorm : ‖a • p₂ + b • p₃‖ ^ 2 =
      a ^ 2 * ‖p₂‖ ^ 2 + 2 * a * b * ⟪p₂, p₃⟫ + b ^ 2 * ‖p₃‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hnorm]; ring

private lemma proj_comb_det_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p₂ p₃ : E) (a b c d : ℝ) :
    ‖a • p₂ + b • p₃‖ ^ 2 * ‖c • p₂ + d • p₃‖ ^ 2 -
        ⟪a • p₂ + b • p₃, c • p₂ + d • p₃⟫ ^ 2 =
      (a * d - b * c) ^ 2 * (‖p₂‖ ^ 2 * ‖p₃‖ ^ 2 - ⟪p₂, p₃⟫ ^ 2) := by
  have h1 : ‖a • p₂ + b • p₃‖ ^ 2 =
      a ^ 2 * ‖p₂‖ ^ 2 + 2 * a * b * ⟪p₂, p₃⟫ + b ^ 2 * ‖p₃‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : ‖c • p₂ + d • p₃‖ ^ 2 =
      c ^ 2 * ‖p₂‖ ^ 2 + 2 * c * d * ⟪p₂, p₃⟫ + d ^ 2 * ‖p₃‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have h12 : ⟪a • p₂ + b • p₃, c • p₂ + d • p₃⟫ =
      a * c * ‖p₂‖ ^ 2 + (a * d + b * c) * ⟪p₂, p₃⟫ + b * d * ‖p₃‖ ^ 2 := by
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm p₃ p₂]
    ring
  rw [h1, h2, h12]; ring

private lemma hermite_three_lagrange_step (p₂ p₃ : EuclideanSpace ℝ (Fin 3))
    (hD_pos : 0 < ‖p₂‖ ^ 2 * ‖p₃‖ ^ 2 - ⟪p₂, p₃⟫ ^ 2) :
    ∃ a₀ b₀ c₀ d₀ : ℤ, a₀ * d₀ - b₀ * c₀ = 1 ∧
      ‖(a₀ : ℝ) • p₂ + (b₀ : ℝ) • p₃‖ ^ 2 ≤ ‖(c₀ : ℝ) • p₂ + (d₀ : ℝ) • p₃‖ ^ 2 ∧
      2 * |⟪(a₀ : ℝ) • p₂ + (b₀ : ℝ) • p₃, (c₀ : ℝ) • p₂ + (d₀ : ℝ) • p₃⟫| ≤
        ‖(a₀ : ℝ) • p₂ + (b₀ : ℝ) • p₃‖ ^ 2 ∧
      ‖(a₀ : ℝ) • p₂ + (b₀ : ℝ) • p₃‖ ^ 2 * ‖(c₀ : ℝ) • p₂ + (d₀ : ℝ) • p₃‖ ^ 2 -
        ⟪(a₀ : ℝ) • p₂ + (b₀ : ℝ) • p₃, (c₀ : ℝ) • p₂ + (d₀ : ℝ) • p₃⟫ ^ 2 =
        ‖p₂‖ ^ 2 * ‖p₃‖ ^ 2 - ⟪p₂, p₃⟫ ^ 2 := by
  let D : ℝ := ‖p₂‖ ^ 2 * ‖p₃‖ ^ 2 - ⟪p₂, p₃⟫ ^ 2
  have hp₂_pos : 0 < ‖p₂‖ ^ 2 := by
    by_contra h
    have h0 : ‖p₂‖ ^ 2 = 0 := le_antisymm (not_lt.mp h) (sq_nonneg _)
    rw [h0, zero_mul, zero_sub] at hD_pos
    linarith [sq_nonneg ⟪p₂, p₃⟫]
  let B : ℤ := ⌈‖p₂‖ ^ 2 / Real.sqrt D⌉
  let A : ℤ := ⌈1 + (B : ℝ) * |⟪p₂, p₃⟫| / ‖p₂‖ ^ 2⌉
  have hB0 : 0 ≤ B := Int.ceil_nonneg (by positivity)
  let box : Finset (ℤ × ℤ) := Finset.Icc (-A) A ×ˢ Finset.Icc (-B) B
  let S : Finset (ℤ × ℤ) := box.filter fun x ↦
    (x.1 ≠ 0 ∨ x.2 ≠ 0) ∧ ‖(x.1 : ℝ) • p₂ + (x.2 : ℝ) • p₃‖ ^ 2 ≤ ‖p₂‖ ^ 2
  have h10_mem : (1, 0) ∈ S := by
    simp only [S, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq, one_ne_zero,
      not_false_eq_true, true_or, Int.cast_one, one_smul, Int.cast_zero, zero_smul, add_zero,
      le_refl, and_true]
    have hA1 : 1 ≤ A := Int.one_le_ceil_iff.mpr (by
      have h0 : 0 ≤ (B : ℝ) * |⟪p₂, p₃⟫| / ‖p₂‖ ^ 2 := by positivity
      linarith)
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  obtain ⟨⟨a₀, b₀⟩, hmin_mem, hmin_le⟩ :=
    S.exists_min_image (fun x : ℤ × ℤ ↦ ‖(x.1 : ℝ) • p₂ + (x.2 : ℝ) • p₃‖ ^ 2) ⟨(1, 0), h10_mem⟩
  have hmin_info := Finset.mem_filter.mp hmin_mem
  have ha₀b₀_ne : a₀ ≠ 0 ∨ b₀ ≠ 0 := hmin_info.2.1
  have ha₀b₀_le_p2 : ‖(a₀ : ℝ) • p₂ + (b₀ : ℝ) • p₃‖ ^ 2 ≤ ‖p₂‖ ^ 2 := hmin_info.2.2
  have hmin_global : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      ‖(a₀ : ℝ) • p₂ + (b₀ : ℝ) • p₃‖ ^ 2 ≤ ‖(a : ℝ) • p₂ + (b : ℝ) • p₃‖ ^ 2 := by
    intro a b hab
    by_cases hle : ‖(a : ℝ) • p₂ + (b : ℝ) • p₃‖ ^ 2 ≤ ‖p₂‖ ^ 2
    · have hid := proj_comb_norm_sq_id p₂ p₃ (a : ℝ) (b : ℝ)
      have hmul_le : ‖p₂‖ ^ 2 * ‖(a : ℝ) • p₂ + (b : ℝ) • p₃‖ ^ 2 ≤ ‖p₂‖ ^ 4 := by
        nlinarith [hp₂_pos]
      have hb_sq : (b : ℝ) ^ 2 * D ≤ ‖p₂‖ ^ 4 := by
        nlinarith [sq_nonneg ((a : ℝ) * ‖p₂‖ ^ 2 + (b : ℝ) * ⟪p₂, p₃⟫)]
      have hb_abs : |(b : ℝ)| ≤ (B : ℝ) := by
        have hsqrt : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
        have hb_sq' : (|(b : ℝ)| * Real.sqrt D) ^ 2 ≤ (‖p₂‖ ^ 2) ^ 2 := by
          rw [mul_pow, sq_abs, hsqrt]; nlinarith
        have hmul_b : |(b : ℝ)| * Real.sqrt D ≤ ‖p₂‖ ^ 2 :=
          (abs_le_of_sq_le_sq' hb_sq' (by positivity)).2
        have hdiv_b : |(b : ℝ)| ≤ ‖p₂‖ ^ 2 / Real.sqrt D :=
          (le_div_iff₀ (Real.sqrt_pos.mpr hD_pos)).mpr hmul_b
        exact hdiv_b.trans (Int.le_ceil _)
      have ha_abs : |(a : ℝ)| ≤ (A : ℝ) := by
        have ha_sq : ((a : ℝ) * ‖p₂‖ ^ 2 + (b : ℝ) * ⟪p₂, p₃⟫) ^ 2 ≤ (‖p₂‖ ^ 2) ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg (b : ℝ)) hD_pos.le]
        have ha_lin : |(a : ℝ) * ‖p₂‖ ^ 2 + (b : ℝ) * ⟪p₂, p₃⟫| ≤ ‖p₂‖ ^ 2 :=
          abs_le.mpr (abs_le_of_sq_le_sq' ha_sq (by positivity))
        have htri : |(a : ℝ)| * ‖p₂‖ ^ 2 ≤ ‖p₂‖ ^ 2 + |(b : ℝ)| * |⟪p₂, p₃⟫| := by
          have h1 : |(a : ℝ) * ‖p₂‖ ^ 2| ≤ |(a : ℝ) * ‖p₂‖ ^ 2 + (b : ℝ) * ⟪p₂, p₃⟫| +
              |-(b : ℝ) * ⟪p₂, p₃⟫| := by
            calc |(a : ℝ) * ‖p₂‖ ^ 2|
                = |((a : ℝ) * ‖p₂‖ ^ 2 + (b : ℝ) * ⟪p₂, p₃⟫) + (-(b : ℝ) * ⟪p₂, p₃⟫)| := by
                  ring_nf
              _ ≤ |(a : ℝ) * ‖p₂‖ ^ 2 + (b : ℝ) * ⟪p₂, p₃⟫| + |-(b : ℝ) * ⟪p₂, p₃⟫| :=
                  abs_add_le _ _
          rw [abs_mul, abs_of_pos hp₂_pos, neg_mul, abs_neg, abs_mul] at h1
          linarith
        have htri2 : |(a : ℝ)| * ‖p₂‖ ^ 2 ≤ ‖p₂‖ ^ 2 + (B : ℝ) * |⟪p₂, p₃⟫| :=
          htri.trans (add_le_add_right (mul_le_mul_of_nonneg_right hb_abs (abs_nonneg _)) _)
        have hdiv_a : |(a : ℝ)| ≤ (‖p₂‖ ^ 2 + (B : ℝ) * |⟪p₂, p₃⟫|) / ‖p₂‖ ^ 2 :=
          (le_div_iff₀ hp₂_pos).mpr htri2
        have hsimp : (‖p₂‖ ^ 2 + (B : ℝ) * |⟪p₂, p₃⟫|) / ‖p₂‖ ^ 2 =
            1 + (B : ℝ) * |⟪p₂, p₃⟫| / ‖p₂‖ ^ 2 := by
          rw [add_div, div_self hp₂_pos.ne']
        exact hdiv_a.trans (hsimp ▸ Int.le_ceil _)
      have hb_int : -B ≤ b ∧ b ≤ B := abs_le.mp (by exact_mod_cast hb_abs)
      have ha_int : -A ≤ a ∧ a ≤ A := abs_le.mp (by exact_mod_cast ha_abs)
      exact hmin_le (a, b) (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ha_int, Finset.mem_Icc.mpr hb_int⟩, hab, hle⟩)
    · push Not at hle
      exact ha₀b₀_le_p2.trans hle.le
  have hgcd1 : Int.gcd a₀ b₀ = 1 := by
    let g : ℤ := (Int.gcd a₀ b₀ : ℤ)
    have hg_pos : 0 < Int.gcd a₀ b₀ := by
      rw [Int.gcd_pos_iff]; exact ha₀b₀_ne
    have ha_dvd : g ∣ a₀ := Int.gcd_dvd_left (a := a₀) (b := b₀)
    have hb_dvd : g ∣ b₀ := Int.gcd_dvd_right (a := a₀) (b := b₀)
    obtain ⟨a', ha'⟩ := ha_dvd
    obtain ⟨b', hb'⟩ := hb_dvd
    have hab'_ne : a' ≠ 0 ∨ b' ≠ 0 := by
      rcases ha₀b₀_ne with ha0 | hb0'
      · left; rintro rfl; rw [mul_zero] at ha'; exact ha0 ha'
      · right; rintro rfl; rw [mul_zero] at hb'; exact hb0' hb'
    have hcomb_eq : (a₀ : ℝ) • p₂ + (b₀ : ℝ) • p₃ = (g : ℝ) • ((a' : ℝ) • p₂ + (b' : ℝ) • p₃) := by
      rw [ha', hb']; push_cast; module
    have hnorm_g : (g : ℝ) ^ 2 * ‖(a' : ℝ) • p₂ + (b' : ℝ) • p₃‖ ^ 2 ≤
        ‖(a' : ℝ) • p₂ + (b' : ℝ) • p₃‖ ^ 2 := by
      have h0 := hmin_global a' b' hab'_ne
      rwa [hcomb_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h0
    have hcomb_pos : 0 < ‖(a' : ℝ) • p₂ + (b' : ℝ) • p₃‖ ^ 2 := by
      have hid := proj_comb_norm_sq_id p₂ p₃ (a' : ℝ) (b' : ℝ)
      by_contra h0
      have hzero : ‖(a' : ℝ) • p₂ + (b' : ℝ) • p₃‖ ^ 2 = 0 :=
        le_antisymm (not_lt.mp h0) (sq_nonneg _)
      rw [hzero, mul_zero] at hid
      have hb'0 : b' = 0 := by
        have hb'_sq : (b' : ℝ) ^ 2 * D ≤ 0 := by
          nlinarith [sq_nonneg ((a' : ℝ) * ‖p₂‖ ^ 2 + (b' : ℝ) * ⟪p₂, p₃⟫)]
        by_contra hbn
        have hbR : (b' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hbn
        have : 0 < (b' : ℝ) ^ 2 * D := by positivity
        linarith
      rw [hb'0, Int.cast_zero, zero_mul, add_zero, zero_pow two_ne_zero, zero_mul, add_zero] at hid
      have ha'0 : a' = 0 := by
        have ha'_z : (a' : ℝ) * ‖p₂‖ ^ 2 = 0 := sq_eq_zero_iff.mp hid.symm
        exact_mod_cast (mul_eq_zero.mp ha'_z).resolve_right hp₂_pos.ne'
      exact hab'_ne.elim (fun h ↦ h ha'0) (fun h ↦ h hb'0)
    nth_rw 2 [← one_mul (‖(a' : ℝ) • p₂ + (b' : ℝ) • p₃‖ ^ 2)] at hnorm_g
    have hg_le1 : (g : ℝ) ^ 2 ≤ 1 := le_of_mul_le_mul_right hnorm_g hcomb_pos
    have hg_le1_int : g ^ 2 ≤ 1 := by exact_mod_cast hg_le1
    have hg1 : g = 1 := by nlinarith [Int.ofNat_le.mpr hg_pos]
    exact Int.ofNat.inj hg1
  let c₀ : ℤ := -Int.gcdB a₀ b₀
  let d₀ : ℤ := Int.gcdA a₀ b₀
  have hbez : a₀ * d₀ - b₀ * c₀ = 1 := by
    have h0 := Int.gcd_eq_gcd_ab a₀ b₀
    rw [hgcd1, Nat.cast_one] at h0
    dsimp only [c₀, d₀]
    linarith
  let q₂ : EuclideanSpace ℝ (Fin 3) := (a₀ : ℝ) • p₂ + (b₀ : ℝ) • p₃
  let q₃' : EuclideanSpace ℝ (Fin 3) := (c₀ : ℝ) • p₂ + (d₀ : ℝ) • p₃
  have hdet' : ‖q₂‖ ^ 2 * ‖q₃'‖ ^ 2 - ⟪q₂, q₃'⟫ ^ 2 = D := by
    dsimp only [q₂, q₃']
    rw [proj_comb_det_id]
    have hbezR : (a₀ : ℝ) * (d₀ : ℝ) - (b₀ : ℝ) * (c₀ : ℝ) = 1 := by exact_mod_cast hbez
    rw [hbezR, one_pow, one_mul]
  have hq₂_pos : 0 < ‖q₂‖ ^ 2 := by
    by_contra h
    have h0 : ‖q₂‖ ^ 2 = 0 := le_antisymm (not_lt.mp h) (sq_nonneg _)
    rw [h0, zero_mul, zero_sub] at hdet'
    linarith [sq_nonneg ⟪q₂, q₃'⟫]
  let k : ℤ := round (⟪q₂, q₃'⟫ / ‖q₂‖ ^ 2)
  let c₁ : ℤ := c₀ - k * a₀
  let d₁ : ℤ := d₀ - k * b₀
  let q₃ : EuclideanSpace ℝ (Fin 3) := (c₁ : ℝ) • p₂ + (d₁ : ℝ) • p₃
  have hq₃_eq : q₃ = q₃' - (k : ℝ) • q₂ := by
    dsimp only [q₃, q₃', q₂, c₁, d₁]; push_cast; module
  have hbez₁ : a₀ * d₁ - b₀ * c₁ = 1 := by
    dsimp only [c₁, d₁]; linarith
  have hc₁d₁_ne : c₁ ≠ 0 ∨ d₁ ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, h0.2] at hbez₁; norm_num at hbez₁
  have hdet_q : ‖q₂‖ ^ 2 * ‖q₃‖ ^ 2 - ⟪q₂, q₃⟫ ^ 2 = D := by
    have hq_id := proj_comb_det_id q₂ q₃' 1 0 (-(k : ℝ)) 1
    have hq_lhs : (1 : ℝ) • q₂ + (0 : ℝ) • q₃' = q₂ := by simp
    have hq_rhs : (-(k : ℝ)) • q₂ + (1 : ℝ) • q₃' = q₃ := by rw [hq₃_eq]; module
    rw [hq_lhs, hq_rhs, hdet'] at hq_id
    simpa using hq_id
  have hq_le : ‖q₂‖ ^ 2 ≤ ‖q₃‖ ^ 2 := hmin_global c₁ d₁ hc₁d₁_ne
  have hs_le : 2 * |⟪q₂, q₃⟫| ≤ ‖q₂‖ ^ 2 := by
    have hinner : ⟪q₂, q₃⟫ = ⟪q₂, q₃'⟫ - (k : ℝ) * ‖q₂‖ ^ 2 := by
      rw [hq₃_eq, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hround : |⟪q₂, q₃'⟫ / ‖q₂‖ ^ 2 - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hdiv : |⟪q₂, q₃⟫| / ‖q₂‖ ^ 2 ≤ 1 / 2 := by
      calc |⟪q₂, q₃⟫| / ‖q₂‖ ^ 2
          = |⟪q₂, q₃'⟫ - (k : ℝ) * ‖q₂‖ ^ 2| / |‖q₂‖ ^ 2| := by
            rw [hinner, abs_of_pos hq₂_pos]
        _ = |(⟪q₂, q₃'⟫ - (k : ℝ) * ‖q₂‖ ^ 2) / ‖q₂‖ ^ 2| := (abs_div _ _).symm
        _ = |⟪q₂, q₃'⟫ / ‖q₂‖ ^ 2 - (k : ℝ)| := by
            rw [sub_div, mul_div_cancel_right₀ _ hq₂_pos.ne']
        _ ≤ 1 / 2 := hround
    rw [div_le_iff₀ hq₂_pos] at hdiv; linarith
  exact ⟨a₀, b₀, c₁, d₁, hbez₁, hq_le, hs_le, hdet_q⟩

private lemma hermite_three_core
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology L] [IsZLattice ℝ L]
    (v₁ u₂ u₃ : EuclideanSpace ℝ (Fin 3)) (hv₁ : v₁ ∈ L) (hu₂ : u₂ ∈ L) (hu₃ : u₃ ∈ L)
    (m : ℝ) (hm0 : 0 < m) (hm_eq : ‖v₁‖ ^ 2 = m)
    (hmin_vec : ∀ w ∈ L, w ≠ 0 → m ≤ ‖w‖ ^ 2)
    (hq_le : ‖orthoProj v₁ u₂‖ ^ 2 ≤ ‖orthoProj v₁ u₃‖ ^ 2)
    (hs_le : 2 * |⟪orthoProj v₁ u₂, orthoProj v₁ u₃⟫| ≤ ‖orthoProj v₁ u₂‖ ^ 2)
    (hcov : covolume L ^ 2 =
      m * (‖orthoProj v₁ u₂‖ ^ 2 * ‖orthoProj v₁ u₃‖ ^ 2 -
        ⟪orthoProj v₁ u₂, orthoProj v₁ u₃⟫ ^ 2)) :
    m ^ 3 ≤ 2 * covolume L ^ 2 := by
  have hm_ne : ‖v₁‖ ^ 2 ≠ 0 := hm_eq.symm ▸ hm0.ne'
  set q₂ := orthoProj v₁ u₂
  set q₃ := orthoProj v₁ u₃
  set D := ‖q₂‖ ^ 2 * ‖q₃‖ ^ 2 - ⟪q₂, q₃⟫ ^ 2
  have hD_pos : 0 < D := by
    have hcov_sq : 0 < covolume L ^ 2 := pow_pos (covolume_pos L volume) 2
    nlinarith only [hcov, hcov_sq, hm0]
  have hq₂_pos : 0 < ‖q₂‖ ^ 2 := by
    by_contra h
    have h0 : ‖q₂‖ ^ 2 = 0 := le_antisymm (not_lt.mp h) (sq_nonneg _)
    rw [show D = ‖q₂‖ ^ 2 * ‖q₃‖ ^ 2 - ⟪q₂, q₃⟫ ^ 2 from rfl, h0, zero_mul, zero_sub] at hD_pos
    linarith only [hD_pos, sq_nonneg ⟪q₂, q₃⟫]
  set r₂ : ℝ := ⟪u₂, v₁⟫ / m
  set n₂ : ℤ := round r₂
  set w₂ : EuclideanSpace ℝ (Fin 3) := u₂ - n₂ • v₁
  have hw₂_mem : w₂ ∈ L := L.sub_mem hu₂ (L.smul_mem n₂ hv₁)
  have hpw₂ : orthoProj v₁ w₂ = q₂ := by
    rw [orthoProj_sub, orthoProj_zsmul, orthoProj_self hm_ne, smul_zero, sub_zero]
  have hwr₂ : ⟪w₂, v₁⟫ = (r₂ - (n₂ : ℝ)) * ‖v₁‖ ^ 2 := by
    rw [inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hm_eq, sub_mul]
    congr 1; simp only [r₂]; exact (div_mul_cancel₀ _ hm0.ne').symm
  set r₃ : ℝ := ⟪u₃, v₁⟫ / m
  set n₃ : ℤ := round r₃
  set w₃ : EuclideanSpace ℝ (Fin 3) := u₃ - n₃ • v₁
  have hw₃_mem : w₃ ∈ L := L.sub_mem hu₃ (L.smul_mem n₃ hv₁)
  have hpw₃ : orthoProj v₁ w₃ = q₃ := by
    rw [orthoProj_sub, orthoProj_zsmul, orthoProj_self hm_ne, smul_zero, sub_zero]
  have hwr₃ : ⟪w₃, v₁⟫ = (r₃ - (n₃ : ℝ)) * ‖v₁‖ ^ 2 := by
    rw [inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hm_eq, sub_mul]
    congr 1; simp only [r₃]; exact (div_mul_cancel₀ _ hm0.ne').symm
  set e₂ : EuclideanSpace ℝ (Fin 3) := if 0 ≤ r₂ - (n₂ : ℝ) then w₂ else -w₂
  set e₃ : EuclideanSpace ℝ (Fin 3) := if 0 ≤ r₃ - (n₃ : ℝ) then w₃ else -w₃
  set q₂' := orthoProj v₁ e₂
  set q₃' := orthoProj v₁ e₃
  set x : ℝ := |r₂ - (n₂ : ℝ)|
  set y : ℝ := |r₃ - (n₃ : ℝ)|
  have hx_bd : x ≤ 1 / 2 := abs_sub_round r₂
  have hy_bd : y ≤ 1 / 2 := abs_sub_round r₃
  have he₂_mem : e₂ ∈ L := by
    dsimp only [e₂]; split_ifs <;> [exact hw₂_mem; exact L.neg_mem hw₂_mem]
  have he₃_mem : e₃ ∈ L := by
    dsimp only [e₃]; split_ifs <;> [exact hw₃_mem; exact L.neg_mem hw₃_mem]
  have he₂_inner : ⟪e₂, v₁⟫ = x * ‖v₁‖ ^ 2 := by
    dsimp only [e₂, x]; split_ifs with h0
    · rw [abs_of_nonneg h0]; exact hwr₂
    · rw [inner_neg_left, abs_of_neg (lt_of_not_ge h0), hwr₂]; ring
  have he₃_inner : ⟪e₃, v₁⟫ = y * ‖v₁‖ ^ 2 := by
    dsimp only [e₃, y]; split_ifs with h0
    · rw [abs_of_nonneg h0]; exact hwr₃
    · rw [inner_neg_left, abs_of_neg (lt_of_not_ge h0), hwr₃]; ring
  have hq₂'_eq : q₂' = q₂ ∨ q₂' = -q₂ := by
    dsimp only [q₂', e₂]; split_ifs
    · exact Or.inl hpw₂
    · rw [orthoProj_neg, hpw₂]; exact Or.inr rfl
  have hq₃'_eq : q₃' = q₃ ∨ q₃' = -q₃ := by
    dsimp only [q₃', e₃]; split_ifs
    · exact Or.inl hpw₃
    · rw [orthoProj_neg, hpw₃]; exact Or.inr rfl
  have hq₂'_norm : ‖q₂'‖ ^ 2 = ‖q₂‖ ^ 2 := by rcases hq₂'_eq with h | h <;> simp [h]
  have hq₃'_norm : ‖q₃'‖ ^ 2 = ‖q₃‖ ^ 2 := by rcases hq₃'_eq with h | h <;> simp [h]
  have hq'_inner_abs : |⟪q₂', q₃'⟫| = |⟪q₂, q₃⟫| := by
    rcases hq₂'_eq with h2 | h2 <;> rcases hq₃'_eq with h3 | h3 <;> simp [h2, h3, abs_neg]
  have hdet_q' : ‖q₂'‖ ^ 2 * ‖q₃'‖ ^ 2 - ⟪q₂', q₃'⟫ ^ 2 = D := by
    rw [hq₂'_norm, hq₃'_norm, ← sq_abs ⟪q₂', q₃'⟫, hq'_inner_abs, sq_abs]
  have hlin_comb_ne : ∀ (α β : ℝ), (α ≠ 0 ∨ β ≠ 0) → α • q₂' + β • q₃' ≠ 0 := by
    intro α β hne h0
    have hid2 := proj_comb_norm_sq_id q₂' q₃' α β
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, hdet_q'] at hid2
    have hq₂'_pos : 0 < ‖q₂'‖ ^ 2 := hq₂'_norm ▸ hq₂_pos
    have hβ0 : β = 0 := by
      have hsq : β ^ 2 * D ≤ 0 := by
        nlinarith only [hid2, sq_nonneg (α * ‖q₂'‖ ^ 2 + β * ⟪q₂', q₃'⟫)]
      by_contra hbn
      have hpos : 0 < β ^ 2 * D := mul_pos (sq_pos_of_ne_zero hbn) hD_pos
      linarith only [hsq, hpos]
    rw [hβ0, zero_mul, add_zero, zero_pow two_ne_zero, zero_mul, add_zero] at hid2
    have hα0 : α = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp hid2.symm)).resolve_right hq₂'_pos.ne'
    exact hne.elim (fun h ↦ h hα0) (fun h ↦ h hβ0)
  have hmem_ge_m : ∀ w ∈ L, orthoProj v₁ w ≠ 0 → m ≤ ‖w‖ ^ 2 := fun w hwL hpw ↦ by
    exact hmin_vec w hwL fun h0 ↦ hpw (h0 ▸ orthoProj_zero v₁)
  let P : ℝ := ‖q₂'‖ ^ 2 / m
  let Q : ℝ := ‖q₃'‖ ^ 2 / m
  let s : ℝ := ⟪q₂', q₃'⟫ / m
  have hP_lb : 1 - x ^ 2 ≤ P := by
    have he₂_ne : orthoProj v₁ e₂ ≠ 0 := by
      have h := hlin_comb_ne 1 0 (Or.inl one_ne_zero); simpa [q₂'] using h
    have hge := hmem_ge_m e₂ he₂_mem he₂_ne
    rw [norm_sq_eq_orthoProj_add hm_ne x he₂_inner, hm_eq] at hge
    rw [← mul_le_mul_iff_left₀ hm0, show (1 - x ^ 2) * m = m - x ^ 2 * m by ring,
      show P * m = ‖q₂'‖ ^ 2 by dsimp only [P]; exact div_mul_cancel₀ _ hm0.ne']
    linarith only [hge]
  have hQ_lb : 1 - y ^ 2 ≤ Q := by
    have he₃_ne : orthoProj v₁ e₃ ≠ 0 := by
      have h := hlin_comb_ne 0 1 (Or.inr one_ne_zero); simpa [q₃'] using h
    have hge := hmem_ge_m e₃ he₃_mem he₃_ne
    rw [norm_sq_eq_orthoProj_add hm_ne y he₃_inner, hm_eq] at hge
    rw [← mul_le_mul_iff_left₀ hm0, show (1 - y ^ 2) * m = m - y ^ 2 * m by ring,
      show Q * m = ‖q₃'‖ ^ 2 by dsimp only [Q]; exact div_mul_cancel₀ _ hm0.ne']
    linarith only [hge]
  have hPQ : P ≤ Q := by
    dsimp only [P, Q]; rw [hq₂'_norm, hq₃'_norm]; exact div_le_div_of_nonneg_right hq_le hm0.le
  have hs_abs_le : 2 * |s| ≤ P := by
    have hs_abs : |s| = |⟪q₂', q₃'⟫| / m := by dsimp only [s]; rw [abs_div, abs_of_pos hm0]
    rw [hs_abs, hq'_inner_abs]; dsimp only [P]; rw [hq₂'_norm]
    rw [show 2 * (|⟪q₂, q₃⟫| / m) = (2 * |⟪q₂, q₃⟫|) / m by ring]
    exact div_le_div_of_nonneg_right hs_le hm0.le
  let t : ℝ := if 0 ≤ s then (x - y) ^ 2 else (1 - x - y) ^ 2
  have hsum_lb : 1 - t ≤ P + Q - 2 * |s| := by
    dsimp only [t]; split_ifs with hs0
    · rw [abs_of_nonneg hs0]
      have hpw : orthoProj v₁ (e₂ - e₃) = q₂' - q₃' := orthoProj_sub v₁ e₂ e₃
      have hne : orthoProj v₁ (e₂ - e₃) ≠ 0 := by
        rw [hpw]; have h := hlin_comb_ne 1 (-1) (Or.inl one_ne_zero); simpa [sub_eq_add_neg] using h
      have hin : ⟪e₂ - e₃, v₁⟫ = (x - y) * ‖v₁‖ ^ 2 := by
        rw [inner_sub_left, he₂_inner, he₃_inner]; ring
      have hge := hmem_ge_m (e₂ - e₃) (L.sub_mem he₂_mem he₃_mem) hne
      have hqsub : ‖q₂' - q₃'‖ ^ 2 = ‖q₂'‖ ^ 2 + ‖q₃'‖ ^ 2 - 2 * ⟪q₂', q₃'⟫ := by
        rw [norm_sub_sq_real]; ring
      rw [norm_sq_eq_orthoProj_add hm_ne (x - y) hin, hpw, hqsub, hm_eq] at hge
      rw [← mul_le_mul_iff_left₀ hm0,
        show (1 - (x - y) ^ 2) * m = m - (x - y) ^ 2 * m by ring,
        show (P + Q - 2 * s) * m = ‖q₂'‖ ^ 2 + ‖q₃'‖ ^ 2 - 2 * ⟪q₂', q₃'⟫ by
          dsimp only [P, Q, s]; field_simp [hm0.ne']]
      linarith only [hge]
    · rw [abs_of_neg (lt_of_not_ge hs0)]
      have hpw : orthoProj v₁ (e₂ + e₃ - v₁) = q₂' + q₃' := by
        rw [orthoProj_sub, orthoProj_add, orthoProj_self hm_ne, sub_zero]
      have hne : orthoProj v₁ (e₂ + e₃ - v₁) ≠ 0 := by
        rw [hpw]; have h := hlin_comb_ne 1 1 (Or.inl one_ne_zero); simpa using h
      have hin : ⟪e₂ + e₃ - v₁, v₁⟫ = (x + y - 1) * ‖v₁‖ ^ 2 := by
        rw [inner_sub_left, inner_add_left, he₂_inner, he₃_inner, real_inner_self_eq_norm_sq]
        ring
      have hge := hmem_ge_m (e₂ + e₃ - v₁) (L.sub_mem (L.add_mem he₂_mem he₃_mem) hv₁) hne
      have hqadd : ‖q₂' + q₃'‖ ^ 2 = ‖q₂'‖ ^ 2 + ‖q₃'‖ ^ 2 + 2 * ⟪q₂', q₃'⟫ := by
        rw [norm_add_sq_real]; ring
      rw [norm_sq_eq_orthoProj_add hm_ne (x + y - 1) hin, hpw, hqadd, hm_eq] at hge
      have htsq : (x + y - 1) ^ 2 = (1 - x - y) ^ 2 := by ring
      rw [htsq] at hge
      rw [mul_neg, sub_neg_eq_add, ← mul_le_mul_iff_left₀ hm0,
        show (1 - (1 - x - y) ^ 2) * m = m - (1 - x - y) ^ 2 * m by ring,
        show (P + Q + 2 * s) * m = ‖q₂'‖ ^ 2 + ‖q₃'‖ ^ 2 + 2 * ⟪q₂', q₃'⟫ by
          dsimp only [P, Q, s]; field_simp [hm0.ne']]
      linarith only [hge]
  have ht_cases : t = (x - y) ^ 2 ∨ t = (1 - x - y) ^ 2 := by dsimp only [t]; split_ifs <;> tauto
  have hmain := hermite_three_ratio_bound (abs_nonneg _) hx_bd (abs_nonneg _) hy_bd hP_lb hQ_lb
    hPQ (abs_nonneg _) hs_abs_le ht_cases hsum_lb
  have hratio : P * Q - |s| ^ 2 = covolume L ^ 2 / m ^ 3 := by
    rw [hcov, sq_abs]
    dsimp only [P, Q, s]
    calc (‖q₂'‖ ^ 2 / m) * (‖q₃'‖ ^ 2 / m) - (⟪q₂', q₃'⟫ / m) ^ 2
        = (‖q₂'‖ ^ 2 * ‖q₃'‖ ^ 2 - ⟪q₂', q₃'⟫ ^ 2) / m ^ 2 := by ring
      _ = D / m ^ 2 := by rw [hdet_q']
      _ = m * D / m ^ 3 := by field_simp [hm0.ne']
  rw [hratio, le_div_iff₀ (pow_pos hm0 3)] at hmain
  linarith only [hmain]

/-- **Hermite's inequality in dimension $3$ ($\gamma_3^3 = 2$)**: every discrete full-rank lattice
$L \le \mathbb{R}^3$ satisfies $\mathrm{minNorm}(L)^6 \le 2\,\mathrm{covolume}(L)^2$. -/
theorem hermite_three_le (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    minNorm L ^ 6 ≤ 2 * covolume L ^ 2 := by
  have := nontrivial_euclid (n := 3) (by decide)
  let v₁ := minVector L
  have hv₁_mem : v₁ ∈ L := minVector_mem L
  have hm_pos : 0 < minNorm L := minNorm_pos L
  let m : ℝ := minNorm L ^ 2
  have hm_eq : ‖v₁‖ ^ 2 = m := by rw [norm_minVector L]
  have hm0 : 0 < m := pow_pos hm_pos 2
  obtain ⟨e, he0, heL⟩ := exists_lattice_basis_from_minVector L
  obtain ⟨b, hb⟩ := exists_basis_triangular e heL
  have hb0 : (b 0 : EuclideanSpace ℝ (Fin 3)) = v₁ :=
    basis_triangular_zero_eq L e he0 b (hb 0)
  have hcov_eq := covolume_sq_eq_proj_det L b hb0 (hm_eq.symm ▸ hm0.ne')
  rw [hm_eq] at hcov_eq
  have hD_pos : 0 < ‖orthoProj v₁ (b 1 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 *
      ‖orthoProj v₁ (b 2 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 -
      ⟪orthoProj v₁ (b 1 : EuclideanSpace ℝ (Fin 3)),
        orthoProj v₁ (b 2 : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 := by
    have hcov_sq : 0 < covolume L ^ 2 := pow_pos (covolume_pos L volume) 2
    nlinarith only [hcov_eq, hcov_sq, hm0]
  obtain ⟨a₀, b₀, c₀, d₀, _, hq_le, hs_le, hdet_q⟩ := hermite_three_lagrange_step
    (orthoProj v₁ (b 1 : EuclideanSpace ℝ (Fin 3)))
    (orthoProj v₁ (b 2 : EuclideanSpace ℝ (Fin 3))) hD_pos
  let u₂ : EuclideanSpace ℝ (Fin 3) :=
    a₀ • (b 1 : EuclideanSpace ℝ (Fin 3)) + b₀ • (b 2 : EuclideanSpace ℝ (Fin 3))
  let u₃ : EuclideanSpace ℝ (Fin 3) :=
    c₀ • (b 1 : EuclideanSpace ℝ (Fin 3)) + d₀ • (b 2 : EuclideanSpace ℝ (Fin 3))
  have hpu₂ : orthoProj v₁ u₂ =
      (a₀ : ℝ) • orthoProj v₁ (b 1 : EuclideanSpace ℝ (Fin 3)) +
        (b₀ : ℝ) • orthoProj v₁ (b 2 : EuclideanSpace ℝ (Fin 3)) := by
    dsimp only [u₂]; rw [orthoProj_add, orthoProj_zsmul, orthoProj_zsmul]
  have hpu₃ : orthoProj v₁ u₃ =
      (c₀ : ℝ) • orthoProj v₁ (b 1 : EuclideanSpace ℝ (Fin 3)) +
        (d₀ : ℝ) • orthoProj v₁ (b 2 : EuclideanSpace ℝ (Fin 3)) := by
    dsimp only [u₃]; rw [orthoProj_add, orthoProj_zsmul, orthoProj_zsmul]
  have hu₂_mem : u₂ ∈ L := L.add_mem (L.smul_mem a₀ (b 1).property) (L.smul_mem b₀ (b 2).property)
  have hu₃_mem : u₃ ∈ L := L.add_mem (L.smul_mem c₀ (b 1).property) (L.smul_mem d₀ (b 2).property)
  have hmin_vec : ∀ w ∈ L, w ≠ 0 → m ≤ ‖w‖ ^ 2 := fun w hwL hw0 ↦ by
    have hmin := minNorm_le_norm hwL hw0
    dsimp only [m]; nlinarith only [hmin, norm_nonneg w, hm_pos]
  have hcore := hermite_three_core L v₁ u₂ u₃ hv₁_mem hu₂_mem hu₃_mem m hm0 hm_eq hmin_vec
    (hpu₂ ▸ hpu₃ ▸ hq_le) (hpu₂ ▸ hpu₃ ▸ hs_le) (by rw [hcov_eq, hpu₂, hpu₃, hdet_q])
  have hm3 : m ^ 3 = minNorm L ^ 6 := by dsimp only [m]; ring
  rwa [hm3] at hcore

/-- Every discrete full-rank lattice $L \le \mathbb{R}^3$ has center density at most
$1 / (4\sqrt{2})$. -/
theorem centerDensity_le_fin_three (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    centerDensity L ≤ 1 / (4 * Real.sqrt 2) := by
  have hcov_pos : 0 < covolume L := covolume_pos L volume
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (minNorm L ^ 3) ^ 2 ≤ (Real.sqrt 2 * covolume L) ^ 2 := by
    rw [← pow_mul, mul_pow, h2sq]
    exact hermite_three_le L
  have hprod_nn : 0 ≤ Real.sqrt 2 * covolume L := by positivity
  have hcub : minNorm L ^ 3 ≤ Real.sqrt 2 * covolume L := by
    nlinarith [pow_nonneg (minNorm_nonneg L) 3]
  have hmul : minNorm L ^ 3 * (4 * Real.sqrt 2) ≤ 8 * covolume L := by
    have h1 : minNorm L ^ 3 * (4 * Real.sqrt 2) ≤
        (Real.sqrt 2 * covolume L) * (4 * Real.sqrt 2) :=
      mul_le_mul_of_nonneg_right hcub (by positivity)
    rw [show (Real.sqrt 2 * covolume L volume) * (4 * Real.sqrt 2) =
      4 * Real.sqrt 2 ^ 2 * covolume L volume by ring, h2sq] at h1
    linarith
  rw [centerDensity_def,
    show (minNorm L / 2) ^ 3 / covolume L volume = minNorm L ^ 3 / (8 * covolume L volume) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Every discrete full-rank lattice $L \le \mathbb{R}^3$ has canonical packing density at most
$\pi / (3\sqrt{2})$. -/
theorem canonicalPackingDensity_le_fin_three (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    canonicalPackingDensity L ≤ Real.pi / (3 * Real.sqrt 2) := by
  rw [canonicalPackingDensity_eq_centerDensity_mul (by decide) L, volume_real_unitBall_fin_three]
  calc centerDensity L * (4 / 3 * Real.pi)
      ≤ (1 / (4 * Real.sqrt 2)) * (4 / 3 * Real.pi) :=
        mul_le_mul_of_nonneg_right (centerDensity_le_fin_three L) (by positivity)
    _ = Real.pi / (3 * Real.sqrt 2) := by ring

end DimensionThree
end ZLattice

namespace EuclideanGeometry

/-- The underlying set of `octahedralPackingMatrix.euclideanColLattice` equals
`octahedralPackingLattice`. -/
theorem octahedralPackingColLattice_coe :
    (octahedralPackingMatrix.euclideanColLattice : Set (EuclideanSpace ℝ (Fin 3))) =
      octahedralPackingLattice := by
  ext x
  simp only [SetLike.mem_coe, Matrix.mem_euclideanColLattice_iff,
    mem_octahedralPackingLattice_iff, euclideanLatticePoint_def]

/-- The underlying set of `fccHexMatrix.euclideanColLattice` equals `fccHexLattice`. -/
theorem fccHexColLattice_coe :
    (fccHexMatrix.euclideanColLattice : Set (EuclideanSpace ℝ (Fin 3))) = fccHexLattice := by
  ext x
  simp only [SetLike.mem_coe, Matrix.mem_euclideanColLattice_iff, mem_fccHexLattice_iff,
    euclideanLatticePoint_def]

end EuclideanGeometry

namespace ZLattice
section DimensionThree

/-- Minimal nonzero norm of `octahedralPackingMatrix.euclideanColLattice` is `2`. -/
@[simp, grind =]
theorem minNorm_octahedralPackingColLattice :
    minNorm octahedralPackingMatrix.euclideanColLattice = 2 := by
  refine minNorm_eq_two_of_colLattice det_octahedralPackingMatrix_ne_zero (by decide)
    (octahedralPackingColLattice_coe.symm ▸ isSpherePacking_octahedralPackingLattice) (j₀ := 0) ?_
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by norm_num), Fin.sum_univ_three, octahedralPackingMatrix_def]
  norm_num

/-- Covolume of `octahedralPackingMatrix.euclideanColLattice` is `4 * √2`. -/
@[simp, grind =]
theorem covolume_octahedralPackingColLattice :
    covolume octahedralPackingMatrix.euclideanColLattice = 4 * Real.sqrt 2 := by
  rw [Matrix.covolume_euclideanColLattice det_octahedralPackingMatrix_ne_zero]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  calc |octahedralPackingMatrix.det|
      = |4 * Real.sqrt 2| := by
        rw [octahedralPackingMatrix_def]
        simp only [Matrix.det_fin_three, Matrix.of_apply]
        ring_nf
    _ = 4 * Real.sqrt 2 := abs_of_pos (by positivity)

/-- Center density of `octahedralPackingMatrix.euclideanColLattice` is `1 / (4 * √2)`. -/
@[simp, grind =]
theorem centerDensity_octahedralPackingColLattice :
    centerDensity octahedralPackingMatrix.euclideanColLattice = 1 / (4 * Real.sqrt 2) := by
  rw [centerDensity_def, minNorm_octahedralPackingColLattice,
    covolume_octahedralPackingColLattice]
  norm_num

/-- Canonical packing density of `octahedralPackingMatrix.euclideanColLattice` is `π / (3 * √2)`. -/
@[simp, grind =]
theorem canonicalPackingDensity_octahedralPackingColLattice :
    canonicalPackingDensity octahedralPackingMatrix.euclideanColLattice =
      Real.pi / (3 * Real.sqrt 2) := by
  have := Matrix.discreteTopology_euclideanColLattice det_octahedralPackingMatrix_ne_zero
  have := Matrix.isZLattice_euclideanColLattice det_octahedralPackingMatrix_ne_zero
  rw [canonicalPackingDensity_eq_centerDensity_mul (by decide),
    centerDensity_octahedralPackingColLattice, volume_real_unitBall_fin_three]
  ring

/-- The octahedral close-packing lattice `octahedralPackingMatrix.euclideanColLattice` is a densest
lattice in $\mathbb{R}^3$. -/
theorem isDensestLattice_octahedralPackingColLattice :
    IsDensestLattice octahedralPackingMatrix.euclideanColLattice := by
  rw [isDensestLattice_iff]
  intro L _ _
  rw [canonicalPackingDensity_octahedralPackingColLattice]
  exact canonicalPackingDensity_le_fin_three L

/-- Similarity between `fccHexMatrix.euclideanColLattice` and
`octahedralPackingMatrix.euclideanColLattice`. -/
theorem areSimilar_fccHexColLattice_octahedral :
    AreSimilar fccHexMatrix.euclideanColLattice octahedralPackingMatrix.euclideanColLattice :=
  ⟨1, one_pos, fccToOctahedralEquiv.symm, by
    rw [one_smul, fccHexColLattice_coe, octahedralPackingColLattice_coe,
      image_fccToOctahedralEquiv_symm_octahedral]⟩

/-- Minimal nonzero norm of `fccHexMatrix.euclideanColLattice` is `2`. -/
@[simp, grind =]
theorem minNorm_fccHexColLattice : minNorm fccHexMatrix.euclideanColLattice = 2 := by
  refine minNorm_eq_two_of_colLattice det_fccHexMatrix_ne_zero (by decide)
    (fccHexColLattice_coe.symm ▸ isSpherePacking_fccHexLattice) (j₀ := 0) ?_
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by norm_num), Fin.sum_univ_three, fccHexMatrix_def]
  norm_num

/-- Covolume of `fccHexMatrix.euclideanColLattice` is `4 * √2`. -/
@[simp, grind =]
theorem covolume_fccHexColLattice :
    covolume fccHexMatrix.euclideanColLattice = 4 * Real.sqrt 2 := by
  have := Matrix.discreteTopology_euclideanColLattice det_fccHexMatrix_ne_zero
  have := Matrix.isZLattice_euclideanColLattice det_fccHexMatrix_ne_zero
  have := Matrix.discreteTopology_euclideanColLattice det_octahedralPackingMatrix_ne_zero
  have := Matrix.isZLattice_euclideanColLattice det_octahedralPackingMatrix_ne_zero
  have hsim := areSimilar_fccHexColLattice_octahedral
  rcases hsim with ⟨c, hc, U, hL⟩
  have hmin := minNorm_eq_mul_of_similarity hc hL
  rw [minNorm_fccHexColLattice, minNorm_octahedralPackingColLattice] at hmin
  have hc1 : c = 1 := by linarith
  have hcov := covolume_eq_pow_mul_of_similarity hc hL
  rw [hc1, one_pow, one_mul, covolume_octahedralPackingColLattice] at hcov
  exact hcov

/-- Center density of `fccHexMatrix.euclideanColLattice` is `1 / (4 * √2)`. -/
@[simp, grind =]
theorem centerDensity_fccHexColLattice :
    centerDensity fccHexMatrix.euclideanColLattice = 1 / (4 * Real.sqrt 2) := by
  have := Matrix.discreteTopology_euclideanColLattice det_fccHexMatrix_ne_zero
  have := Matrix.isZLattice_euclideanColLattice det_fccHexMatrix_ne_zero
  have := Matrix.discreteTopology_euclideanColLattice det_octahedralPackingMatrix_ne_zero
  have := Matrix.isZLattice_euclideanColLattice det_octahedralPackingMatrix_ne_zero
  rw [areSimilar_fccHexColLattice_octahedral.centerDensity_eq (by decide),
    centerDensity_octahedralPackingColLattice]

/-- Canonical packing density of `fccHexMatrix.euclideanColLattice` is `π / (3 * √2)`. -/
@[simp, grind =]
theorem canonicalPackingDensity_fccHexColLattice :
    canonicalPackingDensity fccHexMatrix.euclideanColLattice = Real.pi / (3 * Real.sqrt 2) := by
  have := Matrix.discreteTopology_euclideanColLattice det_fccHexMatrix_ne_zero
  have := Matrix.isZLattice_euclideanColLattice det_fccHexMatrix_ne_zero
  rw [canonicalPackingDensity_eq_centerDensity_mul (by decide), centerDensity_fccHexColLattice,
    volume_real_unitBall_fin_three]
  ring

/-- The hexagonal-layer FCC lattice `fccHexMatrix.euclideanColLattice` is a densest lattice in
$\mathbb{R}^3$. -/
theorem isDensestLattice_fccHexColLattice :
    IsDensestLattice fccHexMatrix.euclideanColLattice := by
  rw [isDensestLattice_iff]
  intro L _ _
  rw [canonicalPackingDensity_fccHexColLattice]
  exact canonicalPackingDensity_le_fin_three L

/-- A discrete full-rank lattice $L \le \mathbb{R}^3$ is densest iff its center density equals
$1 / (4\sqrt{2})$. -/
theorem isDensestLattice_fin_three_iff (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    IsDensestLattice L ↔ centerDensity L = 1 / (4 * Real.sqrt 2) := by
  have := Matrix.discreteTopology_euclideanColLattice det_octahedralPackingMatrix_ne_zero
  have := Matrix.isZLattice_euclideanColLattice det_octahedralPackingMatrix_ne_zero
  rw [isDensestLattice_iff_forall_centerDensity_le (by decide) L]
  refine ⟨fun h ↦ le_antisymm (centerDensity_le_fin_three L) ?_, fun heq M _ _ ↦ ?_⟩
  · simpa [centerDensity_octahedralPackingColLattice] using
      h octahedralPackingMatrix.euclideanColLattice
  · exact (centerDensity_le_fin_three M).trans_eq heq.symm

/-- Standard $\mathbb{Z}^3 \le \mathbb{R}^3$ has center density `1 / 8`. -/
theorem centerDensity_span_basisFun_three :
    centerDensity (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 3) ℝ))) = 1 / 8 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℤ (Set.range b)
  have hUni := isUnimodular_span_orthonormalBasis b
  have : DiscreteTopology L := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨hUni.span_eq_top⟩
  rw [centerDensity_def, minNorm_span_orthonormalBasis b, hUni.covolume_eq_one]
  norm_num

/-- Standard $\mathbb{Z}^3 \le \mathbb{R}^3$ is strictly suboptimal (not a densest lattice). -/
theorem not_isDensestLattice_span_basisFun_three :
    ¬ IsDensestLattice (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 3) ℝ))) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℤ (Set.range b)
  have hUni := isUnimodular_span_orthonormalBasis b
  have : DiscreteTopology L := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨hUni.span_eq_top⟩
  rw [isDensestLattice_fin_three_iff L, centerDensity_span_basisFun_three]
  intro heq
  have h42 : 4 * Real.sqrt 2 = 8 := by
    have hinv := congrArg (·⁻¹) heq
    simpa [one_div] using hinv.symm
  have hsq : (4 * Real.sqrt 2) ^ 2 = 64 := by rw [h42]; norm_num
  have h32 : (4 * Real.sqrt 2) ^ 2 = 32 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith

end DimensionThree

end ZLattice
