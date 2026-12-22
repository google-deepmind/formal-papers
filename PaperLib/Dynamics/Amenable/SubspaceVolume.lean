/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Subspace Cube Volume and Lattice Tubes in Euclidean Space

This module formalizes real and integer cubes in $\mathbb{R}^k$ and $\mathbb{Z}^k$, the
$h$-dimensional volume $\mathrm{vol}_h(V \cap [-N, N]^k)$ of a linear subspace $V \subseteq
\mathbb{R}^k$ intersected with $[-N, N]^k$, uniform two-sided volume bounds independent of $V$,
the exact volume for coordinate hyperplanes, and lattice tubes $B_r(V) \subseteq \mathbb{Z}^k$
together with the finite-shift covering lemma used to establish radius independence of directional
mean dimension.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `EuclideanSpace.realCube`: the closed real cube $[-N, N]^k \subseteq \mathbb{R}^k$.
- `EuclideanSpace.subspaceCubeVol`: the intrinsic $h$-dimensional Lebesgue volume
  $\mathrm{vol}_h(V \cap [-N, N]^k)$ of a linear subspace $V \subseteq \mathbb{R}^k$.
- `Dynamics.intCube`, `Dynamics.intCubeBoundary`: integer cubes
  $[-N, N]^k \subseteq \mathbb{Z}^k$ and their boundaries $\partial[-N, N]^k$.
- `Dynamics.intVecToEuclidean`: canonical embedding $\mathbb{Z}^k \hookrightarrow
  \mathbb{R}^k$.
- `Dynamics.latticeTube`: lattice tube $B_r(V) \subseteq \mathbb{Z}^k$ around a linear
  subspace $V \subseteq \mathbb{R}^k$.

## Main results

- `EuclideanSpace.isCompact_realCube`, `EuclideanSpace.convex_realCube`,
  `EuclideanSpace.volume_realCube`: compactness, convexity, and $k$-dimensional Lebesgue
  measure of $[-N, N]^k$.
- `EuclideanSpace.subspaceCubeVol_eq_of_orthonormalBasis`,
  `EuclideanSpace.subspaceCubeVol_bounds`,
  `EuclideanSpace.exists_subspaceCubeVol_bounds`,
  `EuclideanSpace.subspaceCubeVol_orth_single`: orthonormal-basis invariance, uniform
  two-sided bounds $C_1 N^h \le \mathrm{vol}_h(V \cap [-N, N]^k) \le C_2 N^h$ independent of $V$,
  and exact coordinate-hyperplane volume $(2N)^{k-1}$.
- `Dynamics.card_intCube`, `Dynamics.card_intCubeBoundary_le`: integer-cube
  and boundary cardinality formulas.
- `Dynamics.exists_intVec_dist_lt_of_sqrt_div_two_lt`,
  `Dynamics.infinite_latticeTube`,
  `Dynamics.exists_finset_latticeTube_inter_intCube_subset`: lattice rounding
  approximation, infinitude for $V \ne \{0\}$ and $r > \sqrt{k}/2$, and the $N$-independent
  finite-shift covering lemma.

## References

* E. Lindenstrauss and B. Weiss, *Mean topological dimension*, Israel J. Math. **115** (2000),
  1–24, `doi:10.1007/bf02810577`.
* M. Coornaert, *Topological Dimension and Dynamical Systems*, Springer, 2015,
  `doi:10.1007/978-3-319-19794-4`.
* Sebastián Donoso, Lei Jin, Alejandro Maass, Yixiao Qiao, *Directional mean dimension and
  continuum-wise expansive $\mathbb{Z}^k$-actions*, arXiv:2108.06308 (2021) (source licensed
  under CC BY 4.0).

## Tags

subspace volume, Euclidean cube, lattice tube, Haar measure, directional mean dimension,
amenable dynamics
-/

public section

open MeasureTheory Set WithLp
open scoped BigOperators ENNReal RealInnerProductSpace

namespace EuclideanSpace

section RealCube

/-- The closed real cube $[-N, N]^k \subseteq \mathbb{R}^k$. -/
@[expose] def realCube (k : ℕ) (N : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ i, x i ∈ Set.Icc (-N) N}

/-- Definitional formula for `EuclideanSpace.realCube`. -/
theorem realCube_def (k : ℕ) (N : ℝ) :
    realCube k N = {x | ∀ i, x i ∈ Set.Icc (-N) N} := rfl

theorem mem_realCube_iff {k : ℕ} {N : ℝ} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ realCube k N ↔ ∀ i, -N ≤ x i ∧ x i ≤ N := Iff.rfl

private lemma realCube_mono {k : ℕ} {N₁ N₂ : ℝ} (hN : N₁ ≤ N₂) :
    realCube k N₁ ⊆ realCube k N₂ := fun _ hx i ↦
  ⟨(neg_le_neg hN).trans (hx i).1, (hx i).2.trans hN⟩

private lemma zero_mem_realCube (k : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    (0 : EuclideanSpace ℝ (Fin k)) ∈ realCube k N := fun _ ↦
  ⟨neg_nonpos.mpr hN, hN⟩

private lemma realCube_zero (k : ℕ) : realCube k 0 = {0} := by
  ext x
  simp only [mem_realCube_iff, neg_zero, Set.mem_singleton_iff]
  constructor
  · intro hx
    ext i
    exact le_antisymm (hx i).2 (hx i).1
  · rintro rfl _
    exact ⟨le_rfl, le_rfl⟩

private lemma realCube_eq_empty_of_neg {k : ℕ} (hk : 1 ≤ k) {N : ℝ} (hN : N < 0) :
    realCube k N = ∅ := by
  ext x
  simp only [mem_realCube_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨⟨0, hk⟩, ?_⟩
  rintro ⟨h1, h2⟩
  linarith

/-- The real cube $[-N, N]^k$ is compact in $\mathbb{R}^k$. -/
theorem isCompact_realCube (k : ℕ) (N : ℝ) : IsCompact (realCube k N) := by
  let hHomeo :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toContinuousLinearEquiv.toHomeomorph
  have hEq : realCube k N =
      hHomeo ⁻¹' Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-N) N) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, mem_realCube_iff]
    rfl
  rw [hEq]
  exact hHomeo.isCompact_preimage.2 (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The real cube $[-N, N]^k$ is convex in $\mathbb{R}^k$. -/
theorem convex_realCube (k : ℕ) (N : ℝ) : Convex ℝ (realCube k N) := by
  intro x hx y hy a b ha hb hab i
  have h1 : a * (-N) + b * (-N) ≤ a * x i + b * y i :=
    add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha) (mul_le_mul_of_nonneg_left (hy i).1 hb)
  have h2 : a * x i + b * y i ≤ a * N + b * N :=
    add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
  constructor
  · calc
      -N = (a + b) * (-N) := by rw [hab, one_mul]
      _ = a * (-N) + b * (-N) := add_mul a b (-N)
      _ ≤ a * x i + b * y i := h1
  · calc
      a * x i + b * y i ≤ a * N + b * N := h2
      _ = (a + b) * N := (add_mul a b N).symm
      _ = N := by rw [hab, one_mul]

/-- The $k$-dimensional Lebesgue measure of $[-N, N]^k \subseteq \mathbb{R}^k$ equals
$\mathrm{ofReal}(2N)^k$. -/
theorem volume_realCube (k : ℕ) (N : ℝ) :
    volume (realCube k N) = (ENNReal.ofReal (2 * N)) ^ k := by
  have hpre : realCube k N =
      (@WithLp.ofLp 2 (Fin k → ℝ)) ⁻¹' Set.Icc (fun _ : Fin k ↦ -N) (fun _ : Fin k ↦ N) := by
    ext x
    simp [realCube, Pi.le_def, forall_and]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [two_mul, sub_neg_eq_add]

end RealCube

section SubspaceVolume

private lemma isCompact_preimage_realCube {k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (N : ℝ) :
    IsCompact (Subtype.val ⁻¹' realCube k N : Set V) := by
  have hclosed : IsClosed (V : Set (EuclideanSpace ℝ (Fin k))) :=
    V.isClosed_of_finiteDimensional
  have hcmp : IsCompact (realCube k N ∩ (V : Set (EuclideanSpace ℝ (Fin k)))) :=
    (isCompact_realCube k N).inter_right hclosed
  refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
  convert hcmp using 1
  ext x
  simp [and_comm]

private lemma eq_of_toBasis_addHaar {ι : Type*} [Fintype ι] {k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (b : OrthonormalBasis ι ℝ V) (N : ℝ) :
    volume (b.repr '' (Subtype.val ⁻¹' realCube k N : Set V)) =
      (volume : Measure V) (Subtype.val ⁻¹' realCube k N) := by
  have hpre : b.repr ⁻¹' (b.repr '' (Subtype.val ⁻¹' realCube k N : Set V)) =
      (Subtype.val ⁻¹' realCube k N : Set V) :=
    Set.preimage_image_eq _ b.repr.injective
  have hmeas : MeasurableSet (b.repr '' (Subtype.val ⁻¹' realCube k N : Set V)) :=
    ((isCompact_preimage_realCube V N).image b.repr.continuous).isClosed.measurableSet
  rw [← b.measurePreserving_repr.measure_preimage hmeas.nullMeasurableSet, hpre]

private lemma mem_realCube_of_norm_le {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} {N : ℝ}
    (hx : ‖x‖ ≤ N) : x ∈ realCube k N := fun i ↦
  abs_le.mp ((PiLp.norm_apply_le x i).trans hx)

private lemma norm_le_sqrt_mul_of_mem_realCube {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} {N : ℝ}
    (hN : 0 ≤ N) (hx : x ∈ realCube k N) : ‖x‖ ≤ N * Real.sqrt k := by
  have hsq : ‖x‖ ^ 2 ≤ (N * Real.sqrt k) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin k, (x i) ^ 2 ≤ ∑ _i : Fin k, N ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [sq_le_sq, abs_of_nonneg hN]
        exact abs_le.mpr (hx i)
      _ = (k : ℝ) * N ^ 2 := by simp
      _ = (N * Real.sqrt k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), mul_comm]
  nlinarith [norm_nonneg x, mul_nonneg hN (Real.sqrt_nonneg k)]

/-- The intrinsic $h$-dimensional Lebesgue volume $\mathrm{vol}_h(V \cap [-N, N]^k)$ of the
intersection of a linear subspace $V \subseteq \mathbb{R}^k$ with $[-N, N]^k$, where
$h = \dim_{\mathbb{R}} V$. -/
@[expose] noncomputable def subspaceCubeVol {k : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (N : ℝ) : ℝ :=
  ((volume : Measure V) (Subtype.val ⁻¹' realCube k N)).toReal

/-- Definitional formula for `EuclideanSpace.subspaceCubeVol`. -/
theorem subspaceCubeVol_def {k : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (N : ℝ) :
    subspaceCubeVol V N = ((volume : Measure V) (Subtype.val ⁻¹' realCube k N)).toReal := rfl

/-- Invariance of `EuclideanSpace.subspaceCubeVol` under every orthonormal basis of $V$:
for any orthonormal basis `b` of $V$, $\mathrm{vol}_h(V \cap [-N, N]^k)$ equals the Lebesgue
volume of the coordinate image of $V \cap [-N, N]^k$ in $\mathbb{R}^\iota$. -/
theorem subspaceCubeVol_eq_of_orthonormalBasis {ι : Type*} [Fintype ι] {k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (b : OrthonormalBasis ι ℝ V) (N : ℝ) :
    subspaceCubeVol V N =
      (volume (b.repr '' (Subtype.val ⁻¹' realCube k N : Set V))).toReal := by
  rw [subspaceCubeVol_def, eq_of_toBasis_addHaar]

/-- The subspace cube volume is always nonnegative. -/
theorem subspaceCubeVol_nonneg {k : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (N : ℝ) :
    0 ≤ subspaceCubeVol V N := ENNReal.toReal_nonneg

private lemma subspaceCubeVol_measure_ne_top {k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (N : ℝ) :
    (volume : Measure V) (Subtype.val ⁻¹' realCube k N) ≠ ⊤ :=
  (isCompact_preimage_realCube V N).measure_lt_top.ne

/-- Monotonicity of `EuclideanSpace.subspaceCubeVol` in the cube radius $N$. -/
@[gcongr]
theorem subspaceCubeVol_mono {k : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    {N₁ N₂ : ℝ} (hN : N₁ ≤ N₂) :
    subspaceCubeVol V N₁ ≤ subspaceCubeVol V N₂ := by
  rw [subspaceCubeVol_def, subspaceCubeVol_def]
  refine ENNReal.toReal_mono (subspaceCubeVol_measure_ne_top V N₂) (measure_mono ?_)
  exact Set.preimage_mono (realCube_mono hN)

/-- When $N < 0$ and $k \ge 1$, the cube $[-N, N]^k$ is empty and hence has zero subspace volume. -/
theorem subspaceCubeVol_eq_zero_of_neg {k : ℕ} (hk : 1 ≤ k)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {N : ℝ} (hN : N < 0) :
    subspaceCubeVol V N = 0 := by
  rw [subspaceCubeVol_def, realCube_eq_empty_of_neg hk hN, Set.preimage_empty, measure_empty,
    ENNReal.toReal_zero]

/-- For the trivial subspace $V = \{0\}$ and any $N \ge 0$, the $0$-dimensional cube volume
is $1$. -/
@[simp]
theorem subspaceCubeVol_bot {k : ℕ} {N : ℝ} (hN : 0 ≤ N) :
    subspaceCubeVol (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) N = 1 := by
  let V0 : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := ⊥
  let b := stdOrthonormalBasis ℝ V0
  rw [subspaceCubeVol_eq_of_orthonormalBasis V0 b N]
  have hEmpty : IsEmpty (Fin (Module.finrank ℝ V0)) := by
    rw [show Module.finrank ℝ V0 = 0 from finrank_bot ℝ (EuclideanSpace ℝ (Fin k))]
    infer_instance
  have hmem : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V0))) ∈
      b.repr '' (Subtype.val ⁻¹' realCube k N : Set V0) :=
    ⟨0, zero_mem_realCube k hN, map_zero _⟩
  rw [volume_euclideanSpace_eq_dirac, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_of_mem hmem]
  simp

/-- When $\dim_{\mathbb{R}} V \ge 1$, the subspace cube volume at $N = 0$ is $0$. -/
theorem subspaceCubeVol_zero_of_pos_finrank {k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (hpos : 1 ≤ Module.finrank ℝ V) :
    subspaceCubeVol V 0 = 0 := by
  let b := stdOrthonormalBasis ℝ V
  rw [subspaceCubeVol_eq_of_orthonormalBasis V b 0]
  have hsub : b.repr '' (Subtype.val ⁻¹' realCube k 0 : Set V) ⊆ {0} := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : (x : EuclideanSpace ℝ (Fin k)) = 0 := by
      rw [Set.mem_preimage, realCube_zero] at hx
      exact hx
    have hxv : x = 0 := Subtype.ext hx0
    simp [hxv]
  have hvol0 : volume ({0} : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))) = 0 := by
    rw [← realCube_zero (Module.finrank ℝ V), volume_realCube, mul_zero, ENNReal.ofReal_zero,
      zero_pow (by omega)]
  have hle : volume (b.repr '' (Subtype.val ⁻¹' realCube k 0 : Set V)) ≤ 0 :=
    (measure_mono hsub).trans hvol0.le
  rw [nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]

/-- Explicit two-sided subspace cube volume bounds independent of $V$: for every $k \ge 1$,
every subspace $V \subseteq \mathbb{R}^k$ of dimension $h = \dim_{\mathbb{R}} V$, and every
$N \ge 0$,
$$
\left(\frac{2}{\sqrt{k}}\right)^h N^h \le \mathrm{vol}_h(V \cap [-N, N]^k) \le (2\sqrt{k})^h N^h.
$$ -/
theorem subspaceCubeVol_bounds {k : ℕ} (hk : 1 ≤ k)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {N : ℝ} (hN : 0 ≤ N) :
    (2 / Real.sqrt k) ^ Module.finrank ℝ V * N ^ Module.finrank ℝ V ≤ subspaceCubeVol V N ∧
      subspaceCubeVol V N ≤
        (2 * Real.sqrt k) ^ Module.finrank ℝ V * N ^ Module.finrank ℝ V := by
  let h := Module.finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  rw [subspaceCubeVol_eq_of_orthonormalBasis V b N]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hle_h_k : h ≤ k := by
    calc
      h = Module.finrank ℝ V := rfl
      _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.finrank_le V
      _ = k := finrank_euclideanSpace_fin
  -- Step 1: Lower cube inclusion `[-N / √k, N / √k]^h ⊆ b.repr '' (V ∩ [-N, N]^k)`
  have hsub_lower :
      realCube h (N / Real.sqrt k) ⊆ b.repr '' (Subtype.val ⁻¹' realCube k N : Set V) := by
    intro y hy
    refine ⟨b.repr.symm y, ?_, b.repr.apply_symm_apply y⟩
    have hy_norm : ‖y‖ ≤ (N / Real.sqrt k) * Real.sqrt h :=
      norm_le_sqrt_mul_of_mem_realCube (div_nonneg hN hsqrt_pos.le) hy
    have hnorm : ‖(b.repr.symm y : EuclideanSpace ℝ (Fin k))‖ ≤ N := by
      have h1 : ‖(b.repr.symm y : EuclideanSpace ℝ (Fin k))‖ = ‖y‖ := by
        change ‖b.repr.symm y‖ = ‖y‖
        exact b.repr.symm.norm_map y
      have hsqrt_le : Real.sqrt h ≤ Real.sqrt k := Real.sqrt_le_sqrt (Nat.cast_le.mpr hle_h_k)
      calc
        ‖(b.repr.symm y : EuclideanSpace ℝ (Fin k))‖ = ‖y‖ := h1
        _ ≤ (N / Real.sqrt k) * Real.sqrt h := hy_norm
        _ ≤ (N / Real.sqrt k) * Real.sqrt k :=
          mul_le_mul_of_nonneg_left hsqrt_le (div_nonneg hN hsqrt_pos.le)
        _ = N := div_mul_cancel₀ N hsqrt_pos.ne'
    exact mem_realCube_of_norm_le hnorm
  -- Step 2: Upper cube inclusion `b.repr '' (V ∩ [-N, N]^k) ⊆ [-N√k, N√k]^h`
  have hsub_upper :
      b.repr '' (Subtype.val ⁻¹' realCube k N : Set V) ⊆ realCube h (N * Real.sqrt k) := by
    rintro _ ⟨x, hx, rfl⟩
    have hnorm : ‖b.repr x‖ ≤ N * Real.sqrt k := by
      rw [b.repr.norm_map x]
      exact norm_le_sqrt_mul_of_mem_realCube hN hx
    exact mem_realCube_of_norm_le hnorm
  -- Step 3: Compare volumes and simplify powers
  have hvol_upper_ne_top : volume (realCube h (N * Real.sqrt k)) ≠ ⊤ := by
    rw [volume_realCube]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hvol_mid_ne_top : volume (b.repr '' (Subtype.val ⁻¹' realCube k N : Set V)) ≠ ⊤ :=
    ne_top_of_le_ne_top hvol_upper_ne_top (measure_mono hsub_upper)
  have hlow : (volume (realCube h (N / Real.sqrt k))).toReal ≤
      (volume (b.repr '' (Subtype.val ⁻¹' realCube k N : Set V))).toReal :=
    ENNReal.toReal_mono hvol_mid_ne_top (measure_mono hsub_lower)
  have hup : (volume (b.repr '' (Subtype.val ⁻¹' realCube k N : Set V))).toReal ≤
      (volume (realCube h (N * Real.sqrt k))).toReal :=
    ENNReal.toReal_mono hvol_upper_ne_top (measure_mono hsub_upper)
  rw [volume_realCube, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two (div_nonneg hN hsqrt_pos.le)),
    ← mul_div_assoc, mul_comm (2 : ℝ) N, mul_div_assoc, mul_comm N, mul_pow] at hlow
  rw [volume_realCube, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two (mul_nonneg hN hsqrt_pos.le)),
    ← mul_assoc, mul_right_comm (2 : ℝ) N (Real.sqrt k), mul_pow] at hup
  exact ⟨hlow, hup⟩

/-- Uniform subspace cube volume bounds depending only on the ambient dimension $k$:
for every $k \ge 1$, there exist constants $0 < C_1 \le C_2$ depending only on $k$ such that
for every subspace $V \subseteq \mathbb{R}^k$ and every $N \ge 0$,
$$
C_1 N^{\dim V} \le \mathrm{vol}_{\dim V}(V \cap [-N, N]^k) \le C_2 N^{\dim V}.
$$ -/
theorem exists_subspaceCubeVol_bounds {k : ℕ} (hk : 1 ≤ k) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) {N : ℝ}, 0 ≤ N →
        C₁ * N ^ Module.finrank ℝ V ≤ subspaceCubeVol V N ∧
          subspaceCubeVol V N ≤ C₂ * N ^ Module.finrank ℝ V := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  let c₁ : ℝ := min (2 / Real.sqrt k) 1
  let c₂ : ℝ := max (2 * Real.sqrt k) 1
  have hc₁_pos : 0 < c₁ := lt_min (div_pos two_pos hsqrt_pos) one_pos
  have hc₁_le_one : c₁ ≤ 1 := min_le_right _ _
  have hone_le_c₂ : 1 ≤ c₂ := le_max_right _ _
  refine ⟨c₁ ^ k, c₂ ^ k, pow_pos hc₁_pos k,
    pow_le_pow_left₀ hc₁_pos.le (hc₁_le_one.trans hone_le_c₂) k, ?_⟩
  intro V N hN
  have hle_h_k : Module.finrank ℝ V ≤ k := by
    calc
      Module.finrank ℝ V ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.finrank_le V
      _ = k := finrank_euclideanSpace_fin
  obtain ⟨hlow, hup⟩ := subspaceCubeVol_bounds hk V hN
  have hc₁_pow : c₁ ^ k ≤ (2 / Real.sqrt k) ^ Module.finrank ℝ V := by
    calc
      c₁ ^ k ≤ c₁ ^ Module.finrank ℝ V :=
        pow_le_pow_of_le_one hc₁_pos.le hc₁_le_one hle_h_k
      _ ≤ (2 / Real.sqrt k) ^ Module.finrank ℝ V :=
        pow_le_pow_left₀ hc₁_pos.le (min_le_left _ _) _
  have hc₂_pow : (2 * Real.sqrt k) ^ Module.finrank ℝ V ≤ c₂ ^ k := by
    calc
      (2 * Real.sqrt k) ^ Module.finrank ℝ V ≤ c₂ ^ Module.finrank ℝ V :=
        pow_le_pow_left₀ (mul_nonneg zero_le_two hsqrt_pos.le) (le_max_left _ _) _
      _ ≤ c₂ ^ k := pow_le_pow_right₀ hone_le_c₂ hle_h_k
  exact ⟨(mul_le_mul_of_nonneg_right hc₁_pow (pow_nonneg hN _)).trans hlow,
    hup.trans (mul_le_mul_of_nonneg_right hc₂_pow (pow_nonneg hN _))⟩

private lemma mem_orthSingle_iff {k : ℕ} (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    x ∈ (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
      Set (EuclideanSpace ℝ (Fin k))))ᗮ ↔ x i = 0 := by
  simp [Submodule.mem_orthogonal_singleton_iff_inner_left, EuclideanSpace.inner_single_right]

private noncomputable def orthSingleEquiv {k : ℕ} (i : Fin k) :
    (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
      Set (EuclideanSpace ℝ (Fin k))))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ {j : Fin k // j ≠ i} :=
  let V := (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
    Set (EuclideanSpace ℝ (Fin k))))ᗮ
  let f : EuclideanSpace ℝ {j : Fin k // j ≠ i} →ₗᵢ[ℝ] V :=
    { toLinearMap :=
        { toFun := fun y ↦
            ⟨WithLp.toLp 2 (fun j ↦ if hj : j = i then 0 else y ⟨j, hj⟩),
              (mem_orthSingle_iff i _).mpr (by simp)⟩
          map_add' := fun y₁ y₂ ↦ by ext j; by_cases hj : j = i <;> simp [hj]
          map_smul' := fun c y ↦ by ext j; by_cases hj : j = i <;> simp [hj] }
      norm_map' := fun y ↦ by
        let z : EuclideanSpace ℝ (Fin k) :=
          WithLp.toLp 2 (fun j : Fin k ↦ if hj : j = i then (0 : ℝ) else y ⟨j, hj⟩)
        have hsq : ‖z‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
            Fintype.sum_eq_add_sum_subtype_ne _ i]
          simp only [z, ↓reduceDIte, ne_eq, zero_pow two_ne_zero, zero_add]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [j.property]
        change ‖z‖ = ‖y‖
        nlinarith [norm_nonneg z, norm_nonneg y] }
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap :=
        { toFun := fun x ↦ WithLp.toLp 2 (fun j : {j : Fin k // j ≠ i} ↦
            (x : EuclideanSpace ℝ (Fin k)) j.val)
          map_add' := fun _ _ ↦ by ext _; rfl
          map_smul' := fun _ _ ↦ by ext _; rfl }
      norm_map' := fun x ↦ by
        let w : EuclideanSpace ℝ {j : Fin k // j ≠ i} :=
          WithLp.toLp 2 (fun j : {j : Fin k // j ≠ i} ↦ (x : EuclideanSpace ℝ (Fin k)) j.val)
        have hxi : (x : EuclideanSpace ℝ (Fin k)) i = 0 :=
          (mem_orthSingle_iff i x.val).mp x.property
        have hsq : ‖w‖ ^ 2 = ‖(x : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
            Fintype.sum_eq_add_sum_subtype_ne _ i]
          simp [w, hxi]
        change ‖w‖ = ‖(x : EuclideanSpace ℝ (Fin k))‖
        nlinarith [norm_nonneg w, norm_nonneg (x : EuclideanSpace ℝ (Fin k))] }
    f.toLinearMap
    (by ext y j; simp [f, j.property])
    (by
      ext x j
      by_cases hj : j = i
      · subst hj; simp [f, (mem_orthSingle_iff j x.val).mp x.property]
      · simp [f, hj])

/-- Exact cube volume of a coordinate hyperplane: for $k \ge 1$, $i \in \mathrm{Fin}\,k$, and
$N \ge 0$, the $(k-1)$-dimensional volume of $\langle e_i \rangle^\perp \cap [-N, N]^k$ equals
$(2N)^{k-1}$. -/
theorem subspaceCubeVol_orth_single {k : ℕ} (i : Fin k) {N : ℝ} (hN : 0 ≤ N) :
    subspaceCubeVol (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
      Set (EuclideanSpace ℝ (Fin k))))ᗮ N = (2 * N) ^ (k - 1) := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin k))))ᗮ
  let eFin : {j : Fin k // j ≠ i} ≃ Fin (k - 1) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
  let g := orthSingleEquiv i
  let b : OrthonormalBasis (Fin (k - 1)) ℝ V :=
    OrthonormalBasis.ofRepr (g.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eFin))
  rw [subspaceCubeVol_eq_of_orthonormalBasis V b N]
  have himg : b.repr '' (Subtype.val ⁻¹' realCube k N : Set V) = realCube (k - 1) N := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩ m
      have hval : b.repr x m = (x : EuclideanSpace ℝ (Fin k)) (eFin.symm m).val := by
        simp [b, g, orthSingleEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]
      rw [hval]
      exact hx (eFin.symm m).val
    · intro hz
      let y : EuclideanSpace ℝ {j : Fin k // j ≠ i} :=
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eFin).symm z
      refine ⟨g.symm y, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst hj
          have h0 : (g.symm y : EuclideanSpace ℝ (Fin k)) j = 0 :=
            (mem_orthSingle_iff j _).mp (g.symm y).property
          rw [h0]
          exact ⟨neg_nonpos.mpr hN, hN⟩
        · have hval : (g.symm y : EuclideanSpace ℝ (Fin k)) j = z (eFin ⟨j, hj⟩) := by
            have h2 := congrArg (fun v : EuclideanSpace ℝ {j : Fin k // j ≠ i} ↦ v ⟨j, hj⟩)
              (g.apply_symm_apply y)
            have hy : y ⟨j, hj⟩ = z (eFin ⟨j, hj⟩) := by
              simp [y, LinearIsometryEquiv.piLpCongrLeft_symm,
                LinearIsometryEquiv.piLpCongrLeft_apply]
            simpa [g, orthSingleEquiv, hy] using h2
          rw [hval]
          exact hz (eFin ⟨j, hj⟩)
      · change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eFin) (g (g.symm y)) = z
        rw [g.apply_symm_apply]
        exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eFin).apply_symm_apply z
  rw [himg, volume_realCube, ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg zero_le_two hN)]

end SubspaceVolume

section Examples

private noncomputable def diagUnitVec : EuclideanSpace ℝ (Fin 2) :=
  (1 / Real.sqrt 2) • !₂[(1 : ℝ), 1]

private lemma norm_diagUnitVec : ‖diagUnitVec‖ = 1 := by
  have hsq : ‖diagUnitVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [diagUnitVec, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, one_div, inv_pow,
      Real.sq_sqrt zero_le_two]
    norm_num
  nlinarith [norm_nonneg diagUnitVec]

private lemma diagFinTwo_inner_eq
    (x : Submodule.span ℝ ({!₂[(1 : ℝ), 1]} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ c : ℝ, (x : EuclideanSpace ℝ (Fin 2)) = (c * Real.sqrt 2) • diagUnitVec ∧
      inner ℝ diagUnitVec (x : EuclideanSpace ℝ (Fin 2)) = c * Real.sqrt 2 ∧
      (x : EuclideanSpace ℝ (Fin 2)) 0 = c := by
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rcases Submodule.mem_span_singleton.mp x.property with ⟨c, hc⟩
  have hx : (x : EuclideanSpace ℝ (Fin 2)) = (c * Real.sqrt 2) • diagUnitVec := by
    rw [← hc, diagUnitVec, smul_smul]
    congr 1
    field_simp [hsqrt2_pos.ne']
  have hinner : inner ℝ diagUnitVec (x : EuclideanSpace ℝ (Fin 2)) = c * Real.sqrt 2 := by
    rw [hx, inner_smul_right, real_inner_self_eq_norm_sq, norm_diagUnitVec]
    ring
  have hx0 : (x : EuclideanSpace ℝ (Fin 2)) 0 = c := by
    rw [← hc]
    simp
  exact ⟨c, hx, hinner, hx0⟩

private noncomputable def diagFinTwoEquiv :
    Submodule.span ℝ ({!₂[(1 : ℝ), 1]} : Set (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 1) :=
  let V := Submodule.span ℝ ({!₂[(1 : ℝ), 1]} : Set (EuclideanSpace ℝ (Fin 2)))
  have hu_mem : diagUnitVec ∈ V := Submodule.smul_mem V _ (Submodule.subset_span rfl)
  let f : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] V :=
    { toLinearMap :=
        { toFun := fun t ↦ t 0 • ⟨diagUnitVec, hu_mem⟩
          map_add' := fun _ _ ↦ by simp [add_smul]
          map_smul' := fun _ _ ↦ by simp [smul_smul] }
      norm_map' := fun t ↦ by
        change ‖t 0 • diagUnitVec‖ = ‖t‖
        rw [norm_smul, norm_diagUnitVec, mul_one, EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [Real.sqrt_sq_eq_abs] }
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap :=
        { toFun := fun x ↦
            WithLp.toLp 2 (fun _ : Fin 1 ↦ inner ℝ diagUnitVec (x : EuclideanSpace ℝ (Fin 2)))
          map_add' := fun _ _ ↦ by ext _; simp [inner_add_right]
          map_smul' := fun _ _ ↦ by ext _; simp [inner_smul_right] }
      norm_map' := fun x ↦ by
        obtain ⟨c, hx, hinner, _⟩ := diagFinTwo_inner_eq x
        change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦
          inner ℝ diagUnitVec (x : EuclideanSpace ℝ (Fin 2)))‖ =
          ‖(x : EuclideanSpace ℝ (Fin 2))‖
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp only [Real.norm_eq_abs, hinner, sq_abs, Real.sqrt_sq_eq_abs]
        rw [hx, norm_smul, norm_diagUnitVec, mul_one, Real.norm_eq_abs] }
    f.toLinearMap
    (by
      ext t j
      fin_cases j
      change inner ℝ diagUnitVec (t 0 • diagUnitVec) = t 0
      rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_diagUnitVec]
      ring)
    (by
      ext x i
      obtain ⟨c, hx, hinner, _⟩ := diagFinTwo_inner_eq x
      change (inner ℝ diagUnitVec (x : EuclideanSpace ℝ (Fin 2)) • diagUnitVec) i =
        (x : EuclideanSpace ℝ (Fin 2)) i
      rw [hinner, ← hx])

/-- The diagonal line $\mathbb{R}(1, 1) \subseteq \mathbb{R}^2$ intersects $[-N, N]^2$ in a
segment of length $2\sqrt{2}\,N$ for every $N \ge 0$. -/
theorem subspaceCubeVol_diag_finTwo {N : ℝ} (hN : 0 ≤ N) :
    subspaceCubeVol (Submodule.span ℝ ({!₂[(1 : ℝ), 1]} : Set (EuclideanSpace ℝ (Fin 2)))) N =
      2 * Real.sqrt 2 * N := by
  let V := Submodule.span ℝ ({!₂[(1 : ℝ), 1]} : Set (EuclideanSpace ℝ (Fin 2)))
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let b : OrthonormalBasis (Fin 1) ℝ V := OrthonormalBasis.ofRepr diagFinTwoEquiv
  rw [subspaceCubeVol_eq_of_orthonormalBasis V b N]
  have himg : b.repr '' (Subtype.val ⁻¹' realCube 2 N : Set V) = realCube 1 (Real.sqrt 2 * N) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ _
      obtain ⟨c, _, hinner, hx0⟩ := diagFinTwo_inner_eq x
      have hcIcc : -N ≤ c ∧ c ≤ N := by
        have h := hx 0; rwa [hx0] at h
      have hy0 : b.repr x 0 = c * Real.sqrt 2 := hinner
      change -(Real.sqrt 2 * N) ≤ b.repr x 0 ∧ b.repr x 0 ≤ Real.sqrt 2 * N
      rw [hy0]
      exact ⟨by nlinarith [hcIcc.1, hsqrt2_pos], by nlinarith [hcIcc.2, hsqrt2_pos]⟩
    · intro hy
      refine ⟨diagFinTwoEquiv.symm y, ?_, diagFinTwoEquiv.apply_symm_apply y⟩
      have hy0 := hy 0
      intro i
      have hval : (diagFinTwoEquiv.symm y : EuclideanSpace ℝ (Fin 2)) i = y 0 / Real.sqrt 2 := by
        change (y 0 • diagUnitVec) i = y 0 / Real.sqrt 2
        fin_cases i <;> simp [diagUnitVec, div_eq_mul_inv, mul_comm]
      rw [hval]
      constructor
      · rw [le_div_iff₀ hsqrt2_pos]
        nlinarith [hy0.1]
      · rw [div_le_iff₀ hsqrt2_pos]
        nlinarith [hy0.2]
  rw [himg, volume_realCube, pow_one,
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two (mul_nonneg hsqrt2_pos.le hN)), mul_assoc]

/-- The orthogonal complement of $e_1 = (0, 1)$ in $\mathbb{R}^2$ intersects $[-N, N]^2$ in a
segment of length $2N$ for every $N \ge 0$. -/
theorem subspaceCubeVol_coord_finTwo {N : ℝ} (hN : 0 ≤ N) :
    subspaceCubeVol (Submodule.span ℝ ({EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} :
      Set (EuclideanSpace ℝ (Fin 2))))ᗮ N = 2 * N := by
  simpa using subspaceCubeVol_orth_single (1 : Fin 2) hN

end Examples

end EuclideanSpace

namespace Dynamics

section IntCube

/-- The integer cube $[-N, N]^k \subseteq \mathbb{Z}^k$. -/
@[expose] def intCube (k N : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) N

/-- Definitional formula for `Dynamics.intCube`. -/
theorem intCube_def (k N : ℕ) :
    intCube k N = Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) N := rfl

theorem mem_intCube_iff {k N : ℕ} {u : Fin k → ℤ} :
    u ∈ intCube k N ↔ ∀ i, -(N : ℤ) ≤ u i ∧ u i ≤ N := by
  simp [intCube, Fintype.mem_piFinset]

private lemma zero_mem_intCube (k N : ℕ) : (0 : Fin k → ℤ) ∈ intCube k N := by
  rw [mem_intCube_iff]
  intro _
  exact ⟨neg_nonpos.mpr (Nat.cast_nonneg N), Nat.cast_nonneg N⟩

/-- The cardinality of the integer cube $[-N, N]^k$ is $(2N + 1)^k$. -/
@[simp, grind =]
theorem card_intCube (k N : ℕ) : (intCube k N).card = (2 * N + 1) ^ k := by
  rw [intCube_def, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- The boundary $\partial[-N, N]^k$ of the integer cube $[-N, N]^k \subseteq \mathbb{Z}^k$,
consisting of lattice points in $[-N, N]^k$ with at least one coordinate equal to $\pm N$. -/
@[expose] def intCubeBoundary (k N : ℕ) : Finset (Fin k → ℤ) :=
  (intCube k N).filter fun x ↦ ∃ j, x j = -(N : ℤ) ∨ x j = (N : ℤ)

/-- Definitional formula for `Dynamics.intCubeBoundary`. -/
theorem intCubeBoundary_def (k N : ℕ) :
    intCubeBoundary k N =
      (intCube k N).filter fun x ↦ ∃ j, x j = -(N : ℤ) ∨ x j = (N : ℤ) := rfl

theorem mem_intCubeBoundary_iff {k N : ℕ} {u : Fin k → ℤ} :
    u ∈ intCubeBoundary k N ↔
      (∀ i, -(N : ℤ) ≤ u i ∧ u i ≤ N) ∧ ∃ j, u j = -(N : ℤ) ∨ u j = (N : ℤ) := by
  simp [intCubeBoundary, mem_intCube_iff]

/-- The boundary $\partial[-N, N]^k$ is contained in $[-N, N]^k$. -/
theorem intCubeBoundary_subset (k N : ℕ) : intCubeBoundary k N ⊆ intCube k N :=
  Finset.filter_subset _ _

/-- Upper bound on the cardinality of the integer cube boundary: for all $k, N \in \mathbb{N}$,
$|\partial[-N, N]^k| \le 2k(2N + 1)^{k-1}$. -/
theorem card_intCubeBoundary_le (k N : ℕ) :
    (intCubeBoundary k N).card ≤ 2 * k * (2 * N + 1) ^ (k - 1) := by
  let face (j : Fin k) (s : Bool) : Finset (Fin k → ℤ) :=
    Fintype.piFinset fun i ↦
      if i = j then {if s then (N : ℤ) else -(N : ℤ)} else Finset.Icc (-(N : ℤ)) N
  have hsub : intCubeBoundary k N ⊆
      Finset.univ.biUnion fun p : Fin k × Bool ↦ face p.1 p.2 := by
    intro u hu
    rw [mem_intCubeBoundary_iff] at hu
    rcases hu.2 with ⟨j, hj | hj⟩
    · refine Finset.mem_biUnion.mpr ⟨(j, false), Finset.mem_univ _, ?_⟩
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij, hu.1 i]
    · refine Finset.mem_biUnion.mpr ⟨(j, true), Finset.mem_univ _, ?_⟩
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij, hu.1 i]
  have hface_card : ∀ p : Fin k × Bool, (face p.1 p.2).card = (2 * N + 1) ^ (k - 1) := by
    rintro ⟨j, s⟩
    rw [Fintype.card_piFinset]
    have hprod :
        ∏ i : Fin k,
          (if i = j then ({if s then (N : ℤ) else -(N : ℤ)} : Finset ℤ)
            else Finset.Icc (-(N : ℤ)) N).card =
          ∏ _i ∈ Finset.univ.erase j, (Finset.Icc (-(N : ℤ)) N).card := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, Finset.card_singleton, one_mul]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_erase.mp hi).1]
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    omega
  calc
    (intCubeBoundary k N).card
        ≤ (Finset.univ.biUnion fun p : Fin k × Bool ↦ face p.1 p.2).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ p : Fin k × Bool, (face p.1 p.2).card := Finset.card_biUnion_le
    _ = ∑ _p : Fin k × Bool, (2 * N + 1) ^ (k - 1) :=
          Finset.sum_congr rfl fun p _ ↦ hface_card p
    _ = 2 * k * (2 * N + 1) ^ (k - 1) := by
          simp [mul_comm]

/-- Canonical embedding $\mathbb{Z}^k \hookrightarrow \mathbb{R}^k$ into Euclidean space. -/
@[expose] def intVecToEuclidean {k : ℕ} (u : Fin k → ℤ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i ↦ (u i : ℝ))

/-- Definitional formula for `Dynamics.intVecToEuclidean`. -/
theorem intVecToEuclidean_def {k : ℕ} (u : Fin k → ℤ) :
    intVecToEuclidean u = WithLp.toLp 2 (fun i ↦ (u i : ℝ)) := rfl

@[simp, grind =]
theorem intVecToEuclidean_apply {k : ℕ} (u : Fin k → ℤ) (i : Fin k) :
    intVecToEuclidean u i = (u i : ℝ) := rfl

@[simp, grind =]
theorem intVecToEuclidean_zero {k : ℕ} :
    intVecToEuclidean (0 : Fin k → ℤ) = 0 := by
  ext i; simp

@[simp, grind =]
theorem intVecToEuclidean_add {k : ℕ} (u v : Fin k → ℤ) :
    intVecToEuclidean (u + v) = intVecToEuclidean u + intVecToEuclidean v := by
  ext i; simp

@[simp, grind =]
theorem intVecToEuclidean_neg {k : ℕ} (u : Fin k → ℤ) :
    intVecToEuclidean (-u) = -intVecToEuclidean u := by
  ext i; simp

@[simp, grind =]
theorem intVecToEuclidean_sub {k : ℕ} (u v : Fin k → ℤ) :
    intVecToEuclidean (u - v) = intVecToEuclidean u - intVecToEuclidean v := by
  ext i; simp

/-- The canonical embedding `Dynamics.intVecToEuclidean` is injective. -/
theorem intVecToEuclidean_injective {k : ℕ} :
    Function.Injective (@intVecToEuclidean k) := by
  intro u v huv
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) huv
  exact Int.cast_injective hi

end IntCube

section LatticeTube

/-- The lattice tube $B_r(V) = \{u \in \mathbb{Z}^k \mid \exists w \in V,\; \|u - w\|_2 < r\}$
around a linear subspace $V \subseteq \mathbb{R}^k$. -/
@[expose] def latticeTube (k : ℕ) (r : ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    Set (Fin k → ℤ) :=
  {u | ∃ w ∈ V, dist (intVecToEuclidean u) w < r}

/-- Definitional formula for `Dynamics.latticeTube`. -/
theorem latticeTube_def (k : ℕ) (r : ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    latticeTube k r V = {u | ∃ w ∈ V, dist (intVecToEuclidean u) w < r} := rfl

theorem mem_latticeTube_iff {k : ℕ} {r : ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin k))}
    {u : Fin k → ℤ} :
    u ∈ latticeTube k r V ↔ ∃ w ∈ V, dist (intVecToEuclidean u) w < r := Iff.rfl

/-- Monotonicity of `Dynamics.latticeTube` in the tube radius $r$. -/
@[gcongr]
theorem latticeTube_mono_radius {k : ℕ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    latticeTube k r₁ V ⊆ latticeTube k r₂ V := by
  rintro u ⟨w, hw, hdist⟩
  exact ⟨w, hw, hdist.trans_le hr⟩

private lemma dist_round_le_sqrt_div_two {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) :
    dist (intVecToEuclidean (fun i ↦ round (w i))) w ≤ Real.sqrt k / 2 := by
  have hsq : dist (intVecToEuclidean (fun i ↦ round (w i))) w ^ 2 ≤ (Real.sqrt k / 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      ∑ i : Fin k, dist ((round (w i) : ℤ) : ℝ) (w i) ^ 2
          ≤ ∑ _i : Fin k, (1 / 2 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.dist_eq, abs_sub_comm, sq_le_sq, abs_of_nonneg (by positivity)]
            simpa using abs_sub_round (w i)
      _ = (k : ℝ) * (1 / 2 : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Real.sqrt k / 2) ^ 2 := by
            rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
            ring
  have hnonneg : 0 ≤ Real.sqrt k / 2 := div_nonneg (Real.sqrt_nonneg _) zero_le_two
  nlinarith [dist_nonneg (x := intVecToEuclidean (fun i ↦ round (w i))) (y := w)]

private lemma abs_sub_le_of_dist_le {k : ℕ} {u : Fin k → ℤ} {w : EuclideanSpace ℝ (Fin k)}
    {r : ℝ} (hdist : dist (intVecToEuclidean u) w ≤ r) (i : Fin k) :
    |(u i : ℝ) - w i| ≤ r := by
  have h1 : |intVecToEuclidean u i - w i| ≤ dist (intVecToEuclidean u) w := by
    rw [← Real.dist_eq]
    exact PiLp.dist_apply_le (intVecToEuclidean u) w i
  exact h1.trans hdist

/-- Every point $w \in \mathbb{R}^k$ lies within Euclidean distance strictly less than $r$ of some
integer lattice point whenever $r > \sqrt{k}/2$. -/
theorem exists_intVec_dist_lt_of_sqrt_div_two_lt {k : ℕ} {r : ℝ} (hr : Real.sqrt k / 2 < r)
    (w : EuclideanSpace ℝ (Fin k)) :
    ∃ u : Fin k → ℤ, dist (intVecToEuclidean u) w < r :=
  ⟨fun i ↦ round (w i), (dist_round_le_sqrt_div_two w).trans_lt hr⟩

/-- If $V \subseteq \mathbb{R}^k$ is a nontrivial subspace and $r > \sqrt{k}/2$, then the lattice
tube $B_r(V)$ is infinite. -/
theorem infinite_latticeTube {k : ℕ} {r : ℝ} (hr : Real.sqrt k / 2 < r)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin k))} (hV : V ≠ ⊥) :
    (latticeTube k r V).Infinite := by
  obtain ⟨v, hvV, hv0⟩ : ∃ v ∈ V, v ≠ 0 := by
    by_contra h
    push Not at h
    exact hV ((Submodule.eq_bot_iff V).mpr h)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hr_pos : 0 < r := lt_of_le_of_lt (div_nonneg (Real.sqrt_nonneg _) zero_le_two) hr
  let step : ℝ := (2 * r + 1) / ‖v‖
  let f : ℕ → Fin k → ℤ := fun n i ↦ round ((((n : ℝ) * step) • v) i)
  have hf_mem : ∀ n : ℕ, f n ∈ latticeTube k r V := fun n ↦
    ⟨((n : ℝ) * step) • v, V.smul_mem _ hvV, (dist_round_le_sqrt_div_two _).trans_lt hr⟩
  have hf_inj : Function.Injective f := by
    intro m n hmn
    by_contra hne
    have hdiff_ge : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hdist_w : 2 * r + 1 ≤ dist (((m : ℝ) * step) • v) (((n : ℝ) * step) • v) := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_mul, abs_mul,
        abs_of_pos (div_pos (by linarith) hv_pos)]
      have hcalc : |(m : ℝ) - (n : ℝ)| * ((2 * r + 1) / ‖v‖) * ‖v‖ =
          |(m : ℝ) - (n : ℝ)| * (2 * r + 1) := by
        field_simp [hv_pos.ne']
      rw [hcalc]
      nlinarith
    have hdm : dist (intVecToEuclidean (f m)) (((m : ℝ) * step) • v) < r :=
      (dist_round_le_sqrt_div_two _).trans_lt hr
    have hdn : dist (intVecToEuclidean (f n)) (((n : ℝ) * step) • v) < r :=
      (dist_round_le_sqrt_div_two _).trans_lt hr
    have htri : dist (((m : ℝ) * step) • v) (((n : ℝ) * step) • v) < 2 * r := by
      calc
        dist (((m : ℝ) * step) • v) (((n : ℝ) * step) • v)
            ≤ dist (((m : ℝ) * step) • v) (intVecToEuclidean (f m)) +
                dist (intVecToEuclidean (f m)) (((n : ℝ) * step) • v) := dist_triangle _ _ _
        _ = dist (intVecToEuclidean (f m)) (((m : ℝ) * step) • v) +
              dist (intVecToEuclidean (f n)) (((n : ℝ) * step) • v) := by
              rw [dist_comm, hmn]
        _ < r + r := add_lt_add hdm hdn
        _ = 2 * r := by ring
    linarith
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

/-- Finite-shift covering lemma for lattice tubes: for any $k \in \mathbb{N}$, any radii
$\sqrt{k}/2 < r_1 \le r_2$, and any linear subspace $V \subseteq \mathbb{R}^k$, there exists a
finite set $F \subseteq \mathbb{Z}^k$ (independent of $N$) such that for every $N \in \mathbb{N}$,
$$
B_{r_2}(V) \cap [-N, N]^k \subseteq
  \bigcup_{m \in F} \bigl((B_{r_1}(V) \cap [-N, N]^k) + m\bigr).
$$ -/
theorem exists_finset_latticeTube_inter_intCube_subset {k : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : Real.sqrt k / 2 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    ∃ F : Finset (Fin k → ℤ), ∀ N : ℕ,
      (latticeTube k r₂ V ∩ (intCube k N : Set (Fin k → ℤ))) ⊆
        ⋃ m ∈ F, (fun v ↦ v + m) '' (latticeTube k r₁ V ∩ (intCube k N : Set (Fin k → ℤ))) := by
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (div_nonneg (Real.sqrt_nonneg _) zero_le_two) hr₁
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hr₁₂
  let M : ℕ := Nat.ceil (2 * r₂ + 2)
  refine ⟨intCube k M, fun N u hu ↦ ?_⟩
  rcases hu with ⟨⟨w, hwV, hdist_uw⟩, huCube⟩
  rw [Finset.mem_coe, mem_intCube_iff] at huCube
  -- Step 1: Handle the degenerate radius `N = 0` directly
  by_cases hN0 : N = 0
  · subst hN0
    have hu0 : u = 0 := by
      ext i
      have hi := huCube i
      simp only [Nat.cast_zero, neg_zero] at hi
      exact le_antisymm hi.2 hi.1
    refine Set.mem_iUnion₂.mpr ⟨0, zero_mem_intCube k M, ?_⟩
    refine ⟨0, ⟨⟨0, V.zero_mem, ?_⟩, ?_⟩, by simp [hu0]⟩
    · simpa using hr₁_pos
    · exact Finset.mem_coe.mpr (zero_mem_intCube k 0)
  -- Step 2: For `N ≥ 1`, radially shrink `w ∈ V` to `w' = λ w` inside `[-(N - 1/2), N - 1/2]^k`
  · have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
    have hdenom_pos : 0 < (N : ℝ) + r₂ := by linarith
    let lam : ℝ := ((N : ℝ) - 1 / 2) / ((N : ℝ) + r₂)
    have hlam_nonneg : 0 ≤ lam := div_nonneg (by linarith) hdenom_pos.le
    have hlam_le_one : lam ≤ 1 := (div_le_one hdenom_pos).mpr (by linarith)
    let w' : EuclideanSpace ℝ (Fin k) := lam • w
    let v : Fin k → ℤ := fun i ↦ round (w' i)
    have hv_tube : v ∈ latticeTube k r₁ V :=
      ⟨w', V.smul_mem lam hwV, (dist_round_le_sqrt_div_two w').trans_lt hr₁⟩
    have hw_bound : ∀ i : Fin k, |w i| ≤ (N : ℝ) + r₂ := by
      intro i
      have hdiff : |(u i : ℝ) - w i| ≤ r₂ := abs_sub_le_of_dist_le hdist_uw.le i
      have hui : |(u i : ℝ)| ≤ (N : ℝ) := by
        rw [abs_le]
        exact ⟨by exact_mod_cast (huCube i).1, by exact_mod_cast (huCube i).2⟩
      have htri : |w i| ≤ |(u i : ℝ)| + |(u i : ℝ) - w i| := by
        simpa [add_sub_cancel, abs_sub_comm] using abs_add_le (u i : ℝ) (w i - (u i : ℝ))
      linarith
    have hw'_bound : ∀ i : Fin k, |w' i| ≤ (N : ℝ) - 1 / 2 := by
      intro i
      change |lam * w i| ≤ (N : ℝ) - 1 / 2
      rw [abs_mul, abs_of_nonneg hlam_nonneg]
      calc
        lam * |w i| ≤ lam * ((N : ℝ) + r₂) := mul_le_mul_of_nonneg_left (hw_bound i) hlam_nonneg
        _ = (N : ℝ) - 1 / 2 := div_mul_cancel₀ _ hdenom_pos.ne'
    -- Step 3: Round `w'` to `v ∈ B_{r₁}(V) ∩ [-N, N]^k` and bound the shift `u - v ∈ [-M, M]^k`
    have hv_cube : v ∈ intCube k N := by
      rw [mem_intCube_iff]
      intro i
      have hvi_abs : |(v i : ℝ)| ≤ (N : ℝ) := by
        have h1 : |(v i : ℝ) - w' i| ≤ 1 / 2 := by
          rw [abs_sub_comm]; exact abs_sub_round (w' i)
        have h2 : |(v i : ℝ)| ≤ |(v i : ℝ) - w' i| + |w' i| := by
          simpa [sub_add_cancel] using abs_add_le ((v i : ℝ) - w' i) (w' i)
        linarith [hw'_bound i]
      have hvi := abs_le.mp hvi_abs
      exact ⟨by exact_mod_cast hvi.1, by exact_mod_cast hvi.2⟩
    have hm_cube : u - v ∈ intCube k M := by
      rw [mem_intCube_iff]
      intro i
      have h1 : |(u i : ℝ) - w i| ≤ r₂ := abs_sub_le_of_dist_le hdist_uw.le i
      have h2 : |w i - w' i| ≤ r₂ + 1 / 2 := by
        have hEq : w i - w' i = (1 - lam) * w i := by
          change w i - lam * w i = (1 - lam) * w i; ring
        rw [hEq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlam_le_one)]
        have h1mlam : 1 - lam = (r₂ + 1 / 2) / ((N : ℝ) + r₂) := by
          dsimp [lam]; field_simp [hdenom_pos.ne']; ring
        rw [h1mlam]
        calc
          ((r₂ + 1 / 2) / ((N : ℝ) + r₂)) * |w i|
              ≤ ((r₂ + 1 / 2) / ((N : ℝ) + r₂)) * ((N : ℝ) + r₂) :=
                mul_le_mul_of_nonneg_left (hw_bound i) (div_nonneg (by linarith) hdenom_pos.le)
          _ = r₂ + 1 / 2 := div_mul_cancel₀ _ hdenom_pos.ne'
      have h3 : |w' i - (v i : ℝ)| ≤ 1 / 2 := abs_sub_round (w' i)
      have hdiff_real : |((u - v) i : ℝ)| ≤ 2 * r₂ + 1 := by
        have hsplit : ((u - v) i : ℝ) =
            ((u i : ℝ) - w i) + ((w i - w' i) + (w' i - (v i : ℝ))) := by
          simp
        rw [hsplit]
        have htri1 := abs_add_le ((u i : ℝ) - w i) ((w i - w' i) + (w' i - (v i : ℝ)))
        have htri2 := abs_add_le (w i - w' i) (w' i - (v i : ℝ))
        linarith
      have hle_M : |((u - v) i : ℝ)| ≤ (M : ℝ) :=
        hdiff_real.trans (by linarith [Nat.le_ceil (2 * r₂ + 2)])
      have hbound := abs_le.mp hle_M
      exact ⟨by exact_mod_cast hbound.1, by exact_mod_cast hbound.2⟩
    refine Set.mem_iUnion₂.mpr ⟨u - v, hm_cube, ?_⟩
    exact ⟨v, ⟨hv_tube, Finset.mem_coe.mpr hv_cube⟩, by simp⟩

/-- Sharpness of the threshold $r > \sqrt{k}/2$ in $\mathbb{R}^2$: the half-integer center
$w = (1/2, 1/2)$ lies at Euclidean distance at least $\sqrt{2}/2$ from every integer lattice
point $u \in \mathbb{Z}^2$, so the strict inequality $r > \sqrt{2}/2$ cannot be weakened to
$r = \sqrt{2}/2$. -/
theorem not_mem_latticeTube_sharp_finTwo (u : Fin 2 → ℤ) :
    Real.sqrt 2 / 2 ≤ dist (intVecToEuclidean u) !₂[(1 / 2 : ℝ), 1 / 2] := by
  have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ dist (intVecToEuclidean u) !₂[(1 / 2 : ℝ), 1 / 2] ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, div_pow, Real.sq_sqrt zero_le_two]
    have hcoord : ∀ n : ℤ, (1 / 4 : ℝ) ≤ dist (n : ℝ) (1 / 2 : ℝ) ^ 2 := by
      intro n
      rw [Real.dist_eq, sq_abs]
      rcases le_or_gt n 0 with hn | hn
      · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
        nlinarith
      · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
    have h0 := hcoord (u 0)
    have h1 := hcoord (u 1)
    simp only [intVecToEuclidean_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hnonneg : 0 ≤ Real.sqrt 2 / 2 := div_nonneg (Real.sqrt_nonneg _) zero_le_two
  nlinarith [hnonneg, dist_nonneg (x := intVecToEuclidean u) (y := !₂[(1 / 2 : ℝ), 1 / 2])]

end LatticeTube

end Dynamics
