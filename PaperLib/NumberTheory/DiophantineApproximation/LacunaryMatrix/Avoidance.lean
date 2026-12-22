module

public import PaperLib.NumberTheory.DiophantineApproximation.LacunaryMatrix.Defs
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Broderick–Fishman–Kleinbock Lacunary Matrix Avoidance Theorem

This module proves the lacunary matrix avoidance theorem of Broderick, Fishman, and Kleinbock
(2011) in the uniformly separated setting (`PaperLib.Real.nonempty_lacunaryAvoidanceSet` and
`PaperLib.Matrix.nonempty_lacunaryAvoidanceSet`), completely under standard Lean axioms, via nested
coordinate subcubes and an orthogonal Fubini slice measure estimate along an operator-norm-
achieving unit vector of each linear map. It also exposes the supporting 1D separation and cube
Fubini measure bounds, together with positive witnesses and sharpness counterexamples showing the
necessity of uniform separation across `k` and of positive initial operator norm.

## Main definitions

- `PaperLib.EuclideanSpace.closedCube`: closed coordinate cubes $c + [-s, s]^n$ in
  `EuclideanSpace ℝ (Fin n)`.

## Main results

- `PaperLib.EuclideanSpace.isCompact_closedCube`, `PaperLib.EuclideanSpace.closedCube_nonempty`:
  compactness and nonemptiness of closed coordinate cubes.
- `PaperLib.Real.oneDim_bad_slice_subinterval_lt`, `PaperLib.Real.volume_oneDim_bad_slice_le`,
  `PaperLib.Real.volume_affine_bad_slice_le`, `PaperLib.Real.volume_bad_closedCube_le`: 1D affine
  separation, 1D slice measure bound, and $n$-dimensional cube Fubini measure bound.
- `PaperLib.Real.nonempty_lacunaryAvoidanceSet`,
  `PaperLib.Real.exists_forall_dist_ge_of_isLacunaryOpSeq`: nonemptiness of $\widetilde{E}(M, Z)$
  and existence of a point $x \in \mathbb{R}^n$ uniformly avoiding all targets $Z_k$ for any
  lacunary operator sequence `M` and uniformly `ρ`-separated sequence `Z`.
- `PaperLib.Matrix.nonempty_lacunaryAvoidanceSet`,
  `PaperLib.Matrix.exists_forall_dist_ge_of_isLacunaryMatrixSeq`: real `m × n` matrix
  specializations on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`.
- `PaperLib.Real.one_third_mem_lacunaryAvoidanceSet_two_pow`,
  `PaperLib.Real.lacunaryAvoidanceSet_inv_nat_eq_empty`,
  `PaperLib.Real.lacunaryAvoidanceSet_zero_eq_empty`: positive witness and sharpness
  counterexamples for uniform separation across `k` and nonzero initial operator norm.

## References

- Ryan Broderick, Lior Fishman, and Dmitry Kleinbock, *Schmidt's game, fractals, and orbits of
  toral endomorphisms*, Ergodic Theory and Dynamical Systems **31** (2011), no. 4, 1095–1107.
  DOI: `10.1017/S0143385710000374`.
- Wolfgang M. Schmidt, *Diophantine Approximations and Diophantine Equations*, Lecture Notes in
  Mathematics **1467**, Springer, 1991. DOI: `10.1007/BFb0098246`.
* Nabh Singh, *Proof of the Finiteness of the Chromatic Number of Two-Dimensional Lacunary
  Distance Graphs*, arXiv:2606.22539 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix.Norms.L2Operator RealInnerProductSpace

namespace PaperLib.EuclideanSpace

/-- The closed coordinate cube $c + [-s, s]^n$ in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def closedCube (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc (c i - s) (c i + s)}

/-- Definitional unfolding of `PaperLib.EuclideanSpace.closedCube`. -/
theorem closedCube_def (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    closedCube n c s = {x | ∀ i, x i ∈ Set.Icc (c i - s) (c i + s)} := rfl

/-- Membership characterization for `PaperLib.EuclideanSpace.closedCube`. -/
@[grind =]
theorem mem_closedCube_iff {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {s : ℝ} :
    x ∈ closedCube n c s ↔ ∀ i, x i ∈ Set.Icc (c i - s) (c i + s) := Iff.rfl

/-- Every closed coordinate cube `PaperLib.EuclideanSpace.closedCube n c s` is compact. -/
theorem isCompact_closedCube {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    IsCompact (closedCube n c s) := by
  have himg : closedCube n c s =
      (WithLp.toLp 2) '' (Set.pi Set.univ fun i : Fin n ↦ Set.Icc (c i - s) (c i + s)) := by
    ext x
    simp only [closedCube, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩
  rw [himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- When `0 ≤ s`, `PaperLib.EuclideanSpace.closedCube n c s` is nonempty (it contains `c`). -/
theorem closedCube_nonempty {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s) :
    (closedCube n c s).Nonempty :=
  ⟨c, fun i ↦ ⟨by linarith, by linarith⟩⟩

end PaperLib.EuclideanSpace

section Helpers

private lemma exists_unit_norm_apply_eq_opNorm {n : ℕ} (hn : 0 < n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : EuclideanSpace ℝ (Fin n) →L[ℝ] F) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ ‖T v‖ = ‖T‖ := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hS_compact : IsCompact S := isCompact_sphere 0 1
  have hv0 : EuclideanSpace.single (𝕜 := ℝ) (⟨0, hn⟩ : Fin n) 1 ∈ S := by
    simp [S, PiLp.norm_single]
  obtain ⟨v, hvS, hvmax⟩ :=
    hS_compact.exists_isMaxOn ⟨_, hv0⟩ T.continuous.norm.continuousOn
  have hv1 : ‖v‖ = 1 := by simpa [S] using hvS
  refine ⟨v, hv1, le_antisymm ?_ ?_⟩
  · simpa [hv1] using T.le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T v)) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : EuclideanSpace ℝ (Fin n) := (‖x‖⁻¹ : ℝ) • x
      have huS : u ∈ S := by
        simp [S, u, norm_smul, hnx.ne']
      have humax : ‖T u‖ ≤ ‖T v‖ := hvmax huS
      have hTu : ‖T u‖ = ‖x‖⁻¹ * ‖T x‖ := by
        simp [u, map_smul, norm_smul]
      rw [hTu, inv_mul_le_iff₀ hnx] at humax
      simpa [mul_comm] using humax

private lemma exists_linearIsometryEquiv_single_zero {n : ℕ} (hn : 0 < n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U (EuclideanSpace.single ⟨0, hn⟩ 1) = v := by
  let s : Set (Fin n) := {⟨0, hn⟩}
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun _ ↦ v
  have hon : Orthonormal ℝ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [f, hv]
    · exfalso
      exact hij (Subtype.ext (i.property.trans j.property.symm))
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    simp
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b.repr.symm, ?_⟩
  rw [b.repr_symm_single ⟨0, hn⟩]
  exact hb ⟨0, hn⟩ rfl

end Helpers

namespace PaperLib.Real

/-- **1D subinterval bad-set separation and diameter bound**: on any interval of length at most
`ρ / (2 * R)`, two points `t₁, t₂` whose images under an `R`-dilating map `p` both lie within
distance `< η ≤ ρ / 4` of a `ρ`-separated set `Z` must approximate the same point `z₁ = z₂ ∈ Z`
and satisfy `|t₁ - t₂| < 2 * η / R`. -/
theorem oneDim_bad_slice_subinterval_lt {F : Type*} [PseudoMetricSpace F]
    {p : ℝ → F} {R ρ η : ℝ} (hR : 0 < R) (hη : η ≤ ρ / 4)
    (hp : ∀ t₁ t₂, dist (p t₁) (p t₂) = R * |t₁ - t₂|)
    {Z : Set F} (hZ : Metric.IsUniformlyDiscreteWith ρ Z)
    {t₁ t₂ : ℝ} (ht : |t₁ - t₂| ≤ ρ / (2 * R)) {z₁ z₂ : F}
    (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (hd₁ : dist (p t₁) z₁ < η) (hd₂ : dist (p t₂) z₂ < η) :
    z₁ = z₂ ∧ |t₁ - t₂| < 2 * η / R := by
  have hz_eq : z₁ = z₂ := by
    by_contra hzne
    have hsep : ρ ≤ dist z₁ z₂ := hZ.le_dist hz₁ hz₂ hzne
    have htri : dist z₁ z₂ ≤ dist z₁ (p t₁) + dist (p t₁) (p t₂) + dist (p t₂) z₂ :=
      dist_triangle4 z₁ (p t₁) (p t₂) z₂
    rw [dist_comm z₁ (p t₁), hp t₁ t₂] at htri
    have hbound : dist (p t₁) z₁ + R * |t₁ - t₂| + dist (p t₂) z₂ <
        η + R * (ρ / (2 * R)) + η := by
      nlinarith [hR]
    have hrho : R * (ρ / (2 * R)) = ρ / 2 := by field_simp [hR.ne']
    linarith
  refine ⟨hz_eq, ?_⟩
  subst hz_eq
  have htri2 : dist (p t₁) (p t₂) ≤ dist (p t₁) z₁ + dist z₁ (p t₂) := dist_triangle _ _ _
  rw [hp t₁ t₂, dist_comm z₁ (p t₂)] at htri2
  have hlt2 : R * |t₁ - t₂| < 2 * η := by linarith
  exact (lt_div_iff₀ hR).mpr (by linarith [hlt2])

/-- **One-dimensional slice measure bound**: for an `R`-dilating map `p : ℝ → F` (`0 < R`), a
`ρ`-separated target set `Z : Set F` (`0 < ρ`), and `0 < η ≤ ρ / 4`, the bad set of parameters
`t ∈ [a, b]` lying within `< η` of `Z` has Lebesgue measure at most
`(2 * R * (b - a) / ρ + 1) * (4 * η / R)`. -/
theorem volume_oneDim_bad_slice_le {F : Type*} [PseudoMetricSpace F]
    {p : ℝ → F} {R ρ η a b : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hη0 : 0 < η) (hη : η ≤ ρ / 4)
    (hab : a ≤ b) (hp : ∀ t₁ t₂, dist (p t₁) (p t₂) = R * |t₁ - t₂|)
    {Z : Set F} (hZ : Metric.IsUniformlyDiscreteWith ρ Z) :
    volume ({t ∈ Set.Icc a b | ∃ z ∈ Z, dist (p t) z < η}) ≤
      ENNReal.ofReal ((2 * R * (b - a) / ρ + 1) * (4 * η / R)) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hsub : {t ∈ Set.Icc a a | ∃ z ∈ Z, dist (p t) z < η} ⊆ {a} := by
      intro t ht
      have ht_eq : t = a := le_antisymm ht.1.2 ht.1.1
      simp [ht_eq]
    exact (measure_mono hsub).trans (by simp)
  · have hstep0 : 0 < ρ / (2 * R) := by positivity
    let P : ℕ := Nat.ceil ((b - a) / (ρ / (2 * R)))
    have hP_pos : 0 < P := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hab_lt) hstep0)
    have hP_real : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
    have hP_le : (b - a) / (ρ / (2 * R)) ≤ (P : ℝ) := Nat.le_ceil _
    have hP_lt : (P : ℝ) < (b - a) / (ρ / (2 * R)) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hab) hstep0.le)
    let h : ℝ := (b - a) / (P : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab_lt) hP_real
    have hh_le : h ≤ ρ / (2 * R) := by
      rw [div_le_iff₀ hP_real]
      linarith [(div_le_iff₀ hstep0).mp hP_le]
    let J : Fin P → Set ℝ := fun i ↦ Set.Icc (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h)
    have hcover : Set.Icc a b ⊆ ⋃ i : Fin P, J i := by
      intro t ht
      let k : ℕ := min (Nat.floor ((t - a) / h)) (P - 1)
      have hk_lt : k < P := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hP_pos zero_lt_one)
      have hk_cast : ((⟨k, hk_lt⟩ : Fin P) : ℝ) = (k : ℝ) := rfl
      refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · rw [hk_cast]
        have hk_le : (k : ℝ) ≤ (t - a) / h := by
          rcases le_total (Nat.floor ((t - a) / h)) (P - 1) with hle | hge
          · dsimp only [k]
            rw [min_eq_left hle]
            exact Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le)
          · dsimp only [k]
            rw [min_eq_right hge]
            exact (Nat.cast_le.mpr hge).trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1)
              hh_pos.le))
        have hmul := (le_div_iff₀ hh_pos).mp hk_le
        linarith
      · rw [hk_cast]
        rcases le_total (Nat.floor ((t - a) / h)) (P - 1) with hle | hge
        · dsimp only [k]
          rw [min_eq_left hle]
          have hlt := Nat.lt_floor_add_one ((t - a) / h)
          have hmul := ((div_lt_iff₀ hh_pos).mp hlt).le
          linarith
        · have hP1 : ((P - 1 : ℕ) : ℝ) + 1 = (P : ℝ) := by
            norm_cast
            exact Nat.sub_add_cancel hP_pos
          dsimp only [k]
          rw [min_eq_right hge, hP1]
          have hPh : (P : ℝ) * h = b - a := by
            simp [h, mul_div_cancel₀ _ hP_real.ne']
          linarith [ht.2]
    let S : Fin P → Set ℝ := fun i ↦ {t ∈ J i | ∃ z ∈ Z, dist (p t) z < η}
    have hS_sub : {t ∈ Set.Icc a b | ∃ z ∈ Z, dist (p t) z < η} ⊆ ⋃ i : Fin P, S i := by
      intro t ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover ht.1)
      exact Set.mem_iUnion.mpr ⟨i, hi, ht.2⟩
    have hS_vol (i : Fin P) : volume (S i) ≤ ENNReal.ofReal (4 * η / R) := by
      by_cases hne : (S i).Nonempty
      · obtain ⟨t0, ht0⟩ := hne
        have hsub : S i ⊆ Set.Icc (t0 - 2 * η / R) (t0 + 2 * η / R) := by
          intro t ht
          obtain ⟨z0, hz0_mem, hz0⟩ := ht0.2
          obtain ⟨z, hz_mem, hz⟩ := ht.2
          have hlen : |t - t0| ≤ ρ / (2 * R) := by
            have h1 := ht.1.1
            have h2 := ht.1.2
            have h3 := ht0.1.1
            have h4 := ht0.1.2
            exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans hh_le
          have habs : |t - t0| ≤ 2 * η / R :=
            (oneDim_bad_slice_subinterval_lt hR hη hp hZ hlen hz_mem hz0_mem hz hz0).2.le
          exact ⟨by linarith [abs_le.mp habs], by linarith [abs_le.mp habs]⟩
        calc volume (S i) ≤ volume (Set.Icc (t0 - 2 * η / R) (t0 + 2 * η / R)) := measure_mono hsub
          _ = ENNReal.ofReal ((t0 + 2 * η / R) - (t0 - 2 * η / R)) := Real.volume_Icc
          _ = ENNReal.ofReal (4 * η / R) := by ring_nf
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        simp
    calc volume ({t ∈ Set.Icc a b | ∃ z ∈ Z, dist (p t) z < η})
        ≤ volume (⋃ i : Fin P, S i) := measure_mono hS_sub
      _ ≤ ∑ i : Fin P, volume (S i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin P, ENNReal.ofReal (4 * η / R) := Finset.sum_le_sum fun i _ ↦ hS_vol i
      _ = (P : ℝ≥0∞) * ENNReal.ofReal (4 * η / R) := by simp [Finset.card_univ]
      _ = ENNReal.ofReal ((P : ℝ) * (4 * η / R)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((2 * R * (b - a) / ρ + 1) * (4 * η / R)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have hrew : (b - a) / (ρ / (2 * R)) = 2 * R * (b - a) / ρ := by
            field_simp [hR.ne', hρ.ne']
          linarith

/-- **One-dimensional affine slice measure bound**: specialization of
`PaperLib.Real.volume_oneDim_bad_slice_le` along the line `t ↦ y + t • T v` for a norm-achieving
vector `v` with `‖T v‖ = ‖T‖ > 0`. -/
theorem volume_affine_bad_slice_le {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (hT : 0 < ‖T‖)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖T v‖ = ‖T‖) (y : F)
    {ρ η a b : ℝ} (hρ : 0 < ρ) (hη0 : 0 < η) (hη : η ≤ ρ / 4) (hab : a ≤ b)
    {Z : Set F} (hZ : Metric.IsUniformlyDiscreteWith ρ Z) :
    volume ({t ∈ Set.Icc a b | ∃ z ∈ Z, dist (y + t • T v) z < η}) ≤
      ENNReal.ofReal ((2 * ‖T‖ * (b - a) / ρ + 1) * (4 * η / ‖T‖)) := by
  refine volume_oneDim_bad_slice_le hT hρ hη0 hη hab (fun t₁ t₂ ↦ ?_) hZ
  calc dist (y + t₁ • T v) (y + t₂ • T v)
      = ‖(y + t₁ • T v) - (y + t₂ • T v)‖ := dist_eq_norm _ _
    _ = ‖(t₁ - t₂) • T v‖ := by rw [add_sub_add_left_eq_sub, sub_smul]
    _ = |t₁ - t₂| * ‖T v‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖T‖ * |t₁ - t₂| := by rw [hv, mul_comm]

end PaperLib.Real

section Helpers

open PaperLib

private def openCube (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Ioo (c i - s) (c i + s)}

private lemma openCube_subset_closedCube {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    openCube n c s ⊆ EuclideanSpace.closedCube n c s :=
  fun _ hx i ↦ Set.Ioo_subset_Icc_self (hx i)

private lemma norm_sub_le_of_mem_closedCube {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hs : 0 ≤ s) (hx : x ∈ EuclideanSpace.closedCube n c s) :
    ‖x - c‖ ≤ Real.sqrt (n : ℝ) * s := by
  rw [EuclideanSpace.norm_eq]
  have hterm : ∑ i : Fin n, ‖(x - c) i‖ ^ 2 ≤ (n : ℝ) * s ^ 2 := by
    calc ∑ i : Fin n, ‖(x - c) i‖ ^ 2
        ≤ ∑ _ : Fin n, s ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hmem := hx i
          have habs : |x i - c i| ≤ s := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          simpa [Real.norm_eq_abs, sq_abs] using
            sq_le_sq' (by linarith [abs_nonneg (x i - c i)]) habs
      _ = (n : ℝ) * s ^ 2 := by simp
  calc √(∑ i : Fin n, ‖(x - c) i‖ ^ 2)
      ≤ √((n : ℝ) * s ^ 2) := Real.sqrt_le_sqrt hterm
    _ = Real.sqrt (n : ℝ) * s := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hs]

private lemma dist_le_of_mem_closedCube {n : ℕ} {c x y : EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hs : 0 ≤ s) (hx : x ∈ EuclideanSpace.closedCube n c s)
    (hy : y ∈ EuclideanSpace.closedCube n c s) :
    dist x y ≤ 2 * Real.sqrt (n : ℝ) * s := by
  calc dist x y = ‖x - y‖ := dist_eq_norm x y
    _ = ‖(x - c) - (y - c)‖ := by abel_nf
    _ ≤ ‖x - c‖ + ‖y - c‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (n : ℝ) * s + Real.sqrt (n : ℝ) * s :=
        add_le_add (norm_sub_le_of_mem_closedCube hs hx) (norm_sub_le_of_mem_closedCube hs hy)
    _ = 2 * Real.sqrt (n : ℝ) * s := by ring

private lemma volume_openCube {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s) :
    volume (openCube n c s) = ENNReal.ofReal ((2 * s) ^ n) := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      volume volume := PiLp.volume_preserving_toLp (Fin n)
  have heq : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' openCube n c s =
      Set.pi Set.univ fun i : Fin n ↦ Set.Ioo (c i - s) (c i + s) := by
    ext y
    simp [openCube]
  have hmeas : MeasurableSet (openCube n c s) := by
    have ho : IsOpen (openCube n c s) := by
      have hset : openCube n c s = ⋂ i : Fin n, {x | x i ∈ Set.Ioo (c i - s) (c i + s)} := by
        ext x; simp [openCube]
      rw [hset]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
    exact ho.measurableSet
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet, heq, Real.volume_pi_Ioo]
  have hdiff (i : Fin n) : (c i + s) - (c i - s) = 2 * s := by ring
  simp_rw [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

private lemma volume_badCube_le {n' : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : EuclideanSpace ℝ (Fin (n' + 1)) →L[ℝ] F) (hT : 0 < ‖T‖)
    (c : EuclideanSpace ℝ (Fin (n' + 1))) {s ρ η : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hη0 : 0 < η) (hη : η ≤ ρ / 4) {Z : Set F} (hZ : Metric.IsUniformlyDiscreteWith ρ Z) :
    volume ({x ∈ EuclideanSpace.closedCube (n' + 1) c s | ∃ z ∈ Z, dist (T x) z < η}) ≤
      ENNReal.ofReal ((Real.sqrt (n' + 1 : ℝ)) ^ n' * (2 * s) ^ (n' + 1) *
        (8 * Real.sqrt (n' + 1 : ℝ) * η / ρ + 2 * η / (‖T‖ * s))) := by
  have hn : 0 < n' + 1 := Nat.succ_pos n'
  obtain ⟨v, hv1, hvT⟩ := exists_unit_norm_apply_eq_opNorm hn T
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero hn hv1
  let L : ℝ := Real.sqrt (n' + 1 : ℝ) * s
  have hL_pos : 0 < L := by positivity
  let e1 : ℝ × (Fin n' → ℝ) ≃ᵐ (Fin (n' + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) 0).symm
  let e2 : (Fin (n' + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n' + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (n' + 1) → ℝ)
  let e3 : EuclideanSpace ℝ (Fin (n' + 1)) ≃ᵐ EuclideanSpace ℝ (Fin (n' + 1)) :=
    U.toHomeomorph.toMeasurableEquiv.trans (Homeomorph.addLeft c).toMeasurableEquiv
  let ψ : ℝ × (Fin n' → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n' + 1)) := e1.trans (e2.trans e3)
  have hψ_apply (t : ℝ) (y' : Fin n' → ℝ) :
      ψ (t, y') = c + U (WithLp.toLp 2 (Fin.cons t y')) := by
    simp [ψ, e1, e2, e3]
  have he1 : MeasurePreserving e1 volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) 0).symm
  have he2 : MeasurePreserving e2 volume volume := PiLp.volume_preserving_toLp (Fin (n' + 1))
  have he3 : MeasurePreserving e3 volume volume := by
    have hadd : MeasurePreserving (fun y ↦ c + y) volume volume :=
      measurePreserving_add_left volume c
    exact hadd.comp U.measurePreserving
  have hψ : MeasurePreserving ψ volume volume := he3.comp (he2.comp he1)
  let B : Set (EuclideanSpace ℝ (Fin (n' + 1))) :=
    {x ∈ EuclideanSpace.closedCube (n' + 1) c s | ∃ z ∈ Z, dist (T x) z < η}
  have hB_meas : MeasurableSet B := by
    have hc : MeasurableSet (EuclideanSpace.closedCube (n' + 1) c s) :=
      (EuclideanSpace.isCompact_closedCube c s).isClosed.measurableSet
    have ho : IsOpen {x : EuclideanSpace ℝ (Fin (n' + 1)) | ∃ z ∈ Z, dist (T x) z < η} := by
      have hset : {x : EuclideanSpace ℝ (Fin (n' + 1)) | ∃ z ∈ Z, dist (T x) z < η} =
          ⋃ z : F, ⋃ (_ : z ∈ Z), T ⁻¹' Metric.ball z η := by
        ext x
        simp [Metric.mem_ball]
      rw [hset]
      exact isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball.preimage T.continuous
    exact hc.inter ho.measurableSet
  have hsub_pre : ψ ⁻¹' B ⊆
      ({p : ℝ × (Fin n' → ℝ) | p.1 ∈ Set.Icc (-L) L ∧
        p.2 ∈ (Set.pi Set.univ fun _ : Fin n' ↦ Set.Icc (-L) L) ∧
        ∃ z ∈ Z, dist (T (ψ p)) z < η}) := by
    rintro ⟨t, y'⟩ hp
    have hx_mem : ψ (t, y') ∈ EuclideanSpace.closedCube (n' + 1) c s := hp.1
    have hnorm : ‖U.symm (ψ (t, y') - c)‖ ≤ L := by
      rw [LinearIsometryEquiv.norm_map]
      simpa [L, Nat.cast_add, Nat.cast_one] using norm_sub_le_of_mem_closedCube hs.le hx_mem
    have hback : U.symm (ψ (t, y') - c) = WithLp.toLp 2 (Fin.cons t y') := by
      rw [hψ_apply, add_sub_cancel_left, U.symm_apply_apply]
    rw [hback] at hnorm
    have hcoord (i : Fin (n' + 1)) : |(Fin.cons t y' : Fin (n' + 1) → ℝ) i| ≤ L := by
      have hi : ‖(WithLp.toLp 2 (Fin.cons t y' : Fin (n' + 1) → ℝ)) i‖ ≤
          ‖WithLp.toLp 2 (Fin.cons t y' : Fin (n' + 1) → ℝ)‖ :=
        PiLp.norm_apply_le _ i
      simpa [Real.norm_eq_abs] using hi.trans hnorm
    refine ⟨abs_le.mp (by simpa using hcoord 0), fun i _ ↦ ?_, hp.2⟩
    exact abs_le.mp (by simpa using hcoord i.succ)
  let boxY : Set (Fin n' → ℝ) := Set.pi Set.univ fun _ : Fin n' ↦ Set.Icc (-L) L
  let S : Set (ℝ × (Fin n' → ℝ)) := ψ ⁻¹' B
  have hS_meas : MeasurableSet S := hB_meas.preimage ψ.measurable
  have hvol_eq : volume B = volume S := (hψ.measure_preimage hB_meas.nullMeasurableSet).symm
  have hslice_bound (y' : Fin n' → ℝ) :
      volume ((fun t ↦ (t, y')) ⁻¹' S) ≤
        ENNReal.ofReal ((4 * ‖T‖ * L / ρ + 1) * (4 * η / ‖T‖)) := by
    let q : ℝ → F := fun t ↦ T (ψ (t, y'))
    have hq_dist (t₁ t₂ : ℝ) : dist (q t₁) (q t₂) = ‖T‖ * |t₁ - t₂| := by
      have hψ_diff : ψ (t₁, y') - ψ (t₂, y') = (t₁ - t₂) • v := by
        rw [hψ_apply, hψ_apply, add_sub_add_left_eq_sub, ← map_sub]
        have hto : WithLp.toLp 2 (Fin.cons t₁ y') - WithLp.toLp 2 (Fin.cons t₂ y') =
            (t₁ - t₂) • (EuclideanSpace.single (𝕜 := ℝ) (⟨0, hn⟩ : Fin (n' + 1)) 1) := by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [EuclideanSpace.single]
        rw [hto, map_smul, hU]
      calc dist (q t₁) (q t₂) = ‖T (ψ (t₁, y')) - T (ψ (t₂, y'))‖ := dist_eq_norm _ _
        _ = ‖T (ψ (t₁, y') - ψ (t₂, y'))‖ := by rw [map_sub]
        _ = ‖T ((t₁ - t₂) • v)‖ := by rw [hψ_diff]
        _ = |t₁ - t₂| * ‖T v‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs]
        _ = ‖T‖ * |t₁ - t₂| := by rw [hvT, mul_comm]
    have hsub_t : (fun t ↦ (t, y')) ⁻¹' S ⊆
        {t ∈ Set.Icc (-L) L | ∃ z ∈ Z, dist (q t) z < η} := fun t ht ↦ by
      have h1 := hsub_pre ht
      exact ⟨h1.1, h1.2.2⟩
    have h1d := Real.volume_oneDim_bad_slice_le hT hρ hη0 hη (by linarith : -L ≤ L) hq_dist hZ
    have hrew : 2 * ‖T‖ * (L - -L) / ρ + 1 = 4 * ‖T‖ * L / ρ + 1 := by ring
    rw [hrew] at h1d
    exact (measure_mono hsub_t).trans h1d
  have hsub_prod : S ⊆ Set.univ ×ˢ boxY := fun p hp ↦ ⟨Set.mem_univ _, (hsub_pre hp).2.1⟩
  have hS_prod : volume S ≤
      (volume : Measure (Fin n' → ℝ)) boxY *
        ENNReal.ofReal ((4 * ‖T‖ * L / ρ + 1) * (4 * η / ‖T‖)) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS_meas]
    have hbox_meas : MeasurableSet boxY :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    calc ∫⁻ y', volume ((fun t ↦ (t, y')) ⁻¹' S)
        ≤ ∫⁻ y', boxY.indicator (fun _ ↦
            ENNReal.ofReal ((4 * ‖T‖ * L / ρ + 1) * (4 * η / ‖T‖))) y' := by
          refine lintegral_mono fun y' ↦ ?_
          by_cases hy : y' ∈ boxY
          · simp [hy, hslice_bound y']
          · have hempty : (fun t ↦ (t, y')) ⁻¹' S = ∅ := by
              ext t
              simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
              intro ht
              exact hy (hsub_prod ht).2
            simp [hempty, hy]
      _ = ENNReal.ofReal ((4 * ‖T‖ * L / ρ + 1) * (4 * η / ‖T‖)) * volume boxY := by
          rw [lintegral_indicator hbox_meas, lintegral_const, Measure.restrict_apply_univ]
      _ = volume boxY * ENNReal.ofReal ((4 * ‖T‖ * L / ρ + 1) * (4 * η / ‖T‖)) := mul_comm _ _
  have hbox_vol : (volume : Measure (Fin n' → ℝ)) boxY = ENNReal.ofReal ((2 * L) ^ n') := by
    have hbox_eq : boxY = Set.Icc (fun _ : Fin n' ↦ -L) (fun _ : Fin n' ↦ L) := by
      ext y; simp [boxY]
    rw [hbox_eq, Real.volume_Icc_pi]
    simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), two_mul]
  rw [hvol_eq]
  refine hS_prod.trans ?_
  rw [hbox_vol, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hsq : Real.sqrt (n' + 1 : ℝ) * (2 * s) = 2 * L := by
    simp only [L]; ring
  have hpow : (2 * L) ^ n' = (Real.sqrt (n' + 1 : ℝ)) ^ n' * (2 * s) ^ n' := by
    rw [← hsq, mul_pow]
  have hs0 : s ≠ 0 := hs.ne'
  have hT0 : ‖T‖ ≠ 0 := hT.ne'
  rw [hpow, pow_succ]
  simp only [L]
  field_simp [hs0, hT0, hρ.ne']
  ring

private lemma window_finite_and_card {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {M : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hM : Real.IsLacunaryOpSeq M) {r : ℝ} (hr1 : 1 < r)
    (hstep : ∀ k : ℕ, r * ‖M k‖ ≤ ‖M (k + 1)‖) {N m0 : ℕ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hm0_pow : (N : ℝ) < r ^ m0) {K sj : ℝ} :
    ∃ S : Finset ℕ,
      (∀ k, k ∈ S ↔ K / sj ≤ ‖M k‖ ∧ ‖M k‖ < K * (N : ℝ) / sj) ∧ S.card ≤ m0 := by
  let W : Set ℕ := {k : ℕ | K / sj ≤ ‖M k‖ ∧ ‖M k‖ < K * (N : ℝ) / sj}
  by_cases hne : W.Nonempty
  · classical
    let k0 : ℕ := Nat.find hne
    have hk0_mem : k0 ∈ W := Nat.find_spec hne
    have hk0_le {k : ℕ} (hk : k ∈ W) : k0 ≤ k := Nat.find_min' hne hk
    have hk_lt_bound {k : ℕ} (hk : k ∈ W) : k < k0 + m0 := by
      by_contra hge
      have hkm : m0 ≤ k - k0 := by omega
      have hpow_le : r ^ m0 ≤ r ^ (k - k0) := pow_le_pow_right₀ hr1.le hkm
      have hstep_pow := Real.IsLacunaryOpSeq.pow_mul_le hr1 hstep k0 (k - k0)
      rw [Nat.add_sub_cancel' (hk0_le hk)] at hstep_pow
      have h1 : (N : ℝ) * ‖M k0‖ < r ^ m0 * ‖M k0‖ :=
        mul_lt_mul_of_pos_right hm0_pow (hM.pos k0)
      have h2 : r ^ m0 * ‖M k0‖ ≤ ‖M k‖ :=
        (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans hstep_pow
      have h3 : K * (N : ℝ) / sj ≤ (N : ℝ) * ‖M k0‖ := by
        have := mul_le_mul_of_nonneg_left hk0_mem.1 hN_pos.le
        linarith [show (N : ℝ) * (K / sj) = K * (N : ℝ) / sj by ring]
      exact absurd (h3.trans_lt (h1.trans_le h2)) (not_lt.mpr hk.2.le)
    let S : Finset ℕ := (Finset.Ico k0 (k0 + m0)).filter (fun k ↦ k ∈ W)
    refine ⟨S, fun k ↦ ?_, (Finset.card_filter_le _ _).trans (by simp)⟩
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hk0_le h, hk_lt_bound h⟩, h⟩⟩
  · refine ⟨∅, fun k ↦ ?_, by simp⟩
    simp only [Finset.notMem_empty, false_iff]
    intro hk
    exact hne ⟨k, hk⟩

private lemma bfk_choose_params (n' : ℕ) {r ρ : ℝ} (hr1 : 1 < r) (hρ : 0 < ρ) :
    ∃ N m0 : ℕ, ∃ K δ : ℝ,
      2 ≤ N ∧ 0 < m0 ∧ 0 < K ∧ 0 < δ ∧
      (N : ℝ) < r ^ m0 ∧
      δ ≤ ρ / 16 ∧
      2 * Real.sqrt (n' + 1 : ℝ) * K ≤ ρ / 64 ∧
      (m0 : ℝ) * ((Real.sqrt (n' + 1 : ℝ)) ^ n') *
        (8 * Real.sqrt (n' + 1 : ℝ) * δ / ρ + 2 * δ / K +
          16 * ((n' + 1 : ℕ) : ℝ) * K / ρ + 4 * Real.sqrt (n' + 1 : ℝ) / (N : ℝ)) < 1 := by
  let Cn : ℝ := (Real.sqrt (n' + 1 : ℝ)) ^ n'
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (n' + 1 : ℝ) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n'])
  have hCn_ge_one : 1 ≤ Cn := one_le_pow₀ hsqrt_ge_one
  have hCn_pos : 0 < Cn := by positivity
  obtain ⟨k_step, hk_step⟩ : ∃ k_step : ℕ, (2 : ℝ) ≤ r ^ k_step := by
    obtain ⟨k_step, hk⟩ := pow_unbounded_of_one_lt (2 : ℝ) hr1
    exact ⟨k_step, hk.le⟩
  let A : ℝ := 16 * ((2 * k_step + 1 : ℕ) : ℝ) * Cn * Real.sqrt (n' + 1 : ℝ)
  have hA_pos : 0 < A := by positivity
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1) hA_pos)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let q' : ℕ := max q 1
  have hq'_pow : (1 / 2 : ℝ) ^ q' < 1 / A :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left q 1)).trans_lt hq
  let N : ℕ := 2 ^ (2 * q')
  let m0 : ℕ := k_step * (2 * q') + 1
  have hN_ge_two : 2 ≤ N := by
    have h2 : 1 ≤ 2 * q' := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * q') := Nat.pow_le_pow_right (by norm_num) h2
  have hm0_pos : 0 < m0 := Nat.succ_pos _
  have hm0_real_pos : (0 : ℝ) < (m0 : ℝ) := by positivity
  have hm0_pow : (N : ℝ) < r ^ m0 := by
    have hp1 : (N : ℝ) ≤ (r ^ k_step) ^ (2 * q') := by
      calc (N : ℝ) = (2 : ℝ) ^ (2 * q') := by simp [N]
        _ ≤ (r ^ k_step) ^ (2 * q') := pow_le_pow_left₀ (by norm_num) hk_step (2 * q')
    have hp2 : (r ^ k_step) ^ (2 * q') < r * (r ^ k_step) ^ (2 * q') :=
      lt_mul_of_one_lt_left (by positivity) hr1
    have hp3 : r * (r ^ k_step) ^ (2 * q') = r ^ m0 := by
      dsimp only [m0]
      rw [← pow_mul, ← pow_succ']
    exact hp1.trans_lt (hp2.trans_eq hp3)
  have hm0_N_bound : (m0 : ℝ) * Cn * (4 * Real.sqrt (n' + 1 : ℝ) / (N : ℝ)) < 1 / 4 := by
    have hnat : 2 * q' ≤ 2 ^ q' + 2 ^ q' := by
      have := Nat.lt_two_pow_self (n := q')
      omega
    have h2q : ((2 * q' : ℕ) : ℝ) ≤ (2 : ℝ) ^ q' + (2 : ℝ) ^ q' := by exact_mod_cast hnat
    have hm0_le : (m0 : ℝ) ≤ ((2 * k_step + 1 : ℕ) : ℝ) * (2 : ℝ) ^ q' := by
      have h1 : (m0 : ℝ) = (k_step : ℝ) * ((2 * q' : ℕ) : ℝ) + 1 := by simp [m0]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ q' := one_le_pow₀ (by norm_num)
      have h3 : (k_step : ℝ) * ((2 * q' : ℕ) : ℝ) + 1 ≤
          (k_step : ℝ) * (2 * (2 : ℝ) ^ q') + (2 : ℝ) ^ q' := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k_step]
      have h4 : (k_step : ℝ) * (2 * (2 : ℝ) ^ q') + (2 : ℝ) ^ q' =
          ((2 * k_step + 1 : ℕ) : ℝ) * (2 : ℝ) ^ q' := by
        push_cast; ring
      linarith
    have hN_sq : (N : ℝ) = ((2 : ℝ) ^ q') ^ 2 := by
      simp [N, ← pow_mul, mul_comm 2 q']
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q' := by positivity
    have hdiv_le : (m0 : ℝ) * Cn * (4 * Real.sqrt (n' + 1 : ℝ) / (N : ℝ)) ≤
        (A / 4) * (1 / 2 : ℝ) ^ q' := by
      calc (m0 : ℝ) * Cn * (4 * Real.sqrt (n' + 1 : ℝ) / (N : ℝ))
          ≤ (((2 * k_step + 1 : ℕ) : ℝ) * (2 : ℝ) ^ q') * Cn *
              (4 * Real.sqrt (n' + 1 : ℝ) / ((2 : ℝ) ^ q') ^ 2) := by
            rw [hN_sq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm0_le hCn_pos.le)
              (by positivity)
        _ = (A / 4) * (1 / 2 : ℝ) ^ q' := by
            simp only [A, one_div, inv_pow]
            field_simp [h2q_pos.ne']
            ring
    have hmul_lt : (A / 4) * (1 / 2 : ℝ) ^ q' < (A / 4) * (1 / A) :=
      mul_lt_mul_of_pos_left hq'_pow (by positivity)
    have heq : (A / 4) * (1 / A) = 1 / 4 := by field_simp [hA_pos.ne']
    linarith
  let K : ℝ := ρ / (128 * Cn * ((n' + 1 : ℕ) : ℝ) * (m0 : ℝ))
  have hK_pos : 0 < K := by positivity
  let δ : ℝ :=
    min (ρ / 16)
      (min (ρ / (128 * (m0 : ℝ) * Cn * Real.sqrt (n' + 1 : ℝ))) (K / (16 * (m0 : ℝ) * Cn)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_first : δ ≤ ρ / (128 * (m0 : ℝ) * Cn * Real.sqrt (n' + 1 : ℝ)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ_second : δ ≤ K / (16 * (m0 : ℝ) * Cn) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt_le_n : Real.sqrt (n' + 1 : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) := by
    have hge1 : (1 : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n'
    have hcast : (n' : ℝ) + 1 = ((n' + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [Real.sqrt_le_iff, hcast]
    exact ⟨by positivity, by nlinarith [hge1]⟩
  have h2K_le : 2 * Real.sqrt (n' + 1 : ℝ) * K ≤ ρ / 64 := by
    have hden_le : (128 : ℝ) * ((n' + 1 : ℕ) : ℝ) ≤ 128 * Cn * ((n' + 1 : ℕ) : ℝ) * (m0 : ℝ) := by
      have hm01 : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm0_pos
      have h1 : (1 : ℝ) ≤ Cn * (m0 : ℝ) := one_le_mul_of_one_le_of_one_le hCn_ge_one hm01
      calc (128 : ℝ) * ((n' + 1 : ℕ) : ℝ)
          ≤ (128 * ((n' + 1 : ℕ) : ℝ)) * (Cn * (m0 : ℝ)) :=
            le_mul_of_one_le_right (by positivity) h1
        _ = 128 * Cn * ((n' + 1 : ℕ) : ℝ) * (m0 : ℝ) := by ring
    have hK_le' : K ≤ ρ / (128 * ((n' + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left hρ.le (by positivity) hden_le
    have hnpos' : ((n' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc 2 * Real.sqrt (n' + 1 : ℝ) * K
        ≤ 2 * ((n' + 1 : ℕ) : ℝ) * (ρ / (128 * ((n' + 1 : ℕ) : ℝ))) :=
          mul_le_mul (by linarith) hK_le' hK_pos.le (by positivity)
      _ = ρ / 64 := by field_simp [hnpos']; ring
  have ht1 : (m0 : ℝ) * Cn * (8 * Real.sqrt (n' + 1 : ℝ) * δ / ρ) ≤ 1 / 16 := by
    have hcoeff : 0 ≤ (m0 : ℝ) * Cn * (8 * Real.sqrt (n' + 1 : ℝ) / ρ) := by positivity
    have hle := mul_le_mul_of_nonneg_left hδ_first hcoeff
    have hrhs : (m0 : ℝ) * Cn * (8 * Real.sqrt (n' + 1 : ℝ) / ρ) *
        (ρ / (128 * (m0 : ℝ) * Cn * Real.sqrt (n' + 1 : ℝ))) = 1 / 16 := by
      field_simp [hρ.ne', hm0_real_pos.ne', hCn_pos.ne']
      ring
    linarith [show (m0 : ℝ) * Cn * (8 * Real.sqrt (n' + 1 : ℝ) * δ / ρ) =
      (m0 : ℝ) * Cn * (8 * Real.sqrt (n' + 1 : ℝ) / ρ) * δ by ring]
  have ht2 : (m0 : ℝ) * Cn * (2 * δ / K) ≤ 1 / 8 := by
    have hle := mul_le_mul_of_nonneg_left hδ_second (by positivity : 0 ≤ (m0 : ℝ) * Cn * (2 / K))
    have hrhs : (m0 : ℝ) * Cn * (2 / K) * (K / (16 * (m0 : ℝ) * Cn)) = 1 / 8 := by
      field_simp [hK_pos.ne', hm0_real_pos.ne', hCn_pos.ne']
      ring
    linarith [show (m0 : ℝ) * Cn * (2 * δ / K) = (m0 : ℝ) * Cn * (2 / K) * δ by ring]
  have ht3 : (m0 : ℝ) * Cn * (16 * ((n' + 1 : ℕ) : ℝ) * K / ρ) = 1 / 8 := by
    have hnpos' : ((n' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [K]
    field_simp [hρ.ne', hm0_real_pos.ne', hCn_pos.ne', hnpos']
    ring
  refine ⟨N, m0, K, δ, hN_ge_two, hm0_pos, hK_pos, hδ_pos, hm0_pow, min_le_left _ _, h2K_le, ?_⟩
  dsimp only [Cn] at ht1 ht2 ht3 hm0_N_bound
  linarith

private lemma bfk_subcube_step {n' : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : ℕ → EuclideanSpace ℝ (Fin (n' + 1)) →L[ℝ] F} (hM : Real.IsLacunaryOpSeq M)
    {r ρ : ℝ} (hr1 : 1 < r) (hstep : ∀ k : ℕ, r * ‖M k‖ ≤ ‖M (k + 1)‖) (hρ : 0 < ρ)
    {Z : ℕ → Set F} (hZ : ∀ k : ℕ, Metric.IsUniformlyDiscreteWith ρ (Z k))
    {N m0 : ℕ} {K δ sj : ℝ} (hN_ge_two : 2 ≤ N) (hK_pos : 0 < K) (hδ_pos : 0 < δ)
    (hsj_pos : 0 < sj) (hm0_pow : (N : ℝ) < r ^ m0) (hδ_rho : δ ≤ ρ / 16)
    (h2K_le : 2 * Real.sqrt (n' + 1 : ℝ) * K ≤ ρ / 64)
    (hm0_frac : (m0 : ℝ) * ((Real.sqrt (n' + 1 : ℝ)) ^ n') *
      (8 * Real.sqrt (n' + 1 : ℝ) * δ / ρ + 2 * δ / K +
        16 * ((n' + 1 : ℕ) : ℝ) * K / ρ + 4 * Real.sqrt (n' + 1 : ℝ) / (N : ℝ)) < 1)
    (c : EuclideanSpace ℝ (Fin (n' + 1))) :
    ∃ c' : EuclideanSpace ℝ (Fin (n' + 1)),
      EuclideanSpace.closedCube (n' + 1) c' (sj / (N : ℝ)) ⊆
        EuclideanSpace.closedCube (n' + 1) c sj ∧
      ∀ k : ℕ, K / sj ≤ ‖M k‖ → ‖M k‖ < K * (N : ℝ) / sj →
        ∀ x ∈ EuclideanSpace.closedCube (n' + 1) c' (sj / (N : ℝ)),
          ∀ z ∈ Z k, δ ≤ dist (M k x) z := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_two
    linarith
  let sj1 : ℝ := sj / (N : ℝ)
  have hsj1_pos : 0 < sj1 := div_pos hsj_pos hN_pos
  let center : Fin N → ℝ := fun a ↦ -sj + (2 * (a : ℝ) + 1) * sj1
  let gridCenter : (Fin (n' + 1) → Fin N) → EuclideanSpace ℝ (Fin (n' + 1)) :=
    fun g ↦ WithLp.toLp 2 (fun i ↦ c i + center (g i))
  have hgrid_sub (g : Fin (n' + 1) → Fin N) :
      EuclideanSpace.closedCube (n' + 1) (gridCenter g) sj1 ⊆
        EuclideanSpace.closedCube (n' + 1) c sj := by
    intro x hx i
    have hi := hx i
    have ha_ge : (0 : ℝ) ≤ (g i : ℝ) := Nat.cast_nonneg _
    have ha_le : (g i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (g i).isLt
    have hN_mul : (N : ℝ) * sj1 = sj := by simp only [sj1]; field_simp [hN_pos.ne']
    have hlow : c i - sj ≤ gridCenter g i - sj1 := by
      simp only [gridCenter, center]; nlinarith [ha_ge]
    have hhigh : gridCenter g i + sj1 ≤ c i + sj := by simp only [gridCenter, center]; nlinarith
    exact ⟨hlow.trans hi.1, hi.2.trans hhigh⟩
  have hgrid_disj : Pairwise fun g₁ g₂ : Fin (n' + 1) → Fin N ↦
      Disjoint (openCube (n' + 1) (gridCenter g₁) sj1)
        (openCube (n' + 1) (gridCenter g₂) sj1) := by
    intro g₁ g₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext i
    have h1 := hx₁ i
    have h2 := hx₂ i
    simp only [gridCenter, center, Set.mem_Ioo] at h1 h2
    by_contra hgi
    rcases lt_or_gt_of_ne hgi with hlt | hgt
    · have hsucc : ((g₁ i : ℕ) : ℝ) + 1 ≤ (g₂ i : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hsucc : ((g₂ i : ℕ) : ℝ) + 1 ≤ (g₁ i : ℝ) := by exact_mod_cast hgt
      nlinarith
  by_contra hbad
  push Not at hbad
  obtain ⟨S, hS_mem, hS_card⟩ :=
    window_finite_and_card hM hr1 hstep hN_pos hm0_pow
  have hcover_bad (g : Fin (n' + 1) → Fin N) :
      openCube (n' + 1) (gridCenter g) sj1 ⊆
        ⋃ k ∈ S, {x ∈ EuclideanSpace.closedCube (n' + 1) c sj |
          ∃ z ∈ Z k, dist (M k x) z < δ + 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1} := by
    intro x hx
    obtain ⟨k, hk1, hk2, x', hx'_mem, z, hz_mem, hz_dist⟩ := hbad (gridCenter g) (hgrid_sub g)
    refine Set.mem_iUnion₂.mpr ⟨k, (hS_mem k).mpr ⟨hk1, hk2⟩,
      hgrid_sub g (openCube_subset_closedCube _ _ hx), z, hz_mem, ?_⟩
    have hxx' : dist x x' ≤ 2 * Real.sqrt (n' + 1 : ℝ) * sj1 := by
      simpa [Nat.cast_add, Nat.cast_one] using
        dist_le_of_mem_closedCube hsj1_pos.le (openCube_subset_closedCube _ _ hx) hx'_mem
    have hMx : dist (M k x) (M k x') ≤ ‖M k‖ * dist x x' := by
      rw [dist_eq_norm, ← map_sub, dist_eq_norm]
      exact (M k).le_opNorm _
    have hMx_bound : dist (M k x) (M k x') ≤ 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1 := by
      calc dist (M k x) (M k x') ≤ ‖M k‖ * dist x x' := hMx
        _ ≤ ‖M k‖ * (2 * Real.sqrt (n' + 1 : ℝ) * sj1) :=
            mul_le_mul_of_nonneg_left hxx' (norm_nonneg _)
        _ = 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1 := by ring
    calc dist (M k x) z ≤ dist (M k x) (M k x') + dist (M k x') z := dist_triangle _ _ _
      _ < 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1 + δ := by linarith
      _ = δ + 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1 := by ring
  have hvol_lhs : ENNReal.ofReal ((2 * sj) ^ (n' + 1)) ≤
      ∑ g : Fin (n' + 1) → Fin N, volume (openCube (n' + 1) (gridCenter g) sj1) := by
    have hsum : ∑ g : Fin (n' + 1) → Fin N, volume (openCube (n' + 1) (gridCenter g) sj1) =
        ((N ^ (n' + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * sj1) ^ (n' + 1)) := by
      simp_rw [volume_openCube _ hsj1_pos.le, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    push_cast
    rw [← mul_pow]
    congr 1
    simp only [sj1]
    field_simp [hN_pos.ne']
  have hvol_union :
      ∑ g : Fin (n' + 1) → Fin N, volume (openCube (n' + 1) (gridCenter g) sj1) ≤
        ∑ k ∈ S, volume {x ∈ EuclideanSpace.closedCube (n' + 1) c sj |
          ∃ z ∈ Z k, dist (M k x) z < δ + 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1} := by
    have hm_open (g : Fin (n' + 1) → Fin N) :
        MeasurableSet (openCube (n' + 1) (gridCenter g) sj1) := by
      have hset : openCube (n' + 1) (gridCenter g) sj1 =
          ⋂ i : Fin (n' + 1), {x | x i ∈ Set.Ioo (gridCenter g i - sj1) (gridCenter g i + sj1)} :=
        by ext x; simp [openCube]
      rw [hset]
      exact MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage
        (PiLp.continuous_apply 2 _ i).measurable
    calc ∑ g : Fin (n' + 1) → Fin N, volume (openCube (n' + 1) (gridCenter g) sj1)
        = ∑' g : Fin (n' + 1) → Fin N, volume (openCube (n' + 1) (gridCenter g) sj1) :=
          (tsum_fintype _).symm
      _ = volume (⋃ g : Fin (n' + 1) → Fin N, openCube (n' + 1) (gridCenter g) sj1) :=
          (measure_iUnion hgrid_disj hm_open).symm
      _ ≤ volume (⋃ k ∈ S, {x ∈ EuclideanSpace.closedCube (n' + 1) c sj |
          ∃ z ∈ Z k, dist (M k x) z < δ + 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1}) :=
          measure_mono (Set.iUnion_subset hcover_bad)
      _ ≤ ∑ k ∈ S, volume {x ∈ EuclideanSpace.closedCube (n' + 1) c sj |
          ∃ z ∈ Z k, dist (M k x) z < δ + 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1} :=
          measure_biUnion_finset_le _ _
  let Cn : ℝ := (Real.sqrt (n' + 1 : ℝ)) ^ n'
  have hCn_pos : 0 < Cn := by positivity
  let frac : ℝ :=
    Cn * (8 * Real.sqrt (n' + 1 : ℝ) * δ / ρ + 2 * δ / K +
      16 * ((n' + 1 : ℕ) : ℝ) * K / ρ + 4 * Real.sqrt (n' + 1 : ℝ) / (N : ℝ))
  have hterm_le (k : ℕ) (hk : k ∈ S) :
      volume {x ∈ EuclideanSpace.closedCube (n' + 1) c sj |
          ∃ z ∈ Z k, dist (M k x) z < δ + 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1} ≤
        ENNReal.ofReal ((2 * sj) ^ (n' + 1) * frac) := by
    obtain ⟨hMk_low, hMk_high⟩ := (hS_mem k).mp hk
    let ηk : ℝ := δ + 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1
    have hηk_pos : 0 < ηk := by positivity
    have hMk_sj1 : ‖M k‖ * sj1 < K := by
      have hmul : ‖M k‖ * sj < K * (N : ℝ) := (lt_div_iff₀ hsj_pos).mp hMk_high
      calc ‖M k‖ * sj1 = (‖M k‖ * sj) / (N : ℝ) := by simp only [sj1]; ring
        _ < (K * (N : ℝ)) / (N : ℝ) := div_lt_div_of_pos_right hmul hN_pos
        _ = K := mul_div_cancel_right₀ K hN_pos.ne'
    have hK_le_Mksj : K ≤ ‖M k‖ * sj := (div_le_iff₀ hsj_pos).mp hMk_low
    have hlt_eta : ηk ≤ δ + 2 * Real.sqrt (n' + 1 : ℝ) * K := by
      calc ηk = δ + (2 * Real.sqrt (n' + 1 : ℝ)) * (‖M k‖ * sj1) := by dsimp only [ηk]; ring
        _ ≤ δ + (2 * Real.sqrt (n' + 1 : ℝ)) * K := by gcongr
        _ = δ + 2 * Real.sqrt (n' + 1 : ℝ) * K := by ring
    have hηk_le : ηk ≤ ρ / 4 := by linarith
    refine (volume_badCube_le (M k) (hM.pos k) c hsj_pos hρ hηk_pos hηk_le (hZ k)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hη_over : ηk / (‖M k‖ * sj) ≤ δ / K + 2 * Real.sqrt (n' + 1 : ℝ) / (N : ℝ) := by
      have hterm1 : δ / (‖M k‖ * sj) ≤ δ / K :=
        div_le_div_of_nonneg_left hδ_pos.le hK_pos hK_le_Mksj
      have hterm2 : 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1 / (‖M k‖ * sj) =
          2 * Real.sqrt (n' + 1 : ℝ) / (N : ℝ) := by
        simp only [sj1]
        field_simp [(hM.pos k).ne', hsj_pos.ne', hN_pos.ne']
      rw [show ηk / (‖M k‖ * sj) =
        δ / (‖M k‖ * sj) + 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1 / (‖M k‖ * sj) by
        simp [ηk, add_div]]
      linarith
    have h1 : 8 * Real.sqrt (n' + 1 : ℝ) * ηk / ρ ≤
        8 * Real.sqrt (n' + 1 : ℝ) * δ / ρ + 16 * ((n' + 1 : ℕ) : ℝ) * K / ρ := by
      have hsqn : Real.sqrt (n' + 1 : ℝ) * Real.sqrt (n' + 1 : ℝ) = ((n' + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          Real.mul_self_sqrt (by positivity : 0 ≤ (n' : ℝ) + 1)
      calc 8 * Real.sqrt (n' + 1 : ℝ) * ηk / ρ
          ≤ 8 * Real.sqrt (n' + 1 : ℝ) * (δ + 2 * Real.sqrt (n' + 1 : ℝ) * K) / ρ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlt_eta (by positivity)) hρ.le
        _ = 8 * Real.sqrt (n' + 1 : ℝ) * δ / ρ +
              16 * (Real.sqrt (n' + 1 : ℝ) * Real.sqrt (n' + 1 : ℝ)) * K / ρ := by ring
        _ = 8 * Real.sqrt (n' + 1 : ℝ) * δ / ρ + 16 * ((n' + 1 : ℕ) : ℝ) * K / ρ := by
            rw [hsqn]
    have h2 : 2 * ηk / (‖M k‖ * sj) ≤ 2 * δ / K + 4 * Real.sqrt (n' + 1 : ℝ) / (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hη_over (by norm_num : (0 : ℝ) ≤ 2)
      linarith [hmul, show 2 * ηk / (‖M k‖ * sj) = 2 * (ηk / (‖M k‖ * sj)) by ring,
        show 2 * (δ / K + 2 * Real.sqrt (n' + 1 : ℝ) / (N : ℝ)) =
          2 * δ / K + 4 * Real.sqrt (n' + 1 : ℝ) / (N : ℝ) by ring]
    have hrew_prod :
        Cn * (2 * sj) ^ (n' + 1) *
            (8 * Real.sqrt (n' + 1 : ℝ) * ηk / ρ + 2 * ηk / (‖M k‖ * sj)) =
          (2 * sj) ^ (n' + 1) *
            (Cn * (8 * Real.sqrt (n' + 1 : ℝ) * ηk / ρ + 2 * ηk / (‖M k‖ * sj))) := by ring
    dsimp only [Cn, frac] at hrew_prod ⊢
    rw [hrew_prod]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hCn_pos.le)
      (by positivity)
  have hsum_strict :
      ∑ k ∈ S, volume {x ∈ EuclideanSpace.closedCube (n' + 1) c sj |
          ∃ z ∈ Z k, dist (M k x) z < δ + 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1} <
        ENNReal.ofReal ((2 * sj) ^ (n' + 1)) := by
    have hsum_le :
        ∑ k ∈ S, volume {x ∈ EuclideanSpace.closedCube (n' + 1) c sj |
            ∃ z ∈ Z k, dist (M k x) z < δ + 2 * Real.sqrt (n' + 1 : ℝ) * ‖M k‖ * sj1} ≤
          ENNReal.ofReal ((S.card : ℝ) * ((2 * sj) ^ (n' + 1) * frac)) := by
      calc ∑ k ∈ S, _ ≤ ∑ _ ∈ S, ENNReal.ofReal ((2 * sj) ^ (n' + 1) * frac) :=
            Finset.sum_le_sum hterm_le
        _ = (S.card : ℝ≥0∞) * ENNReal.ofReal ((2 * sj) ^ (n' + 1) * frac) := by simp
        _ = ENNReal.ofReal (S.card : ℝ) * ENNReal.ofReal ((2 * sj) ^ (n' + 1) * frac) := by
            rw [ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal ((S.card : ℝ) * ((2 * sj) ^ (n' + 1) * frac)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    have hcard_le_real : (S.card : ℝ) ≤ (m0 : ℝ) := Nat.cast_le.mpr hS_card
    have hm0_frac' : (m0 : ℝ) * frac < 1 := by
      simpa only [frac, mul_assoc] using hm0_frac
    have hreal_lt : (S.card : ℝ) * ((2 * sj) ^ (n' + 1) * frac) < (2 * sj) ^ (n' + 1) := by
      calc (S.card : ℝ) * ((2 * sj) ^ (n' + 1) * frac)
          ≤ (m0 : ℝ) * ((2 * sj) ^ (n' + 1) * frac) :=
            mul_le_mul_of_nonneg_right hcard_le_real (by positivity)
        _ = ((m0 : ℝ) * frac) * (2 * sj) ^ (n' + 1) := by ring
        _ < 1 * (2 * sj) ^ (n' + 1) :=
            mul_lt_mul_of_pos_right hm0_frac' (by positivity)
        _ = (2 * sj) ^ (n' + 1) := one_mul _
    exact hsum_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal_lt)
  exact (hvol_lhs.trans hvol_union).not_gt hsum_strict

end Helpers

namespace PaperLib.Real

/-- **Cube Fubini slice measure bound**: on any closed coordinate cube `c + [-s, s]^n` (`n ≥ 1`,
`s > 0`), for any bounded linear operator `T : EuclideanSpace ℝ (Fin n) →L[ℝ] F` with `0 < ‖T‖`,
a `ρ`-separated target set `Z : Set F` (`0 < ρ`), and `0 < η ≤ ρ / 4`, the bad set
`{x ∈ PaperLib.EuclideanSpace.closedCube n c s | ∃ z ∈ Z, dist (T x) z < η}` has Lebesgue measure
at most `(2 * √n * s) ^ (n - 1) * (4 * √n * ‖T‖ * s / ρ + 1) * (4 * η / ‖T‖)`. -/
theorem volume_bad_closedCube_le {n : ℕ} (hn : 0 < n) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (hT : 0 < ‖T‖)
    (c : EuclideanSpace ℝ (Fin n)) {s ρ η : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hη0 : 0 < η) (hη : η ≤ ρ / 4) {Z : Set F} (hZ : Metric.IsUniformlyDiscreteWith ρ Z) :
    volume ({x ∈ EuclideanSpace.closedCube n c s | ∃ z ∈ Z, dist (T x) z < η}) ≤
      ENNReal.ofReal ((2 * Real.sqrt (n : ℝ) * s) ^ (n - 1) *
        (4 * Real.sqrt (n : ℝ) * ‖T‖ * s / ρ + 1) * (4 * η / ‖T‖)) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine (volume_badCube_le T hT c hs hρ hη0 hη hZ).trans ?_
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hs0 : s ≠ 0 := hs.ne'
  have hT0 : ‖T‖ ≠ 0 := hT.ne'
  have hcast : ((n'.succ : ℕ) : ℝ) = (n' : ℝ) + 1 := by push_cast; rfl
  rw [Nat.succ_sub_one, hcast]
  rw [show 2 * Real.sqrt (n' + 1 : ℝ) * s = Real.sqrt (n' + 1 : ℝ) * (2 * s) by ring,
    mul_pow, pow_succ]
  field_simp [hs0, hT0, hρ.ne']
  ring

section AvoidanceTheorem

/-- **Broderick--Fishman--Kleinbock lacunary operator avoidance theorem**: for any lacunary
sequence of bounded linear operators `M : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] F` and any
uniformly `ρ`-separated sequence `Z : ℕ → Set F` (`0 < ρ`), the avoidance set
`PaperLib.Real.lacunaryAvoidanceSet (fun k x ↦ M k x) Z` is nonempty. -/
theorem nonempty_lacunaryAvoidanceSet {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {M : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hM : IsLacunaryOpSeq M) {ρ : ℝ} {Z : ℕ → Set F}
    (hZ : ∀ k : ℕ, Metric.IsUniformlyDiscreteWith ρ (Z k)) :
    (lacunaryAvoidanceSet (fun k x ↦ M k x) Z).Nonempty := by
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    have hM0 : M 0 = 0 := by ext x; simp [Subsingleton.elim x 0]
    have hpos0 := hM.norm_zero_pos
    simp [hM0] at hpos0
  obtain ⟨n', hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  subst hn_eq
  have hρ : 0 < ρ := (hZ 0).pos
  rcases hM.2 with ⟨r, hr1, hstep⟩
  obtain ⟨N, m0, K, δ, hN_ge_two, _, hK_pos, hδ_pos, hm0_pow, hδ_rho, h2K_le, hm0_frac⟩ :=
    bfk_choose_params n' hr1 hρ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_two
    linarith
  let s0 : ℝ := K / ‖M 0‖
  have hs0_pos : 0 < s0 := div_pos hK_pos hM.norm_zero_pos
  let rad : ℕ → ℝ := fun j ↦ s0 / (N : ℝ) ^ j
  have hrad_pos (j : ℕ) : 0 < rad j := div_pos hs0_pos (pow_pos hN_pos j)
  have hrad_succ (j : ℕ) : rad (j + 1) = rad j / (N : ℝ) := by simp only [rad, pow_succ]; ring
  have hsubcube_step (j : ℕ) (c : EuclideanSpace ℝ (Fin (n' + 1))) :
      ∃ c' : EuclideanSpace ℝ (Fin (n' + 1)),
        EuclideanSpace.closedCube (n' + 1) c' (rad (j + 1)) ⊆
          EuclideanSpace.closedCube (n' + 1) c (rad j) ∧
        ∀ k : ℕ, K / rad j ≤ ‖M k‖ → ‖M k‖ < K * (N : ℝ) / rad j →
          ∀ x ∈ EuclideanSpace.closedCube (n' + 1) c' (rad (j + 1)),
            ∀ z ∈ Z k, δ ≤ dist (M k x) z := by
    rw [hrad_succ j]
    exact bfk_subcube_step hM hr1 hstep hρ hZ hN_ge_two hK_pos hδ_pos (hrad_pos j)
      hm0_pow hδ_rho h2K_le hm0_frac c
  let stepCenter : ℕ → EuclideanSpace ℝ (Fin (n' + 1)) :=
    Nat.rec 0 fun j cj ↦ Classical.choose (hsubcube_step j cj)
  have hstep_spec (j : ℕ) :
      EuclideanSpace.closedCube (n' + 1) (stepCenter (j + 1)) (rad (j + 1)) ⊆
          EuclideanSpace.closedCube (n' + 1) (stepCenter j) (rad j) ∧
        ∀ k : ℕ, K / rad j ≤ ‖M k‖ → ‖M k‖ < K * (N : ℝ) / rad j →
          ∀ x ∈ EuclideanSpace.closedCube (n' + 1) (stepCenter (j + 1)) (rad (j + 1)),
            ∀ z ∈ Z k, δ ≤ dist (M k x) z :=
    Classical.choose_spec (hsubcube_step j (stepCenter j))
  let Q : ℕ → Set (EuclideanSpace ℝ (Fin (n' + 1))) :=
    fun j ↦ EuclideanSpace.closedCube (n' + 1) (stepCenter j) (rad j)
  obtain ⟨x, hx_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Q
    (fun j ↦ (hstep_spec j).1) (fun j ↦ EuclideanSpace.closedCube_nonempty _ (hrad_pos j).le)
    (EuclideanSpace.isCompact_closedCube _ _)
    (fun j ↦ (EuclideanSpace.isCompact_closedCube _ _).isClosed)
  refine ⟨x, mem_lacunaryAvoidanceSet_iff_exists_pos.mpr ⟨δ, hδ_pos, fun k z hz ↦ ?_⟩⟩
  have hMk_ge : K / rad 0 ≤ ‖M k‖ := by
    have hr0 : rad 0 = s0 := by simp [rad]
    have hK_eq : K / s0 = ‖M 0‖ := by simp only [s0]; field_simp [hM.norm_zero_pos.ne']
    rw [hr0, hK_eq]
    rcases hM.ratio_pow_le with ⟨r', hr'1, hr'k⟩
    have h1 : ‖M 0‖ ≤ r' ^ k * ‖M 0‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hr'1.le)
    exact h1.trans (hr'k k)
  have htend_j : Tendsto (fun j : ℕ ↦ K * (N : ℝ) ^ (j + 1) / s0) atTop atTop := by
    have hpow : Tendsto (fun j : ℕ ↦ (N : ℝ) ^ (j + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hN_ge_two)).comp
        (tendsto_add_atTop_nat 1)
    exact (hpow.const_mul_atTop hK_pos).atTop_div_const hs0_pos
  have hex_j : ∃ j : ℕ, ‖M k‖ < K * (N : ℝ) / rad j := by
    obtain ⟨j, hj⟩ := (htend_j.eventually_gt_atTop ‖M k‖).exists
    refine ⟨j, ?_⟩
    have hrew : K * (N : ℝ) / rad j = K * (N : ℝ) ^ (j + 1) / s0 := by
      simp only [rad, pow_succ]
      field_simp [hs0_pos.ne']
    rwa [hrew]
  let j : ℕ := Nat.find hex_j
  have hj_lt : ‖M k‖ < K * (N : ℝ) / rad j := Nat.find_spec hex_j
  have hj_ge : K / rad j ≤ ‖M k‖ := by
    rcases eq_or_ne j 0 with hj0 | hjne
    · rw [hj0]; exact hMk_ge
    · obtain ⟨j', hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hjne
      have hnot := Nat.find_min hex_j (hj_eq ▸ Nat.lt_succ_self j')
      push Not at hnot
      have hrew : K / rad (j' + 1) = K * (N : ℝ) / rad j' := by
        rw [hrad_succ]
        field_simp [hN_pos.ne']
      rw [hj_eq, hrew]
      exact hnot
  exact (hstep_spec j).2 k hj_ge hj_lt x ((Set.mem_iInter.mp hx_inter) (j + 1)) z hz

/-- Explicit uniform lower bound form of `PaperLib.Real.nonempty_lacunaryAvoidanceSet`. -/
theorem exists_forall_dist_ge_of_isLacunaryOpSeq {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {M : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hM : IsLacunaryOpSeq M) {ρ : ℝ} {Z : ℕ → Set F}
    (hZ : ∀ k : ℕ, Metric.IsUniformlyDiscreteWith ρ (Z k)) :
    ∃ x : EuclideanSpace ℝ (Fin n), ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, ∀ z ∈ Z k, δ ≤ dist (M k x) z := by
  obtain ⟨x, hx⟩ := nonempty_lacunaryAvoidanceSet hM hZ
  exact ⟨x, mem_lacunaryAvoidanceSet_iff_exists_pos.mp hx⟩

private lemma norm_proj_zero_eq_one :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simpa [Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le x (0 : Fin 1)
  · let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hu : ‖u‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [u, Finset.univ_unique]
    have hle := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).le_opNorm u
    simpa [hu, u] using hle

private lemma isLacunaryOpSeq_two_pow_proj :
    IsLacunaryOpSeq (fun k : ℕ ↦ (2 : ℝ) ^ k • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) := by
  have hnorm (k : ℕ) :
      ‖(2 : ℝ) ^ k • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))‖ = (2 : ℝ) ^ k := by
    rw [norm_smul, Real.norm_eq_abs, norm_proj_zero_eq_one, mul_one,
      abs_of_pos (pow_pos (by norm_num) k)]
  rw [isLacunaryOpSeq_iff]
  refine ⟨by rw [hnorm 0]; norm_num, 2, by norm_num, fun k ↦ ?_⟩
  rw [hnorm k, hnorm (k + 1), pow_succ']

private lemma isUniformlyDiscreteWith_one_int_range :
    Metric.IsUniformlyDiscreteWith 1 (Set.range ((↑) : ℤ → ℝ)) := by
  refine ⟨zero_lt_one, fun _ hx _ hy hxy ↦ ?_⟩
  rcases hx with ⟨m, rfl⟩
  rcases hy with ⟨n, rfl⟩
  have hmn : m ≠ n := fun h ↦ hxy (by subst h; rfl)
  have h1 : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  simpa [Real.dist_eq] using h1

/-- Positive non-vacuity witness for `PaperLib.Real.nonempty_lacunaryAvoidanceSet`: for
$M_k(x) = 2^k x_0$ and $Z_k = \mathbb{Z}$, $M$ is lacunary, $(Z_k)$ is uniformly $1$-separated,
and the point $x_0 = 1/3$ satisfies $\mathrm{infDist}(M_k x_0, Z_k) = 1/3$ for all $k \ge 0$, so
$1/3 \in \widetilde{E}(M, Z)$. -/
theorem one_third_mem_lacunaryAvoidanceSet_two_pow :
    let M : ℕ → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      fun k ↦ (2 : ℝ) ^ k • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    let Z : ℕ → Set ℝ := fun _ ↦ Set.range ((↑) : ℤ → ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 3 : ℝ))
    IsLacunaryOpSeq M ∧
      (∀ k : ℕ, Metric.IsUniformlyDiscreteWith 1 (Z k)) ∧
      (∀ k : ℕ, Metric.infDist (M k x₀) (Z k) = 1 / 3) ∧
      x₀ ∈ lacunaryAvoidanceSet (fun k x ↦ M k x) Z := by
  intro M Z x₀
  have hmod (k : ℕ) : (2 : ℤ) ^ k % 3 = 1 ∨ (2 : ℤ) ^ k % 3 = 2 := by
    induction k with
    | zero => left; decide
    | succ k ih =>
      rcases ih with h | h
      · right; omega
      · left; omega
  have h3 (k : ℕ) (m : ℤ) :
      M k x₀ - (m : ℝ) = (((2 : ℤ) ^ k - 3 * m : ℤ) : ℝ) / (3 : ℝ) := by
    simp [M, x₀, smul_eq_mul]
    ring
  have hdist_ge (k : ℕ) (m : ℤ) : 1 / 3 ≤ dist (M k x₀) (m : ℝ) := by
    have hne : (2 : ℤ) ^ k - 3 * m ≠ 0 := by
      intro heq
      have hdvd : (3 : ℤ) ∣ (2 : ℤ) ^ k := ⟨m, by linarith⟩
      have h0 : (2 : ℤ) ^ k % 3 = 0 := Int.emod_eq_zero_of_dvd hdvd
      rcases hmod k with h | h <;> linarith [h0]
    have habs_int : (1 : ℝ) ≤ |((2 : ℤ) ^ k - 3 * m : ℝ)| := by
      have : (1 : ℤ) ≤ |(2 : ℤ) ^ k - 3 * m| := Int.one_le_abs hne
      exact_mod_cast this
    rw [Real.dist_eq, h3 k m, abs_div, show |(3 : ℝ)| = 3 by norm_num]
    have habs_real : (1 : ℝ) ≤ |(((2 : ℤ) ^ k - 3 * m : ℤ) : ℝ)| := by simpa using habs_int
    linarith
  refine ⟨isLacunaryOpSeq_two_pow_proj, fun _ ↦ isUniformlyDiscreteWith_one_int_range,
    fun k ↦ le_antisymm ?_ ?_, ?_⟩
  · let m : ℤ := if (2 : ℤ) ^ k % 3 = 1 then (2 : ℤ) ^ k / 3 else (2 : ℤ) ^ k / 3 + 1
    have hm_abs : |(2 : ℤ) ^ k - 3 * m| = 1 := by
      by_cases h1 : (2 : ℤ) ^ k % 3 = 1
      · have hm_eq : m = (2 : ℤ) ^ k / 3 := by simp [m, h1]
        have hsub : (2 : ℤ) ^ k - 3 * m = 1 := by omega
        rw [hsub]
        norm_num
      · have h2 : (2 : ℤ) ^ k % 3 = 2 := by
          rcases hmod k with h | h
          · exact absurd h h1
          · exact h
        have hm_eq : m = (2 : ℤ) ^ k / 3 + 1 := by simp [m, h1]
        have hsub : (2 : ℤ) ^ k - 3 * m = -1 := by omega
        rw [hsub]
        norm_num
    have hm_dist : dist (M k x₀) (m : ℝ) = 1 / 3 := by
      have hm_real : |(((2 : ℤ) ^ k - 3 * m : ℤ) : ℝ)| = 1 := by exact_mod_cast hm_abs
      rw [Real.dist_eq, h3 k m, abs_div, show |(3 : ℝ)| = 3 by norm_num, hm_real, one_div]
    exact hm_dist ▸ Metric.infDist_le_dist_of_mem ⟨m, rfl⟩
  · have hZ_ne : (Z k).Nonempty := ⟨0, (0 : ℤ), by simp⟩
    exact (Metric.le_infDist hZ_ne).mpr fun _ ⟨m, hm⟩ ↦ hm ▸ hdist_ge k m
  · exact mem_lacunaryAvoidanceSet_iff_exists_pos.mpr ⟨1 / 3, by norm_num,
      fun k _ ⟨m, hm⟩ ↦ hm ▸ hdist_ge k m⟩

/-- Sharpness counterexample for uniform separation across `k`: for $M_k(x) = 2^k x_0$ and
$Z_k = \{m / (k + 1) : m \in \mathbb{Z}\}$, $M$ is lacunary and each $Z_k$ is
$(k+1)^{-1}$-separated, yet $\mathrm{infDist}(M_k x, Z_k) \le \frac{1}{2(k+1)} \to 0$ for every
$x$, so the avoidance set is empty. -/
theorem lacunaryAvoidanceSet_inv_nat_eq_empty :
    let M : ℕ → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      fun k ↦ (2 : ℝ) ^ k • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    let Z : ℕ → Set ℝ := fun k ↦ Set.range fun m : ℤ ↦ (m : ℝ) / ((k + 1 : ℕ) : ℝ)
    IsLacunaryOpSeq M ∧
      (∀ k : ℕ, Metric.IsUniformlyDiscreteWith (((k + 1 : ℕ) : ℝ)⁻¹) (Z k)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        (∀ k : ℕ, Metric.infDist (M k x) (Z k) ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ))) ∧
        Tendsto (fun k ↦ Metric.infDist (M k x) (Z k)) atTop (nhds 0)) ∧
      lacunaryAvoidanceSet (fun k x ↦ M k x) Z = ∅ := by
  intro M Z
  have hdist_bound (x : EuclideanSpace ℝ (Fin 1)) (k : ℕ) :
      ∃ m : ℤ, dist (M k x) ((m : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
    let m : ℤ := round (((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * x 0))
    refine ⟨m, ?_⟩
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hround : |((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * x 0) - (m : ℝ)| ≤ 1 / 2 :=
      abs_sub_round _
    rw [Real.dist_eq]
    have hMx : M k x = (2 : ℝ) ^ k * x 0 := by
      simp [M, smul_eq_mul]
    have heq : M k x - (m : ℝ) / ((k + 1 : ℕ) : ℝ) =
        (((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * x 0) - (m : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
      rw [hMx]
      field_simp [hk_pos.ne']
    rw [heq, abs_div, abs_of_pos hk_pos,
      show (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) = (1 / 2) / ((k + 1 : ℕ) : ℝ) by ring]
    exact div_le_div_of_nonneg_right hround hk_pos.le
  refine ⟨isLacunaryOpSeq_two_pow_proj,
    fun k ↦ ⟨by positivity, fun _ hx _ hy hxy ↦ ?_⟩,
    fun x ↦ ⟨fun k ↦ ?_, ?_⟩, ?_⟩
  · rcases hx with ⟨m, rfl⟩
    rcases hy with ⟨n, rfl⟩
    have hmn : m ≠ n := fun h ↦ hxy (by subst h; rfl)
    have h1 : (1 : ℝ) ≤ |(m - n : ℤ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hk_pos, inv_eq_one_div]
    have : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by exact_mod_cast h1
    exact div_le_div_of_nonneg_right this hk_pos.le
  · obtain ⟨m, hm⟩ := hdist_bound x k
    have hm_mem : (m : ℝ) / ((k + 1 : ℕ) : ℝ) ∈ Z k := ⟨m, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hm_mem).trans hm
  · have htend : Tendsto (fun k : ℕ ↦ 1 / (2 * ((k + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
      have hmul : Tendsto (fun k : ℕ ↦ 2 * ((k + 1 : ℕ) : ℝ)) atTop atTop := by
        have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [Nat.cast_add, Nat.cast_one] using hadd.const_mul_atTop zero_lt_two
      have heq : (fun k : ℕ ↦ 1 / (2 * ((k + 1 : ℕ) : ℝ))) =
          (fun r : ℝ ↦ r⁻¹) ∘ (fun k : ℕ ↦ 2 * ((k + 1 : ℕ) : ℝ)) := by
        ext k
        simp [one_div]
      rw [heq]
      exact tendsto_inv_atTop_zero.comp hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ Metric.infDist_nonneg) fun k ↦ ?_
    obtain ⟨m, hm⟩ := hdist_bound x k
    have hm_mem : (m : ℝ) / ((k + 1 : ℕ) : ℝ) ∈ Z k := ⟨m, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hm_mem).trans hm
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨δ, hδ, hdist⟩ := mem_lacunaryAvoidanceSet_iff_exists_pos.mp hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : 0 < 2 * δ)
    obtain ⟨m, hdist_le⟩ := hdist_bound x k
    have hle := hdist k ((m : ℝ) / ((k + 1 : ℕ) : ℝ)) ⟨m, rfl⟩
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    have hk' : 1 / ((k + 1 : ℕ) : ℝ) < 2 * δ := by
      rw [hk_cast]
      simpa using hk
    have hhalf_lt : 1 / (2 * ((k + 1 : ℕ) : ℝ)) < δ := by
      rw [show 1 / (2 * ((k + 1 : ℕ) : ℝ)) = (1 / ((k + 1 : ℕ) : ℝ)) / 2 by ring]
      linarith
    linarith

/-- Sharpness counterexample for positive initial operator norm: for $M_k = 0$ and
$Z_k = \mathbb{Z}$, $\|M_{k+1}\|_{\mathrm{op}} \ge 2 \|M_k\|_{\mathrm{op}}$ and uniform
$1$-separation hold, yet the avoidance set is empty. -/
theorem lacunaryAvoidanceSet_zero_eq_empty :
    let M : ℕ → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := fun _ ↦ 0
    let Z : ℕ → Set ℝ := fun _ ↦ Set.range ((↑) : ℤ → ℝ)
    (∀ k : ℕ, (2 : ℝ) * ‖M k‖ ≤ ‖M (k + 1)‖) ∧
      (∀ k : ℕ, Metric.IsUniformlyDiscreteWith 1 (Z k)) ∧
      lacunaryAvoidanceSet (fun k x ↦ M k x) Z = ∅ := by
  intro M Z
  refine ⟨fun _ ↦ by simp [M], fun _ ↦ isUniformlyDiscreteWith_one_int_range, ?_⟩
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨δ, hδ, hdist⟩ := mem_lacunaryAvoidanceSet_iff_exists_pos.mp hx
  have hle := hdist 0 0 ⟨0, by simp⟩
  simp [M] at hle
  linarith

end AvoidanceTheorem

end PaperLib.Real

namespace PaperLib.Matrix

section MatrixAvoidance

/-- **Broderick--Fishman--Kleinbock lacunary matrix avoidance theorem**: for any lacunary
sequence of real `m × n` matrices `M` and any uniformly `ρ`-separated sequence `Z` of subsets of
`EuclideanSpace ℝ (Fin m)`, the avoidance set `PaperLib.Matrix.lacunaryAvoidanceSet M Z` is
nonempty. -/
theorem nonempty_lacunaryAvoidanceSet {m n : ℕ} {M : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hM : IsLacunaryMatrixSeq M) {ρ : ℝ} {Z : ℕ → Set (EuclideanSpace ℝ (Fin m))}
    (hZ : ∀ k : ℕ, Metric.IsUniformlyDiscreteWith ρ (Z k)) :
    (lacunaryAvoidanceSet M Z).Nonempty :=
  PaperLib.Real.nonempty_lacunaryAvoidanceSet hM hZ

/-- Explicit uniform lower bound form of `PaperLib.Matrix.nonempty_lacunaryAvoidanceSet`. -/
theorem exists_forall_dist_ge_of_isLacunaryMatrixSeq {m n : ℕ}
    {M : ℕ → Matrix (Fin m) (Fin n) ℝ} (hM : IsLacunaryMatrixSeq M) {ρ : ℝ}
    {Z : ℕ → Set (EuclideanSpace ℝ (Fin m))}
    (hZ : ∀ k : ℕ, Metric.IsUniformlyDiscreteWith ρ (Z k)) :
    ∃ x : EuclideanSpace ℝ (Fin n), ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, ∀ z ∈ Z k, δ ≤ dist (euclideanCLM (M k) x) z :=
  PaperLib.Real.exists_forall_dist_ge_of_isLacunaryOpSeq hM hZ

end MatrixAvoidance

end PaperLib.Matrix
