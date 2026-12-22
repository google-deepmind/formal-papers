module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Set.Card

import PaperLib.Analysis.Fourier.SpectralMeasure.SpectralPackingDensity
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Directional Tube and Subslab-Phase Pigeonhole Theorems

Pigeonhole existence results for difference vectors $\lambda_1 - \lambda_2 \in \Lambda - \Lambda$
of uniformly separated sets with positive lower polynomial density in $\mathbb{R}^d$, and for
spectra of Lebesgue spectral pairs $(\Omega, \Lambda)$:

1. **Directional tube pigeonhole**
   (`PaperLib.MeasureTheory.exists_sub_mem_tube_of_separated_of_density` and
   `PaperLib.MeasureTheory.exists_sub_mem_tube_of_isSpectralPair`): in dimension $d \ge 2$,
   for every unit vector $u \in \mathbb{R}^d$, $\delta > 0$, and $T \in \mathbb{R}$, there exist
   distinct $\lambda_1, \lambda_2 \in \Lambda$ with
   $\|\pi_{u^\perp}(\lambda_1 - \lambda_2)\| \le \delta$ and
   $|\langle \lambda_1 - \lambda_2, u \rangle| \ge T$.
2. **Subslab-phase pigeonhole**
   (`PaperLib.MeasureTheory.exists_sub_mem_subslab_phase_of_separated_of_density` and
   `PaperLib.MeasureTheory.exists_sub_mem_subslab_phase_of_isSpectralPair`): in dimension
   $d \ge 3$, for every orthonormal pair $u, v \in \mathbb{R}^d$, reals $c, a$, phase modulus
   $K_{\mathrm{phase}} \ge 2$, and parameters $\delta > 0$, $M_0 \ge 0$, $S, T_0 \in \mathbb{R}$,
   there exist distinct $\lambda_1, \lambda_2 \in \Lambda$ lying in a $\delta$-tube around
   $\mathrm{span}\{u, v\}$ with $|\langle \lambda_1 - \lambda_2, v \rangle| \ge S$,
   $|\langle \lambda_1 - \lambda_2, u \rangle| \ge
   \max(T_0, M_0 |\langle \lambda_1 - \lambda_2, v \rangle|)$, and
   $\mathrm{dist}(\langle \lambda_1 - \lambda_2, u \rangle c +
   \langle \lambda_1 - \lambda_2, v \rangle a, \mathbb{Z}) \le K_{\mathrm{phase}}^{-1}$.

All results are proved under standard Lean axioms.

## Main results

* `PaperLib.MeasureTheory.exists_sub_mem_tube_of_separated_of_density`
* `PaperLib.MeasureTheory.exists_sub_mem_tube_of_isSpectralPair`
* `PaperLib.MeasureTheory.exists_sub_mem_subslab_phase_of_separated_of_density`
* `PaperLib.MeasureTheory.exists_sub_mem_subslab_phase_of_isSpectralPair`

## References

* R. Greenfeld and N. Lev, *Fuglede's spectral set conjecture for convex polytopes*,
  Analysis & PDE **10** (2017), no. 6, 1497–1538, DOI: `10.2140/apde.2017.10.1497`.
* M. Kolountzakis, *Illinois J. Math.* **44** (2000), no. 3, 542–550.
* Nir Lev, Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  arXiv:1904.12262 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Interval Bucketing and Subspace Coordinate Boxes -/

section Bucketing

private def bucketIdx (A L : ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ) : Fin n :=
  ⟨min (n - 1) ⌊(n : ℝ) * (t - A) / L⌋₊,
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn zero_lt_one)⟩

private def bucketCenter (A L : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  A + ((j : ℝ) + 1 / 2) * (L / n)

private lemma abs_sub_bucketCenter_le {A L t : ℝ} {n : ℕ} (hn : 0 < n) (hL : 0 < L)
    (hAt : A ≤ t) (htL : t ≤ A + L) :
    |t - bucketCenter A L n (bucketIdx A L hn t)| ≤ L / (2 * (n : ℝ)) := by
  let u : ℝ := (n : ℝ) * (t - A) / L
  have hu_nonneg : 0 ≤ u := by positivity [sub_nonneg.mpr hAt]
  have hu_le : u ≤ (n : ℝ) := by
    dsimp only [u]
    rw [div_le_iff₀ hL]
    have hsub : t - A ≤ L := by linarith
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  let j : ℕ := min (n - 1) ⌊u⌋₊
  have hj_le_u : (j : ℝ) ≤ u := by
    by_cases hle : ⌊u⌋₊ ≤ n - 1
    · rw [show j = ⌊u⌋₊ from min_eq_right hle]
      exact Nat.floor_le hu_nonneg
    · have hgt : n - 1 < ⌊u⌋₊ := lt_of_not_ge hle
      rw [show j = n - 1 from min_eq_left hgt.le]
      exact (Nat.cast_le.mpr hgt.le).trans (Nat.floor_le hu_nonneg)
  have hu_le_j : u ≤ (j : ℝ) + 1 := by
    by_cases hle : ⌊u⌋₊ ≤ n - 1
    · rw [show j = ⌊u⌋₊ from min_eq_right hle]
      exact (Nat.lt_floor_add_one u).le
    · have hgt : n - 1 < ⌊u⌋₊ := lt_of_not_ge hle
      rw [show j = n - 1 from min_eq_left hgt.le]
      have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [Nat.cast_sub hn, Nat.cast_one]; ring
      linarith
  have hj_val : ((bucketIdx A L hn t : Fin n) : ℕ) = j := rfl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff : t - bucketCenter A L n (bucketIdx A L hn t) =
      (u - ((j : ℝ) + 1 / 2)) * (L / n) := by
    dsimp only [bucketCenter]
    rw [hj_val]
    dsimp only [u]
    field_simp [hL.ne', hn_pos.ne']
    ring
  have habs_mid : |u - ((j : ℝ) + 1 / 2)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hdiff, abs_mul, abs_of_pos (div_pos hL hn_pos)]
  calc |u - ((j : ℝ) + 1 / 2)| * (L / n)
      ≤ (1 / 2) * (L / n) := by gcongr
    _ = L / (2 * (n : ℝ)) := by ring

private lemma abs_sub_le_of_bucketIdx_eq {A L t₁ t₂ : ℝ} {n : ℕ} (hn : 0 < n) (hL : 0 < L)
    (h1A : A ≤ t₁) (h1L : t₁ ≤ A + L) (h2A : A ≤ t₂) (h2L : t₂ ≤ A + L)
    (heq : bucketIdx A L hn t₁ = bucketIdx A L hn t₂) :
    |t₁ - t₂| ≤ L / (n : ℝ) := by
  let c : ℝ := bucketCenter A L n (bucketIdx A L hn t₁)
  have h1 : |t₁ - c| ≤ L / (2 * (n : ℝ)) := abs_sub_bucketCenter_le hn hL h1A h1L
  have h2 : |t₂ - c| ≤ L / (2 * (n : ℝ)) := by
    simpa only [c, heq] using abs_sub_bucketCenter_le hn hL h2A h2L
  calc |t₁ - t₂| = |(t₁ - c) - (t₂ - c)| := by ring_nf
    _ ≤ |t₁ - c| + |t₂ - c| := abs_sub _ _
    _ ≤ L / (2 * (n : ℝ)) + L / (2 * (n : ℝ)) := add_le_add h1 h2
    _ = L / (n : ℝ) := by ring

private def subspaceBox {d : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (R₁ : ℝ) {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin d)) :
    Fin (Module.finrank ℝ W) → Fin m :=
  fun i ↦ bucketIdx (-R₁) (2 * R₁) hm
    ⟪(stdOrthonormalBasis ℝ W i : EuclideanSpace ℝ (Fin d)), W.starProjection x⟫_ℝ

private lemma norm_starProjection_sub_le_of_subspaceBox_eq {d : ℕ} (hd : 1 ≤ d)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {R₁ δ : ℝ} (hR₁ : 0 < R₁) (hδ : 0 < δ)
    {m : ℕ} (hm : 0 < m) (hm_ge : 2 * R₁ * Real.sqrt d / δ ≤ (m : ℝ))
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R₁) (hy : ‖y‖ ≤ R₁)
    (heq : subspaceBox W R₁ hm x = subspaceBox W R₁ hm y) :
    ‖W.starProjection (x - y)‖ ≤ δ := by
  let bW := stdOrthonormalBasis ℝ W
  let wx : W := W.orthogonalProjectionOnto x
  let wy : W := W.orthogonalProjectionOnto y
  have h2R : 0 < 2 * R₁ := by positivity
  have hcoord : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ R₁ → ∀ i : Fin (Module.finrank ℝ W),
      ⟪(bW i : EuclideanSpace ℝ (Fin d)), W.starProjection z⟫_ℝ ∈ Set.Icc (-R₁) R₁ := by
    intro z hz i
    have hnorm : ‖W.starProjection z‖ ≤ R₁ := (W.norm_starProjection_apply_le z).trans hz
    have hbi : ‖(bW i : EuclideanSpace ℝ (Fin d))‖ = 1 := bW.norm_eq_one i
    have habs : |⟪(bW i : EuclideanSpace ℝ (Fin d)), W.starProjection z⟫_ℝ| ≤ R₁ := by
      calc |⟪(bW i : EuclideanSpace ℝ (Fin d)), W.starProjection z⟫_ℝ|
          ≤ ‖(bW i : EuclideanSpace ℝ (Fin d))‖ * ‖W.starProjection z‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖W.starProjection z‖ := by rw [hbi, one_mul]
        _ ≤ R₁ := hnorm
    exact abs_le.mp habs
  have hbox_le : ∀ i : Fin (Module.finrank ℝ W),
      |⟪bW i, wx - wy⟫_ℝ| ≤ δ / Real.sqrt d := by
    intro i
    have hx_mem := hcoord x hx i
    have hy_mem := hcoord y hy i
    have htop : (-R₁) + (2 * R₁) = R₁ := by ring
    have hdiff_le := abs_sub_le_of_bucketIdx_eq hm h2R hx_mem.1 (htop.symm ▸ hx_mem.2)
      hy_mem.1 (htop.symm ▸ hy_mem.2) (congrFun heq i)
    have hinner_eq : ⟪bW i, wx - wy⟫_ℝ =
        ⟪(bW i : EuclideanSpace ℝ (Fin d)), W.starProjection x⟫_ℝ -
          ⟪(bW i : EuclideanSpace ℝ (Fin d)), W.starProjection y⟫_ℝ := by
      rw [inner_sub_right, W.coe_inner, W.coe_inner, W.coe_orthogonalProjectionOnto_apply,
        W.coe_orthogonalProjectionOnto_apply]
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hstep : 2 * R₁ / (m : ℝ) ≤ δ / Real.sqrt d := by
      rw [div_le_div_iff₀ hm_pos hsqrt_pos]
      calc 2 * R₁ * Real.sqrt d
          = (2 * R₁ * Real.sqrt d / δ) * δ := by field_simp [hδ.ne']
        _ ≤ (m : ℝ) * δ := by gcongr
        _ = δ * (m : ℝ) := mul_comm _ _
    rw [hinner_eq]
    exact hdiff_le.trans hstep
  have hsum_sq : ‖W.starProjection (x - y)‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ W),
      ⟪bW i, wx - wy⟫_ℝ ^ 2 := by
    have hw_eq : W.starProjection (x - y) = ((wx - wy : W) : EuclideanSpace ℝ (Fin d)) := by
      rw [map_sub, Submodule.coe_sub, W.coe_orthogonalProjectionOnto_apply,
        W.coe_orthogonalProjectionOnto_apply]
    have hnorm_coe : ‖((wx - wy : W) : EuclideanSpace ℝ (Fin d))‖ = ‖wx - wy‖ := rfl
    rw [hw_eq, hnorm_coe, ← bW.sum_sq_inner_right (wx - wy)]
  have hfin_le_d : (Module.finrank ℝ W : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (W.finrank_le.trans_eq finrank_euclideanSpace_fin)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsq_le : ‖W.starProjection (x - y)‖ ^ 2 ≤ δ ^ 2 := by
    calc ‖W.starProjection (x - y)‖ ^ 2
        = ∑ i : Fin (Module.finrank ℝ W), ⟪bW i, wx - wy⟫_ℝ ^ 2 := hsum_sq
      _ ≤ ∑ _ : Fin (Module.finrank ℝ W), (δ / Real.sqrt d) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs (⟪bW i, wx - wy⟫_ℝ)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbox_le i) 2
      _ = (Module.finrank ℝ W : ℝ) * (δ ^ 2 / d) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hd_pos.le]
      _ ≤ (d : ℝ) * (δ ^ 2 / d) := by gcongr
      _ = δ ^ 2 := by field_simp [hd_pos.ne']
  exact (abs_le_of_sq_le_sq' hsq_le hδ.le).2

private lemma box_mesh_bounds {d : ℕ} {R R₁ δ : ℝ} (h1 : 1 ≤ R) (hR₁ : R₁ ≤ 2 * R)
    (hR₁_nonneg : 0 ≤ R₁) (hδ : 0 < δ) :
    let m := Nat.ceil (2 * R₁ * Real.sqrt d / δ) + 1
    0 < m ∧ 2 * R₁ * Real.sqrt d / δ ≤ (m : ℝ) ∧
      (m : ℝ) ≤ (4 * Real.sqrt d / δ + 2) * R := by
  intro m
  refine ⟨Nat.succ_pos _, (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _), ?_⟩
  have hceil_lt : (Nat.ceil (2 * R₁ * Real.sqrt d / δ) : ℝ) <
      2 * R₁ * Real.sqrt d / δ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hm_lt : (m : ℝ) < 2 * R₁ * Real.sqrt d / δ + 2 := by
    dsimp only [m]; push_cast; linarith
  have hsqrt : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have h1' : 2 * R₁ * Real.sqrt d / δ ≤ 4 * Real.sqrt d / δ * R := by
    calc 2 * R₁ * Real.sqrt d / δ
        ≤ 2 * (2 * R) * Real.sqrt d / δ := by gcongr
      _ = 4 * Real.sqrt d / δ * R := by ring
  have h2 : (2 : ℝ) ≤ 2 * R := by linarith
  calc (m : ℝ) ≤ 2 * R₁ * Real.sqrt d / δ + 2 := hm_lt.le
    _ ≤ 4 * Real.sqrt d / δ * R + 2 * R := add_le_add h1' h2
    _ = (4 * Real.sqrt d / δ + 2) * R := by ring

end Bucketing

/-! ### 2. Ball-Cover Counting and Phase Coloring -/

section BallCoverAndPhase

private lemma exists_closedBall_ncard_le_of_separated {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsep : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ₀ ≤ dist l₁ l₂) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ∃ M : ℕ, ∀ y : EuclideanSpace ℝ (Fin d),
      (Λ ∩ closedBall y r₀).Finite ∧ (Λ ∩ closedBall y r₀).ncard ≤ M := by
  obtain ⟨C₀, _, hpack⟩ := finite_inter_closedBall_and_ncard_le_of_separated hδ₀ hsep
  refine ⟨⌊C₀ * (r₀ + δ₀ / 3) ^ d⌋₊, fun y ↦ ⟨(hpack y hr₀).1, ?_⟩⟩
  have hle : ((Λ ∩ closedBall y r₀).ncard : ℝ) ≤ C₀ * (r₀ + δ₀ / 3) ^ d := (hpack y hr₀).2
  have hlt : ((Λ ∩ closedBall y r₀).ncard : ℝ) <
      ((⌊C₀ * (r₀ + δ₀ / 3) ^ d⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact hle.trans_lt (Nat.lt_floor_add_one _)
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)

private lemma card_le_mul_of_closedBall_cover {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {Q : Finset (EuclideanSpace ℝ (Fin d))}
    (hQ : (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ)
    {ι : Type*} [Fintype ι] (y : ι → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ι) {r₀ : ℝ} {M : ℕ}
    (hcov : ∀ l ∈ Q, l ∈ closedBall (y (f l)) r₀)
    (hM : ∀ i : ι, (Λ ∩ closedBall (y i) r₀).Finite ∧ (Λ ∩ closedBall (y i) r₀).ncard ≤ M) :
    Q.card ≤ Fintype.card ι * M := by
  classical
  by_contra hnot
  have hlt : (Finset.univ : Finset ι).card * M < Q.card := by
    simpa only [Finset.card_univ] using lt_of_not_ge hnot
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun _ _ ↦ Finset.mem_univ _) hlt
  let G := Q.filter (fun l ↦ f l = i)
  have hG_sub : (G : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ ∩ closedBall (y i) r₀ := by
    intro l hl
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hl) with ⟨hlQ, hfi⟩
    refine ⟨hQ hlQ, ?_⟩
    simpa only [hfi] using hcov l hlQ
  have hG_le : G.card ≤ (Λ ∩ closedBall (y i) r₀).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hG_sub (hM i).1
  have hG_le_M : G.card ≤ M := hG_le.trans (hM i).2
  change M < G.card at hi
  omega

private def phaseVal {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (c a : ℝ)
    (l : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪l, u⟫_ℝ * c + ⟪l, v⟫_ℝ * a

private def phaseColor {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (c a : ℝ)
    {K : ℕ} (hK : 0 < K) (l : EuclideanSpace ℝ (Fin d)) : Fin K :=
  ⟨⌊(K : ℝ) * Int.fract (phaseVal u v c a l)⌋₊, by
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hnonneg : 0 ≤ (K : ℝ) * Int.fract (phaseVal u v c a l) :=
      mul_nonneg hK_pos.le (Int.fract_nonneg _)
    refine (Nat.floor_lt hnonneg).mpr ?_
    calc (K : ℝ) * Int.fract (phaseVal u v c a l)
        < (K : ℝ) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _) hK_pos
      _ = (K : ℝ) := mul_one _⟩

private lemma exists_int_abs_sub_le_of_phaseColor_eq {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} {c a : ℝ} {K : ℕ} (hK : 0 < K)
    {l₁ l₀ : EuclideanSpace ℝ (Fin d)}
    (heq : phaseColor u v c a hK l₁ = phaseColor u v c a hK l₀) :
    ∃ n : ℤ, |⟪l₁ - l₀, u⟫_ℝ * c + ⟪l₁ - l₀, v⟫_ℝ * a - (n : ℝ)| ≤ (K : ℝ)⁻¹ := by
  let x₁ : ℝ := phaseVal u v c a l₁
  let x₀ : ℝ := phaseVal u v c a l₀
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hfl : ⌊(K : ℝ) * Int.fract x₁⌋₊ = ⌊(K : ℝ) * Int.fract x₀⌋₊ := congrArg Fin.val heq
  have h1_nonneg : 0 ≤ (K : ℝ) * Int.fract x₁ := mul_nonneg hK_pos.le (Int.fract_nonneg _)
  have h0_nonneg : 0 ≤ (K : ℝ) * Int.fract x₀ := mul_nonneg hK_pos.le (Int.fract_nonneg _)
  have hk_le1 : (⌊(K : ℝ) * Int.fract x₁⌋₊ : ℝ) ≤ (K : ℝ) * Int.fract x₁ := Nat.floor_le h1_nonneg
  have h1_lt : (K : ℝ) * Int.fract x₁ < (⌊(K : ℝ) * Int.fract x₁⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hk_le0 : (⌊(K : ℝ) * Int.fract x₁⌋₊ : ℝ) ≤ (K : ℝ) * Int.fract x₀ := by
    rw [hfl]; exact Nat.floor_le h0_nonneg
  have h0_lt : (K : ℝ) * Int.fract x₀ < (⌊(K : ℝ) * Int.fract x₁⌋₊ : ℝ) + 1 := by
    rw [hfl]; exact Nat.lt_floor_add_one _
  have habs_mul : |(K : ℝ) * (Int.fract x₁ - Int.fract x₀)| ≤ 1 := by
    rw [mul_sub]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hK_pos] at habs_mul
  have habs_fract : |Int.fract x₁ - Int.fract x₀| ≤ (K : ℝ)⁻¹ := by
    calc |Int.fract x₁ - Int.fract x₀|
        = (K : ℝ)⁻¹ * ((K : ℝ) * |Int.fract x₁ - Int.fract x₀|) := by field_simp [hK_pos.ne']
      _ ≤ (K : ℝ)⁻¹ * 1 := by gcongr
      _ = (K : ℝ)⁻¹ := mul_one _
  refine ⟨⌊x₁⌋ - ⌊x₀⌋, ?_⟩
  have hid : ⟪l₁ - l₀, u⟫_ℝ * c + ⟪l₁ - l₀, v⟫_ℝ * a - ((⌊x₁⌋ - ⌊x₀⌋ : ℤ) : ℝ) =
      Int.fract x₁ - Int.fract x₀ := by
    rw [inner_sub_left, inner_sub_left, Int.cast_sub, Int.fract, Int.fract]
    dsimp only [x₁, x₀, phaseVal]; ring
  rw [hid]
  exact habs_fract

end BallCoverAndPhase

/-! ### 3. Two-Vector Span Orthogonal Decomposition -/

section SubslabProjection

private lemma starProjection_span_pair {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin d)))).starProjection x =
      ⟪x, u⟫_ℝ • u + ⟪x, v⟫_ℝ • v := by
  let U₂ := Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin d)))
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  have hmem : ⟪x, u⟫_ℝ • u + ⟪x, v⟫_ℝ • v ∈ U₂ :=
    U₂.add_mem (U₂.smul_mem _ (Submodule.subset_span (by simp)))
      (U₂.smul_mem _ (Submodule.subset_span (by simp)))
  have horth : x - (⟪x, u⟫_ℝ • u + ⟪x, v⟫_ℝ • v) ∈ U₂ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with rfl | rfl
      · rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
          huu, huv, mul_one, mul_zero, add_zero, real_inner_comm, sub_self]
      · rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
          hvu, hvv, mul_zero, mul_one, zero_add, real_inner_comm, sub_self]
    | zero => rw [inner_zero_left]
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [inner_add_left, hx₁, hx₂, add_zero]
    | smul a x₁ _ hx₁ => rw [inner_smul_left, hx₁, mul_zero]
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth

private lemma starProjection_orthogonal_span_pair {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin d))))ᗮ.starProjection x =
      x - (⟪x, u⟫_ℝ • u + ⟪x, v⟫_ℝ • v) := by
  rw [Submodule.starProjection_orthogonal_val, starProjection_span_pair hu hv huv]

private lemma finrank_orthogonal_span_pair {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin d))))ᗮ = d - 2 := by
  let b₂ : Fin 2 → EuclideanSpace ℝ (Fin d) := ![u, v]
  have hb₂ : Orthonormal ℝ b₂ := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [b₂, hu, hv, huv, real_inner_comm]
  have hrange : Set.range b₂ = ({u, v} : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      b₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    tauto
  have hfin_span :
      Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin d)))) = 2 := by
    rw [← hrange, finrank_span_eq_card hb₂.linearIndependent, Fintype.card_fin]
  have hsum := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin d))))
  rw [hfin_span, finrank_euclideanSpace_fin] at hsum
  omega

end SubslabProjection

/-! ### 4. Directional Tube Pigeonhole Theorems -/

section TubePigeonhole

/-- **Directional tube pigeonhole theorem**: if $\Lambda \subseteq \mathbb{R}^d$ ($d \ge 2$) is
uniformly separated and satisfies a lower polynomial density bound of order $R^d$, then for every
unit direction $u$, every tube radius $\delta > 0$, and every threshold $T \in \mathbb{R}$, there
exist distinct $\lambda_1, \lambda_2 \in \Lambda$ with $\|\pi_{u^\perp}(\lambda_1 - \lambda_2)\|
\le \delta$ and $|\langle \lambda_1 - \lambda_2, u \rangle| \ge T$. -/
theorem exists_sub_mem_tube_of_separated_of_density {d : ℕ} (hd : 2 ≤ d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hsep : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ₀ ≤ dist l₁ l₂)
    {c₀ K₀ : ℝ} (hc₀ : 0 < c₀) (hK₀ : 0 ≤ K₀)
    (hdens : ∀ R : ℝ, 0 ≤ R →
      c₀ * R ^ d ≤ ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₀)).ncard : ℝ))
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) {δ T : ℝ} (hδ : 0 < δ) :
    ∃ l₁ ∈ Λ, ∃ l₂ ∈ Λ, l₁ ≠ l₂ ∧
      ‖(ℝ ∙ u)ᗮ.starProjection (l₁ - l₂)‖ ≤ δ ∧ T ≤ |⟪l₁ - l₂, u⟫_ℝ| := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ u)ᗮ
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  have hdim_u : Module.finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hu_ne
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
  rw [hdim_u, finrank_euclideanSpace_fin] at hdim_sum
  have hdim_W : Module.finrank ℝ W = d - 1 := by
    change 1 + Module.finrank ℝ W = d at hdim_sum; omega
  obtain ⟨M_cell, hM_cell⟩ := exists_closedBall_ncard_le_of_separated hδ₀ hsep (r₀ := δ + 1)
    (by positivity)
  let T₁ : ℝ := max T 1
  have hT₁_ge_one : 1 ≤ T₁ := le_max_right _ _
  let n_u : ℕ := Nat.ceil (2 * T₁) + 1
  have hn_u_pos : 0 < n_u := Nat.succ_pos _
  let A : ℝ := 4 * Real.sqrt d / δ + 2
  have hA_pos : 0 < A := by positivity
  let R : ℝ := max (max K₀ 1) ((A ^ (d - 1) * (n_u : ℝ) * (M_cell : ℝ) + 1) / c₀)
  have hK₀_le_R : K₀ ≤ R := (le_max_left K₀ 1).trans (le_max_left _ _)
  have h1_le_R : 1 ≤ R := (le_max_right K₀ 1).trans (le_max_left _ _)
  have hc₀R_ge : A ^ (d - 1) * (n_u : ℝ) * (M_cell : ℝ) + 1 ≤ c₀ * R :=
    (div_le_iff₀' hc₀).mp (le_max_right _ _)
  let R₁ : ℝ := R + K₀
  have hR₁_pos : 0 < R₁ := by positivity
  have hR₁_le : R₁ ≤ 2 * R := by dsimp only [R₁]; linarith
  let m : ℕ := Nat.ceil (2 * R₁ * Real.sqrt d / δ) + 1
  obtain ⟨hm_pos, hm_ge, hm_le⟩ := box_mesh_bounds (d := d) h1_le_R hR₁_le hR₁_pos.le hδ
  obtain ⟨_, _, hpack_R₁⟩ := finite_inter_closedBall_and_ncard_le_of_separated hδ₀ hsep
  have hS₀_fin : (Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁).Finite :=
    (hpack_R₁ 0 (by positivity)).1
  let S₀ : Finset (EuclideanSpace ℝ (Fin d)) := hS₀_fin.toFinset
  have hS₀_card_real : c₀ * R ^ d ≤ (S₀.card : ℝ) := by
    rw [← Set.ncard_coe_finset]
    simpa only [S₀, Set.Finite.coe_toFinset] using hdens R (by positivity)
  have hS₀_sub : (S₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ := fun l hl ↦
    ((hS₀_fin.mem_toFinset).mp (Finset.mem_coe.mp hl)).1
  have hS₀_norm : ∀ l ∈ S₀, ‖l‖ ≤ R₁ := fun l hl ↦ by
    simpa only [mem_closedBall, dist_zero_right] using ((hS₀_fin.mem_toFinset).mp hl).2
  let boxFn := subspaceBox W R₁ hm_pos
  have hbox_card : Fintype.card (Fin (Module.finrank ℝ W) → Fin m) = m ^ (d - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hdim_W]
  have hpig_lt :
      (Finset.univ : Finset (Fin (Module.finrank ℝ W) → Fin m)).card * (n_u * M_cell) <
        S₀.card := by
    rw [Finset.card_univ, hbox_card, ← Nat.cast_lt (α := ℝ)]
    push_cast
    have hpow_le : (m : ℝ) ^ (d - 1) ≤ A ^ (d - 1) * R ^ (d - 1) := by
      calc (m : ℝ) ^ (d - 1) ≤ (A * R) ^ (d - 1) := pow_le_pow_left₀ (by positivity) hm_le _
        _ = A ^ (d - 1) * R ^ (d - 1) := mul_pow A R (d - 1)
    have hRd : R ^ d = R ^ (d - 1) * R := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    have hRpow_pos : 0 < R ^ (d - 1) := pow_pos (by linarith) _
    have hlt_c₀R : A ^ (d - 1) * (n_u : ℝ) * (M_cell : ℝ) < c₀ * R := by linarith
    calc (m : ℝ) ^ (d - 1) * ((n_u : ℝ) * (M_cell : ℝ))
        ≤ (A ^ (d - 1) * R ^ (d - 1)) * ((n_u : ℝ) * (M_cell : ℝ)) := by gcongr
      _ = (A ^ (d - 1) * (n_u : ℝ) * (M_cell : ℝ)) * R ^ (d - 1) := by ring
      _ < (c₀ * R) * R ^ (d - 1) := mul_lt_mul_of_pos_right hlt_c₀R hRpow_pos
      _ = c₀ * R ^ d := by rw [hRd]; ring
      _ ≤ (S₀.card : ℝ) := hS₀_card_real
  obtain ⟨b_box, _, hb_card⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun _ _ ↦ Finset.mem_univ _) hpig_lt
  let F_box := S₀.filter (fun l ↦ boxFn l = b_box)
  change n_u * M_cell < F_box.card at hb_card
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hb_card)
  have hl₀_S₀ : l₀ ∈ S₀ := (Finset.mem_filter.mp hl₀).1
  have hl₀_box : boxFn l₀ = b_box := (Finset.mem_filter.mp hl₀).2
  have hexists_out : ∃ l₁ ∈ F_box, T₁ ≤ |⟪l₁ - l₀, u⟫_ℝ| := by
    by_contra hno
    push Not at hno
    let A_u : ℝ := ⟪l₀, u⟫_ℝ - T₁
    let L_u : ℝ := 2 * T₁
    have hL_u_pos : 0 < L_u := by positivity
    let f_u : EuclideanSpace ℝ (Fin d) → Fin n_u :=
      fun l ↦ bucketIdx A_u L_u hn_u_pos ⟪l, u⟫_ℝ
    let y_u : Fin n_u → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ W.starProjection l₀ + bucketCenter A_u L_u n_u j • u
    have hcov_u : ∀ l ∈ F_box, l ∈ closedBall (y_u (f_u l)) (δ + 1) := by
      intro l hl
      have hl_S₀ : l ∈ S₀ := (Finset.mem_filter.mp hl).1
      have hl_box : boxFn l = b_box := (Finset.mem_filter.mp hl).2
      have hproj_le : ‖W.starProjection (l - l₀)‖ ≤ δ :=
        norm_starProjection_sub_le_of_subspaceBox_eq (by omega) W hR₁_pos hδ hm_pos hm_ge
          (hS₀_norm l hl_S₀) (hS₀_norm l₀ hl₀_S₀) (hl_box.trans hl₀_box.symm)
      have hmem_Icc : A_u ≤ ⟪l, u⟫_ℝ ∧ ⟪l, u⟫_ℝ ≤ A_u + L_u := by
        have habs : |⟪l, u⟫_ℝ - ⟪l₀, u⟫_ℝ| ≤ T₁ := by
          rw [← inner_sub_left]; exact (hno l hl).le
        have hp := abs_le.mp habs
        dsimp only [A_u, L_u]; exact ⟨by linarith, by linarith⟩
      have hcenter_le : |⟪l, u⟫_ℝ - bucketCenter A_u L_u n_u (f_u l)| ≤ 1 := by
        have h1 := abs_sub_bucketCenter_le hn_u_pos hL_u_pos hmem_Icc.1 hmem_Icc.2
        have hLu_le_nu : L_u ≤ (n_u : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have hnu_pos : (0 : ℝ) < n_u := Nat.cast_pos.mpr hn_u_pos
        exact h1.trans (by rw [div_le_one (by positivity)]; linarith)
      have hdecomp : l - y_u (f_u l) =
          W.starProjection (l - l₀) + (⟪l, u⟫_ℝ - bucketCenter A_u L_u n_u (f_u l)) • u := by
        have hsplit : l = (ℝ ∙ u).starProjection l + W.starProjection l :=
          ((ℝ ∙ u).starProjection_add_starProjection_orthogonal l).symm
        rw [Submodule.starProjection_unit_singleton ℝ hu l] at hsplit
        have hcomm : ⟪u, l⟫_ℝ = ⟪l, u⟫_ℝ := real_inner_comm l u
        rw [hcomm] at hsplit
        dsimp only [y_u]
        rw [map_sub]
        nth_rw 1 [hsplit]
        rw [sub_smul]; abel
      rw [mem_closedBall, dist_eq_norm, hdecomp]
      calc ‖W.starProjection (l - l₀) +
              (⟪l, u⟫_ℝ - bucketCenter A_u L_u n_u (f_u l)) • u‖
          ≤ ‖W.starProjection (l - l₀)‖ +
              ‖(⟪l, u⟫_ℝ - bucketCenter A_u L_u n_u (f_u l)) • u‖ := norm_add_le _ _
        _ = ‖W.starProjection (l - l₀)‖ +
              |⟪l, u⟫_ℝ - bucketCenter A_u L_u n_u (f_u l)| * ‖u‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ δ + 1 * 1 := by rw [hu]; gcongr
        _ = δ + 1 := by ring
    have hF_sub_Λ : (F_box : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ := fun l hl ↦
      hS₀_sub ((Finset.mem_filter.mp (Finset.mem_coe.mp hl)).1)
    have hcard_le := card_le_mul_of_closedBall_cover hF_sub_Λ y_u f_u hcov_u
      (fun j ↦ hM_cell (y_u j))
    rw [Fintype.card_fin] at hcard_le
    omega
  obtain ⟨l₁, hl₁, hT₁_le⟩ := hexists_out
  have hl₁_S₀ : l₁ ∈ S₀ := (Finset.mem_filter.mp hl₁).1
  have hl₁_box : boxFn l₁ = b_box := (Finset.mem_filter.mp hl₁).2
  have hne : l₁ ≠ l₀ := by
    intro heq
    rw [heq, sub_self, inner_zero_left, abs_zero] at hT₁_le
    linarith
  have hproj : ‖W.starProjection (l₁ - l₀)‖ ≤ δ :=
    norm_starProjection_sub_le_of_subspaceBox_eq (by omega) W hR₁_pos hδ hm_pos hm_ge
      (hS₀_norm l₁ hl₁_S₀) (hS₀_norm l₀ hl₀_S₀) (hl₁_box.trans hl₀_box.symm)
  exact ⟨l₁, hS₀_sub hl₁_S₀, l₀, hS₀_sub hl₀_S₀, hne, hproj, (le_max_left T 1).trans hT₁_le⟩

private lemma spectralPair_separated_and_density {d : ℕ}
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hpair : _root_.MeasureTheory.IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ) :
    ∃ δ₀ > 0, ∃ c₀ > 0, ∃ K₀ ≥ 0,
      (∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ₀ ≤ dist l₁ l₂) ∧
      (∀ R : ℝ, 0 ≤ R →
        c₀ * R ^ d ≤ ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₀)).ncard : ℝ)) := by
  have hprob : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
    isProbabilityMeasure_normalized_restrict hpos hfin
  obtain ⟨δ₀, hδ₀, _, _, hsep, _⟩ := exists_ball_packing_of_isSpectralPair hpair
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  let ε : ℝ := volume.real Ω / 2
  have hε : 0 < ε := by positivity
  obtain ⟨K₀, hK₀, hlandau⟩ := spectral_ncard_closedBall_ge hmeas hpos hfin hpair hε
  have hball_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
  have hclosed_pos : 0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    hball_pos.trans_le (measure_mono ball_subset_closedBall)
  have hv₁ : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos hclosed_pos.ne' (isCompact_closedBall _ _).measure_lt_top.ne
  let c₀ : ℝ := (volume.real Ω / 2) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hc₀ : 0 < c₀ := mul_pos (by positivity) hv₁
  refine ⟨δ₀, hδ₀, c₀, hc₀, K₀, hK₀, hsep, fun R hR ↦ ?_⟩
  have hvol_eq : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) =
      R ^ d * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.addHaar_real_closedBall' volume 0 hR, finrank_euclideanSpace_fin]
  calc c₀ * R ^ d
      = (volume.real Ω - ε) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
          dsimp only [c₀, ε]; rw [hvol_eq]; ring
    _ ≤ ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₀)).ncard : ℝ) := hlandau R hR

/-- **Directional tube pigeonhole theorem for spectral pairs**: if $(\Omega, \Lambda)$ is a
Lebesgue spectral pair in $\mathbb{R}^d$ ($d \ge 2$) with $0 < \mathrm{vol}(\Omega) < \infty$,
then for every unit vector $u$, $\delta > 0$, and $T \in \mathbb{R}$, there exist distinct
$\lambda_1, \lambda_2 \in \Lambda$ with $\|\pi_{u^\perp}(\lambda_1 - \lambda_2)\| \le \delta$
and $|\langle \lambda_1 - \lambda_2, u \rangle| \ge T$. -/
theorem exists_sub_mem_tube_of_isSpectralPair {d : ℕ} (hd : 2 ≤ d)
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hpair : _root_.MeasureTheory.IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) {δ T : ℝ} (hδ : 0 < δ) :
    ∃ l₁ ∈ Λ, ∃ l₂ ∈ Λ, l₁ ≠ l₂ ∧
      ‖(ℝ ∙ u)ᗮ.starProjection (l₁ - l₂)‖ ≤ δ ∧ T ≤ |⟪l₁ - l₂, u⟫_ℝ| := by
  obtain ⟨δ₀, hδ₀, c₀, hc₀, K₀, hK₀, hsep, hdens⟩ :=
    spectralPair_separated_and_density hmeas hpos hfin hpair
  exact exists_sub_mem_tube_of_separated_of_density hd hδ₀ hsep hc₀ hK₀ hdens u hu hδ

end TubePigeonhole

/-! ### 5. Subslab-Phase Pigeonhole Theorems -/

section SubslabPhase

/-- **Subslab-phase pigeonhole theorem**: if $\Lambda \subseteq \mathbb{R}^d$ ($d \ge 3$) is
uniformly separated and satisfies a lower polynomial density bound of order $R^d$, then for any
orthonormal pair $u, v \in \mathbb{R}^d$, $c, a \in \mathbb{R}$, $K_{\mathrm{phase}} \ge 2$,
$\delta > 0$, $M_0 \ge 0$, and $S, T_0 \in \mathbb{R}$, there exist distinct $\lambda_1, \lambda_2
\in \Lambda$ in a $\delta$-tube around $\mathrm{span}\{u, v\}$ with
$|\langle \lambda_1 - \lambda_2, v \rangle| \ge S$, $|\langle \lambda_1 - \lambda_2, u \rangle|
\ge \max(T_0, M_0|\langle \lambda_1 - \lambda_2, v \rangle|)$, and $\mathrm{dist}(\langle
\lambda_1 - \lambda_2, u \rangle c + \langle \lambda_1 - \lambda_2, v \rangle a, \mathbb{Z}) \le
K_{\mathrm{phase}}^{-1}$. -/
theorem exists_sub_mem_subslab_phase_of_separated_of_density {d : ℕ} (hd : 3 ≤ d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hsep : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ₀ ≤ dist l₁ l₂)
    {c₀ K₀ : ℝ} (hc₀ : 0 < c₀) (hK₀ : 0 ≤ K₀)
    (hdens : ∀ R : ℝ, 0 ≤ R →
      c₀ * R ^ d ≤ ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₀)).ncard : ℝ))
    (u v : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (c a : ℝ) {K_phase : ℕ} (hKp : 2 ≤ K_phase) {δ S M₀ T₀ : ℝ}
    (hδ : 0 < δ) (hM₀ : 0 ≤ M₀) :
    ∃ l₁ ∈ Λ, ∃ l₂ ∈ Λ, l₁ ≠ l₂ ∧
      ‖(Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin d))))ᗮ.starProjection
        (l₁ - l₂)‖ ≤ δ ∧
      S ≤ |⟪l₁ - l₂, v⟫_ℝ| ∧
      T₀ ≤ |⟪l₁ - l₂, u⟫_ℝ| ∧
      M₀ * |⟪l₁ - l₂, v⟫_ℝ| ≤ |⟪l₁ - l₂, u⟫_ℝ| ∧
      ∃ n : ℤ, |⟪l₁ - l₂, u⟫_ℝ * c + ⟪l₁ - l₂, v⟫_ℝ * a - (n : ℝ)| ≤ (K_phase : ℝ)⁻¹ := by
  classical
  have hKp_pos : 0 < K_phase := by omega
  let W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    (Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin d))))ᗮ
  have hdim_W₂ : Module.finrank ℝ W₂ = d - 2 := finrank_orthogonal_span_pair hu hv huv
  obtain ⟨M_cell, hM_cell⟩ := exists_closedBall_ncard_le_of_separated hδ₀ hsep (r₀ := δ + 2)
    (by positivity)
  let S₁ : ℝ := max S 1
  let M₁ : ℝ := M₀ + 1
  let T₁ : ℝ := max T₀ 1
  have hS₁_ge : 1 ≤ S₁ := le_max_right _ _
  have hM₁_ge : 1 ≤ M₁ := by dsimp only [M₁]; linarith
  have hT₁_ge : 1 ≤ T₁ := le_max_right _ _
  let A_w : ℝ := 4 * Real.sqrt d / δ + 2
  have hA_w_pos : 0 < A_w := by positivity
  let c_Q : ℝ := c₀ / (8 * (K_phase : ℝ) * A_w ^ (d - 2))
  have hc_Q_pos : 0 < c_Q := by positivity
  let N_v : ℕ := Nat.ceil (2 * S₁) + 1
  let α : ℝ := min 1 (c_Q / (2 * (16 * M₁ * (M_cell : ℝ) + 1)))
  have hα_pos : 0 < α := lt_min zero_lt_one (by positivity)
  have hα_le_one : α ≤ 1 := min_le_left _ _
  let B_lin : ℝ := (6 * (N_v : ℝ) + 8 * (M₁ + 1) + 4) * (M_cell : ℝ)
  have hB_lin_nonneg : 0 ≤ B_lin := by positivity
  let R : ℝ := max (max K₀ 1) (max (T₁ / (M₁ * α)) (2 * B_lin / (c_Q * α)))
  have hK₀_le_R : K₀ ≤ R := (le_max_left K₀ 1).trans (le_max_left _ _)
  have h1_le_R : 1 ≤ R := (le_max_right K₀ 1).trans (le_max_left _ _)
  have hR_pos : 0 < R := by linarith
  have hR_T : T₁ / (M₁ * α) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_B : 2 * B_lin / (c_Q * α) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  let R₁ : ℝ := R + K₀
  have hR₁_pos : 0 < R₁ := by positivity
  have hR_le_R₁ : R ≤ R₁ := by dsimp only [R₁]; linarith
  have hR₁_le : R₁ ≤ 2 * R := by dsimp only [R₁]; linarith
  let m : ℕ := Nat.ceil (2 * R₁ * Real.sqrt d / δ) + 1
  obtain ⟨hm_pos, hm_ge, hm_le⟩ := box_mesh_bounds (d := d) h1_le_R hR₁_le hR₁_pos.le hδ
  let N_s : ℕ := Nat.ceil (2 / α) + 1
  have hN_s_pos : 0 < N_s := Nat.succ_pos _
  have hN_s_le : (N_s : ℝ) ≤ 4 / α := by
    have hceil_lt : (Nat.ceil (2 / α) : ℝ) < 2 / α + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2_le : (2 : ℝ) ≤ 2 / α := by rw [le_div_iff₀ hα_pos]; linarith
    have hNs_lt : (N_s : ℝ) < 2 / α + 2 := by dsimp only [N_s]; push_cast; linarith
    calc (N_s : ℝ) ≤ 2 / α + 2 := hNs_lt.le
      _ ≤ 2 / α + 2 / α := by gcongr
      _ = 4 / α := by ring
  have hN_s_ge : 2 / α ≤ (N_s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  obtain ⟨_, _, hpack_R₁⟩ := finite_inter_closedBall_and_ncard_le_of_separated hδ₀ hsep
  have hS₀_fin : (Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁).Finite :=
    (hpack_R₁ 0 (by positivity)).1
  let S₀ : Finset (EuclideanSpace ℝ (Fin d)) := hS₀_fin.toFinset
  have hS₀_card_real : c₀ * R ^ d ≤ (S₀.card : ℝ) := by
    rw [← Set.ncard_coe_finset]
    simpa only [S₀, Set.Finite.coe_toFinset] using hdens R (by positivity)
  have hS₀_sub : (S₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ := fun l hl ↦
    ((hS₀_fin.mem_toFinset).mp (Finset.mem_coe.mp hl)).1
  have hS₀_norm : ∀ l ∈ S₀, ‖l‖ ≤ R₁ := fun l hl ↦ by
    simpa only [mem_closedBall, dist_zero_right] using ((hS₀_fin.mem_toFinset).mp hl).2
  let bktFn : EuclideanSpace ℝ (Fin d) →
      (Fin (Module.finrank ℝ W₂) → Fin m) × Fin N_s × Fin K_phase :=
    fun l ↦ (subspaceBox W₂ R₁ hm_pos l,
      bucketIdx (-R₁) (2 * R₁) hN_s_pos ⟪l, v⟫_ℝ,
      phaseColor u v c a hKp_pos l)
  let n_Q : ℕ := ⌊c_Q * α * R ^ 2⌋₊
  have hbkt_card :
      Fintype.card ((Fin (Module.finrank ℝ W₂) → Fin m) × Fin N_s × Fin K_phase) =
        m ^ (d - 2) * N_s * K_phase := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hdim_W₂]
    ring
  have hpig_lt :
      (Finset.univ :
          Finset ((Fin (Module.finrank ℝ W₂) → Fin m) × Fin N_s × Fin K_phase)).card *
        n_Q < S₀.card := by
    rw [Finset.card_univ, hbkt_card, ← Nat.cast_lt (α := ℝ)]
    push_cast
    have hm_pow : (m : ℝ) ^ (d - 2) ≤ A_w ^ (d - 2) * R ^ (d - 2) := by
      calc (m : ℝ) ^ (d - 2) ≤ (A_w * R) ^ (d - 2) := pow_le_pow_left₀ (by positivity) hm_le _
        _ = A_w ^ (d - 2) * R ^ (d - 2) := mul_pow A_w R (d - 2)
    have hnQ_le : (n_Q : ℝ) ≤ c_Q * α * R ^ 2 := Nat.floor_le (by positivity)
    have hRd : R ^ d = R ^ (d - 2) * R ^ 2 := by rw [← pow_add, show d - 2 + 2 = d by omega]
    have hcQ_eq : (4 * (K_phase : ℝ) * A_w ^ (d - 2) / α) * (c_Q * α) = c₀ / 2 := by
      dsimp only [c_Q]
      have hAw_ne : A_w ^ (d - 2) ≠ 0 := (pow_pos hA_w_pos _).ne'
      have hKp_ne : (K_phase : ℝ) ≠ 0 := (Nat.cast_pos.mpr hKp_pos).ne'
      field_simp [hα_pos.ne', hAw_ne, hKp_ne]; ring
    have hc₀R_pos : 0 < c₀ * R ^ d := by positivity
    calc ((m : ℝ) ^ (d - 2) * (N_s : ℝ) * (K_phase : ℝ)) * (n_Q : ℝ)
        ≤ ((A_w ^ (d - 2) * R ^ (d - 2)) * (4 / α) * (K_phase : ℝ)) * (c_Q * α * R ^ 2) := by
          gcongr
      _ = ((4 * (K_phase : ℝ) * A_w ^ (d - 2) / α) * (c_Q * α)) * (R ^ (d - 2) * R ^ 2) := by
          ring
      _ = (c₀ / 2) * R ^ d := by rw [hcQ_eq, hRd]
      _ < c₀ * R ^ d := by linarith
      _ ≤ (S₀.card : ℝ) := hS₀_card_real
  obtain ⟨b_bkt, _, hb_lt⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun _ _ ↦ Finset.mem_univ _) hpig_lt
  let Q := S₀.filter (fun l ↦ bktFn l = b_bkt)
  change n_Q < Q.card at hb_lt
  have hQ_gt : c_Q * α * R ^ 2 < (Q.card : ℝ) := by
    have hnQ_lt : (n_Q : ℝ) + 1 ≤ (Q.card : ℝ) := by exact_mod_cast hb_lt
    exact (Nat.lt_floor_add_one (c_Q * α * R ^ 2)).trans_le hnQ_lt
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hb_lt)
  have hl₀_S₀ : l₀ ∈ S₀ := (Finset.mem_filter.mp hl₀).1
  have hl₀_bkt : bktFn l₀ = b_bkt := (Finset.mem_filter.mp hl₀).2
  have hQ_sub_Λ : (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ := fun l hl ↦
    hS₀_sub (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).1
  have hQ_proj : ∀ l ∈ Q, ‖W₂.starProjection (l - l₀)‖ ≤ δ := fun l hl ↦ by
    have hl_S₀ : l ∈ S₀ := (Finset.mem_filter.mp hl).1
    have hbox_eq : subspaceBox W₂ R₁ hm_pos l = subspaceBox W₂ R₁ hm_pos l₀ :=
      congrArg Prod.fst ((Finset.mem_filter.mp hl).2.trans hl₀_bkt.symm)
    exact norm_starProjection_sub_le_of_subspaceBox_eq (by omega) W₂ hR₁_pos hδ hm_pos hm_ge
      (hS₀_norm l hl_S₀) (hS₀_norm l₀ hl₀_S₀) hbox_eq
  have hQ_v_le : ∀ l ∈ Q, |⟪l - l₀, v⟫_ℝ| ≤ α * R₁ := fun l hl ↦ by
    have hl_S₀ : l ∈ S₀ := (Finset.mem_filter.mp hl).1
    have hstrip_eq :
        bucketIdx (-R₁) (2 * R₁) hN_s_pos ⟪l, v⟫_ℝ =
          bucketIdx (-R₁) (2 * R₁) hN_s_pos ⟪l₀, v⟫_ℝ :=
      congrArg (fun p ↦ p.2.1) ((Finset.mem_filter.mp hl).2.trans hl₀_bkt.symm)
    have hmem : ∀ z ∈ S₀, ⟪z, v⟫_ℝ ∈ Set.Icc (-R₁) R₁ := fun z hz ↦ abs_le.mp <| by
      calc |⟪z, v⟫_ℝ| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = ‖z‖ := by rw [hv, mul_one]
        _ ≤ R₁ := hS₀_norm z hz
    have h1_mem := hmem l hl_S₀
    have h0_mem := hmem l₀ hl₀_S₀
    have htop : (-R₁) + (2 * R₁) = R₁ := by ring
    have hle := abs_sub_le_of_bucketIdx_eq hN_s_pos (by positivity) h1_mem.1
      (htop.symm ▸ h1_mem.2) h0_mem.1 (htop.symm ▸ h0_mem.2) hstrip_eq
    have hNs_pos_r : (0 : ℝ) < N_s := Nat.cast_pos.mpr hN_s_pos
    have hstep : 2 * R₁ / (N_s : ℝ) ≤ α * R₁ := by
      rw [div_le_iff₀ hNs_pos_r]
      calc 2 * R₁ = α * (2 / α) * R₁ := by field_simp [hα_pos.ne']
        _ ≤ α * (N_s : ℝ) * R₁ := by gcongr
        _ = α * R₁ * (N_s : ℝ) := by ring
    rw [inner_sub_left]
    exact hle.trans hstep
  have hQ_phase : ∀ l ∈ Q, ∃ n : ℤ,
      |⟪l - l₀, u⟫_ℝ * c + ⟪l - l₀, v⟫_ℝ * a - (n : ℝ)| ≤ (K_phase : ℝ)⁻¹ := fun l hl ↦ by
    have hcol_eq : phaseColor u v c a hKp_pos l = phaseColor u v c a hKp_pos l₀ :=
      congrArg (fun p ↦ p.2.2) ((Finset.mem_filter.mp hl).2.trans hl₀_bkt.symm)
    exact exists_int_abs_sub_le_of_phaseColor_eq hKp_pos hcol_eq
  have hrect_bound : ∀ (Q' : Finset (EuclideanSpace ℝ (Fin d))),
      (∀ l ∈ Q', l ∈ Q) →
      ∀ (Au Lu Av Lv : ℝ), 0 < Lu → 0 < Lv →
      (∀ l ∈ Q', ⟪l, u⟫_ℝ ∈ Set.Icc Au (Au + Lu)) →
      (∀ l ∈ Q', ⟪l, v⟫_ℝ ∈ Set.Icc Av (Av + Lv)) →
      Q'.card ≤ (Nat.ceil Lu + 1) * (Nat.ceil Lv + 1) * M_cell := by
    intro Q' hQ' Au Lu Av Lv hLu hLv hIu hIv
    let nu := Nat.ceil Lu + 1
    let nv := Nat.ceil Lv + 1
    have hnu_pos : 0 < nu := Nat.succ_pos _
    have hnv_pos : 0 < nv := Nat.succ_pos _
    let f_uv : EuclideanSpace ℝ (Fin d) → Fin nu × Fin nv := fun l ↦
      (bucketIdx Au Lu hnu_pos ⟪l, u⟫_ℝ, bucketIdx Av Lv hnv_pos ⟪l, v⟫_ℝ)
    let y_uv : Fin nu × Fin nv → EuclideanSpace ℝ (Fin d) := fun p ↦
      W₂.starProjection l₀ + bucketCenter Au Lu nu p.1 • u + bucketCenter Av Lv nv p.2 • v
    have hcov : ∀ l ∈ Q', l ∈ closedBall (y_uv (f_uv l)) (δ + 2) := by
      intro l hl
      have hproj := hQ_proj l (hQ' l hl)
      have hcu : |⟪l, u⟫_ℝ - bucketCenter Au Lu nu (f_uv l).1| ≤ 1 := by
        have h1 := abs_sub_bucketCenter_le hnu_pos hLu (hIu l hl).1 (hIu l hl).2
        have hle : Lu ≤ (nu : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have hpos : (0 : ℝ) < nu := Nat.cast_pos.mpr hnu_pos
        exact h1.trans (by rw [div_le_one (by positivity)]; linarith)
      have hcv : |⟪l, v⟫_ℝ - bucketCenter Av Lv nv (f_uv l).2| ≤ 1 := by
        have h1 := abs_sub_bucketCenter_le hnv_pos hLv (hIv l hl).1 (hIv l hl).2
        have hle : Lv ≤ (nv : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have hpos : (0 : ℝ) < nv := Nat.cast_pos.mpr hnv_pos
        exact h1.trans (by rw [div_le_one (by positivity)]; linarith)
      have hdecomp : l - y_uv (f_uv l) =
          W₂.starProjection (l - l₀) +
            (⟪l, u⟫_ℝ - bucketCenter Au Lu nu (f_uv l).1) • u +
            (⟪l, v⟫_ℝ - bucketCenter Av Lv nv (f_uv l).2) • v := by
        have hW₂l : W₂.starProjection l = l - (⟪l, u⟫_ℝ • u + ⟪l, v⟫_ℝ • v) :=
          starProjection_orthogonal_span_pair hu hv huv l
        have hl_eq : l = W₂.starProjection l + ⟪l, u⟫_ℝ • u + ⟪l, v⟫_ℝ • v := by
          rw [hW₂l]; abel
        dsimp only [y_uv]
        rw [map_sub]
        nth_rw 1 [hl_eq]
        rw [sub_smul, sub_smul]; abel
      rw [mem_closedBall, dist_eq_norm, hdecomp]
      calc ‖W₂.starProjection (l - l₀) +
              (⟪l, u⟫_ℝ - bucketCenter Au Lu nu (f_uv l).1) • u +
              (⟪l, v⟫_ℝ - bucketCenter Av Lv nv (f_uv l).2) • v‖
          ≤ ‖W₂.starProjection (l - l₀) +
                (⟪l, u⟫_ℝ - bucketCenter Au Lu nu (f_uv l).1) • u‖ +
              ‖(⟪l, v⟫_ℝ - bucketCenter Av Lv nv (f_uv l).2) • v‖ := norm_add_le _ _
        _ ≤ (‖W₂.starProjection (l - l₀)‖ +
                ‖(⟪l, u⟫_ℝ - bucketCenter Au Lu nu (f_uv l).1) • u‖) +
              ‖(⟪l, v⟫_ℝ - bucketCenter Av Lv nv (f_uv l).2) • v‖ := by
            gcongr; exact norm_add_le _ _
        _ = ‖W₂.starProjection (l - l₀)‖ +
              |⟪l, u⟫_ℝ - bucketCenter Au Lu nu (f_uv l).1| * ‖u‖ +
              |⟪l, v⟫_ℝ - bucketCenter Av Lv nv (f_uv l).2| * ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
        _ ≤ δ + 1 * 1 + 1 * 1 := by rw [hu, hv]; gcongr
        _ = δ + 2 := by ring
    have hQ'_sub_Λ : (Q' : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ := fun l hl ↦
      hQ_sub_Λ (Finset.mem_coe.mpr (hQ' l (Finset.mem_coe.mp hl)))
    have hcard := card_le_mul_of_closedBall_cover hQ'_sub_Λ y_uv f_uv hcov
      (fun p ↦ hM_cell (y_uv p))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard
  let Q_bad_v := Q.filter (fun l ↦ |⟪l - l₀, v⟫_ℝ| < S₁)
  let Q_bad_u := Q.filter (fun l ↦ |⟪l - l₀, u⟫_ℝ| < M₁ * α * R₁)
  have hQ_bad_v_le : (Q_bad_v.card : ℝ) ≤ (6 * (N_v : ℝ) * (M_cell : ℝ)) * R := by
    have hcard_nat := hrect_bound Q_bad_v (fun l hl ↦ (Finset.mem_filter.mp hl).1)
      (-R₁) (2 * R₁) (⟪l₀, v⟫_ℝ - S₁) (2 * S₁) (by positivity) (by positivity)
      (fun l hl ↦ by
        have hl_S₀ : l ∈ S₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
        have habs : |⟪l, u⟫_ℝ| ≤ R₁ := by
          calc |⟪l, u⟫_ℝ| ≤ ‖l‖ * ‖u‖ := abs_real_inner_le_norm _ _
            _ = ‖l‖ := by rw [hu, mul_one]
            _ ≤ R₁ := hS₀_norm l hl_S₀
        have hp := abs_le.mp habs
        exact ⟨hp.1, by linarith [hp.2]⟩)
      (fun l hl ↦ by
        have hlt := (Finset.mem_filter.mp hl).2
        rw [inner_sub_left] at hlt
        have hp := abs_le.mp hlt.le
        exact ⟨by linarith [hp.1], by linarith [hp.2]⟩)
    have hcast : (Q_bad_v.card : ℝ) ≤
        ((Nat.ceil (2 * R₁) + 1 : ℕ) : ℝ) * (N_v : ℝ) * (M_cell : ℝ) := by
      exact_mod_cast hcard_nat
    have hNu1_le : ((Nat.ceil (2 * R₁) + 1 : ℕ) : ℝ) ≤ 6 * R := by
      have hceil_lt : (Nat.ceil (2 * R₁) : ℝ) < 2 * R₁ + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast; linarith
    calc (Q_bad_v.card : ℝ)
        ≤ ((Nat.ceil (2 * R₁) + 1 : ℕ) : ℝ) * (N_v : ℝ) * (M_cell : ℝ) := hcast
      _ ≤ (6 * R) * (N_v : ℝ) * (M_cell : ℝ) := by gcongr
      _ = (6 * (N_v : ℝ) * (M_cell : ℝ)) * R := by ring
  have hQ_bad_u_le : (Q_bad_u.card : ℝ) ≤
      (16 * M₁ * (M_cell : ℝ)) * α ^ 2 * R ^ 2 +
        ((8 * (M₁ + 1) + 4) * (M_cell : ℝ)) * R := by
    have hcard_nat := hrect_bound Q_bad_u (fun l hl ↦ (Finset.mem_filter.mp hl).1)
      (⟪l₀, u⟫_ℝ - M₁ * α * R₁) (2 * (M₁ * α * R₁))
      (⟪l₀, v⟫_ℝ - α * R₁) (2 * (α * R₁)) (by positivity) (by positivity)
      (fun l hl ↦ by
        have hlt := (Finset.mem_filter.mp hl).2
        rw [inner_sub_left] at hlt
        have hp := abs_le.mp hlt.le
        exact ⟨by linarith [hp.1], by linarith [hp.2]⟩)
      (fun l hl ↦ by
        have hle := hQ_v_le l (Finset.mem_filter.mp hl).1
        rw [inner_sub_left] at hle
        have hp := abs_le.mp hle
        exact ⟨by linarith [hp.1], by linarith [hp.2]⟩)
    have hcast : (Q_bad_u.card : ℝ) ≤
        ((Nat.ceil (2 * (M₁ * α * R₁)) + 1 : ℕ) : ℝ) *
          ((Nat.ceil (2 * (α * R₁)) + 1 : ℕ) : ℝ) * (M_cell : ℝ) := by
      exact_mod_cast hcard_nat
    have hceil_step : ∀ c₀' : ℝ, 0 ≤ c₀' →
        ((Nat.ceil (2 * (c₀' * α * R₁)) + 1 : ℕ) : ℝ) ≤ 4 * c₀' * α * R + 2 := fun c₀' hc₀' ↦ by
      have hceil_lt : (Nat.ceil (2 * (c₀' * α * R₁)) : ℝ) < 2 * (c₀' * α * R₁) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hmul : 2 * (c₀' * α * R₁) ≤ 4 * c₀' * α * R := by
        calc 2 * (c₀' * α * R₁) ≤ 2 * (c₀' * α * (2 * R)) := by gcongr
          _ = 4 * c₀' * α * R := by ring
      push_cast; linarith
    have hNu2_le := hceil_step M₁ (by positivity)
    have hNv2_le : ((Nat.ceil (2 * (α * R₁)) + 1 : ℕ) : ℝ) ≤ 4 * α * R + 2 := by
      simpa only [one_mul, mul_one] using hceil_step 1 zero_le_one
    have hprod_le : (4 * M₁ * α * R + 2) * (4 * α * R + 2) ≤
        16 * M₁ * α ^ 2 * R ^ 2 + (8 * (M₁ + 1) + 4) * R := by
      have hlin1 : α * R ≤ R := mul_le_of_le_one_left hR_pos.le hα_le_one
      have hlin2 : M₁ * α * R ≤ M₁ * R := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlin1 (by positivity)
      have h4 : (4 : ℝ) ≤ 4 * R := by linarith
      calc (4 * M₁ * α * R + 2) * (4 * α * R + 2)
          = 16 * M₁ * α ^ 2 * R ^ 2 + 8 * (M₁ * α * R) + 8 * (α * R) + 4 := by ring
        _ ≤ 16 * M₁ * α ^ 2 * R ^ 2 + 8 * (M₁ * R) + 8 * R + 4 * R := by gcongr
        _ = 16 * M₁ * α ^ 2 * R ^ 2 + (8 * (M₁ + 1) + 4) * R := by ring
    calc (Q_bad_u.card : ℝ)
        ≤ ((Nat.ceil (2 * (M₁ * α * R₁)) + 1 : ℕ) : ℝ) *
            ((Nat.ceil (2 * (α * R₁)) + 1 : ℕ) : ℝ) * (M_cell : ℝ) := hcast
      _ ≤ (4 * M₁ * α * R + 2) * (4 * α * R + 2) * (M_cell : ℝ) := by gcongr
      _ ≤ (16 * M₁ * α ^ 2 * R ^ 2 + (8 * (M₁ + 1) + 4) * R) * (M_cell : ℝ) := by gcongr
      _ = (16 * M₁ * (M_cell : ℝ)) * α ^ 2 * R ^ 2 +
            ((8 * (M₁ + 1) + 4) * (M_cell : ℝ)) * R := by ring
  have hbad_sum_lt : ((Q_bad_v ∪ Q_bad_u).card : ℝ) < (Q.card : ℝ) := by
    have hquad_le : (16 * M₁ * (M_cell : ℝ)) * α ^ 2 * R ^ 2 ≤ (c_Q / 2) * α * R ^ 2 := by
      have hα_bound : α ≤ c_Q / (2 * (16 * M₁ * (M_cell : ℝ) + 1)) := min_le_right _ _
      have hcoef_le : 16 * M₁ * (M_cell : ℝ) * α ≤ c_Q / 2 := by
        calc 16 * M₁ * (M_cell : ℝ) * α
            ≤ (16 * M₁ * (M_cell : ℝ) + 1) * α := by gcongr; linarith
          _ ≤ (16 * M₁ * (M_cell : ℝ) + 1) *
              (c_Q / (2 * (16 * M₁ * (M_cell : ℝ) + 1))) := by gcongr
          _ = c_Q / 2 := by
              have hne : (16 * M₁ * (M_cell : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne]
      calc (16 * M₁ * (M_cell : ℝ)) * α ^ 2 * R ^ 2
          = (16 * M₁ * (M_cell : ℝ) * α) * (α * R ^ 2) := by ring
        _ ≤ (c_Q / 2) * (α * R ^ 2) := by gcongr
        _ = (c_Q / 2) * α * R ^ 2 := by ring
    have hlin_le : B_lin * R ≤ (c_Q / 2) * α * R ^ 2 := by
      have hmul : 2 * B_lin ≤ c_Q * α * R := (div_le_iff₀' (by positivity)).mp hR_B
      calc B_lin * R = (2 * B_lin) / 2 * R := by ring
        _ ≤ (c_Q * α * R) / 2 * R := by gcongr
        _ = (c_Q / 2) * α * R ^ 2 := by ring
    have hunion_real : ((Q_bad_v ∪ Q_bad_u).card : ℝ) ≤
        (Q_bad_v.card : ℝ) + (Q_bad_u.card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hsum_B : (Q_bad_v.card : ℝ) + (Q_bad_u.card : ℝ) ≤
        (16 * M₁ * (M_cell : ℝ)) * α ^ 2 * R ^ 2 + B_lin * R := by
      have hB_eq : (6 * (N_v : ℝ) * (M_cell : ℝ)) * R +
          ((8 * (M₁ + 1) + 4) * (M_cell : ℝ)) * R = B_lin * R := by
        dsimp only [B_lin]; ring
      linarith
    calc ((Q_bad_v ∪ Q_bad_u).card : ℝ)
        ≤ (Q_bad_v.card : ℝ) + (Q_bad_u.card : ℝ) := hunion_real
      _ ≤ (16 * M₁ * (M_cell : ℝ)) * α ^ 2 * R ^ 2 + B_lin * R := hsum_B
      _ ≤ (c_Q / 2) * α * R ^ 2 + (c_Q / 2) * α * R ^ 2 := add_le_add hquad_le hlin_le
      _ = c_Q * α * R ^ 2 := by ring
      _ < (Q.card : ℝ) := hQ_gt
  have hbad_lt_nat : (Q_bad_v ∪ Q_bad_u).card < Q.card := Nat.cast_lt.mp hbad_sum_lt
  have hgood_nonempty : (Q \ (Q_bad_v ∪ Q_bad_u)).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact absurd (Finset.card_le_card hsub) hbad_lt_nat.not_ge
  obtain ⟨l₁, hl₁_diff⟩ := hgood_nonempty
  rcases Finset.mem_sdiff.mp hl₁_diff with ⟨hl₁_Q, hl₁_not⟩
  have hS₁_le_v : S₁ ≤ |⟪l₁ - l₀, v⟫_ℝ| := by
    by_contra hlt
    exact hl₁_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl₁_Q, not_le.mp hlt⟩))
  have hMαR₁_le_u : M₁ * α * R₁ ≤ |⟪l₁ - l₀, u⟫_ℝ| := by
    by_contra hlt
    exact hl₁_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl₁_Q, not_le.mp hlt⟩))
  have hne : l₁ ≠ l₀ := by
    intro heq
    rw [heq, sub_self, inner_zero_left, abs_zero] at hS₁_le_v
    linarith
  have hT₀_le_u : T₀ ≤ |⟪l₁ - l₀, u⟫_ℝ| := by
    have hT₁_le_R : T₁ ≤ M₁ * α * R := (div_le_iff₀' (by positivity)).mp hR_T
    have hT₁_le_prod : T₁ ≤ M₁ * α * R₁ := hT₁_le_R.trans (by gcongr)
    exact (le_max_left T₀ 1).trans (hT₁_le_prod.trans hMαR₁_le_u)
  have hM₀_le_u : M₀ * |⟪l₁ - l₀, v⟫_ℝ| ≤ |⟪l₁ - l₀, u⟫_ℝ| := by
    have hv_le := hQ_v_le l₁ hl₁_Q
    have hM₀_le : M₀ ≤ M₁ := by dsimp only [M₁]; linarith
    calc M₀ * |⟪l₁ - l₀, v⟫_ℝ|
        ≤ M₁ * |⟪l₁ - l₀, v⟫_ℝ| := by gcongr
      _ ≤ M₁ * (α * R₁) := by gcongr
      _ = M₁ * α * R₁ := (mul_assoc _ _ _).symm
      _ ≤ |⟪l₁ - l₀, u⟫_ℝ| := hMαR₁_le_u
  exact ⟨l₁, hQ_sub_Λ hl₁_Q, l₀, hQ_sub_Λ hl₀, hne,
    hQ_proj l₁ hl₁_Q, (le_max_left S 1).trans hS₁_le_v, hT₀_le_u, hM₀_le_u, hQ_phase l₁ hl₁_Q⟩

/-- **Subslab-phase pigeonhole theorem for spectral pairs**: if $(\Omega, \Lambda)$ is a Lebesgue
spectral pair in $\mathbb{R}^d$ ($d \ge 3$) with $0 < \mathrm{vol}(\Omega) < \infty$, then for
any orthonormal pair $u, v \in \mathbb{R}^d$, $c, a \in \mathbb{R}$, $K_{\mathrm{phase}} \ge 2$,
$\delta > 0$, $M_0 \ge 0$, and $S, T_0 \in \mathbb{R}$, there exist distinct $\lambda_1, \lambda_2
\in \Lambda$ satisfying the subslab-phase tube conclusions. -/
theorem exists_sub_mem_subslab_phase_of_isSpectralPair {d : ℕ} (hd : 3 ≤ d)
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hpair : _root_.MeasureTheory.IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ)
    (u v : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (c a : ℝ) {K_phase : ℕ} (hKp : 2 ≤ K_phase) {δ S M₀ T₀ : ℝ}
    (hδ : 0 < δ) (hM₀ : 0 ≤ M₀) :
    ∃ l₁ ∈ Λ, ∃ l₂ ∈ Λ, l₁ ≠ l₂ ∧
      ‖(Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin d))))ᗮ.starProjection
        (l₁ - l₂)‖ ≤ δ ∧
      S ≤ |⟪l₁ - l₂, v⟫_ℝ| ∧
      T₀ ≤ |⟪l₁ - l₂, u⟫_ℝ| ∧
      M₀ * |⟪l₁ - l₂, v⟫_ℝ| ≤ |⟪l₁ - l₂, u⟫_ℝ| ∧
      ∃ n : ℤ, |⟪l₁ - l₂, u⟫_ℝ * c + ⟪l₁ - l₂, v⟫_ℝ * a - (n : ℝ)| ≤ (K_phase : ℝ)⁻¹ := by
  obtain ⟨δ₀, hδ₀, c₀, hc₀, K₀, hK₀, hsep, hdens⟩ :=
    spectralPair_separated_and_density hmeas hpos hfin hpair
  exact exists_sub_mem_subslab_phase_of_separated_of_density hd hδ₀ hsep hc₀ hK₀ hdens
    u v hu hv huv c a hKp hδ hM₀

end SubslabPhase

end PaperLib.MeasureTheory
