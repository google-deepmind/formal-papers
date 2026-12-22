module

public import PaperLib.MeasureTheory.Geometric.ConeFlattening
public import PaperLib.MeasureTheory.Geometric.EuclideanDavid

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Quantitative Cone Separation and Alberti Cone-Speed Exhaustion

This module develops the finite-dimensional cone-separation linear algebra and countable
Hahn–Banach curve-cone exhaustion linking `AlbertiDichotomy` and `EuclideanDavid` to
`ConeFlattening` and `LipschitzPerturbation`.

## Main declarations

- `MeasureTheory.orthSepConst`, `MeasureTheory.areXiSeparatedVectors_of_orthProjection_ge`,
  `MeasureTheory.areXiSeparatedCones_albertiCone_of_vectors`,
  `MeasureTheory.exists_projection_preserving_albertiCones`,
  `MeasureTheory.exists_orthonormal_orthCompl_of_finrank_le`,
  `MeasureTheory.exists_orth_seq_or_span_finrank_le`: greedy orthogonal separation and
  low-dimensional subspace complement frames in `EuclideanSpace ℝ (Fin m)`.
- `MeasureTheory.coneSpeedCurves`, `MeasureTheory.isClosed_coneSpeedCurves`,
  `MeasureTheory.exists_disjoint_alberti_exhaustion_and_compact_avoidance`,
  `MeasureTheory.exists_subcurve_in_coneSpeedCurves_of_directionalSpeed`: closed directional
  speed-cone curve families, countable Hahn–Banach exhaustion, and positive-measure secant
  restriction onto `δ_net`-sphere directions.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace MeasureTheory Module
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory

/-! ### Part 2: Linear Algebra of Separated Cones, Orthogonal Projection, and Frames -/

section ConeLinearAlgebra

/-- Inductive separation constant for `r` unit vectors each having orthogonal distance `≥ η` from
the span of its predecessors. -/
noncomputable def orthSepConst (η : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | r + 2 => orthSepConst η (r + 1) * η / (2 * (1 + η))

lemma orthSepConst_pos {η : ℝ} (hη : 0 < η) : ∀ r : ℕ, 0 < orthSepConst η r
  | 0 => by norm_num [orthSepConst]
  | 1 => by norm_num [orthSepConst]
  | r + 2 => by
      dsimp only [orthSepConst]
      exact div_pos (mul_pos (orthSepConst_pos hη (r + 1)) hη) (by positivity)

lemma orthSepConst_le_half {η : ℝ} (hη : 0 < η) : ∀ r : ℕ, orthSepConst η r ≤ 1 / 2
  | 0 => le_rfl
  | 1 => le_rfl
  | r + 2 => by
      dsimp only [orthSepConst]
      have h1 : orthSepConst η (r + 1) * η / (2 * (1 + η)) ≤
          (1 / 2) * (η / (2 * (1 + η))) := by
        rw [mul_div_assoc']
        gcongr
        exact orthSepConst_le_half hη (r + 1)
      have h2 : η / (2 * (1 + η)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith [orthSepConst_pos hη (r + 1)]

/-- If `e : Fin r → V` consists of unit vectors in a real inner product space such that each `e k`
has orthogonal projection onto `(span {e j | j < k})ᗮ` of norm `≥ η` (`0 < η`), then `e` is
`(orthSepConst η r)`-separated. -/
theorem areXiSeparatedVectors_of_orthProjection_ge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {η : ℝ} (hη : 0 < η) :
    ∀ {r : ℕ} (e : Fin r → V), (∀ i, ‖e i‖ = 1) →
      (∀ i : Fin r,
        η ≤ ‖(Submodule.span ℝ (e '' {j : Fin r | j.val < i.val}))ᗮ.starProjection (e i)‖) →
      AreXiSeparatedVectors (orthSepConst η r) e
  | 0, _, _, _ => fun _ _ i ↦ Fin.elim0 i
  | 1, e, he_unit, _ => fun lam hlam i ↦ by
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      have hne : lam 0 ≠ 0 := fun h0 ↦ hlam (funext fun j ↦ by
        have hj : j = 0 := Fin.ext (by omega); subst hj; exact h0)
      rw [Fin.sum_univ_one]
      have hpos : 0 < ‖lam 0 • e 0‖ := by
        rw [norm_smul, he_unit 0, mul_one, Real.norm_eq_abs]; exact abs_pos.mpr hne
      dsimp only [orthSepConst]; linarith
  | r + 2, e, he_unit, horth => by
      let m := r + 1
      let e' : Fin m → V := fun j ↦ e j.castSucc
      have he'_unit : ∀ j, ‖e' j‖ = 1 := fun j ↦ he_unit j.castSucc
      have he'_orth : ∀ j : Fin m,
          η ≤ ‖(Submodule.span ℝ (e' '' {k : Fin m | k.val < j.val}))ᗮ.starProjection (e' j)‖ := by
        intro j
        have hset : e' '' {k : Fin m | k.val < j.val} =
            e '' {k : Fin (m + 1) | k.val < (j.castSucc).val} := by
          ext v; constructor
          · rintro ⟨k, hk, rfl⟩; exact ⟨k.castSucc, hk, rfl⟩
          · rintro ⟨k, hk, rfl⟩
            have hkm : k.val < m := lt_trans hk j.isLt
            exact ⟨⟨k.val, hkm⟩, hk, congrArg e (Fin.ext rfl)⟩
        rw [hset]; exact horth j.castSucc
      have ih := areXiSeparatedVectors_of_orthProjection_ge hη e' he'_unit he'_orth
      intro lam hlam i
      let W : Submodule ℝ V := Submodule.span ℝ (e '' {j : Fin (m + 1) | j.val < m})
      let u : V := ∑ j : Fin m, lam j.castSucc • e j.castSucc
      have hu_mem : u ∈ W := Submodule.sum_mem W fun j _ ↦
        Submodule.smul_mem W _ (Submodule.subset_span ⟨j.castSucc, j.isLt, rfl⟩)
      let w : V := W.starProjection (e (Fin.last m))
      let z : V := Wᗮ.starProjection (e (Fin.last m))
      have hz_ge : η ≤ ‖z‖ := by
        simpa [z, W, Fin.last] using horth (Fin.last m)
      have he_split : e (Fin.last m) = w + z := by
        dsimp only [w, z]; rw [Submodule.starProjection_orthogonal_val]; abel
      have hsum_eq : (∑ j : Fin (m + 1), lam j • e j) = u + lam (Fin.last m) • e (Fin.last m) :=
        Fin.sum_univ_castSucc _
      have horth_uz : ⟪u + lam (Fin.last m) • w, lam (Fin.last m) • z⟫_ℝ = 0 := by
        have h1 : u + lam (Fin.last m) • w ∈ W :=
          W.add_mem hu_mem (W.smul_mem _ (W.starProjection_apply_mem _))
        have h2 : lam (Fin.last m) • z ∈ Wᗮ := Wᗮ.smul_mem _ (Wᗮ.starProjection_apply_mem _)
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' W _).mp h2 _ h1
      have hpyth : ‖∑ j : Fin (m + 1), lam j • e j‖ ^ 2 =
          ‖u + lam (Fin.last m) • w‖ ^ 2 + ‖lam (Fin.last m) • z‖ ^ 2 := by
        rw [hsum_eq, he_split, smul_add, ← add_assoc,
          norm_add_sq_real, horth_uz, mul_zero, add_zero]
      have hlast_bound : |lam (Fin.last m)| * η ≤ ‖∑ j : Fin (m + 1), lam j • e j‖ := by
        have hsq : (|lam (Fin.last m)| * η) ^ 2 ≤ ‖∑ j : Fin (m + 1), lam j • e j‖ ^ 2 := by
          have h1 : |lam (Fin.last m)| * η ≤ ‖lam (Fin.last m) • z‖ := by
            rw [norm_smul, Real.norm_eq_abs]; gcongr
          nlinarith [sq_nonneg ‖u + lam (Fin.last m) • w‖,
            mul_nonneg (abs_nonneg (lam (Fin.last m))) hη.le]
        exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))
      have hsum_pos : 0 < ‖∑ j : Fin (m + 1), lam j • e j‖ := by
        by_contra hle
        have hzero : ‖∑ j : Fin (m + 1), lam j • e j‖ = 0 :=
          le_antisymm (not_lt.mp hle) (norm_nonneg _)
        have hlast0 : lam (Fin.last m) = 0 := by
          have : |lam (Fin.last m)| * η ≤ 0 := hzero ▸ hlast_bound
          exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left this hη) (abs_nonneg _))
        have hu0 : u = 0 := by
          have h := norm_eq_zero.mp hzero
          rw [hsum_eq, hlast0, zero_smul, add_zero] at h; exact h
        have hlam' : (fun j : Fin m ↦ lam j.castSucc) ≠ 0 := fun h0 ↦ hlam (funext fun k ↦ by
          rcases Fin.lastCases (motive := fun k ↦ lam k = 0) hlast0
            (fun j ↦ congrFun h0 j) k with hk
          exact hk)
        have hsep0 := ih (fun j ↦ lam j.castSucc) hlam' ⟨0, Nat.succ_pos r⟩
        change orthSepConst η m * _ < ‖u‖ at hsep0
        rw [hu0, norm_zero] at hsep0
        linarith [mul_nonneg (orthSepConst_pos hη m).le
          (norm_nonneg (lam (Fin.castSucc ⟨0, Nat.succ_pos r⟩) •
            e' ⟨0, Nat.succ_pos r⟩))]
      have hc_lt : orthSepConst η (r + 2) < orthSepConst η m * η / (1 + η) := by
        change orthSepConst η m * η / (2 * (1 + η)) < orthSepConst η m * η / (1 + η)
        have hnum : 0 < orthSepConst η m * η := mul_pos (orthSepConst_pos hη m) hη
        exact div_lt_div_of_pos_left hnum (by positivity) (by linarith)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [norm_smul, he_unit (Fin.last m), mul_one, Real.norm_eq_abs]
        have hc_eta : orthSepConst η (r + 2) < η := by
          have h1 := orthSepConst_le_half hη m
          calc orthSepConst η (r + 2) < orthSepConst η m * η / (1 + η) := hc_lt
            _ ≤ (1 / 2) * η / (1 + η) := by gcongr
            _ < η := by rw [div_lt_iff₀ (by positivity)]; nlinarith
        rcases eq_or_ne (lam (Fin.last m)) 0 with h0 | hne
        · rw [h0, abs_zero, mul_zero]; exact hsum_pos
        · calc orthSepConst η (r + 2) * |lam (Fin.last m)|
              < η * |lam (Fin.last m)| := mul_lt_mul_of_pos_right hc_eta (abs_pos.mpr hne)
            _ = |lam (Fin.last m)| * η := mul_comm _ _
            _ ≤ ‖∑ k : Fin (m + 1), lam k • e k‖ := hlast_bound
      · rw [norm_smul, he_unit j.castSucc, mul_one, Real.norm_eq_abs]
        rcases eq_or_ne (lam j.castSucc) 0 with h0 | hne
        · rw [h0, abs_zero, mul_zero]; exact hsum_pos
        · have hlam' : (fun k : Fin m ↦ lam k.castSucc) ≠ 0 := fun h0 ↦ hne (congrFun h0 j)
          have hj_sep := ih (fun k ↦ lam k.castSucc) hlam' j
          rw [norm_smul, he'_unit j, mul_one, Real.norm_eq_abs] at hj_sep
          have hu_le : ‖u‖ ≤ ((1 + η) / η) * ‖∑ k : Fin (m + 1), lam k • e k‖ := by
            have htri : ‖u‖ ≤ ‖∑ k : Fin (m + 1), lam k • e k‖ + |lam (Fin.last m)| := by
              have h1 := norm_sub_le (∑ k : Fin (m + 1), lam k • e k)
                (lam (Fin.last m) • e (Fin.last m))
              rw [hsum_eq, add_sub_cancel_right, norm_smul, he_unit (Fin.last m), mul_one,
                Real.norm_eq_abs] at h1
              rwa [← hsum_eq] at h1
            have hl2 : |lam (Fin.last m)| ≤ ‖∑ k : Fin (m + 1), lam k • e k‖ / η :=
              (le_div_iff₀ hη).mpr hlast_bound
            calc ‖u‖ ≤ ‖∑ k : Fin (m + 1), lam k • e k‖ +
                  ‖∑ k : Fin (m + 1), lam k • e k‖ / η := htri.trans (add_le_add_right hl2 _)
              _ = ((1 + η) / η) * ‖∑ k : Fin (m + 1), lam k • e k‖ := by
                  field_simp [hη.ne']; ring
          have hstep : (orthSepConst η m * η / (1 + η)) * |lam j.castSucc| ≤
              ‖∑ k : Fin (m + 1), lam k • e k‖ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            have h1 := mul_le_mul_of_nonneg_right hj_sep.le hη.le
            have hu' : ‖u‖ * η ≤ (1 + η) * ‖∑ k : Fin (m + 1), lam k • e k‖ := by
              have h2 := mul_le_mul_of_nonneg_right hu_le hη.le
              have h3 : (1 + η) / η * ‖∑ k : Fin (m + 1), lam k • e k‖ * η =
                  (1 + η) * ‖∑ k : Fin (m + 1), lam k • e k‖ := by field_simp [hη.ne']
              exact h2.trans_eq h3
            change orthSepConst η m * |lam j.castSucc| < ‖u‖ at hj_sep
            nlinarith
          exact (mul_lt_mul_of_pos_right hc_lt (abs_pos.mpr hne)).trans_le hstep

/-- Narrow cones `albertiCone (e i) σ₀` around `4ζ`-separated unit vectors `e` in `ℝ^n` are
`2ζ`-separated whenever `0 < σ₀` and `√2 * n * σ₀ ≤ ζ`. -/
theorem areXiSeparatedCones_albertiCone_of_vectors {n : ℕ} (hn : 1 ≤ n) {ζ σ₀ : ℝ}
    (hζ : 0 < ζ) (hσ₀ : 0 < σ₀) (hσ_small : Real.sqrt 2 * (n : ℝ) * σ₀ ≤ ζ)
    {e : Fin n → EuclideanSpace ℝ (Fin n)} (he_unit : ∀ i, ‖e i‖ = 1)
    (he_sep : AreXiSeparatedVectors (4 * ζ) e) :
    AreXiSeparatedCones (2 * ζ) (fun i ↦ albertiCone (e i) σ₀) := by
  intro v hv lam hlam i
  have hv_pos : ∀ j, 0 < ‖v j‖ := fun j ↦ norm_pos_iff.mpr (hv j).2
  let u : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ ‖v j‖⁻¹ • v j
  have hu_dist : ∀ j, ‖u j - e j‖ ≤ Real.sqrt 2 * σ₀ := fun j ↦ by
    have hcone := (hv j).1
    rw [mem_albertiCone_iff] at hcone
    have hinner : 1 - σ₀ ^ 2 ≤ ⟪u j, e j⟫_ℝ := by
      dsimp only [u]; rw [real_inner_smul_left]
      exact (le_inv_mul_iff₀ (hv_pos j)).mpr (by linarith)
    have hu_norm : ‖u j‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hv_pos j).le),
        inv_mul_cancel₀ (hv_pos j).ne']
    have hsq : ‖u j - e j‖ ^ 2 ≤ (Real.sqrt 2 * σ₀) ^ 2 := by
      rw [norm_sub_sq_real, hu_norm, he_unit j, mul_pow, Real.sq_sqrt zero_le_two]
      linarith
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hσ₀.le))
  let μc : Fin n → ℝ := fun j ↦ lam j * ‖v j‖
  have hμ_ne : μc ≠ 0 := fun h0 ↦ hlam (funext fun j ↦
    (mul_eq_zero.mp (congrFun h0 j)).resolve_right (hv_pos j).ne')
  have h_lam_v : ∀ j, lam j • v j = μc j • u j := fun j ↦ by
    dsimp only [μc, u]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hv_pos j).ne', mul_one]
  have h_norm_i : ‖lam i • v i‖ = |μc i| := by
    dsimp only [μc]; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hv_pos i)]
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |μc j|)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hmax_pos : 0 < |μc j_max| := by
    by_contra hle
    refine hμ_ne (funext fun j ↦ abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
    exact (hj_max j (Finset.mem_univ j)).trans (not_lt.mp hle)
  have hsep_j := he_sep μc hμ_ne j_max
  rw [norm_smul, he_unit j_max, mul_one, Real.norm_eq_abs] at hsep_j
  have herr : ‖∑ j, μc j • (u j - e j)‖ ≤ ζ * |μc j_max| := by
    calc ‖∑ j, μc j • (u j - e j)‖
        ≤ ∑ j, ‖μc j • (u j - e j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, |μc j_max| * (Real.sqrt 2 * σ₀) := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hj_max j (Finset.mem_univ j)) (hu_dist j) (norm_nonneg _) hmax_pos.le
      _ = (Real.sqrt 2 * (n : ℝ) * σ₀) * |μc j_max| := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ ζ * |μc j_max| := mul_le_mul_of_nonneg_right hσ_small hmax_pos.le
  have hsum_split : (∑ j, lam j • v j) = (∑ j, μc j • e j) + ∑ j, μc j • (u j - e j) := by
    simp_rw [h_lam_v, ← Finset.sum_add_distrib, ← smul_add, add_sub_cancel]
  have htri : ‖∑ j, μc j • e j‖ ≤ ‖∑ j, lam j • v j‖ + ‖∑ j, μc j • (u j - e j)‖ := by
    have h1 := norm_sub_le (∑ j, lam j • v j) (∑ j, μc j • (u j - e j))
    have hsub : (∑ j, lam j • v j) - ∑ j, μc j • (u j - e j) = ∑ j, μc j • e j := by
      rw [hsum_split, add_sub_cancel_right]
    rw [hsub] at h1
    exact h1
  have hi_le : |μc i| ≤ |μc j_max| := hj_max i (Finset.mem_univ i)
  rw [h_norm_i]
  nlinarith

/-- Orthogonal projection of `n` `ξ`-separated unit vectors `e : Fin n → ℝ^m` (`ξ > 0`) onto their
`n`-dimensional span `span(range e) ≃ₗᵢ[ℝ] ℝ^n` produces a `1`-Lipschitz linear map
`π : ℝ^m →ₗ[ℝ] ℝ^n` preserving norms, inner products with `e i`, `ξ`-separation, and every cone
`albertiCone (e i) σ` (`σ^2 ≤ 1`). -/
theorem exists_projection_preserving_albertiCones {m n : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {e : Fin n → EuclideanSpace ℝ (Fin m)} (he_unit : ∀ i, ‖e i‖ = 1)
    (he_sep : AreXiSeparatedVectors ξ e) :
    ∃ π : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      LipschitzWith 1 π ∧
      (∀ i, ‖π (e i)‖ = 1) ∧
      AreXiSeparatedVectors ξ (fun i ↦ π (e i)) ∧
      (∀ (u : EuclideanSpace ℝ (Fin m)) (i : Fin n), ⟪π u, π (e i)⟫_ℝ = ⟪u, e i⟫_ℝ) ∧
      (∀ (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) {σ : ℝ}, σ ^ 2 ≤ 1 →
        u ∈ albertiCone (e i) σ → π u ∈ albertiCone (π (e i)) σ) := by
  have hli : LinearIndependent ℝ e := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    by_contra hne
    have hlt := he_sep c (fun h0 ↦ hne (congrFun h0 i)) i
    rw [hc, norm_zero] at hlt
    linarith [mul_nonneg hξ.le (norm_nonneg (c i • e i))]
  let Vn : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range e)
  have hfin : finrank ℝ Vn = n := by simpa [Vn] using finrank_span_eq_card hli
  let b : OrthonormalBasis (Fin n) ℝ Vn :=
    (stdOrthonormalBasis ℝ Vn).reindex (finCongr hfin)
  let eV : Vn ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr
  let projV : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] Vn :=
    Vn.starProjection.toLinearMap.codRestrict Vn (Submodule.starProjection_apply_mem Vn)
  let π : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := eV.toLinearMap.comp projV
  have hπ_norm : ∀ u, ‖π u‖ ≤ ‖u‖ := fun u ↦ by
    change ‖eV ⟨Vn.starProjection u, _⟩‖ ≤ ‖u‖
    rw [eV.norm_map]
    exact Submodule.norm_starProjection_apply_le Vn u
  have hπ_lip : LipschitzWith 1 π := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hπ_norm (x - y)
  have he_mem : ∀ i, e i ∈ Vn := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  have hπ_mem : ∀ {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Vn), π w = eV ⟨w, hw⟩ := fun hw ↦ by
    change eV ⟨Vn.starProjection _, _⟩ = eV ⟨_, hw⟩
    congr 1
    exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hw)
  have hπ_norm_mem : ∀ {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Vn), ‖π w‖ = ‖w‖ := fun hw ↦ by
    rw [hπ_mem hw, eV.norm_map]; rfl
  have hπ_unit : ∀ i, ‖π (e i)‖ = 1 := fun i ↦ (hπ_norm_mem (he_mem i)).trans (he_unit i)
  have hπ_inner : ∀ u i, ⟪π u, π (e i)⟫_ℝ = ⟪u, e i⟫_ℝ := fun u i ↦ by
    rw [hπ_mem (he_mem i)]
    change ⟪eV ⟨Vn.starProjection u, _⟩, eV ⟨e i, he_mem i⟩⟫_ℝ = ⟪u, e i⟫_ℝ
    rw [eV.inner_map_map]
    change ⟪Vn.starProjection u, e i⟫_ℝ = ⟪u, e i⟫_ℝ
    have hsub := Vn.starProjection_inner_eq_zero u (e i) (he_mem i)
    rw [inner_sub_left, sub_eq_zero] at hsub
    exact hsub.symm
  have hπ_sep : AreXiSeparatedVectors ξ (fun i ↦ π (e i)) := fun lam hlam i ↦ by
    have hsum_mem : ∑ j, lam j • e j ∈ Vn := Vn.sum_mem fun j _ ↦ Vn.smul_mem _ (he_mem j)
    have hsum_eq : (∑ j, lam j • π (e j)) = π (∑ j, lam j • e j) := by simp [map_sum, map_smul]
    rw [hsum_eq, hπ_norm_mem hsum_mem, ← map_smul, hπ_norm_mem (Vn.smul_mem _ (he_mem i))]
    exact he_sep lam hlam i
  refine ⟨π, hπ_lip, hπ_unit, hπ_sep, hπ_inner, fun u i {σ} hσ hu ↦ ?_⟩
  rw [mem_albertiCone_iff] at hu ⊢
  calc (1 - σ ^ 2) * ‖π u‖
      ≤ (1 - σ ^ 2) * ‖u‖ := mul_le_mul_of_nonneg_left (hπ_norm u) (sub_nonneg.mpr hσ)
    _ ≤ ⟪u, e i⟫_ℝ := hu
    _ = ⟪π u, π (e i)⟫_ℝ := (hπ_inner u i).symm

/-- Any subspace `W ≤ EuclideanSpace ℝ (Fin m)` of dimension `finrank ℝ W ≤ n - 1` (`1 ≤ n ≤ m`)
admits an orthonormal `(m - n + 1)`-frame in `Wᗮ`. -/
theorem exists_orthonormal_orthCompl_of_finrank_le {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hW : finrank ℝ W ≤ n - 1) :
    ∃ v : Fin (m - n + 1) → EuclideanSpace ℝ (Fin m),
      Orthonormal ℝ v ∧ ∀ s, v s ∈ Wᗮ := by
  have hdim_sum : finrank ℝ W + finrank ℝ Wᗮ = m := by
    simpa [finrank_euclideanSpace_fin] using W.finrank_add_finrank_orthogonal
  have hge : m - n + 1 ≤ finrank ℝ Wᗮ := by omega
  let b := stdOrthonormalBasis ℝ Wᗮ
  refine ⟨fun s ↦ (b (Fin.castLE hge s) : EuclideanSpace ℝ (Fin m)),
    ⟨fun s ↦ b.orthonormal.1 (Fin.castLE hge s), fun s t hst ↦ ?_⟩, fun s ↦ (b _).property⟩
  exact b.orthonormal.2 fun h ↦ hst (Fin.castLE_injective hge h)

/-- **Greedy `η`-orthogonal selection dichotomy**: given a finite set `J` in a finite-dimensional
real inner product space `V` and `n : ℕ`, either there exists a sequence `e : Fin n → V` in `J`
such that each `e i` has orthogonal projection onto `(span {e j | j < i})ᗮ` of norm `≥ η`, or
there exists a subspace `W ≤ V` with `finrank ℝ W ≤ n - 1` such that `‖Wᗮ.starProjection u‖ < η`
for every `u ∈ J`. -/
theorem exists_orth_seq_or_span_finrank_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : Finset V) {η : ℝ} (n : ℕ) :
    (∃ e : Fin n → V, (∀ i, e i ∈ J) ∧
      ∀ i : Fin n,
        η ≤ ‖(Submodule.span ℝ (e '' {j : Fin n | j.val < i.val}))ᗮ.starProjection (e i)‖) ∨
    (∃ W : Submodule ℝ V, finrank ℝ W ≤ n - 1 ∧ ∀ u ∈ J, ‖Wᗮ.starProjection u‖ < η) := by
  classical
  have hrec : ∀ r : ℕ,
      (∃ e : Fin r → V, (∀ i, e i ∈ J) ∧
        ∀ i : Fin r,
          η ≤ ‖(Submodule.span ℝ (e '' {j : Fin r | j.val < i.val}))ᗮ.starProjection (e i)‖) ∨
      (∃ (r' : ℕ) (W : Submodule ℝ V), r' < r ∧ finrank ℝ W ≤ r' ∧
        ∀ u ∈ J, ‖Wᗮ.starProjection u‖ < η) := by
    intro r
    induction r with
    | zero =>
      left
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ r ih =>
      rcases ih with ⟨e, he_J, he_orth⟩ | ⟨r', W, hr', hW, hW_lt⟩
      · let W : Submodule ℝ V := Submodule.span ℝ (Set.range e)
        by_cases hfull : ∀ u ∈ J, ‖Wᗮ.starProjection u‖ < η
        · right
          refine ⟨r, W, Nat.lt_succ_self r, ?_, hfull⟩
          exact (finrank_span_le_card (Set.range e)).trans
            (by simpa [Set.toFinset_range] using
              (Finset.card_image_le : (Finset.univ.image e).card ≤ _))
        · push Not at hfull
          obtain ⟨u, hu_J, hu_orth⟩ := hfull
          left
          let e' : Fin (r + 1) → V := Fin.snoc e u
          refine ⟨e', fun i ↦ Fin.lastCases (by simpa [e'] using hu_J)
            (fun j ↦ by simpa [e'] using he_J j) i, fun i ↦ ?_⟩
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · have hset : e' '' {k : Fin (r + 1) | k.val < (Fin.last r).val} = Set.range e := by
              ext v; constructor
              · rintro ⟨k, hk, rfl⟩
                have hkr : k.val < r := hk
                exact ⟨⟨k.val, hkr⟩, by simp [e', Fin.snoc, hkr]; rfl⟩
              · rintro ⟨j, rfl⟩
                exact ⟨j.castSucc, j.isLt, by simp [e']⟩
            simpa [e', W, hset] using hu_orth
          · have hset : e' '' {k : Fin (r + 1) | k.val < (j.castSucc).val} =
                e '' {k : Fin r | k.val < j.val} := by
              ext v; constructor
              · rintro ⟨k, hk, rfl⟩
                have hkr : k.val < r := lt_trans hk j.isLt
                exact ⟨⟨k.val, hkr⟩, hk, by simp [e', Fin.snoc, hkr]; rfl⟩
              · rintro ⟨k, hk, rfl⟩
                exact ⟨k.castSucc, hk, by simp [e']⟩
            simpa [e', hset] using he_orth j
      · right
        exact ⟨r', W, Nat.lt_succ_of_lt hr', hW, hW_lt⟩
  rcases hrec n with ⟨e, he_J, he_orth⟩ | ⟨r', W, hr', hW, hW_lt⟩
  · exact Or.inl ⟨e, he_J, he_orth⟩
  · exact Or.inr ⟨W, hW.trans (Nat.le_pred_of_lt hr'), hW_lt⟩

end ConeLinearAlgebra

/-! ### Part 3: Cone-Speed Curve Families, Exhaustion, and Secant Restriction -/

section ConeSpeedExhaustion

/-- Closed cone of `[1, M]`-bi-Lipschitz curve fragments in `K` whose `f`-secants lie in
`albertiCone e σ` with directional speed at least `δ_spd` along `e`. -/
def coneSpeedCurves {K : Type*} [MetricSpace K] {m : ℕ}
    (f : K → EuclideanSpace ℝ (Fin m)) (M Lmax : ℝ)
    (e : EuclideanSpace ℝ (Fin m)) (σ δ_spd : ℝ) : Set (BoundedBiLipCurve K M Lmax) :=
  {γ | (∀ a b : γ.dom, (a : ℝ) ≤ (b : ℝ) →
      f (γ.toFun b) - f (γ.toFun a) ∈ albertiCone e σ) ∧
    (∀ a b : γ.dom, (a : ℝ) ≤ (b : ℝ) →
      δ_spd * ((b : ℝ) - (a : ℝ)) ≤ ⟪f (γ.toFun b) - f (γ.toFun a), e⟫_ℝ)}

/-- Definitional unfolding of `MeasureTheory.coneSpeedCurves`. -/
theorem coneSpeedCurves_def {K : Type*} [MetricSpace K] {m : ℕ}
    (f : K → EuclideanSpace ℝ (Fin m)) (M Lmax : ℝ)
    (e : EuclideanSpace ℝ (Fin m)) (σ δ_spd : ℝ) :
    coneSpeedCurves f M Lmax e σ δ_spd =
      {γ | (∀ a b : γ.dom, (a : ℝ) ≤ (b : ℝ) →
          f (γ.toFun b) - f (γ.toFun a) ∈ albertiCone e σ) ∧
        (∀ a b : γ.dom, (a : ℝ) ≤ (b : ℝ) →
          δ_spd * ((b : ℝ) - (a : ℝ)) ≤ ⟪f (γ.toFun b) - f (γ.toFun a), e⟫_ℝ)} :=
  rfl

/-- Membership characterization for `MeasureTheory.coneSpeedCurves`. -/
@[simp]
theorem mem_coneSpeedCurves_iff {K : Type*} [MetricSpace K] {m : ℕ}
    {f : K → EuclideanSpace ℝ (Fin m)} {M Lmax : ℝ}
    {e : EuclideanSpace ℝ (Fin m)} {σ δ_spd : ℝ} {γ : BoundedBiLipCurve K M Lmax} :
    γ ∈ coneSpeedCurves f M Lmax e σ δ_spd ↔
      (∀ a b : γ.dom, (a : ℝ) ≤ (b : ℝ) →
        f (γ.toFun b) - f (γ.toFun a) ∈ albertiCone e σ) ∧
      (∀ a b : γ.dom, (a : ℝ) ≤ (b : ℝ) →
        δ_spd * ((b : ℝ) - (a : ℝ)) ≤ ⟪f (γ.toFun b) - f (γ.toFun a), e⟫_ℝ) :=
  Iff.rfl

/-- `coneSpeedCurves f M Lmax e σ δ_spd` is closed in `BoundedBiLipCurve K M Lmax` whenever `f`
is continuous. -/
theorem isClosed_coneSpeedCurves {K : Type*} [MetricSpace K] {m : ℕ}
    {f : K → EuclideanSpace ℝ (Fin m)} (hf : Continuous f) (M Lmax : ℝ)
    (e : EuclideanSpace ℝ (Fin m)) (σ δ_spd : ℝ) :
    IsClosed (coneSpeedCurves f M Lmax e σ δ_spd) := by
  have heq : coneSpeedCurves f M Lmax e σ δ_spd =
      {γ : BoundedBiLipCurve K M Lmax | ∀ a b : γ.dom, (a : ℝ) ≤ (b : ℝ) →
          f (γ.toFun b) - f (γ.toFun a) ∈ albertiCone e σ} ∩
      {γ : BoundedBiLipCurve K M Lmax | ∀ a b : γ.dom, (a : ℝ) ≤ (b : ℝ) →
          δ_spd * ((b : ℝ) - (a : ℝ)) ≤ ⟪f (γ.toFun b) - f (γ.toFun a), e⟫_ℝ} := rfl
  rw [heq]
  refine IsClosed.inter ?_ (BoundedBiLipCurve.isClosed_directionalSpeed hf e δ_spd)
  refine IsSeqClosed.isClosed fun seq γ hseq htend a b hab ↦ ?_
  let δ (k : ℕ) : ℝ := dist γ (seq k) + 1 / ((k : ℝ) + 1)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    dsimp only [δ]
    simpa using (tendsto_iff_dist_tendsto_zero.mp htend |>.congr fun k ↦
      by rw [dist_comm]).add tendsto_one_div_add_atTop_nhds_zero_nat
  choose sa hsa_t hsa_x using fun k ↦
    (seq k).exists_graph_coord_lt (lt_add_of_le_of_pos le_rfl (by positivity :
      (0 : ℝ) < 1 / ((k : ℝ) + 1))) a
  choose sb hsb_t hsb_x using fun k ↦
    (seq k).exists_graph_coord_lt (lt_add_of_le_of_pos le_rfl (by positivity :
      (0 : ℝ) < 1 / ((k : ℝ) + 1))) b
  have hsa_tend : Tendsto (fun k ↦ (sa k : ℝ)) atTop (𝓝 (a : ℝ)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ by simpa [δ, Real.dist_eq, abs_sub_comm] using (hsa_t k).le) hδ_tend
  have hsb_tend : Tendsto (fun k ↦ (sb k : ℝ)) atTop (𝓝 (b : ℝ)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ by simpa [δ, Real.dist_eq, abs_sub_comm] using (hsb_t k).le) hδ_tend
  have hfa : Tendsto (fun k ↦ f ((seq k).toFun (sa k))) atTop (𝓝 (f (γ.toFun a))) :=
    hf.continuousAt.tendsto.comp <| tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ by rw [dist_comm]; exact (hsa_x k).le) hδ_tend
  have hfb : Tendsto (fun k ↦ f ((seq k).toFun (sb k))) atTop (𝓝 (f (γ.toFun b))) :=
    hf.continuousAt.tendsto.comp <| tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ by rw [dist_comm]; exact (hsb_x k).le) hδ_tend
  rcases hab.eq_or_lt with heq | hlt
  · have hab' : a = b := Subtype.ext heq; subst hab'; simp [mem_albertiCone_iff]
  · have hev : ∀ᶠ k in atTop, (sa k : ℝ) ≤ (sb k : ℝ) :=
      ((hsb_tend.sub hsa_tend).eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).mono fun _ hk ↦
        (sub_pos.mp hk).le
    exact (isClosed_albertiCone e σ).mem_of_tendsto (hfb.sub hfa)
      (hev.mono fun k hk ↦ hseq k (sa k) (sb k) hk)

/-- Length-free countable Hahn–Banach exhaustion for a single closed cone `Γ₀`: for any finite Borel
measure `μ` on compact `K`, closed `Γ₀ ⊆ BoundedBiLipCurve K M Lmax`, and `τ > 0`, `K` splits into a
countable pairwise-disjoint family `D : ℕ → Set K` of measurable sets (each positive-measure `D k`
carrying a `Γ₀`-supported `BoundedBiLipAlbertiRep`) and a compact set `F ⊆ K \ ⋃ k, D k` with
`μ ((K \ ⋃ k, D k) \ F) < ENNReal.ofReal τ` containing no positive-length curve `γ ∈ Γ₀`. -/
theorem exists_disjoint_alberti_exhaustion_and_compact_avoidance {K : Type*} [MetricSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    {M Lmax : ℝ} (Γ₀ : Set (BoundedBiLipCurve K M Lmax)) (hΓ₀ : IsClosed Γ₀)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (D : ℕ → Set K) (F : Set K),
      (∀ k, MeasurableSet (D k)) ∧ Pairwise (Disjoint on D) ∧
      (∀ k, 0 < μ (D k) →
        ∃ 𝒜 : BoundedBiLipAlbertiRep μ (D k) M Lmax, ∀ᵐ γ ∂𝒜.prob, γ ∈ Γ₀) ∧
      IsCompact F ∧ Disjoint (⋃ k, D k) F ∧
      μ ((univ \ ⋃ k, D k) \ F) < ENNReal.ofReal τ ∧
      ∀ γ ∈ Γ₀, γ.image ⊆ F → volume γ.dom = 0 := by
  classical
  let HasRep : Set K → Prop := fun A ↦
    MeasurableSet A ∧ 0 < μ A ∧ ∃ 𝒜 : BoundedBiLipAlbertiRep μ A M Lmax, ∀ᵐ γ ∂𝒜.prob, γ ∈ Γ₀
  let step : Set K → Set K := fun R ↦
    let S : Set ℝ := (fun A ↦ (μ A).toReal) '' {A : Set K | A ⊆ R ∧ HasRep A}
    if h : ∃ A : Set K, A ⊆ R ∧ HasRep A ∧ sSup S / 2 < (μ A).toReal then h.choose else ∅
  have hstep_sub : ∀ R, step R ⊆ R := fun R ↦ by
    dsimp only [step]; split_ifs with h <;> [exact h.choose_spec.1; exact empty_subset R]
  have hstep_meas : ∀ R, MeasurableSet (step R) := fun R ↦ by
    dsimp only [step]; split_ifs with h <;> [exact h.choose_spec.2.1.1; exact MeasurableSet.empty]
  let seq : ℕ → Set K := Nat.rec univ fun _ R ↦ R \ step R
  let D : ℕ → Set K := fun k ↦ step (seq k)
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦ hstep_meas (seq k)
  have hseq_anti : Antitone seq := antitone_nat_of_succ_le fun _ ↦ sdiff_subset
  have hD_disj : Pairwise (Disjoint on D) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact disjoint_left.mpr fun x hxi hxj ↦
        (hseq_anti (Nat.succ_le_of_lt hlt) (hstep_sub (seq j) hxj)).2 hxi
    · exact (disjoint_left.mpr fun x hxj hxi ↦
        (hseq_anti (Nat.succ_le_of_lt hgt) (hstep_sub (seq i) hxi)).2 hxj).symm
  have hD_rep : ∀ k, 0 < μ (D k) →
      ∃ 𝒜 : BoundedBiLipAlbertiRep μ (D k) M Lmax, ∀ᵐ γ ∂𝒜.prob, γ ∈ Γ₀ := fun k hpos ↦ by
    have hex : ∃ A : Set K, A ⊆ seq k ∧ HasRep A ∧
        sSup ((fun A ↦ (μ A).toReal) '' {A : Set K | A ⊆ seq k ∧ HasRep A}) / 2 <
          (μ A).toReal := by
      by_contra h; dsimp only [D, step] at hpos; split_ifs at hpos; simp at hpos
    have hD_eq : D k = hex.choose := by dsimp only [D, step]; simp only [hex, ↓reduceDIte]
    rw [hD_eq]; exact hex.choose_spec.2.1.2.2
  let E_rem : Set K := univ \ ⋃ k, D k
  have hE_rem_meas : MeasurableSet E_rem := MeasurableSet.univ.diff (.iUnion hD_meas)
  have hE_rem_sub : ∀ k, E_rem ⊆ seq k := fun k ↦ by
    induction k with
    | zero => exact sdiff_subset
    | succ k ih => exact fun x hx ↦ ⟨ih hx, fun hxk ↦ hx.2 (mem_iUnion.mpr ⟨k, hxk⟩)⟩
  have htsum_ne_top : (∑' k : ℕ, μ (D k)) ≠ ⊤ :=
    measure_iUnion hD_disj hD_meas ▸ measure_ne_top μ _
  have hD_tend : Tendsto (fun k ↦ (μ (D k)).toReal) atTop (𝓝 0) :=
    (ENNReal.summable_toReal htsum_ne_top).tendsto_atTop_zero
  have hno_rem : ∀ (C : Set K) (𝒜 : BoundedBiLipAlbertiRep (μ.restrict E_rem) C M Lmax),
      MeasurableSet C → 0 < (μ.restrict E_rem) C → ¬ (∀ᵐ γ ∂𝒜.prob, γ ∈ Γ₀) := by
    intro C 𝒜 hC_meas hC_pos hC_Γ
    let C' : Set K := C ∩ E_rem
    have hC'_meas : MeasurableSet C' := hC_meas.inter hE_rem_meas
    have hC'_pos : 0 < μ C' := by rwa [Measure.restrict_apply hC_meas] at hC_pos
    let 𝒜' : BoundedBiLipAlbertiRep μ C' M Lmax :=
      { prob := 𝒜.prob, isProbabilityMeasure_prob := 𝒜.isProbabilityMeasure_prob
        slice := 𝒜.slice, absolutelyContinuous_slice := 𝒜.absolutelyContinuous_slice
        measurable_slice_apply := 𝒜.measurable_slice_apply
        lintegral_slice_eq := fun B hB ↦ by
          rw [𝒜.lintegral_slice_eq B hB, Measure.restrict_apply (hC_meas.inter hB)]
          congr 1; ext x; exact ⟨fun ⟨⟨hxC, hxB⟩, hxE⟩ ↦ ⟨⟨hxC, hxE⟩, hxB⟩,
            fun ⟨⟨hxC, hxE⟩, hxB⟩ ↦ ⟨⟨hxC, hxB⟩, hxE⟩⟩ }
    have hC'_rep : HasRep C' := ⟨hC'_meas, hC'_pos, 𝒜', hC_Γ⟩
    have hC'_real : 0 < (μ C').toReal := ENNReal.toReal_pos hC'_pos.ne' (measure_ne_top μ C')
    have hD_ge : ∀ k, (μ C').toReal / 2 ≤ (μ (D k)).toReal := fun k ↦ by
      have hsub_k : C' ⊆ seq k := inter_subset_right.trans (hE_rem_sub k)
      let Sk : Set ℝ := (fun A ↦ (μ A).toReal) '' {A : Set K | A ⊆ seq k ∧ HasRep A}
      have hSk_bdd : BddAbove Sk := ⟨(μ univ).toReal, by
        rintro _ ⟨A, -, rfl⟩
        exact ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ A))⟩
      have hmem : (μ C').toReal ∈ Sk := ⟨C', ⟨hsub_k, hC'_rep⟩, rfl⟩
      have hsSup_ge : (μ C').toReal ≤ sSup Sk := le_csSup hSk_bdd hmem
      have hex_k : ∃ A : Set K, A ⊆ seq k ∧ HasRep A ∧ sSup Sk / 2 < (μ A).toReal := by
        obtain ⟨y, ⟨A, hA, rfl⟩, hy⟩ :=
          exists_lt_of_lt_csSup ⟨_, hmem⟩ (half_lt_self (hC'_real.trans_le hsSup_ge))
        exact ⟨A, hA.1, hA.2, hy⟩
      have hval : sSup Sk / 2 < (μ (D k)).toReal := by
        have hDk : D k = hex_k.choose := by dsimp only [D, step]; simp only [Sk, hex_k, ↓reduceDIte]
        rw [hDk]; exact hex_k.choose_spec.2.2
      linarith
    linarith [ge_of_tendsto' hD_tend hD_ge]
  let τ' : ℝ := min τ 1
  have hτ' : 0 < τ' := lt_min hτ zero_lt_one
  have hτ2 : (0 : ℝ≥0∞) < ENNReal.ofReal (τ' / 2) := ENNReal.ofReal_pos.mpr (half_pos hτ')
  obtain ⟨H, hH_sub, hH_comp, _, hH_diff⟩ :=
    hE_rem_meas.exists_isCompact_isClosed_sdiff_lt (measure_ne_top μ E_rem) hτ2.ne'
  have hstep_q : ∀ q : ℕ, ∃ F₀ : Set K,
      IsCompact F₀ ∧ (μ.restrict H) F₀ᶜ < ENNReal.ofReal (τ' * (2 : ℝ)⁻¹ ^ (q + 3)) ∧
      ∀ γ ∈ Γ₀, γ.image ⊆ F₀ → volume γ.dom < (((2 : ℝ≥0) ^ q : ℝ≥0) : ℝ≥0∞)⁻¹ := fun q ↦ by
    rcases hahnBanach_alberti_dichotomy (μ.restrict H) M Lmax Γ₀ hΓ₀ ((2 : ℝ≥0) ^ q)
        (Mwt := (2 : ℝ) ^ (q + 3) / τ') (div_pos (by positivity) hτ') with
      ⟨A, 𝒜, hA_meas, hA_pos, hA_Γ⟩ | ⟨F₀, hF₀_comp, hF₀_meas, hF₀_no⟩
    · exfalso
      have hAH_pos : 0 < (μ.restrict E_rem) (A ∩ H) := by
        rw [Measure.restrict_apply (hA_meas.inter hH_comp.measurableSet),
          inter_assoc, inter_eq_self_of_subset_left hH_sub]
        rwa [Measure.restrict_apply hA_meas] at hA_pos
      let 𝒜_rem : BoundedBiLipAlbertiRep (μ.restrict E_rem) (A ∩ H) M Lmax :=
        { prob := 𝒜.prob, isProbabilityMeasure_prob := 𝒜.isProbabilityMeasure_prob
          slice := 𝒜.slice, absolutelyContinuous_slice := 𝒜.absolutelyContinuous_slice
          measurable_slice_apply := 𝒜.measurable_slice_apply
          lintegral_slice_eq := fun B hB ↦ by
            rw [𝒜.lintegral_slice_eq B hB, Measure.restrict_apply (hA_meas.inter hB),
              Measure.restrict_apply ((hA_meas.inter hH_comp.measurableSet).inter hB)]
            congr 1; ext x; simp only [mem_inter_iff]
            exact ⟨fun ⟨⟨hxA, hxB⟩, hxH⟩ ↦ ⟨⟨⟨hxA, hxH⟩, hxB⟩, hH_sub hxH⟩,
              fun ⟨⟨⟨hxA, hxH⟩, hxB⟩, _⟩ ↦ ⟨⟨hxA, hxB⟩, hxH⟩⟩ }
      exact hno_rem (A ∩ H) 𝒜_rem (hA_meas.inter hH_comp.measurableSet) hAH_pos hA_Γ
    · rw [inv_div, div_eq_mul_inv, ← inv_pow] at hF₀_meas
      exact ⟨F₀, hF₀_comp, hF₀_meas, hF₀_no⟩
  choose F₀ hF₀_comp hF₀_meas hF₀_no using hstep_q
  let F : Set K := H ∩ ⋂ q : ℕ, F₀ q
  have hF_comp : IsCompact F :=
    hH_comp.inter ((hF₀_comp 0).of_isClosed_subset
      (isClosed_iInter fun q ↦ (hF₀_comp q).isClosed) (iInter_subset _ 0))
  have hF_disj : Disjoint (⋃ k, D k) F := disjoint_left.mpr fun x hxD hxF ↦ (hH_sub hxF.1).2 hxD
  have hF_err : μ (E_rem \ F) < ENNReal.ofReal τ := by
    have hsub : E_rem \ F ⊆ (E_rem \ H) ∪ ⋃ q : ℕ, (F₀ q)ᶜ ∩ H := fun x ⟨hxE, hxF⟩ ↦ by
      by_cases hxH : x ∈ H
      · have hnot : ¬ ∀ q, x ∈ F₀ q := fun hall ↦ hxF ⟨hxH, mem_iInter.mpr hall⟩
        push Not at hnot; obtain ⟨q, hxq⟩ := hnot
        exact Or.inr (mem_iUnion.mpr ⟨q, hxq, hxH⟩)
      · exact Or.inl ⟨hxE, hxH⟩
    have h_sum : Summable fun q : ℕ ↦ τ' * (2 : ℝ)⁻¹ ^ (q + 3) := by
      simp_rw [pow_add]
      exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _).mul_left _
    have h_tsum : (∑' q : ℕ, τ' * (2 : ℝ)⁻¹ ^ (q + 3)) = τ' / 4 := by
      have hg : (∑' q : ℕ, (2 : ℝ)⁻¹ ^ (q + 3)) = 1 / 4 := by
        simp_rw [pow_add]
        rw [tsum_mul_right, show (∑' q : ℕ, (2 : ℝ)⁻¹ ^ q) = 2 by
          simpa [one_div] using tsum_geometric_two]
        norm_num
      rw [tsum_mul_left, hg]; ring
    have hHF₀ : μ (⋃ q : ℕ, (F₀ q)ᶜ ∩ H) ≤ ENNReal.ofReal (τ' / 4) := by
      calc μ (⋃ q : ℕ, (F₀ q)ᶜ ∩ H) ≤ ∑' q : ℕ, μ ((F₀ q)ᶜ ∩ H) := measure_iUnion_le _
        _ ≤ ∑' q : ℕ, ENNReal.ofReal (τ' * (2 : ℝ)⁻¹ ^ (q + 3)) := tsum_le_tsum fun q ↦ by
            rw [← Measure.restrict_apply (hF₀_comp q).isClosed.measurableSet.compl]
            exact (hF₀_meas q).le
        _ = ENNReal.ofReal (τ' / 4) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h_sum, h_tsum]
    calc μ (E_rem \ F) ≤ μ (E_rem \ H) + μ (⋃ q : ℕ, (F₀ q)ᶜ ∩ H) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ < ENNReal.ofReal (τ' / 2) + ENNReal.ofReal (τ' / 4) :=
          ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ _) hH_diff hHF₀
      _ = ENNReal.ofReal (3 * τ' / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ < ENNReal.ofReal τ := (ENNReal.ofReal_lt_ofReal_iff hτ).mpr (by linarith [min_le_left τ 1])
  refine ⟨D, F, hD_meas, hD_disj, hD_rep, hF_comp, hF_disj, hF_err, fun γ hγ hγF ↦ ?_⟩
  by_contra hne
  have hvol_pos : 0 < volume γ.dom := pos_iff_ne_zero.mpr hne
  have hvol_top : volume γ.dom < ⊤ :=
    (measure_mono γ.dom_subset).trans_lt isCompact_Icc.measure_lt_top
  have hreal_pos : 0 < (volume γ.dom).toReal := ENNReal.toReal_pos hvol_pos.ne' hvol_top.ne
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (volume γ.dom).toReal⁻¹ (by norm_num : (1 : ℝ) < 2)
  have hge : (((2 : ℝ≥0) ^ q : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ volume γ.dom := by
    rw [← ENNReal.ofReal_toReal hvol_top.ne,
      show (((2 : ℝ≥0) ^ q : ℝ≥0) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ q)⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.coe_pow, ENNReal.coe_ofNat]]
    exact ENNReal.ofReal_le_ofReal (by simpa using inv_anti₀ (inv_pos.mpr hreal_pos) hq.le)
  exact (hF₀_no q γ hγ (hγF.trans (inter_subset_right.trans (iInter_subset F₀ q)))).not_ge hge

/-- **Secant curve restriction lemma**: given a `1`-Lipschitz map `f₀ : K → ℝ^m`, `0 < β ≤ 1`,
narrow cone width `σ₀ ∈ (0, 1/2)`, a `δ_net`-net `E_net` of the unit sphere `sphere 0 1 ⊆ ℝ^m`
with `δ_net > 0` small relative to `σ₀^2` and `β`, a subspace `W ≤ ℝ^m`, a unit vector `v ∈ Wᗮ`,
and a `[1, 1/β]`-bi-Lipschitz curve fragment `γ` in `K` with `0 < volume γ.dom` and
`∀ a ≤ b, β * (b - a) ≤ ⟪f₀ (γ b) - f₀ (γ a), v⟫_ℝ`, restricting `γ.dom` to a positive-measure
compact subset produces a `[1, 1/β]`-bi-Lipschitz curve fragment `γ'` with `γ'.image ⊆ γ.image`,
`0 < volume γ'.dom`, `γ' ∈ coneSpeedCurves f₀ (1 / β) Lmax e σ₀ (β / 2)` for some `e ∈ E_net`
satisfying `β ^ 2 / 2 ≤ ‖Wᗮ.starProjection e‖`. -/
theorem exists_subcurve_in_coneSpeedCurves_of_directionalSpeed {K : Type*} [MetricSpace K]
    {m : ℕ} {f₀ : K → EuclideanSpace ℝ (Fin m)} (hf₀ : LipschitzWith 1 f₀)
    {β Lmax σ₀ δ_net : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ₀ : 0 < σ₀) (hσ₀_lt : σ₀ < 1 / 2) (hδ_net : 0 < δ_net)
    (hδ_small : δ_net ≤ min (β ^ 2 / 2) (σ₀ ^ 2 / 8))
    {E_net : Finset (EuclideanSpace ℝ (Fin m))}
    (hE_unit : ∀ e ∈ E_net, ‖e‖ = 1)
    (hE_cov : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ⊆ ⋃ e ∈ E_net, ball e δ_net)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin m))} {v : EuclideanSpace ℝ (Fin m)}
    (hv_unit : ‖v‖ = 1) (hv_mem : v ∈ Wᗮ)
    (γ : BoundedBiLipCurve K (1 / β) Lmax) (hvol : 0 < volume γ.dom)
    (hspd : ∀ a b : γ.dom, (a : ℝ) ≤ (b : ℝ) →
      β * ((b : ℝ) - (a : ℝ)) ≤ ⟪f₀ (γ.toFun b) - f₀ (γ.toFun a), v⟫_ℝ) :
    ∃ (e : EuclideanSpace ℝ (Fin m)) (γ' : BoundedBiLipCurve K (1 / β) Lmax),
      e ∈ E_net ∧ β ^ 2 / 2 ≤ ‖Wᗮ.starProjection e‖ ∧
      γ'.image ⊆ γ.image ∧ 0 < volume γ'.dom ∧
      γ' ∈ coneSpeedCurves f₀ (1 / β) Lmax e σ₀ (β / 2) := by
  classical
  let ρ : ℝ := β * (σ₀ ^ 2 / 8)
  have hρ_pos : 0 < ρ := by positivity
  let S_cone : Set (EuclideanSpace ℝ (Fin m)) :=
    {w | w ∈ albertiCone v 2 ∧ β ≤ ⟪w, v⟫_ℝ ∧ ‖w‖ ≤ (1 : ℝ) * max 0 (1 / β)}
  have hslice_comp : IsCompact S_cone := by
    have hcl : IsClosed (albertiCone v 2 ∩
        ({w : EuclideanSpace ℝ (Fin m) | β ≤ ⟪w, v⟫_ℝ} ∩ {w | ‖w‖ ≤ (1 : ℝ) * max 0 (1 / β)})) :=
      (isClosed_albertiCone v 2).inter ((isClosed_le continuous_const
        (continuous_id.inner continuous_const)).inter
          (isClosed_le continuous_norm continuous_const))
    have heq : S_cone = albertiCone v 2 ∩
        ({w | β ≤ ⟪w, v⟫_ℝ} ∩ {w | ‖w‖ ≤ (1 : ℝ) * max 0 (1 / β)}) := by
      ext w; exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [heq]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) ((1 : ℝ) * max 0 (1 / β)))
      |>.of_isClosed_subset hcl fun _ hw ↦ by simpa [mem_closedBall, dist_zero_right] using hw.2.2
  obtain ⟨W_set, hW_sub_set, hW_fin, hW_cov_set⟩ :=
    hslice_comp.elim_finite_subcover_image (fun w _ ↦ isOpen_ball (x := w) (ε := ρ / 2))
      fun w hw ↦ mem_biUnion hw (mem_ball_self (half_pos hρ_pos))
  let W_net : Finset (EuclideanSpace ℝ (Fin m)) := hW_fin.toFinset
  have hW_sub : ∀ w ∈ W_net, w ∈ S_cone := fun w hw ↦ hW_sub_set (hW_fin.mem_toFinset.mp hw)
  have hW_cov : S_cone ⊆ ⋃ w ∈ W_net, ball w (ρ / 2) := by simpa [W_net] using hW_cov_set
  have hcone_triv : ∀ a b : γ.dom, (a : ℝ) ≤ (b : ℝ) →
      f₀ (γ.toFun b) - f₀ (γ.toFun a) ∈ albertiCone v 2 := fun a b hab ↦ by
    rw [mem_albertiCone_iff]
    have h0 : 0 ≤ ⟪f₀ (γ.toFun b) - f₀ (γ.toFun a), v⟫_ℝ :=
      le_trans (mul_nonneg hβ0.le (sub_nonneg.mpr hab)) (hspd a b hab)
    nlinarith [norm_nonneg (f₀ (γ.toFun b) - f₀ (γ.toFun a))]
  have hae := ae_mem_iUnion_secantLocus hf₀ γ hcone_triv hspd hρ_pos hW_cov
  let S_pair (w : EuclideanSpace ℝ (Fin m)) (k : ℕ) : Set ℝ :=
    {t : ℝ | (γ, t) ∈ secantLocus f₀ (1 / β) Lmax w ρ k}
  have hS_closed : ∀ w k, IsClosed (S_pair w k) := fun w k ↦
    (isClosed_secantLocus hf₀.continuous (1 / β) Lmax w ρ k).preimage
      (continuous_const.prodMk continuous_id)
  have hS_sub : ∀ w k, S_pair w k ⊆ γ.dom := fun _ _ _ ht ↦ ht.1
  have hpos_pair : ∃ w ∈ W_net, ∃ k : ℕ, 0 < volume (S_pair w k) := by
    by_contra! hzero
    have hnull : volume (⋃ w ∈ W_net, ⋃ k : ℕ, S_pair w k) = 0 :=
      nonpos_iff_eq_zero.mp <| (measure_biUnion_finset_le W_net _).trans_eq <|
        Finset.sum_eq_zero fun w hw ↦
          measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hzero w hw k)
    rw [ae_restrict_iff' γ.dom_isCompact.isClosed.measurableSet] at hae
    have hbad_null : volume {t | t ∈ γ.dom ∧ ¬ ∃ (w : EuclideanSpace ℝ (Fin m)) (k : ℕ),
        w ∈ W_net ∧ (γ, t) ∈ secantLocus f₀ (1 / β) Lmax w ρ k} = 0 := by
      simpa [not_imp] using ae_iff.mp hae
    have hdom_cov : γ.dom ⊆
        {t | t ∈ γ.dom ∧ ¬ ∃ (w : EuclideanSpace ℝ (Fin m)) (k : ℕ),
          w ∈ W_net ∧ (γ, t) ∈ secantLocus f₀ (1 / β) Lmax w ρ k} ∪
        (⋃ w ∈ W_net, ⋃ k : ℕ, S_pair w k) := fun t ht ↦ by
      by_cases h : ∃ (w : EuclideanSpace ℝ (Fin m)) (k : ℕ),
          w ∈ W_net ∧ (γ, t) ∈ secantLocus f₀ (1 / β) Lmax w ρ k
      · rcases h with ⟨w, k, hw, htk⟩
        exact Or.inr (mem_biUnion hw (mem_iUnion.mpr ⟨k, htk⟩))
      · exact Or.inl ⟨ht, h⟩
    exact hvol.ne' (measure_mono_null hdom_cov (measure_union_null hbad_null hnull))
  obtain ⟨w, hw_mem, k, hk_pos⟩ := hpos_pair
  have hw_slice := hW_sub w hw_mem
  have hw_in : β ≤ ⟪w, v⟫_ℝ := hw_slice.2.1
  have hw_ub : ‖w‖ ≤ 1 / β := by
    have h1 := hw_slice.2.2; rwa [one_mul, max_eq_right (by positivity)] at h1
  have hw_lb : β ≤ ‖w‖ := hw_in.trans
    ((real_inner_le_norm w v).trans_eq (by rw [hv_unit, mul_one]))
  have hw_pos : 0 < ‖w‖ := hβ0.trans_le hw_lb
  let what : EuclideanSpace ℝ (Fin m) := ‖w‖⁻¹ • w
  have hwhat_sphere : what ∈ sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    rw [mem_sphere_zero_iff_norm]; dsimp only [what]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  obtain ⟨e, he_mem, he_ball⟩ := mem_iUnion₂.mp (hE_cov hwhat_sphere)
  have he_dist : ‖what - e‖ < δ_net := by simpa [dist_eq_norm] using mem_ball.mp he_ball
  have he_unit := hE_unit e he_mem
  have hwe_in : (1 - δ_net) * ‖w‖ ≤ ⟪w, e⟫_ℝ := by
    have hwhat_e : 1 - δ_net ≤ ⟪what, e⟫_ℝ := by
      have h1 : ‖what - e‖ ≤ 1 + 1 :=
        (norm_sub_le what e).trans_eq (by rw [mem_sphere_zero_iff_norm.mp hwhat_sphere, he_unit])
      have hsq : ‖what - e‖ ^ 2 = 2 - 2 * ⟪what, e⟫_ℝ := by
        rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp hwhat_sphere, he_unit]; ring
      nlinarith [he_dist.le, norm_nonneg (what - e)]
    have hmul := mul_le_mul_of_nonneg_right hwhat_e hw_pos.le
    have h2 : ⟪what, e⟫_ℝ * ‖w‖ = ⟪w, e⟫_ℝ := by
      dsimp only [what]
      rw [real_inner_smul_left, mul_comm, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
    rwa [h2] at hmul
  have he_orth : β ^ 2 / 2 ≤ ‖Wᗮ.starProjection e‖ := by
    have hwhat_orth : β ^ 2 ≤ ‖Wᗮ.starProjection what‖ := by
      have hin : ⟪Wᗮ.starProjection what, v⟫_ℝ = ⟪what, v⟫_ℝ := by
        have hsub := Wᗮ.starProjection_inner_eq_zero what v hv_mem
        rw [inner_sub_left, sub_eq_zero] at hsub; exact hsub.symm
      have hcs : ⟪what, v⟫_ℝ ≤ ‖Wᗮ.starProjection what‖ :=
        hin ▸ (real_inner_le_norm _ v).trans_eq (by rw [hv_unit, mul_one])
      have hge : β ^ 2 ≤ ⟪what, v⟫_ℝ := by
        dsimp only [what]; rw [real_inner_smul_left]
        have hinv : β ≤ ‖w‖⁻¹ := by rw [le_inv_comm₀ hβ0 hw_pos]; simpa [one_div] using hw_ub
        nlinarith [mul_le_mul hinv hw_in hβ0.le (inv_nonneg.mpr hw_pos.le)]
      exact hge.trans hcs
    have hdiff_orth : ‖Wᗮ.starProjection what - Wᗮ.starProjection e‖ ≤ δ_net := by
      rw [← map_sub]; exact (Submodule.norm_starProjection_apply_le Wᗮ (what - e)).trans he_dist.le
    have htri := norm_le_norm_sub_add (Wᗮ.starProjection what) (Wᗮ.starProjection e)
    linarith [hδ_small.trans (min_le_left _ _)]
  let step : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have hstep_pos : 0 < step := by positivity
  have hstep_lt : step < 1 / ((k : ℝ) + 1) :=
    div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
  have hex_int : ∃ j : ℕ,
      0 < volume (S_pair w k ∩ Icc ((j : ℝ) * step) (((j : ℝ) + 1) * step)) := by
    by_contra! hzero
    have hcov : S_pair w k ⊆ ⋃ j : ℕ, S_pair w k ∩ Icc ((j : ℝ) * step) (((j : ℝ) + 1) * step) := by
      intro t ht
      have ht0 : 0 ≤ t := (γ.dom_subset (hS_sub w k ht)).1
      refine mem_iUnion.mpr ⟨Nat.floor (t / step), ht, ?_, ?_⟩
      · exact (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg ht0 hstep_pos.le))
      · exact (div_le_iff₀ hstep_pos).mp (Nat.lt_floor_add_one (t / step)).le
    exact hk_pos.ne' (measure_mono_null hcov (measure_iUnion_null fun j ↦
      nonpos_iff_eq_zero.mp (hzero j)))
  obtain ⟨j, hj_pos⟩ := hex_int
  let D' : Set ℝ := S_pair w k ∩ Icc ((j : ℝ) * step) (((j : ℝ) + 1) * step)
  have hD'_comp : IsCompact D' :=
    isCompact_Icc.of_isClosed_subset ((hS_closed w k).inter isClosed_Icc) inter_subset_right
  have hD'_ne : D'.Nonempty := ne_empty_iff_nonempty.mp fun h ↦ by simp [D', h] at hj_pos
  have hD'_sub_dom : D' ⊆ γ.dom := inter_subset_left.trans (hS_sub w k)
  let γ' : BoundedBiLipCurve K (1 / β) Lmax :=
    { dom := D', dom_nonempty := hD'_ne, dom_isCompact := hD'_comp
      dom_subset := hD'_sub_dom.trans γ.dom_subset
      toFun := fun t ↦ γ.toFun ⟨t.val, hD'_sub_dom t.property⟩
      dist_ge := fun s t ↦ γ.dist_ge ⟨s.val, hD'_sub_dom s.property⟩ ⟨t.val, hD'_sub_dom t.property⟩
      dist_le := fun s t ↦ γ.dist_le ⟨s.val, hD'_sub_dom s.property⟩ ⟨t.val, hD'_sub_dom
          t.property⟩ }
  have hγ'_img : γ'.image ⊆ γ.image := by
      rintro _ ⟨t, rfl⟩; exact ⟨⟨t.val, hD'_sub_dom t.property⟩, rfl⟩
  have hδ_σ : δ_net ≤ σ₀ ^ 2 / 8 := hδ_small.trans (min_le_right _ _)
  refine ⟨e, γ', he_mem, he_orth, hγ'_img, hj_pos, ?_, ?_⟩
  · intro a b hab
    rcases hab.eq_or_lt with heq | hlt
    · have hab' : a = b := Subtype.ext heq; subst hab'; simp [mem_albertiCone_iff]
    · have ha_sec : (γ, (a : ℝ)) ∈ secantLocus f₀ (1 / β) Lmax w ρ k := a.property.1
      have hba_lt : |(b : ℝ) - (a : ℝ)| < 1 / ((k : ℝ) + 1) := by
        rw [abs_of_pos (sub_pos.mpr hlt)]; linarith [a.property.2.1, a.property.2.2,
            b.property.2.1, b.property.2.2]
      have herr := ha_sec.2 (b : ℝ) (hD'_sub_dom b.property) hba_lt
      rw [γ.extendFun_apply (hD'_sub_dom b.property), γ.extendFun_apply (hD'_sub_dom a.property),
        abs_of_pos (sub_pos.mpr hlt)] at herr
      let u := f₀ (γ'.toFun b) - f₀ (γ'.toFun a)
      change ‖u - ((b : ℝ) - (a : ℝ)) • w‖ ≤ ρ * ((b : ℝ) - (a : ℝ)) at herr
      have hdt : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hlt
      have hu_ub : ‖u‖ ≤ (‖w‖ + ρ) * ((b : ℝ) - (a : ℝ)) := by
        have h1 := norm_le_norm_sub_add u (((b : ℝ) - (a : ℝ)) • w)
        rw [norm_smul, Real.norm_of_nonneg hdt.le] at h1; linarith
      have hu_in : ((1 - δ_net) * ‖w‖ - ρ) * ((b : ℝ) - (a : ℝ)) ≤ ⟪u, e⟫_ℝ := by
        have hdiff_in : |⟪u - ((b : ℝ) - (a : ℝ)) • w, e⟫_ℝ| ≤ ρ * ((b : ℝ) - (a : ℝ)) :=
          (abs_real_inner_le_norm _ e).trans (by rw [he_unit, mul_one]; exact herr)
        rw [inner_sub_left, real_inner_smul_left] at hdiff_in
        nlinarith [(abs_le.mp hdiff_in).1, mul_le_mul_of_nonneg_left hwe_in hdt.le]
      rw [mem_albertiCone_iff]
      have hρ_le : ρ ≤ (σ₀ ^ 2 / 8) * ‖w‖ := by
        dsimp only [ρ]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left hw_lb (by positivity)
      have hcoef : (1 - σ₀ ^ 2) * (‖w‖ + ρ) ≤ (1 - δ_net) * ‖w‖ - ρ := by
        nlinarith [hσ₀_lt, hσ₀, hw_pos]
      exact (mul_le_mul_of_nonneg_left hu_ub (by nlinarith [hσ₀_lt])).trans
        ((by ring_nf : (1 - σ₀ ^ 2) * ((‖w‖ + ρ) * ((b : ℝ) - (a : ℝ))) =
          ((1 - σ₀ ^ 2) * (‖w‖ + ρ)) * ((b : ℝ) - (a : ℝ))) ▸
          (mul_le_mul_of_nonneg_right hcoef hdt.le).trans hu_in)
  · intro a b hab
    rcases hab.eq_or_lt with heq | hlt
    · have hab' : a = b := Subtype.ext heq; subst hab'; simp
    · have ha_sec : (γ, (a : ℝ)) ∈ secantLocus f₀ (1 / β) Lmax w ρ k := a.property.1
      have hba_lt : |(b : ℝ) - (a : ℝ)| < 1 / ((k : ℝ) + 1) := by
        rw [abs_of_pos (sub_pos.mpr hlt)]; linarith [a.property.2.1, a.property.2.2,
            b.property.2.1, b.property.2.2]
      have herr := ha_sec.2 (b : ℝ) (hD'_sub_dom b.property) hba_lt
      rw [γ.extendFun_apply (hD'_sub_dom b.property), γ.extendFun_apply (hD'_sub_dom a.property),
        abs_of_pos (sub_pos.mpr hlt)] at herr
      let u := f₀ (γ'.toFun b) - f₀ (γ'.toFun a)
      change ‖u - ((b : ℝ) - (a : ℝ)) • w‖ ≤ ρ * ((b : ℝ) - (a : ℝ)) at herr
      have hdt : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hlt
      have hdiff_in : |⟪u - ((b : ℝ) - (a : ℝ)) • w, e⟫_ℝ| ≤ ρ * ((b : ℝ) - (a : ℝ)) :=
        (abs_real_inner_le_norm _ e).trans (by rw [he_unit, mul_one]; exact herr)
      rw [inner_sub_left, real_inner_smul_left] at hdiff_in
      have hcoef : β / 2 ≤ (1 - δ_net) * ‖w‖ - ρ := by
        have hσ2 : σ₀ ^ 2 ≤ 1 / 4 := by nlinarith [hσ₀, hσ₀_lt]
        have hw1 : (1 - δ_net) * β ≤ (1 - δ_net) * ‖w‖ :=
          mul_le_mul_of_nonneg_left hw_lb (by linarith)
        have hw2 : δ_net * β ≤ (σ₀ ^ 2 / 8) * β := mul_le_mul_of_nonneg_right hδ_σ hβ0.le
        have hσβ : (σ₀ ^ 2 / 4) * β ≤ (1 / 16) * β :=
          mul_le_mul_of_nonneg_right (by linarith) hβ0.le
        dsimp only [ρ]; linarith
      have hd1 := (abs_le.mp hdiff_in).1
      have hd2 := mul_le_mul_of_nonneg_left hwe_in hdt.le
      have hd3 := mul_le_mul_of_nonneg_right hcoef hdt.le
      linarith

end ConeSpeedExhaustion

/-! ### `[Nontrivial]` Witnesses for `coneSpeedCurves` -/

section Witnesses

/-- Positive witness on `ℝ`: `unitIntervalBoundedBiLipCurve` belongs to `coneSpeedCurves` along
`EuclideanSpace.single 0 1` with speed `1`. -/
theorem unitInterval_mem_coneSpeedCurves :
    Nontrivial ℝ ∧
      unitIntervalBoundedBiLipCurve ∈
        coneSpeedCurves (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) 1 1
          (EuclideanSpace.single (0 : Fin 1) 1) (1 / 2) 1 := by
  refine ⟨inferInstance, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [mem_albertiCone_iff]
    have hsub : EuclideanSpace.single (0 : Fin 1) (b : ℝ) -
        EuclideanSpace.single (0 : Fin 1) (a : ℝ) =
        EuclideanSpace.single (0 : Fin 1) ((b : ℝ) - (a : ℝ)) := by
      ext i; fin_cases i; simp
    change (1 - (1 / 2 : ℝ) ^ 2) *
        ‖EuclideanSpace.single (0 : Fin 1) (b : ℝ) - EuclideanSpace.single (0 : Fin 1) (a : ℝ)‖ ≤
      ⟪EuclideanSpace.single (0 : Fin 1) (b : ℝ) - EuclideanSpace.single (0 : Fin 1) (a : ℝ),
        EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ
    rw [hsub, EuclideanSpace.inner_single_left]
    have hnorm : ‖EuclideanSpace.single (0 : Fin 1) ((b : ℝ) - (a : ℝ))‖ = (b : ℝ) - (a : ℝ) := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
    rw [hnorm]
    simp only [Fin.isValue, PiLp.single_apply, ↓reduceIte, mul_one, conj_trivial]
    linarith [sub_nonneg.mpr hab]
  · have hsub : EuclideanSpace.single (0 : Fin 1) (b : ℝ) -
        EuclideanSpace.single (0 : Fin 1) (a : ℝ) =
        EuclideanSpace.single (0 : Fin 1) ((b : ℝ) - (a : ℝ)) := by
      ext i; fin_cases i; simp
    change 1 * ((b : ℝ) - (a : ℝ)) ≤
      ⟪EuclideanSpace.single (0 : Fin 1) (b : ℝ) - EuclideanSpace.single (0 : Fin 1) (a : ℝ),
        EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ
    rw [hsub, EuclideanSpace.inner_single_left]
    simp

/-- Negative witness on `ℝ`: `unitIntervalBoundedBiLipCurve` does not belong to `coneSpeedCurves`
along the opposite direction `-EuclideanSpace.single 0 1`. -/
theorem unitInterval_notMem_coneSpeedCurves_neg :
    Nontrivial ℝ ∧
      unitIntervalBoundedBiLipCurve ∉
        coneSpeedCurves (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) 1 1
          (-EuclideanSpace.single (0 : Fin 1) 1) (1 / 2) 1 := by
  refine ⟨inferInstance, fun hmem ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ unitIntervalBoundedBiLipCurve.dom := by
    change (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1; norm_num
  have h1mem : (1 : ℝ) ∈ unitIntervalBoundedBiLipCurve.dom := by
    change (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1; norm_num
  have h1 := hmem.2 ⟨0, h0⟩ ⟨1, h1mem⟩ zero_le_one
  have hsub : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) -
      EuclideanSpace.single (0 : Fin 1) 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext i; fin_cases i; simp
  change 1 * ((1 : ℝ) - 0) ≤
    ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - EuclideanSpace.single (0 : Fin 1) 0,
      -EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ at h1
  rw [hsub, inner_neg_right, EuclideanSpace.inner_single_left] at h1
  simp only [Fin.isValue, PiLp.single_apply, ↓reduceIte, mul_one, sub_zero, conj_trivial] at h1
  linarith

end Witnesses

end MeasureTheory
