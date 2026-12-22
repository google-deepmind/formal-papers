module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
import PaperLib.Probability.RandomMatrixUniversality.LatticeBootstrap

/-!
# Proof of the Erdős--Schlein--Yau--Yin Optimal Local Semicircle Law

Connects the optimal strong local semicircle law on the finite spectral lattice
(`strong_local_law_on_grid` in `LatticeBootstrap`) to the continuum theorem
`erdos_schlein_yau_local_semicircle_law`:

1. `wignerProdHyp_of_isAsymptoticWignerMatrix`: extracts the product-space hypothesis
   `WignerProdHyp` for the upper-triangular marginal measures `P.map (fun ω ↦ H ω p.1.1 p.1.2)`.
2. `measurableSet_strongGridBadEvent`: proves measurability of the finite-lattice bad event via
   `measurable_minorResEntry_hermOfUpper` and `minorResEntry_empty`.
3. `lattice_snap_of_strong_grid`: upgrades uniform lattice bounds at mesh `2 * N ^ (-5)` to the
   full continuum domain `{z | |z.re| ≤ E₀ ∧ N ^ (-1 + ε) ≤ z.im ≤ η₀}` via resolvent Lipschitz
   bounds (`norm_inv_sub_smul_one_apply_sub_le`, `norm_avg_inv_sub_smul_one_sub_le`,
   `norm_semicircle_sub_le`, `localScale_le_two_mul_of_dist_le`).
4. `erdos_schlein_yau_local_semicircle_law_proof`: pulls back the lattice measure bound along
   `upperProj (H N)` using `map_upperProj_eq_wignerProdMeasure` and `hermOfUpper_upperProj_eq`,
   identifies `resolventTransform (H N ω).spectralMeasure` with the normalized resolvent trace,
   and absorbs all finite `N < N₀` into the prefactor `C`.
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

section LocalSemicircleProof

private lemma wignerProdHyp_of_isAsymptoticWignerMatrix {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {c₁ c₂ c₃ ϑ B : ℝ} (hN : 1 ≤ N)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (htail : ∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B) :
    WignerProdHyp N c₁ c₂ c₃ ϑ B (fun p : UpperIdx N ↦ P.map fun ω ↦ H ω p.val.1 p.val.2) := by
  have ⟨hc₁, hc₁₂, hc₃, _, _, _, _, _, hrow, hlo, hhi⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have ⟨hϑ, hB, _⟩ := (hasSubexpTail_def _ P ϑ B).mp (htail ⟨0, by omega⟩ ⟨0, by omega⟩)
  have ⟨_, hmean, hlp, hmom, hvar⟩ := wignerProdMeasure_marginal_stats hN hW htail
  exact ⟨hc₁, hc₁₂, hc₃, hϑ, hB, hmean, hlp, hmom,
    fun i j hij ↦ by rw [hvar i j]; exact hlo i j hij,
    fun i j ↦ by rw [hvar i j]; exact hhi i j,
    fun i ↦ by simp_rw [hvar i]; exact hrow i⟩

private lemma measurable_hermOfUpper_inv_apply {N : ℕ} (z : ℂ) (i j : Fin N) :
    Measurable (fun x : UpperIdx N → ℂ ↦ (hermOfUpper x - z • 1)⁻¹ i j) := by
  have heq : (fun x : UpperIdx N → ℂ ↦ (hermOfUpper x - z • 1)⁻¹ i j) =
      fun x ↦ minorResEntry (hermOfUpper x) z ∅ i j :=
    funext fun x ↦ (minorResEntry_empty (hermOfUpper x) z i j).symm
  rw [heq]
  exact measurable_minorResEntry_hermOfUpper z ∅ i j

private lemma measurableSet_strongGridBadEvent (N : ℕ) (E₀ η₀ ε δ : ℝ) :
    MeasurableSet {x : UpperIdx N → ℂ |
      ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
        (N : ℝ) ^ (δ / 2) / ((N : ℝ) * gridEta N ε η₀ b) <
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
              (hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ∨
        (∃ i j : Fin N, (N : ℝ) ^ (δ / 2) * localScale N (gridPt N ε E₀ η₀ a b) <
          ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j -
            (if i = j then
              resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)
            else 0)‖)} := by
  have heq : {x : UpperIdx N → ℂ |
      ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
        (N : ℝ) ^ (δ / 2) / ((N : ℝ) * gridEta N ε η₀ b) <
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
              (hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ∨
        (∃ i j : Fin N, (N : ℝ) ^ (δ / 2) * localScale N (gridPt N ε E₀ η₀ a b) <
          ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j -
            (if i = j then
              resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)
            else 0)‖)} =
      ⋃ (a : Fin (gridKE N E₀ + 1)), ⋃ (b : Fin (gridKEta N η₀ + 1)),
        ({x : UpperIdx N → ℂ |
          (N : ℝ) ^ (δ / 2) / ((N : ℝ) * gridEta N ε η₀ b) <
            ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
                (hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖} ∪
         ⋃ (i : Fin N), ⋃ (j : Fin N), {x : UpperIdx N → ℂ |
          (N : ℝ) ^ (δ / 2) * localScale N (gridPt N ε E₀ η₀ a b) <
            ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j -
              (if i = j then
                resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)
              else 0)‖}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union]
  rw [heq]
  refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦ MeasurableSet.union ?_ ?_
  · have hm : Measurable (fun x : UpperIdx N → ℂ ↦
        (N : ℂ)⁻¹ * ∑ i : Fin N, (hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)) :=
      (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_hermOfUpper_inv_apply (gridPt N ε E₀ η₀ a b) i i)).sub measurable_const
    exact measurableSet_lt measurable_const hm.norm
  · refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
    have hm : Measurable (fun x : UpperIdx N → ℂ ↦
        (hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j -
          (if i = j then resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b) else 0)) :=
      (measurable_hermOfUpper_inv_apply (gridPt N ε E₀ η₀ a b) i j).sub measurable_const
    exact measurableSet_lt measurable_const hm.norm

private lemma lattice_snap_of_strong_grid {N : ℕ} [NeZero N] {E₀ η₀ ε δ : ℝ}
    (hN2 : 2 ≤ N) (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (hN_eta : 4 * η₀ ≤ (N : ℝ) ^ 2) (hN_3 : (3 : ℝ) ≤ (N : ℝ) ^ (δ / 2))
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hgrid : ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (A - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ≤
        (N : ℝ) ^ (δ / 2) / ((N : ℝ) * gridEta N ε η₀ b) ∧
      ∀ i j : Fin N,
        ‖(A - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j -
          (if i = j then resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b) else 0)‖ ≤
        (N : ℝ) ^ (δ / 2) * localScale N (gridPt N ε E₀ η₀ a b))
    {z : ℂ} (hre : |z.re| ≤ E₀) (him_lo : (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ z.im) (him_hi : z.im ≤ η₀) :
    ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
      (N : ℝ) ^ δ / ((N : ℝ) * z.im) ∧
    ∀ i j : Fin N,
      ‖(A - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
      (N : ℝ) ^ δ * localScale N z := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hN_cast2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN2
  have hz_ge_inv : (N : ℝ)⁻¹ ≤ z.im := by
    calc (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one (N : ℝ)).symm
      _ ≤ (N : ℝ) ^ (-(1 : ℝ) + ε) :=
          Real.rpow_le_rpow_of_exponent_le hN_cast1 (by linarith [hε.1])
      _ ≤ z.im := him_lo
  have hz_pos : 0 < z.im := lt_of_lt_of_le (inv_pos.mpr hNpos) hz_ge_inv
  obtain ⟨a, b, hdist⟩ := exists_gridPt_dist_le hN1 hE₀ hε hre him_lo him_hi
  set w : ℂ := gridPt N ε E₀ η₀ a b
  have hw_im : w.im = gridEta N ε η₀ b := gridPt_im N ε E₀ η₀ a b
  have hw_ge_inv : (N : ℝ)⁻¹ ≤ w.im := by
    rw [hw_im]
    calc (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one (N : ℝ)).symm
      _ ≤ (N : ℝ) ^ (-(1 : ℝ) + ε) :=
          Real.rpow_le_rpow_of_exponent_le hN_cast1 (by linarith [hε.1])
      _ ≤ gridEta N ε η₀ b := (gridEta_bounds hN1 hε b).1
  have hw_pos : 0 < w.im := lt_of_lt_of_le (inv_pos.mpr hNpos) hw_ge_inv
  have hdist_le : ‖w - z‖ ≤ z.im / 4 := by
    rw [norm_sub_rev]
    have hN4 : (8 : ℝ) ≤ (N : ℝ) ^ 4 := by nlinarith [sq_nonneg ((N : ℝ) - 2)]
    have h2 : 2 * ((N : ℝ) ^ 5)⁻¹ ≤ (N : ℝ)⁻¹ / 4 := by
      have h5 : (N : ℝ) ^ 5 = (N : ℝ) * (N : ℝ) ^ 4 := by ring
      rw [h5, mul_inv, div_eq_mul_inv, mul_comm (N : ℝ)⁻¹ ((N : ℝ) ^ 4)⁻¹, ← mul_assoc,
        mul_comm (N : ℝ)⁻¹ (4 : ℝ)⁻¹]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hNpos.le)
      rw [mul_inv_le_iff₀ (pow_pos hNpos 4)]
      linarith
    linarith
  have hloc_le : localScale N w ≤ 2 * localScale N z :=
    localScale_le_two_mul_of_dist_le N hz_pos hdist_le
  have hinv_im_le : ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ≤ 2 * ((N : ℝ) * z.im)⁻¹ := by
    have him_diff : |w.im - z.im| ≤ z.im / 4 :=
      (Complex.abs_im_le_norm (w - z)).trans hdist_le
    have hw_ge_half : z.im / 2 ≤ gridEta N ε η₀ b := by
      rw [← hw_im]; linarith [(abs_le.mp him_diff).1]
    calc ((N : ℝ) * gridEta N ε η₀ b)⁻¹
        ≤ ((N : ℝ) * (z.im / 2))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hw_ge_half hNpos.le)
      _ = 2 * ((N : ℝ) * z.im)⁻¹ := by field_simp [hNpos.ne', hz_pos.ne']
  have hpert : ‖z - w‖ / (z.im * w.im) ≤ 2 * ((N : ℝ) ^ 3)⁻¹ := by
    have hzw_ge : (N : ℝ)⁻¹ * (N : ℝ)⁻¹ ≤ z.im * w.im :=
      mul_le_mul hz_ge_inv hw_ge_inv (inv_nonneg.mpr hNpos.le) hz_pos.le
    calc ‖z - w‖ / (z.im * w.im)
        ≤ (2 * ((N : ℝ) ^ 5)⁻¹) / ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) :=
          div_le_div₀ (by positivity) hdist (by positivity) hzw_ge
      _ = 2 * ((N : ℝ) ^ 3)⁻¹ := by field_simp [hNpos.ne']
  have h4_le : 4 * ((N : ℝ) ^ 3)⁻¹ ≤ ((N : ℝ) * z.im)⁻¹ := by
    rw [mul_inv_le_iff₀ (pow_pos hNpos 3), inv_mul_eq_div,
      le_div_iff₀ (mul_pos hNpos hz_pos)]
    have h3 : (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) ^ 2 := by ring
    nlinarith
  have h3_factor : 1 + 2 * (N : ℝ) ^ (δ / 2) ≤ (N : ℝ) ^ δ := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := Real.one_le_rpow hN_cast1 (by linarith)
    calc 1 + 2 * (N : ℝ) ^ (δ / 2) ≤ 3 * (N : ℝ) ^ (δ / 2) := by linarith
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_right hN_3 (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ δ := by rw [← Real.rpow_add hNpos]; congr 1; ring
  have hgb := hgrid a b
  have hm_lip : ‖resolventTransform (semicircleReal 0 1) w -
      resolventTransform (semicircleReal 0 1) z‖ ≤ 2 * ((N : ℝ) ^ 3)⁻¹ := by
    have h1 := norm_semicircle_sub_le hw_pos hz_pos
    rw [norm_sub_rev, mul_comm w.im z.im] at h1
    exact h1.trans hpert
  constructor
  · have hG_lip : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
        (N : ℂ)⁻¹ * ∑ i : Fin N, (A - w • 1)⁻¹ i i‖ ≤ 2 * ((N : ℝ) ^ 3)⁻¹ :=
      (norm_avg_inv_sub_smul_one_sub_le hA hz_pos hw_pos).trans hpert
    have htri1 := norm_add_le
      ((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
        (N : ℂ)⁻¹ * ∑ i : Fin N, (A - w • 1)⁻¹ i i)
      ((N : ℂ)⁻¹ * ∑ i : Fin N, (A - w • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) w)
    have htri2 := norm_add_le
      ((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) w)
      (resolventTransform (semicircleReal 0 1) w -
        resolventTransform (semicircleReal 0 1) z)
    simp only [sub_add_sub_cancel] at htri1 htri2
    have hw_term : (N : ℝ) ^ (δ / 2) / ((N : ℝ) * gridEta N ε η₀ b) ≤
        2 * (N : ℝ) ^ (δ / 2) * ((N : ℝ) * z.im)⁻¹ := by
      rw [div_eq_mul_inv]
      calc (N : ℝ) ^ (δ / 2) * ((N : ℝ) * gridEta N ε η₀ b)⁻¹
          ≤ (N : ℝ) ^ (δ / 2) * (2 * ((N : ℝ) * z.im)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv_im_le (Real.rpow_nonneg hNpos.le _)
        _ = 2 * (N : ℝ) ^ (δ / 2) * ((N : ℝ) * z.im)⁻¹ := by ring
    calc ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) z‖
        ≤ 4 * ((N : ℝ) ^ 3)⁻¹ + 2 * (N : ℝ) ^ (δ / 2) * ((N : ℝ) * z.im)⁻¹ := by
          linarith [hgb.1]
      _ ≤ ((N : ℝ) * z.im)⁻¹ + 2 * (N : ℝ) ^ (δ / 2) * ((N : ℝ) * z.im)⁻¹ := by linarith
      _ = (1 + 2 * (N : ℝ) ^ (δ / 2)) * ((N : ℝ) * z.im)⁻¹ := by ring
      _ ≤ (N : ℝ) ^ δ * ((N : ℝ) * z.im)⁻¹ :=
          mul_le_mul_of_nonneg_right h3_factor (inv_nonneg.mpr (mul_pos hNpos hz_pos).le)
      _ = (N : ℝ) ^ δ / ((N : ℝ) * z.im) := (div_eq_mul_inv _ _).symm
  · intro i j
    have hG_lip : ‖(A - z • 1)⁻¹ i j - (A - w • 1)⁻¹ i j‖ ≤ 2 * ((N : ℝ) ^ 3)⁻¹ :=
      (norm_inv_sub_smul_one_apply_sub_le hA hz_pos hw_pos i j).trans hpert
    have hdiag_lip : ‖(if i = j then resolventTransform (semicircleReal 0 1) w else 0) -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
        2 * ((N : ℝ) ^ 3)⁻¹ := by
      split_ifs
      · exact hm_lip
      · simp only [sub_self, norm_zero]; positivity
    have htri1 := norm_add_le
      ((A - z • 1)⁻¹ i j - (A - w • 1)⁻¹ i j)
      ((A - w • 1)⁻¹ i j - (if i = j then resolventTransform (semicircleReal 0 1) w else 0))
    have htri2 := norm_add_le
      ((A - z • 1)⁻¹ i j - (if i = j then resolventTransform (semicircleReal 0 1) w else 0))
      ((if i = j then resolventTransform (semicircleReal 0 1) w else 0) -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0))
    simp only [sub_add_sub_cancel] at htri1 htri2
    have hinv_loc : ((N : ℝ) * z.im)⁻¹ ≤ localScale N z := by
      rw [localScale_def]
      linarith [Real.sqrt_nonneg ((resolventTransform (semicircleReal 0 1) z).im /
        ((N : ℝ) * z.im))]
    have hw_term : (N : ℝ) ^ (δ / 2) * localScale N w ≤
        2 * (N : ℝ) ^ (δ / 2) * localScale N z := by
      calc (N : ℝ) ^ (δ / 2) * localScale N w
          ≤ (N : ℝ) ^ (δ / 2) * (2 * localScale N z) :=
            mul_le_mul_of_nonneg_left hloc_le (Real.rpow_nonneg hNpos.le _)
        _ = 2 * (N : ℝ) ^ (δ / 2) * localScale N z := by ring
    calc ‖(A - z • 1)⁻¹ i j -
            (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖
        ≤ 4 * ((N : ℝ) ^ 3)⁻¹ + 2 * (N : ℝ) ^ (δ / 2) * localScale N z := by
          linarith [hgb.2 i j]
      _ ≤ localScale N z + 2 * (N : ℝ) ^ (δ / 2) * localScale N z := by linarith
      _ = (1 + 2 * (N : ℝ) ^ (δ / 2)) * localScale N z := by ring
      _ ≤ (N : ℝ) ^ δ * localScale N z :=
          mul_le_mul_of_nonneg_right h3_factor (localScale_pos (NeZero.pos N) hz_pos).le

/-- Pure-proof under standard Lean axioms of the Erdős--Schlein--Yau--Yin optimal local semicircle
law, expressed using
expanded domain and control expressions so `LocalSemicircleLaw.lean` can invoke it directly without
cyclic imports. -/
theorem erdos_schlein_yau_local_semicircle_law_proof
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B : ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (htail : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {E₀ η₀ ε δ D : ℝ} (hE₀ : 0 < E₀) (hη₀ : 0 < η₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (hD : 0 < D) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      (P N).real {ω | ∃ z ∈ {z : ℂ | |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ z.im ∧ z.im ≤ η₀},
        (N : ℝ) ^ δ / ((N : ℝ) * z.im) <
          ‖resolventTransform
              ((H N ω).spectralMeasure ((hW N NeZero.one_le).isHermitian ω) : Measure ℝ) z -
            resolventTransform (semicircleReal 0 1) z‖} ≤ C * (N : ℝ) ^ (-D) ∧
      (P N).real {ω | ∃ z ∈ {z : ℂ | |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ z.im ∧ z.im ≤ η₀},
        ∃ i j : Fin N,
        (N : ℝ) ^ δ *
          (Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
            ((N : ℝ) * z.im)⁻¹) <
          ‖(H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ i j -
            (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖} ≤
        C * (N : ℝ) ^ (-D) := by
  have ⟨hc₁, hc₁₂, hc₃, _, _, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def (H 1) (P 1) c₁ c₂ c₃).mp (hW 1 le_rfl)
  obtain ⟨C_grid, hCg_pos, N_grid, hGrid⟩ :=
    strong_local_law_on_grid (ϑ := ϑ) (B := B) hc₁ hc₁₂ hc₃ hE₀ hε hδ hD (η₀ := η₀)
  obtain ⟨N_eta, hN_eta⟩ := exists_nat_rpow_ge (γ := 2) (by norm_num) (4 * η₀)
  obtain ⟨N_3, hN_3⟩ := exists_nat_rpow_ge (γ := δ / 2) (by positivity) 3
  set N₀ : ℕ := max (max N_grid 2) (max N_eta N_3)
  set C : ℝ := max (C_grid + η₀) (max 1 ((N₀ : ℝ) ^ D))
  have hC_pos : 0 < C := lt_of_lt_of_le (add_pos hCg_pos hη₀) (le_max_left _ _)
  refine ⟨C, hC_pos, fun N _ ↦ ?_⟩
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  by_cases hN_ge : N₀ ≤ N
  · have hN2 : 2 ≤ N := by omega
    have hN_eta' : 4 * η₀ ≤ (N : ℝ) ^ 2 := by
      simpa only [Real.rpow_two] using hN_eta N (by omega)
    have hN_3' : (3 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := hN_3 N (by omega)
    let μ : UpperIdx N → Measure ℂ := fun p ↦ (P N).map fun ω ↦ H N ω p.val.1 p.val.2
    let _ : ∀ p, IsProbabilityMeasure (μ p) :=
      (wignerProdMeasure_marginal_stats hN1 (hW N hN1) (htail N hN1)).1
    have hWP : WignerProdHyp N c₁ c₂ c₃ ϑ B μ :=
      wignerProdHyp_of_isAsymptoticWignerMatrix hN1 (hW N hN1) (htail N hN1)
    let E_grid : Set (UpperIdx N → ℂ) := {x |
      ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
        (N : ℝ) ^ (δ / 2) / ((N : ℝ) * gridEta N ε η₀ b) <
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
              (hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ∨
        (∃ i j : Fin N, (N : ℝ) ^ (δ / 2) * localScale N (gridPt N ε E₀ η₀ a b) <
          ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j -
            (if i = j then
              resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)
            else 0)‖)}
    have hE_meas : MeasurableSet E_grid := measurableSet_strongGridBadEvent N E₀ η₀ ε δ
    have hmeas_H : ∀ i j : Fin N, Measurable fun ω ↦ H N ω i j :=
      ((isAsymptoticWignerMatrix_def (H N) (P N) c₁ c₂ c₃).mp (hW N hN1)).2.2.2.2.1
    have hmeas_proj : Measurable (upperProj (H N)) :=
      measurable_pi_iff.mpr fun p ↦ by simpa only [upperProj_def] using hmeas_H p.val.1 p.val.2
    have hP_pre : (P N).real (upperProj (H N) ⁻¹' E_grid) ≤ C * (N : ℝ) ^ (-D) := by
      have hmap : (P N).map (upperProj (H N)) = Measure.pi μ :=
        (map_upperProj_eq_wignerProdMeasure (hW N hN1)).trans (wignerProdMeasure_def _ _)
      have hpull : (P N).real (upperProj (H N) ⁻¹' E_grid) = (Measure.pi μ).real E_grid := by
        rw [measureReal_def, measureReal_def, ← hmap, Measure.map_apply hmeas_proj hE_meas]
      rw [hpull]
      exact (hGrid N (by omega) μ hWP).trans
        (mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right hη₀.le).trans (le_max_left _ _))
          (Real.rpow_nonneg hNpos.le _))
    have hgood_of_not_mem (ω : Ω N) (hω : ω ∉ upperProj (H N) ⁻¹' E_grid) :
        ∀ z ∈ {z : ℂ | |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ z.im ∧ z.im ≤ η₀},
          ‖resolventTransform
              ((H N ω).spectralMeasure ((hW N hN1).isHermitian ω) : Measure ℝ) z -
            resolventTransform (semicircleReal 0 1) z‖ ≤
            (N : ℝ) ^ δ / ((N : ℝ) * z.im) ∧
          ∀ i j : Fin N,
            ‖(H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ i j -
              (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
              (N : ℝ) ^ δ *
                (Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
                  ((N : ℝ) * z.im)⁻¹) := by
      intro z hz
      have hA : (H N ω).IsHermitian := (hW N hN1).isHermitian ω
      have hHeq : hermOfUpper (upperProj (H N) ω) = H N ω := hermOfUpper_upperProj_eq hA
      have hgrid_ok : ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (H N ω - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ≤
            (N : ℝ) ^ (δ / 2) / ((N : ℝ) * gridEta N ε η₀ b) ∧
          ∀ i j : Fin N,
            ‖(H N ω - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j -
              (if i = j then
                resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)
              else 0)‖ ≤
            (N : ℝ) ^ (δ / 2) * localScale N (gridPt N ε E₀ η₀ a b) := by
        intro a b
        have hnot : ¬((N : ℝ) ^ (δ / 2) / ((N : ℝ) * gridEta N ε η₀ b) <
            ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
                (hermOfUpper (upperProj (H N) ω) - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ∨
          (∃ i j : Fin N, (N : ℝ) ^ (δ / 2) * localScale N (gridPt N ε E₀ η₀ a b) <
            ‖(hermOfUpper (upperProj (H N) ω) - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j -
              (if i = j then
                resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)
              else 0)‖)) := fun hbad ↦ hω ⟨a, b, hbad⟩
        rw [hHeq] at hnot
        push Not at hnot
        exact hnot
      have hsnap := lattice_snap_of_strong_grid hN2 hE₀ hε hδ hN_eta' hN_3' hA hgrid_ok
        hz.1 hz.2.1 hz.2.2
      have hz_pos : 0 < z.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hz.2.1
      have hspec : z ∉ spectrum ℂ (H N ω) := hA.notMem_spectrum_of_im_ne_zero hz_pos.ne'
      have htr : resolventTransform ((H N ω).spectralMeasure hA : Measure ℝ) z =
          (N : ℂ)⁻¹ * ∑ i : Fin N, (H N ω - z • 1)⁻¹ i i := by
        rw [Matrix.resolventTransform_spectralMeasure _ hA hspec,
          Matrix.normalizedResolventTrace_def, Fintype.card_fin]
        rfl
      rw [htr]
      exact ⟨hsnap.1, fun i j ↦ by simpa only [localScale_def] using hsnap.2 i j⟩
    constructor
    · refine (measureReal_mono ?_).trans hP_pre
      intro ω hω
      by_contra hnot
      rcases hω with ⟨z, hz, hgt⟩
      exact not_lt_of_ge (hgood_of_not_mem ω hnot z hz).1 hgt
    · refine (measureReal_mono ?_).trans hP_pre
      intro ω hω
      by_contra hnot
      rcases hω with ⟨z, hz, i, j, hgt⟩
      exact not_lt_of_ge ((hgood_of_not_mem ω hnot z hz).2 i j) hgt
  · have h1_le : (1 : ℝ) ≤ C * (N : ℝ) ^ (-D) := by
      have hN_le_N0 : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (le_of_not_ge hN_ge)
      have hpow : (N : ℝ) ^ D ≤ (N₀ : ℝ) ^ D := Real.rpow_le_rpow hNpos.le hN_le_N0 hD.le
      have hC_ge : (N : ℝ) ^ D ≤ C :=
        hpow.trans ((le_max_right 1 ((N₀ : ℝ) ^ D)).trans (le_max_right (C_grid + η₀) _))
      calc (1 : ℝ) = (N : ℝ) ^ D * (N : ℝ) ^ (-D) := by
            rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
        _ ≤ C * (N : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hNpos.le _)
    have hprob_le (S : Set (Ω N)) : (P N).real S ≤ C * (N : ℝ) ^ (-D) := by
      have hle1 : (P N).real S ≤ 1 := by
        calc (P N).real S ≤ (P N).real Set.univ := measureReal_mono (Set.subset_univ S)
          _ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      exact hle1.trans h1_le
    exact ⟨hprob_le _, hprob_le _⟩

end LocalSemicircleProof

end ProbabilityTheory
end
