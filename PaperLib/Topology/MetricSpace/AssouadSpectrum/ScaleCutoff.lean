module

public import PaperLib.Topology.MetricSpace.AssouadDimension
public import PaperLib.Topology.MetricSpace.AssouadSpectrum.Basic
public import PaperLib.Topology.MetricSpace.LowerDimension

/-!
# Scale-Cutoff and Diameter-Cutoff Characterizations of Assouad-Type Dimensions

This module establishes internal covering-number, open-ball, scale-cutoff, and diameter-cutoff
equivalences for the Assouad dimension (`Metric.assouadDim`), the lower dimension
(`Metric.lowerDim`), and the Assouad spectrum (`Metric.assouadSpectrum`) on arbitrary pseudometric
spaces without requiring ambient doubling.

## Main declarations

- `Metric.assouadDim_eq_iInf_coveringNumber`, `Metric.assouadDim_eq_iInf_ball`,
  `Metric.assouadDim_eq_iInf_ball_coveringNumber`: internal covering-number and open-ball
  equivalences for `Metric.assouadDim`.
- `TotallyBounded.assouadDim_eq_iInf_scaleCutoff`,
  `TotallyBounded.assouadDim_eq_iInf_diamCutoff`, `IsCompact.assouadDim_eq_iInf_diamCutoff`:
  scale-cutoff ($0 < r < R < b$) and diameter-cutoff ($0 < r < b$, $r < R < \mathrm{diam}(A)$)
  characterizations of `Metric.assouadDim` on totally bounded and compact sets.
- `Metric.lowerDim_eq_iSup_coveringNumber_scaleCutoff`, `Metric.lowerDim_eq_iSup_diamCutoff`:
  internal-covering scale-cutoff ($0 < r < R < \rho_0$) and diameter-cutoff ($0 < r < b$,
  $r < R < \mathrm{diam}(A)$ when $0 < \mathrm{diam}(A)$) characterizations of `Metric.lowerDim`.
- `TotallyBounded.assouadSpectrum_eq_iInf_scaleCutoff_le`,
  `TotallyBounded.assouadSpectrum_eq_iInf_scaleCutoff`: closed and strict scale-cutoff
  characterizations of `Metric.assouadSpectrum` on totally bounded sets.

## References

* Yanzhe Li, Jun Li, Shuang Liang, Manli Lou, *Assouad type dimensions of homogeneous Moran sets
  and Cantor-like sets*, arXiv:2407.14837 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Set
open scoped ENNReal NNReal

namespace Metric

/-! ### Private Covering and Power Helpers -/

section Helpers

variable {X : Type*} [PseudoMetricSpace X]

private lemma externalCoveringNumber_union_le (r : ℝ≥0) (A B : Set X) :
    externalCoveringNumber r (A ∪ B) ≤
      externalCoveringNumber r A + externalCoveringNumber r B := by
  by_cases hA : externalCoveringNumber r A = ⊤; · simp [hA]
  by_cases hB : externalCoveringNumber r B = ⊤; · simp [hB]
  lift externalCoveringNumber r A to ℕ using hA with m hm
  lift externalCoveringNumber r B to ℕ using hB with n hn
  have hlt : ∀ {S : Set X} {k : ℕ}, (k : ℕ∞) = externalCoveringNumber r S →
      ∃ C : Set X, IsCover r S C ∧ C.encard ≤ k := fun {S k} hk ↦ by
    have h : externalCoveringNumber r S < (k : ℕ∞) + 1 :=
      hk ▸ (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).mpr le_rfl
    simp only [externalCoveringNumber, iInf_lt_iff] at h
    rcases h with ⟨C, hC, hcard⟩; exact ⟨C, hC, Order.le_of_lt_add_one hcard⟩
  obtain ⟨C, hC_cov, hC_card⟩ := hlt hm; obtain ⟨D, hD_cov, hD_card⟩ := hlt hn
  have hCD_cov : IsCover r (A ∪ B) (C ∪ D) := by
    rw [isCover_iff_subset_iUnion_closedBall] at hC_cov hD_cov ⊢
    rintro x (hx | hx)
    · rcases mem_iUnion₂.mp (hC_cov hx) with ⟨y, hy, hxy⟩; exact mem_iUnion₂.mpr ⟨y, .inl hy, hxy⟩
    · rcases mem_iUnion₂.mp (hD_cov hx) with ⟨y, hy, hxy⟩; exact mem_iUnion₂.mpr ⟨y, .inr hy, hxy⟩
  exact hCD_cov.externalCoveringNumber_le_encard.trans <| (encard_union_le C D).trans <|
    (add_le_add hC_card hD_card).trans_eq (by rw [hm, hn])

private lemma externalCoveringNumber_biUnion_le {ι : Type*} (r : ℝ≥0) (F : Finset ι)
    (S : ι → Set X) :
    (externalCoveringNumber r (⋃ i ∈ F, S i) : ℝ≥0∞) ≤
      ∑ i ∈ F, (externalCoveringNumber r (S i) : ℝ≥0∞) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact ((ENat.toENNReal_mono (externalCoveringNumber_union_le r _ _)).trans
      (by rw [ENat.toENNReal_add])).trans (add_le_add le_rfl ih)

private lemma mul_two_div_rpow (C R r s : ℝ≥0) :
    C * ((2 * R) / r) ^ (s : ℝ) = ((2 : ℝ≥0) ^ (s : ℝ) * C) * (R / r) ^ (s : ℝ) := by
  rw [mul_div_assoc, NNReal.mul_rpow]; ring

private lemma assouadDim_eq_zero_of_forall_dist_eq_zero {S : Set X}
    (h0 : ∀ x ∈ S, ∀ y ∈ S, dist x y = 0) : assouadDim S = 0 := by
  refine le_antisymm ?_ zero_le
  suffices hA : IsAssouadHomogeneous 1 0 S from
    by simpa only [ENNReal.coe_zero] using assouadDim_le_of_isAssouadHomogeneous hA
  intro x _ r R _ _
  have hed : ediam (S ∩ closedBall x R) ≤ r := (ediam_le fun a ha b hb ↦ by
    rw [edist_dist, h0 a ha.1 b hb.1, ENNReal.ofReal_zero]).trans zero_le
  simpa using ENat.toENNReal_mono (externalCoveringNumber_le_one_of_ediam_le hed)

private lemma nnreal_rpow_pos {x : ℝ≥0} (hx : 0 < x) (p : ℝ) : 0 < x ^ p := by
  rw [← NNReal.coe_pos, NNReal.coe_rpow]; exact Real.rpow_pos_of_pos hx p

private lemma rpow_inv_le_self {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {R : ℝ≥0}
    (hR0 : 0 < R) (hR1 : R ≤ 1) : R ^ θ⁻¹ ≤ R := by
  rw [← NNReal.coe_le_coe, NNReal.coe_rpow]
  exact (Real.rpow_le_rpow_of_exponent_ge hR0 hR1 ((one_le_inv₀ hθ.1).mpr hθ.2.le)).trans_eq
    (Real.rpow_one R)

private lemma mul_div_rpow_inv_le {L : ℝ≥0} (hL : 1 ≤ L) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {R : ℝ≥0} (hR0 : 0 < R) : (L * R) / (L * R) ^ θ⁻¹ ≤ R / R ^ θ⁻¹ := by
  rw [← NNReal.coe_le_coe]; push_cast
  have hLpow : (L : ℝ) ≤ (L : ℝ) ^ θ⁻¹ := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL)
      ((one_le_inv₀ hθ.1).mpr hθ.2.le)
  rw [Real.mul_rpow L.coe_nonneg R.coe_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hLpow (by positivity : 0 ≤ (R : ℝ) * (R : ℝ) ^ θ⁻¹); linarith

private lemma totallyBounded_externalCoveringNumber_lt_top {A : Set X} (hA : TotallyBounded A)
    {r : ℝ≥0} (hr : 0 < r) : externalCoveringNumber r A < ⊤ := by
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hA r (NNReal.coe_pos.mpr hr)
  exact (isCover_iff_subset_iUnion_closedBall.mpr fun x hx ↦
    let ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht_cov hx)
    mem_iUnion₂.mpr ⟨y, hy, ball_subset_closedBall hxy⟩).externalCoveringNumber_le_encard.trans_lt
      (Set.encard_lt_top_iff.mpr ht_fin)

private lemma enat_toNat_eq_of_lt_top {a : ℕ∞} (ha : a < ⊤) :
    ((a.toNat : ℝ≥0) : ℝ≥0∞) = (a : ℝ≥0∞) := by lift a to ℕ using ha.ne; simp

end Helpers

/-! ### Assouad Dimension Covering-Number, Open-Ball, and Cutoff Equivalences -/

section AssouadDimensionCutoffs

variable {X : Type*} [PseudoMetricSpace X]

/-- Equivalence with internal covering numbers: replacing `Metric.externalCoveringNumber` by
`Metric.coveringNumber` in `Metric.assouadDim` yields the same dimension $\dim_{\mathrm{A}}(A)$. -/
theorem assouadDim_eq_iInf_coveringNumber (A : Set X) :
    assouadDim A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R →
        (coveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))),
        (s : ℝ≥0∞) := by
  refine le_antisymm
    (le_iInf₂ fun s ⟨C, hC⟩ ↦ assouadDim_le_of_isAssouadHomogeneous (C := C) fun _ hx _ _ hr hrR ↦
      (ENat.toENNReal_mono (externalCoveringNumber_le_coveringNumber _ _)).trans (hC hx hr hrR))
    (le_iInf₂ fun s ⟨C, hC⟩ ↦ iInf₂_le_of_le s ⟨(2 : ℝ≥0) ^ (s : ℝ) * C, fun x hx r R hr hrR ↦ ?_⟩
      le_rfl)
  have hcov := (coveringNumber_two_mul_le_externalCoveringNumber (r / 2)
    (A ∩ closedBall x R)).trans_eq' (by rw [mul_div_cancel₀ r two_ne_zero])
  exact (ENat.toENNReal_mono hcov).trans
    ((hC hx (half_pos hr) ((NNReal.half_le_self r).trans hrR)).trans_eq (congrArg ENNReal.ofNNReal
      (by rw [show R / (r / 2) = (2 * R) / r by ext; push_cast; ring, mul_two_div_rpow])))

/-- Equivalence with open balls: replacing closed balls `closedBall x R` by open balls `ball x R`
in `Metric.assouadDim` yields the same dimension $\dim_{\mathrm{A}}(A)$. -/
theorem assouadDim_eq_iInf_ball (A : Set X) :
    assouadDim A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R →
        (externalCoveringNumber r (A ∩ ball x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))),
        (s : ℝ≥0∞) := by
  refine le_antisymm ?_ (le_iInf₂ fun s ⟨C, hC⟩ ↦ iInf₂_le_of_le s ⟨C, fun _ hx _ _ hr hrR ↦
    (ENat.toENNReal_mono (externalCoveringNumber_mono_set
      (inter_subset_inter_right A ball_subset_closedBall))).trans (hC hx hr hrR)⟩ le_rfl)
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦
    assouadDim_le_of_isAssouadHomogeneous (C := (2 : ℝ≥0) ^ (s : ℝ) * C) fun x hx r R hr hrR ↦ ?_
  have hR_pos : (0 : ℝ) < R := NNReal.coe_pos.mpr (lt_of_lt_of_le hr hrR)
  have hsub : A ∩ closedBall x (R : ℝ) ⊆ A ∩ ball x ((2 * R : ℝ≥0) : ℝ) :=
    inter_subset_inter_right A (closedBall_subset_ball (by push_cast; linarith))
  exact (ENat.toENNReal_mono (externalCoveringNumber_mono_set hsub)).trans
    ((hC hx hr (hrR.trans (by rw [← NNReal.coe_le_coe]; push_cast; linarith))).trans_eq
      (congrArg ENNReal.ofNNReal (mul_two_div_rpow C R r s)))

/-- Equivalence with internal covering numbers on open balls: replacing
`Metric.externalCoveringNumber` and `closedBall x R` by `Metric.coveringNumber` and `ball x R`
yields the same Assouad dimension $\dim_{\mathrm{A}}(A)$. -/
theorem assouadDim_eq_iInf_ball_coveringNumber (A : Set X) :
    assouadDim A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R →
        (coveringNumber r (A ∩ ball x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))),
        (s : ℝ≥0∞) := by
  refine le_antisymm ?_ (le_iInf₂ fun s ⟨C, hC⟩ ↦
    iInf₂_le_of_le s ⟨(2 : ℝ≥0) ^ (s : ℝ) * C, fun x hx r R hr hrR ↦ ?_⟩ le_rfl)
  · rw [assouadDim_eq_iInf_ball]
    exact le_iInf₂ fun s ⟨C, hC⟩ ↦ iInf₂_le_of_le s ⟨C, fun _ hx _ _ hr hrR ↦
      (ENat.toENNReal_mono (externalCoveringNumber_le_coveringNumber _ _)).trans (hC hx hr hrR)⟩
      le_rfl
  · have hcov := ((coveringNumber_two_mul_le_externalCoveringNumber (r / 2)
      (A ∩ ball x R)).trans_eq' (by rw [mul_div_cancel₀ r two_ne_zero])).trans
      (externalCoveringNumber_mono_set (inter_subset_inter_right A ball_subset_closedBall))
    exact (ENat.toENNReal_mono hcov).trans
      ((hC hx (half_pos hr) ((NNReal.half_le_self r).trans hrR)).trans_eq (congrArg ENNReal.ofNNReal
        (by rw [show R / (r / 2) = (2 * R) / r by ext; push_cast; ring, mul_two_div_rpow])))

private lemma exists_isAssouadHomogeneous_of_cutoff {A : Set X} (hA : TotallyBounded A)
    {b D C s : ℝ≥0} (hb : 0 < b) (hD : 0 < D)
    (hcov : ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < R → r < b → R < D →
      (coveringNumber r (A ∩ ball x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))) :
    ∃ C' : ℝ≥0, IsAssouadHomogeneous C' s A := by
  let δ : ℝ≥0 := min (b / 2) (D / 3)
  have hδ_pos : 0 < δ := lt_min (half_pos hb) (div_pos hD (by norm_num))
  have hδ_lt_b : δ < b := (min_le_left _ _).trans_lt (NNReal.half_lt_self hb.ne')
  have h2δ_lt_D : 2 * δ < D := by
    rw [← NNReal.coe_lt_coe]; push_cast
    linarith [NNReal.coe_pos.mpr hD, (show (δ : ℝ) ≤ (D : ℝ) / 3 from min_le_right _ _)]
  have hδ_lt_D : δ < D := (le_mul_of_one_le_left zero_le one_le_two).trans_lt h2δ_lt_D
  obtain ⟨t, htA, ht_fin, ht_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hA (δ : ℝ) (NNReal.coe_pos.mpr hδ_pos)
  let F : Finset X := ht_fin.toFinset
  have hδ_cov : IsCover δ A t := isCover_iff_subset_iUnion_closedBall.mpr fun z hz ↦
    let ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (ht_cov hz)
    mem_iUnion₂.mpr ⟨y, hy, ball_subset_closedBall hzy⟩
  let C' : ℝ≥0 :=
    max 1 (max ((2 : ℝ≥0) ^ (s : ℝ) * C) (max ((F.card : ℝ≥0) * C) (F.card : ℝ≥0)))
  refine ⟨C', fun x hx r R hr hrR ↦ ?_⟩
  have hpow_ge1 : (1 : ℝ≥0) ≤ (R / r) ^ (s : ℝ) :=
    NNReal.one_le_rpow ((one_le_div hr).mpr hrR) s.coe_nonneg
  rcases eq_or_lt_of_le hrR with rfl | hrR_lt
  · have hc1 : IsCover r (A ∩ closedBall x (r : ℝ)) ({x} : Set X) :=
      isCover_iff_subset_iUnion_closedBall.mpr fun z hz ↦ mem_iUnion₂.mpr ⟨x, rfl, hz.2⟩
    exact (by simpa using ENat.toENNReal_mono hc1.externalCoveringNumber_le_encard :
      (externalCoveringNumber r (A ∩ closedBall x (r : ℝ)) : ℝ≥0∞) ≤ 1).trans
      (ENNReal.coe_one.symm.trans_le (ENNReal.coe_le_coe.mpr
        (one_le_mul_of_one_le_of_one_le (le_max_left 1 _) hpow_ge1)))
  · by_cases hRδ : R ≤ δ
    · have hR_pos : (0 : ℝ) < R := NNReal.coe_pos.mpr (lt_trans hr hrR_lt)
      have hsub := inter_subset_inter_right A
        (closedBall_subset_ball (x := x) (by push_cast; linarith : (R : ℝ) < (2 * R : ℝ≥0)))
      exact (ENat.toENNReal_mono ((externalCoveringNumber_mono_set hsub).trans
        (externalCoveringNumber_le_coveringNumber _ _))).trans
        ((hcov hx hr (by rw [← NNReal.coe_lt_coe]; push_cast; linarith [show (r : ℝ) < R from
          hrR_lt]) (hrR_lt.trans (hRδ.trans_lt hδ_lt_b))
          ((mul_le_mul_of_nonneg_left hRδ zero_le).trans_lt h2δ_lt_D)).trans <|
          ENNReal.coe_le_coe.mpr ((mul_two_div_rpow C R r s).symm ▸
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) zero_le))
    · push Not at hRδ
      by_cases hrδ : r < δ
      · have hsub_u : A ∩ closedBall x (R : ℝ) ⊆ ⋃ y ∈ F, A ∩ ball y (δ : ℝ) := fun z ⟨hzA, _⟩ ↦
          let ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (ht_cov hzA)
          mem_iUnion₂.mpr ⟨y, ht_fin.mem_toFinset.mpr hy, hzA, hzy⟩
        have hsum_le : (externalCoveringNumber r (A ∩ closedBall x (R : ℝ)) : ℝ≥0∞) ≤
            ∑ _y ∈ F, (↑(C * (R / r) ^ (s : ℝ)) : ℝ≥0∞) := by
          refine (ENat.toENNReal_mono (externalCoveringNumber_mono_set hsub_u)).trans
            ((externalCoveringNumber_biUnion_le r F _).trans (Finset.sum_le_sum fun y hy ↦ ?_))
          exact ((ENat.toENNReal_mono (externalCoveringNumber_le_coveringNumber _ _)).trans
            (hcov (htA (ht_fin.mem_toFinset.mp hy)) hr hrδ (hrδ.trans hδ_lt_b) hδ_lt_D)).trans
            (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow
              (div_le_div_of_nonneg_right hRδ.le zero_le) s.coe_nonneg) zero_le))
        exact hsum_le.trans <| by
          simpa [Finset.sum_const, nsmul_eq_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
            ← mul_assoc] using ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right
              (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) zero_le)
      · push Not at hrδ
        have hle : externalCoveringNumber r (A ∩ closedBall x (R : ℝ)) ≤ t.encard :=
          ((externalCoveringNumber_anti hrδ).trans
            (externalCoveringNumber_mono_set inter_subset_left)).trans
            hδ_cov.externalCoveringNumber_le_encard
        exact (by simpa [F, ht_fin.encard_eq_coe_toFinset_card, ← ENNReal.coe_natCast] using
          ENat.toENNReal_mono hle : (externalCoveringNumber r (A ∩ closedBall x (R : ℝ)) : ℝ≥0∞) ≤
            ((F.card : ℝ≥0) : ℝ≥0∞)).trans (ENNReal.coe_le_coe.mpr
          ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_mul_of_one_le_right zero_le hpow_ge1)))

/-- Scale-cutoff equivalence on totally bounded sets: restricting the ball radius $R$ in
`Metric.assouadDim_eq_iInf_ball_coveringNumber` to $0 < r < R < b$ for any fixed $b > 0$ yields
the same Assouad dimension $\dim_{\mathrm{A}}(A)$. -/
theorem _root_.TotallyBounded.assouadDim_eq_iInf_scaleCutoff {A : Set X} (hA : TotallyBounded A)
    {b : ℝ≥0} (hb : 0 < b) :
    assouadDim A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < R → R < b →
        (coveringNumber r (A ∩ ball x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))),
        (s : ℝ≥0∞) := by
  refine le_antisymm ?_ (assouadDim_eq_iInf_ball_coveringNumber A ▸ le_iInf₂ fun s ⟨C, hC⟩ ↦
    iInf₂_le_of_le s ⟨C, fun _ hx _ _ hr hrR _ ↦ hC hx hr hrR.le⟩ le_rfl)
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  obtain ⟨C', hC'⟩ := exists_isAssouadHomogeneous_of_cutoff hA hb hb
    fun _ hx _ _ hr hrR _ hRb ↦ hC hx hr hrR hRb
  exact assouadDim_le_of_isAssouadHomogeneous hC'

/-- Diameter-cutoff equivalence on totally bounded sets: restricting to positive prefactors $C > 0$
and scales $0 < r < b$ and $r < R < \mathrm{diam}(A)$ for some $b > 0$ yields the same Assouad
dimension $\dim_{\mathrm{A}}(A)$. -/
theorem _root_.TotallyBounded.assouadDim_eq_iInf_diamCutoff {A : Set X} (hA : TotallyBounded A) :
    assouadDim A =
      ⨅ (s : ℝ≥0) (_ : ∃ b C : ℝ≥0, 0 < b ∧ 0 < C ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < b → r < R → (R : ℝ) < Metric.diam A →
          (coveringNumber r (A ∩ ball x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))),
        (s : ℝ≥0∞) := by
  refine le_antisymm ?_ (assouadDim_eq_iInf_ball_coveringNumber A ▸ le_iInf₂ fun s ⟨C, hC⟩ ↦
    iInf₂_le_of_le s ⟨1, max C 1, zero_lt_one, by positivity, fun _ hx _ _ hr _ hrR _ ↦
      (hC hx hr hrR.le).trans
        (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_left C 1) zero_le))⟩ le_rfl)
  refine le_iInf₂ fun s ⟨b, C, hb, _, hC⟩ ↦ ?_
  by_cases hdiam : 0 < Metric.diam A
  · obtain ⟨C', hC'⟩ := exists_isAssouadHomogeneous_of_cutoff hA hb (Real.toNNReal_pos.mpr hdiam)
      fun _ hx _ _ hr hrR hrb hRD ↦ hC hx hr hrb hrR
        ((Real.coe_toNNReal _ hdiam.le) ▸ NNReal.coe_lt_coe.mpr hRD)
    exact assouadDim_le_of_isAssouadHomogeneous hC'
  · rw [assouadDim_eq_zero_of_forall_dist_eq_zero fun x hx y hy ↦ le_antisymm
      ((Metric.dist_le_diam_of_mem hA.isBounded hx hy).trans_eq
        (le_antisymm (not_lt.mp hdiam) Metric.diam_nonneg)) dist_nonneg]
    exact zero_le

/-- Diameter-cutoff equivalence on compact sets: corollary of
`TotallyBounded.assouadDim_eq_iInf_diamCutoff`. -/
theorem _root_.IsCompact.assouadDim_eq_iInf_diamCutoff {A : Set X} (hA : IsCompact A) :
    assouadDim A =
      ⨅ (s : ℝ≥0) (_ : ∃ b C : ℝ≥0, 0 < b ∧ 0 < C ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < b → r < R → (R : ℝ) < Metric.diam A →
          (coveringNumber r (A ∩ ball x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))),
        (s : ℝ≥0∞) :=
  hA.totallyBounded.assouadDim_eq_iInf_diamCutoff

end AssouadDimensionCutoffs

/-! ### Lower Dimension Scale-Cutoff and Diameter-Cutoff Equivalences -/

section LowerDimensionCutoffs

variable {X : Type*} [PseudoMetricSpace X]

/-- Internal-covering scale-cutoff equivalence: for any fixed positive threshold $\rho_0 > 0$,
replacing external covering numbers and $\varepsilon, \rho \in (0, 1)$ by internal covering numbers
`Metric.coveringNumber` over pairs of radii $0 < r < R < \rho_0$ yields the exact same lower
dimension $\dim_{\mathrm{L}}(A)$. -/
theorem lowerDim_eq_iSup_coveringNumber_scaleCutoff {ρ₀ : ℝ≥0} (hρ₀ : 0 < ρ₀) (A : Set X) :
    lowerDim A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < R → R < ρ₀ →
          ↑(c * (R / r) ^ (s : ℝ)) ≤ (coveringNumber r (A ∩ ball x R) : ℝ≥0∞)),
        (s : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · rw [lowerDim_eq_iSup_scaleCutoff hρ₀ A]
    refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦ le_iSup₂_of_le s ⟨c, hA, hc, ?_⟩ le_rfl
    intro x hx r R hr0 hrR hRρ₀
    have hR0 : 0 < R := hr0.trans hrR
    let ε : ℝ≥0 := r / R
    have hbound := h hx (div_pos hr0 hR0) ((div_lt_one hR0).mpr hrR) hR0 hRρ₀
    rw [inv_div r R, div_mul_cancel₀ r hR0.ne'] at hbound
    exact hbound.trans (ENat.toENNReal_mono (externalCoveringNumber_le_coveringNumber _ _))
  · rw [lowerDim_eq_iSup_scaleCutoff hρ₀ A]
    refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦ ?_
    let c' : ℝ≥0 := min c 1 * (2 : ℝ≥0)⁻¹ ^ (s : ℝ)
    refine le_iSup₂_of_le s ⟨c', hA, by positivity, fun x hx ε R hε0 hε1 hR0 hRρ₀ ↦ ?_⟩ le_rfl
    by_cases hε : ε < 1 / 2
    · have hr0 : 0 < 2 * ε * R := by positivity
      have h2ε1 : 2 * ε < 1 := by rw [← NNReal.coe_lt_coe] at hε ⊢; push_cast at hε ⊢; linarith
      have hrR : 2 * ε * R < R := (mul_lt_mul_of_pos_right h2ε1 hR0).trans_eq (one_mul R)
      have hcov : coveringNumber (2 * ε * R) (A ∩ ball x R) ≤
          externalCoveringNumber (ε * R) (A ∩ ball x R) := by
        rw [mul_assoc]
        exact coveringNumber_two_mul_le_externalCoveringNumber (ε * R) (A ∩ ball x R)
      have hratio : R / (2 * ε * R) = (2 : ℝ≥0)⁻¹ * ε⁻¹ := by
        ext; push_cast; field_simp [(NNReal.coe_pos.mpr hR0).ne']
      have hconst : c' * ε⁻¹ ^ (s : ℝ) ≤ c * (R / (2 * ε * R)) ^ (s : ℝ) := by
        rw [hratio, NNReal.mul_rpow]; dsimp [c']; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (min_le_left c 1) zero_le
      exact (ENNReal.coe_le_coe.mpr hconst).trans
        ((h hx hr0 hrR hRρ₀).trans (ENat.toENNReal_mono hcov))
    · push Not at hε
      have hne : (A ∩ ball x R).Nonempty := ⟨x, hx, mem_ball_self (NNReal.coe_pos.mpr hR0)⟩
      have h1_le : (1 : ℝ≥0∞) ≤ (externalCoveringNumber (ε * R) (A ∩ ball x R) : ℝ≥0∞) := by
        simpa using ENat.toENNReal_mono (Order.one_le_iff_pos.mpr
          (externalCoveringNumber_pos_iff.mpr hne))
      have hprod_le1 : (2 : ℝ≥0)⁻¹ * ε⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hε0]; simpa only [one_div] using hε
      have hle1 : c' * ε⁻¹ ^ (s : ℝ) ≤ 1 := calc
        c' * ε⁻¹ ^ (s : ℝ) = min c 1 * ((2 : ℝ≥0)⁻¹ * ε⁻¹) ^ (s : ℝ) := by
          dsimp [c']; rw [mul_assoc, ← NNReal.mul_rpow]
        _ ≤ 1 * 1 := mul_le_mul' (min_le_right c 1) (NNReal.rpow_le_one hprod_le1 s.coe_nonneg)
        _ = 1 := mul_one 1
      exact (ENNReal.coe_le_coe.mpr hle1).trans h1_le

/-- Diameter-cutoff equivalence: for any subset $A \subseteq X$ with positive diameter
$0 < \mathrm{diam}(A)$, $\dim_{\mathrm{L}}(A)$ equals the supremum of exponents $s \ge 0$
admitting $b, c > 0$ such that
$c \cdot (R / r)^s \le N_r(A \cap B(x, R))$ for all $x \in A$ and all $0 < r < b$ with
$r < R < \mathrm{diam}(A)$. -/
theorem lowerDim_eq_iSup_diamCutoff {A : Set X} (hA : 0 < Metric.diam A) :
    lowerDim A =
      ⨆ (s : ℝ≥0) (_ : ∃ b c : ℝ≥0, 0 < b ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < b → r < R → (R : ℝ) < Metric.diam A →
          ↑(c * (R / r) ^ (s : ℝ)) ≤ (coveringNumber r (A ∩ ball x R) : ℝ≥0∞)),
        (s : ℝ≥0∞) := by
  have hAne : A.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, diam_empty] at hA; exact lt_irrefl 0 hA
  let ρ₀ : ℝ≥0 := Real.toNNReal (Metric.diam A)
  have hρ₀_coe : (ρ₀ : ℝ) = Metric.diam A := Real.coe_toNNReal _ hA.le
  have hρ₀ : 0 < ρ₀ := Real.toNNReal_pos.mpr hA
  refine le_antisymm ?_ ?_
  · rw [lowerDim_eq_iSup_coveringNumber_scaleCutoff hρ₀ A]
    refine iSup₂_le fun s ⟨c, _, hc, h⟩ ↦
      le_iSup₂_of_le s ⟨ρ₀, c, hρ₀, hc, fun x hx r R hr0 _ hrR hRdiam ↦ ?_⟩ le_rfl
    exact h hx hr0 hrR (NNReal.coe_lt_coe.mp (hRdiam.trans_eq hρ₀_coe.symm))
  · refine iSup₂_le fun s ⟨b, c, hb, hc, h⟩ ↦ ?_
    let ρ₁ : ℝ≥0 := min b ρ₀; have hρ₁ : 0 < ρ₁ := lt_min hb hρ₀
    rw [lowerDim_eq_iSup_coveringNumber_scaleCutoff hρ₁ A]
    refine le_iSup₂_of_le s ⟨c, hAne, hc, fun x hx r R hr0 hrR hRρ₁ ↦ ?_⟩ le_rfl
    exact h hx hr0 (hrR.trans (hRρ₁.trans_le (min_le_left b ρ₀))) hrR
      (hρ₀_coe ▸ NNReal.coe_lt_coe.mpr (hRρ₁.trans_le (min_le_right b ρ₀)))

end LowerDimensionCutoffs

/-! ### Assouad Spectrum Scale-Cutoff Equivalences -/

section AssouadSpectrumCutoffs

variable {X : Type*} [PseudoMetricSpace X]

private lemma hasAssouadSpectrumScaling_of_le_cutoff {A : Set X} {C s δ : ℝ≥0} {θ : ℝ}
    (hAbdd : Bornology.IsBounded A) (htb : TotallyBounded A) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hδ0 : 0 < δ)
    (h : ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R ≤ δ →
      (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤
        ↑(C * (R / R ^ θ⁻¹) ^ (s : ℝ))) :
    ∃ C' : ℝ≥0, HasAssouadSpectrumScaling C' θ s A := by
  let M₀ : ℝ≥0 := (externalCoveringNumber (δ ^ θ⁻¹) A).toNat
  have hM0 := enat_toNat_eq_of_lt_top
    (totallyBounded_externalCoveringNumber_lt_top htb (nnreal_rpow_pos hδ0 θ⁻¹))
  refine ⟨max M₀ C, hAbdd, fun x hx R hR0 hR1 ↦ ?_⟩
  by_cases hRδ : R ≤ δ
  · exact (h hx hR0 hRδ).trans
      (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_right M₀ C) zero_le))
  · have hcov : (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤ M₀ :=
      (ENat.toENNReal_mono ((externalCoveringNumber_anti
        (NNReal.rpow_le_rpow (le_of_not_ge hRδ) (inv_nonneg.mpr hθ.1.le))).trans
        (externalCoveringNumber_mono_set inter_subset_left))).trans hM0.symm.le
    exact hcov.trans (ENNReal.coe_le_coe.mpr (((le_max_left M₀ C).trans_eq (mul_one _).symm).trans
      (mul_le_mul_of_nonneg_left (NNReal.one_le_rpow
        ((one_le_div (nnreal_rpow_pos hR0 θ⁻¹)).mpr (rpow_inv_le_self hθ hR0 hR1))
        s.coe_nonneg) zero_le)))

/-- Closed scale-cutoff equivalence for `Metric.assouadSpectrum` on totally bounded sets. -/
theorem _root_.TotallyBounded.assouadSpectrum_eq_iInf_scaleCutoff_le
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {A : Set X} (hA : TotallyBounded A)
    {b : ℝ≥0} (hb : 0 < b) :
    assouadSpectrum θ A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R ≤ b →
        (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤
          ↑(C * (R / R ^ θ⁻¹) ^ (s : ℝ))), (s : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun _ ⟨_, hC⟩ ↦ assouadSpectrum_le_of_hasAssouadSpectrumScaling
      (hasAssouadSpectrumScaling_of_le_cutoff hA.isBounded hA hθ hb hC).choose_spec)
    (le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_)
  let M₀ : ℝ≥0 := (externalCoveringNumber 1 A).toNat
  have hM₀ : (M₀ : ℝ≥0∞) = externalCoveringNumber 1 A :=
    enat_toNat_eq_of_lt_top (totallyBounded_externalCoveringNumber_lt_top hA zero_lt_one)
  let q : ℝ≥0 := (b / b ^ θ⁻¹) ^ (s : ℝ)
  have hq : 0 < q := nnreal_rpow_pos (div_pos hb (nnreal_rpow_pos hb θ⁻¹)) (s : ℝ)
  refine iInf₂_le s ⟨max C (M₀ / q), fun x hx R hR0 hRb ↦ ?_⟩
  by_cases hR1 : R ≤ 1
  · exact (hC.2 hx hR0 hR1).trans
      (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_left C (M₀ / q)) zero_le))
  · have hcov : (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤ M₀ :=
      (ENat.toENNReal_mono ((externalCoveringNumber_anti (NNReal.one_le_rpow (not_le.mp hR1).le
        (inv_nonneg.mpr hθ.1.le))).trans
          (externalCoveringNumber_mono_set inter_subset_left))).trans hM₀.symm.le
    have hdiv := mul_div_rpow_inv_le ((one_le_div hR0).mpr hRb) hθ hR0
    rw [div_mul_cancel₀ b hR0.ne'] at hdiv
    exact hcov.trans (ENNReal.coe_le_coe.mpr ((div_mul_cancel₀ M₀ hq.ne').symm.trans_le
      (mul_le_mul (le_max_right C (M₀ / q)) (NNReal.rpow_le_rpow hdiv s.coe_nonneg)
        zero_le zero_le)))

/-- Strict scale-cutoff equivalence for `Metric.assouadSpectrum` on totally bounded sets. -/
theorem _root_.TotallyBounded.assouadSpectrum_eq_iInf_scaleCutoff
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {A : Set X} (hA : TotallyBounded A)
    {b : ℝ≥0} (hb : 0 < b) :
    assouadSpectrum θ A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R < b →
        (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤
          ↑(C * (R / R ^ θ⁻¹) ^ (s : ℝ))), (s : ℝ≥0∞) :=
  le_antisymm
    (le_iInf₂ fun _ ⟨_, hC⟩ ↦ assouadSpectrum_le_of_hasAssouadSpectrumScaling
      (hasAssouadSpectrumScaling_of_le_cutoff hA.isBounded hA hθ (half_pos hb)
        fun _ hx _ hR0 hRb ↦ hC hx hR0 (hRb.trans_lt (half_lt_self hb))).choose_spec)
    ((le_iInf₂ fun s ⟨C, hC⟩ ↦ iInf₂_le s ⟨C, fun _ hx _ hR0 hRb ↦ hC hx hR0 hRb.le⟩).trans_eq
      (hA.assouadSpectrum_eq_iInf_scaleCutoff_le hθ hb).symm)

end AssouadSpectrumCutoffs

end Metric

end
