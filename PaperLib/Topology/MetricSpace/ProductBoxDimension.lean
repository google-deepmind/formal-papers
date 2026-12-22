module

public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Topology.MetricSpace.BoxDimension

/-!
# Product Upper Box-Counting Dimension and Exact Realization

This module bridges the two Layer 3 upper box-counting dimension formalizations
(`Metric.upperBoxDim` in $\mathbb{R}_{\ge 0\infty}$ via power-law scaling and `Metric.eUpperBoxDim`
/ `Metric.realUpperBoxDim` via logarithmic `Filter.limsup`), proves bi-Lipschitz invariance,
product lower and upper bounds, and invariance between the $\ell^\infty$ max and $\ell^1$ sum
product metrics, and establishes the sharp Wei--Wen--Wen exact realization theorem together with
its sharp lower-bound obstruction.

## Main declarations

- `Metric.eUpperBoxDim_eq_coe_upperBoxDim`, `Metric.hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top`,
  `Metric.upperBoxDim_eq_ofReal_realUpperBoxDim`, `Metric.realUpperBoxDim_eq_toReal_upperBoxDim`:
  exact bridge between `Metric.eUpperBoxDim` / `Metric.realUpperBoxDim` and `Metric.upperBoxDim`.
- `BiLipschitzOnWith.totallyBounded_image_iff`, `BiLipschitzOnWith.eUpperBoxDim_image`,
  `BiLipschitzOnWith.hasFiniteUpperBoxDim_image_iff`, `BiLipschitzOnWith.realUpperBoxDim_image`:
  bi-Lipschitz invariance of total boundedness and all upper box-counting dimension variants.
- `Metric.upperBoxDim_prod_ge_left`, `Metric.upperBoxDim_prod_ge_right`,
  `Metric.max_upperBoxDim_le_prod`, `Metric.upperBoxDim_prod_le`,
  `Metric.eUpperBoxDim_prod_ge_left`, `Metric.eUpperBoxDim_prod_ge_right`,
  `Metric.max_eUpperBoxDim_le_prod`, `Metric.realUpperBoxDim_prod_ge_left`,
  `Metric.realUpperBoxDim_prod_ge_right`, `Metric.max_realUpperBoxDim_le_prod`:
  two-sided product inequalities $\max(\overline{\dim}_{\mathrm{B}}(A),
  \overline{\dim}_{\mathrm{B}}(B)) \le \overline{\dim}_{\mathrm{B}}(A \times B) \le
  \overline{\dim}_{\mathrm{B}}(A) + \overline{\dim}_{\mathrm{B}}(B)$.
- `Metric.sumProdPseudoMetricSpace`, `Metric.sumProdMetricSpace`,
  `Metric.biLipschitzWith_id_sumProdPseudoMetricSpace`, `Metric.upperBoxDim_sumProd_eq`,
  `Metric.hasFiniteUpperBoxDim_sumProd_iff`, `Metric.eUpperBoxDim_sumProd_eq`,
  `Metric.realUpperBoxDim_sumProd_eq`, `Metric.sumProdMetricSpace_dist_real_witness`:
  the $\ell^1$ sum product metric $d_X + d_Y$ preserving the product uniformity and bornology,
  its $(1, 2)$-bi-Lipschitz equivalence with the max metric, and exact dimension equality.
- `Metric.not_exists_prod_dim_lt_max`,
  `Metric.exists_compactSpace_realUpperBoxDim_prod_eq`,
  `Metric.exists_compactSpace_sumProd_realUpperBoxDim_prod_eq`,
  `Metric.exists_compactSpace_upperBoxDim_prod_eq`,
  `Metric.exists_compactSpace_realUpperBoxDim_prod_lt_add`:
  sharp obstruction for $\lambda < \max(\beta, \gamma)$, Wei--Wen--Wen exact realization for all
  $\beta, \gamma \ge 0$ and $\max(\beta, \gamma) \le \lambda \le \gamma + \beta$ under both
  product metrics, and a strict product subadditivity witness.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped ENNReal NNReal Uniformity

namespace Metric

/-! ### Bridge Between `upperBoxDim` and `eUpperBoxDim` -/

section Bridge

variable {X : Type*} [PseudoMetricSpace X]

private lemma tendsto_add_div_neg_log_ereal (a b : ℝ) :
    Tendsto (fun r : ℝ ↦ ((a + b / -Real.log r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (a : EReal)) := by
  refine (continuous_coe_real_ereal.tendsto a).comp ?_
  have h0 : Tendsto (fun r : ℝ ↦ b / -Real.log r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  simpa only [add_zero] using tendsto_const_nhds.add h0

private lemma coveringNumber_ne_top_of_totallyBounded {K : Set X} (hK : TotallyBounded K)
    {ε : ℝ≥0} (hε : 0 < ε) : coveringNumber ε K ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded hε hK)

private lemma eUpperBoxDim_le_of_hasBoxScaling {K : Set X} {C s : ℝ≥0}
    (hK : TotallyBounded K) (h : HasBoxScaling C s K) :
    eUpperBoxDim K ≤ ((s : ℝ) : EReal) := by
  rw [eUpperBoxDim_eq_limsup_coveringNumber hK]
  let C' : ℝ := max (C : ℝ) 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  rw [← (tendsto_add_div_neg_log_ereal (s : ℝ) (Real.log C')).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hnlog_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr.1 hr.2)
  rw [boxDimScaleRatio_apply, EReal.coe_le_coe_iff]
  set N : ℕ := (coveringNumber r.toNNReal K).toNat
  rcases N.eq_zero_or_pos with hN0 | hNpos
  · rw [hN0, Nat.cast_zero, Real.log_zero, zero_div]
    exact add_nonneg s.coe_nonneg (div_nonneg (Real.log_nonneg hC'1) hnlog_pos.le)
  · have hr_nn_pos : 0 < r.toNNReal := Real.toNNReal_pos.mpr hr.1
    have hcov := (hasBoxScaling_iff.mp h).2 hr_nn_pos (Real.toNNReal_le_iff_le_coe.mpr hr.2.le)
    have hfin := coveringNumber_ne_top_of_totallyBounded hK hr_nn_pos
    have hN_coe : ((N : ℕ∞) : ℝ≥0∞) ≤ ↑(C * r.toNNReal⁻¹ ^ (s : ℝ)) := by
      simpa only [N, ENat.natCast_toNat hfin] using hcov
    rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at hN_coe
    have hscale : ((C * r.toNNReal⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) = (C : ℝ) * r ^ (-(s : ℝ)) := by
      rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv, Real.coe_toNNReal r hr.1.le,
        Real.inv_rpow hr.1.le, Real.rpow_neg hr.1.le]
    have hN_real : (N : ℝ) ≤ C' * r ^ (-(s : ℝ)) :=
      (by simpa only [NNReal.coe_natCast, hscale] using hN_coe : (N : ℝ) ≤ _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.1.le _))
    have hlog_le : Real.log (N : ℝ) ≤ Real.log C' + (-(s : ℝ)) * Real.log r :=
      (Real.log_le_log (Nat.cast_pos.mpr hNpos) hN_real).trans_eq
        ((Real.log_mul (zero_lt_one.trans_le hC'1).ne' (Real.rpow_pos_of_pos hr.1 _).ne').trans
          (by rw [Real.log_rpow hr.1]))
    rw [div_le_iff₀ hnlog_pos]
    calc Real.log (N : ℝ)
      _ ≤ Real.log C' + (-(s : ℝ)) * Real.log r := hlog_le
      _ = ((s : ℝ) + Real.log C' / -Real.log r) * -Real.log r := by
          rw [add_mul, div_mul_cancel₀ _ hnlog_pos.ne']; ring

private lemma exists_hasBoxScaling_of_eUpperBoxDim_lt {K : Set X} {s : ℝ≥0}
    (hK : TotallyBounded K) (hs : eUpperBoxDim K < ((s : ℝ) : EReal)) :
    ∃ C : ℝ≥0, HasBoxScaling C s K := by
  rw [eUpperBoxDim_eq_limsup_coveringNumber hK] at hs
  have hev := eventually_lt_of_limsup_lt hs
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ₀, hδ₀, hδ_lt⟩
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (by norm_num)
  let δ₂ : ℝ≥0 := (δ / 2).toNNReal
  have hδ₂_pos : 0 < δ₂ := Real.toNNReal_pos.mpr (half_pos hδ_pos)
  let M : ℕ := (coveringNumber δ₂ K).toNat
  let C : ℝ≥0 := max 1 (M : ℝ≥0)
  refine ⟨C, hasBoxScaling_iff.mpr ⟨hK.isBounded, fun ε hε0 hε1 ↦ ?_⟩⟩
  rw [← ENat.natCast_toNat (coveringNumber_ne_top_of_totallyBounded hK hε0), ENat.toENNReal_coe,
    ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  by_cases hε_lt : (ε : ℝ) < δ
  · have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε0
    have hlt := hδ_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
                          exact hε_lt.trans_le (min_le_left _ _)) hε_pos
    rw [boxDimScaleRatio_apply, EReal.coe_lt_coe_iff, Real.toNNReal_coe] at hlt
    have hnlog_pos : 0 < -Real.log (ε : ℝ) :=
      neg_pos.mpr (Real.log_neg hε_pos (hε_lt.trans ((min_le_right _ _).trans_lt (by norm_num))))
    have hrpow_pos : 0 < (ε : ℝ)⁻¹ ^ (s : ℝ) := Real.rpow_pos_of_pos (inv_pos.mpr hε_pos) _
    have hnat_le : ((coveringNumber ε K).toNat : ℝ) ≤ (ε : ℝ)⁻¹ ^ (s : ℝ) := by
      rcases ((coveringNumber ε K).toNat).eq_zero_or_pos with h0 | hpos
      · rw [h0, Nat.cast_zero]; exact hrpow_pos.le
      · have hexp := Real.exp_lt_exp.mpr ((div_lt_iff₀ hnlog_pos).mp hlt)
        rw [Real.exp_log (Nat.cast_pos.mpr hpos)] at hexp
        have hrhs : Real.exp ((s : ℝ) * -Real.log (ε : ℝ)) = (ε : ℝ)⁻¹ ^ (s : ℝ) := by
          rw [show (s : ℝ) * -Real.log (ε : ℝ) = Real.log (ε : ℝ)⁻¹ * (s : ℝ) by
            rw [Real.log_inv]; ring]
          exact (Real.rpow_def_of_pos (inv_pos.mpr hε_pos) (s : ℝ)).symm
        exact (hrhs ▸ hexp).le
    have hC1 : (1 : ℝ) ≤ C := NNReal.coe_le_coe.mpr (le_max_left 1 (M : ℝ≥0))
    push_cast
    exact hnat_le.trans (by simpa using mul_le_mul_of_nonneg_right hC1 hrpow_pos.le)
  · push Not at hε_lt
    have hM_le : (coveringNumber ε K).toNat ≤ M :=
      ENat.toNat_le_toNat (coveringNumber_anti (by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (half_pos hδ_pos).le]; linarith))
        (coveringNumber_ne_top_of_totallyBounded hK hδ₂_pos)
    have hone_pow : (1 : ℝ) ≤ (ε : ℝ)⁻¹ ^ (s : ℝ) :=
      Real.one_le_rpow ((one_le_inv₀ (NNReal.coe_pos.mpr hε0)).mpr (NNReal.coe_le_coe.mpr hε1))
        s.coe_nonneg
    have hCM : (M : ℝ) ≤ C := NNReal.coe_le_coe.mpr (le_max_right 1 (M : ℝ≥0))
    push_cast
    exact ((Nat.cast_le.mpr hM_le).trans hCM).trans
      (by simpa using mul_le_mul_of_nonneg_left hone_pow C.coe_nonneg)

/-- On any totally bounded subset $K \subseteq X$ of a pseudometric space, the logarithmic
`Filter.limsup` upper box-counting dimension `Metric.eUpperBoxDim K` agrees identically with the
power-law upper box-counting dimension `Metric.upperBoxDim K` coerced from
$\mathbb{R}_{\ge 0\infty}$ to $\overline{\mathbb{R}}$. -/
theorem eUpperBoxDim_eq_coe_upperBoxDim {K : Set X} (hK : TotallyBounded K) :
    eUpperBoxDim K = (upperBoxDim K : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases lt_or_ge y ⊤ with hy_top | hy_top
    · have hy_nn : (0 : EReal) ≤ y := (EReal.coe_ennreal_nonneg (upperBoxDim K)).trans hy.le
      let y_nn : ℝ≥0 := ⟨y.toReal, EReal.toReal_nonneg hy_nn⟩
      have hy_enn : ((y_nn : ℝ≥0∞) : EReal) = y :=
        EReal.coe_toReal hy_top.ne (ne_bot_of_le_ne_bot EReal.zero_ne_bot hy_nn)
      rw [← hy_enn, EReal.coe_ennreal_lt_coe_ennreal_iff] at hy
      obtain ⟨s, hs_lt, _, hC⟩ := exists_hasBoxScaling_of_upperBoxDim_lt hy
      exact (eUpperBoxDim_le_of_hasBoxScaling hK hC).trans
        (hy_enn ▸ (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hs_lt).le)
    · exact le_top.trans hy_top
  · rcases eq_or_lt_of_le (le_top : eUpperBoxDim K ≤ ⊤) with htop | hlt
    · rw [htop]; exact le_top
    · let d : ℝ≥0 := ⟨realUpperBoxDim K, realUpperBoxDim_nonneg K⟩
      have hd_eq : ((d : ℝ≥0∞) : EReal) = eUpperBoxDim K := coe_realUpperBoxDim_of_lt_top hlt
      rw [← hd_eq, EReal.coe_ennreal_le_coe_ennreal_iff]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨_, hC⟩ := exists_hasBoxScaling_of_eUpperBoxDim_lt hK (hd_eq ▸
        EReal.coe_ennreal_lt_coe_ennreal_iff.mpr
          (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right d hε)))
      simpa only [ENNReal.coe_add] using upperBoxDim_le_of_hasBoxScaling hC

private lemma totallyBounded_of_hasBoxScaling {K : Set X} {C s : ℝ≥0}
    (h : HasBoxScaling C s K) : TotallyBounded K := by
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  let δ : ℝ≥0 := min (ε / 2).toNNReal 1
  have hcov_ne : coveringNumber δ K ≠ ⊤ := fun htop ↦ by
    have hle := (hasBoxScaling_iff.mp h).2
      (lt_min (Real.toNNReal_pos.mpr (half_pos hε)) zero_lt_one) (min_le_right _ _)
    rw [htop, ENat.toENNReal_top] at hle; exact ENNReal.coe_ne_top (top_le_iff.mp hle)
  obtain ⟨D, _, hDf, hD_cov, _⟩ := exists_set_encard_eq_coveringNumber hcov_ne
  refine ⟨D, hDf, fun x hx ↦ ?_⟩
  rcases mem_iUnion₂.mp (hD_cov.subset_iUnion_closedBall hx) with ⟨y, hyD, hxy⟩
  have hδ_lt : (δ : ℝ) < ε := by
    have h1 : (δ : ℝ) ≤ ((ε / 2).toNNReal : ℝ) := NNReal.coe_le_coe.mpr (min_le_left _ _)
    rw [Real.coe_toNNReal _ (half_pos hε).le] at h1; linarith
  exact mem_iUnion₂.mpr ⟨y, hyD, mem_ball.mpr ((mem_closedBall.mp hxy).trans_lt hδ_lt)⟩

/-- Unconditional equivalence between `Metric.HasFiniteUpperBoxDim K` and finiteness of
`Metric.upperBoxDim K` in $\mathbb{R}_{\ge 0\infty}$. -/
theorem hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top {K : Set X} :
    HasFiniteUpperBoxDim K ↔ upperBoxDim K < ⊤ := by
  refine ⟨fun hK ↦ ?_, fun hlt ↦ ?_⟩
  · have hlt := hK.eUpperBoxDim_lt_top
    rw [eUpperBoxDim_eq_coe_upperBoxDim hK.totallyBounded] at hlt
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp (by simpa using hlt)
  · obtain ⟨_, _, _, hC⟩ := exists_hasBoxScaling_of_upperBoxDim_lt hlt
    have htb := totallyBounded_of_hasBoxScaling hC
    refine hasFiniteUpperBoxDim_iff.mpr ⟨htb, ?_⟩
    rw [eUpperBoxDim_eq_coe_upperBoxDim htb]
    simpa using EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hlt

/-- Under `Metric.HasFiniteUpperBoxDim K`, `Metric.upperBoxDim K` equals
`ENNReal.ofReal (Metric.realUpperBoxDim K)`. -/
theorem upperBoxDim_eq_ofReal_realUpperBoxDim {K : Set X} (hK : HasFiniteUpperBoxDim K) :
    upperBoxDim K = ENNReal.ofReal (realUpperBoxDim K) := by
  have h1 : (upperBoxDim K : EReal) = (realUpperBoxDim K : EReal) := by
    rw [← eUpperBoxDim_eq_coe_upperBoxDim hK.totallyBounded, hK.coe_realUpperBoxDim]
  have h2 : ((ENNReal.ofReal (realUpperBoxDim K) : ℝ≥0∞) : EReal) =
      (realUpperBoxDim K : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (realUpperBoxDim_nonneg K)]
  exact EReal.coe_ennreal_injective (h1.trans h2.symm)

/-- Under `Metric.HasFiniteUpperBoxDim K`, `Metric.realUpperBoxDim K` equals
`(Metric.upperBoxDim K).toReal`. -/
theorem realUpperBoxDim_eq_toReal_upperBoxDim {K : Set X} (hK : HasFiniteUpperBoxDim K) :
    realUpperBoxDim K = (upperBoxDim K).toReal := by
  rw [upperBoxDim_eq_ofReal_realUpperBoxDim hK, ENNReal.toReal_ofReal (realUpperBoxDim_nonneg K)]

end Bridge

/-! ### Bi-Lipschitz Invariance of `eUpperBoxDim` and `realUpperBoxDim` -/

section BiLipschitzTransfer

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A $(K_1, K_2)$-bi-Lipschitz map on $A \subseteq X$ preserves total boundedness in both
directions. -/
theorem _root_.BiLipschitzOnWith.totallyBounded_image_iff {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f A) :
    TotallyBounded (f '' A) ↔ TotallyBounded A := by
  have h1 := _root_.totallyBounded_image_iff
    (biLipschitzOnWith_iff_restrict.mp hf).isUniformInducing (s := (univ : Set A))
  have h2 := _root_.totallyBounded_image_iff (⟨rfl⟩ : IsUniformInducing (Subtype.val : A → X))
    (s := (univ : Set A))
  simpa [Set.domRestrict] using h1.trans h2.symm

/-- Bi-Lipschitz invariance of `Metric.eUpperBoxDim` on totally bounded subsets. -/
theorem _root_.BiLipschitzOnWith.eUpperBoxDim_image {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f A) (hA : TotallyBounded A) :
    eUpperBoxDim (f '' A) = eUpperBoxDim A := by
  rw [eUpperBoxDim_eq_coe_upperBoxDim (hf.totallyBounded_image_iff.mpr hA),
    eUpperBoxDim_eq_coe_upperBoxDim hA, hf.upperBoxDim_image]

/-- Bi-Lipschitz invariance of `Metric.HasFiniteUpperBoxDim`. -/
theorem _root_.BiLipschitzOnWith.hasFiniteUpperBoxDim_image_iff {K₁ K₂ : ℝ≥0} {f : X → Y}
    {A : Set X} (hf : BiLipschitzOnWith K₁ K₂ f A) :
    HasFiniteUpperBoxDim (f '' A) ↔ HasFiniteUpperBoxDim A := by
  rw [hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top, hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top,
    hf.upperBoxDim_image]

/-- Bi-Lipschitz invariance of `Metric.realUpperBoxDim` on totally bounded subsets. -/
theorem _root_.BiLipschitzOnWith.realUpperBoxDim_image {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f A) (hA : TotallyBounded A) :
    realUpperBoxDim (f '' A) = realUpperBoxDim A := by
  rw [realUpperBoxDim_def, realUpperBoxDim_def, hf.eUpperBoxDim_image hA]

end BiLipschitzTransfer

/-! ### Product Lower and Upper Bounds -/

section ProductBounds

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma upperBoxDim_image_le_of_lipschitzWith_one {Z W : Type*}
    [PseudoMetricSpace Z] [PseudoMetricSpace W] {f : Z → W} (hf : LipschitzWith 1 f) (S : Set Z) :
    upperBoxDim (f '' S) ≤ upperBoxDim S :=
  le_iInf₂ fun _ ⟨C, hC⟩ ↦ upperBoxDim_le_of_hasBoxScaling (C := C)
    ⟨hf.isBounded_image (hasBoxScaling_iff.mp hC).1, fun ε hε0 hε1 ↦ by
      have hcov := coveringNumber_image_le_of_lipschitzOnWith (ε := ε) (hf.lipschitzOnWith (s := S))
      rw [one_mul] at hcov
      exact (ENat.toENNReal_mono hcov).trans ((hasBoxScaling_iff.mp hC).2 hε0 hε1)⟩

/-- Product lower bound for `Metric.upperBoxDim` in the first factor: whenever $B$ is nonempty,
$\overline{\dim}_{\mathrm{B}}(A) \le \overline{\dim}_{\mathrm{B}}(A \times B)$. -/
theorem upperBoxDim_prod_ge_left {A : Set X} {B : Set Y} (hB : B.Nonempty) :
    upperBoxDim A ≤ upperBoxDim (A ×ˢ B) := by
  have h := upperBoxDim_image_le_of_lipschitzWith_one
    (f := (Prod.fst : X × Y → X)) (fun _ _ ↦ by simp [Prod.edist_eq]) (A ×ˢ B)
  rwa [fst_image_prod A hB] at h

/-- Product lower bound for `Metric.upperBoxDim` in the second factor: whenever $A$ is nonempty,
$\overline{\dim}_{\mathrm{B}}(B) \le \overline{\dim}_{\mathrm{B}}(A \times B)$. -/
theorem upperBoxDim_prod_ge_right {A : Set X} {B : Set Y} (hA : A.Nonempty) :
    upperBoxDim B ≤ upperBoxDim (A ×ˢ B) := by
  have h := upperBoxDim_image_le_of_lipschitzWith_one
    (f := (Prod.snd : X × Y → Y)) (fun _ _ ↦ by simp [Prod.edist_eq]) (A ×ˢ B)
  rwa [snd_image_prod hA B] at h

/-- Combined product lower bound for `Metric.upperBoxDim`: whenever $A$ and $B$ are nonempty,
$\max(\overline{\dim}_{\mathrm{B}}(A), \overline{\dim}_{\mathrm{B}}(B)) \le
\overline{\dim}_{\mathrm{B}}(A \times B)$. -/
theorem max_upperBoxDim_le_prod {A : Set X} {B : Set Y} (hA : A.Nonempty) (hB : B.Nonempty) :
    max (upperBoxDim A) (upperBoxDim B) ≤ upperBoxDim (A ×ˢ B) :=
  max_le (upperBoxDim_prod_ge_left hB) (upperBoxDim_prod_ge_right hA)

private lemma coveringNumber_prod_le (ε : ℝ≥0) (A : Set X) (B : Set Y) :
    coveringNumber ε (A ×ˢ B) ≤ coveringNumber ε A * coveringNumber ε B := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp [coveringNumber_empty]
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · simp [coveringNumber_empty]
  by_cases hA_top : coveringNumber ε A = ⊤
  · simp [hA_top, mt coveringNumber_eq_zero.mp hB_ne.ne_empty]
  by_cases hB_top : coveringNumber ε B = ⊤
  · simp [hB_top, mt coveringNumber_eq_zero.mp hA_ne.ne_empty]
  obtain ⟨D₁, hD₁A, _, hD₁_cov, hD₁_card⟩ := exists_set_encard_eq_coveringNumber hA_top
  obtain ⟨D₂, hD₂B, _, hD₂_cov, hD₂_card⟩ := exists_set_encard_eq_coveringNumber hB_top
  have hcov : IsCover ε (A ×ˢ B) (D₁ ×ˢ D₂) := by
    rw [isCover_iff_subset_iUnion_closedBall] at hD₁_cov hD₂_cov ⊢
    rintro ⟨x, y⟩ ⟨hxA, hyB⟩
    rcases mem_iUnion₂.mp (hD₁_cov hxA) with ⟨a, haD₁, hxa⟩
    rcases mem_iUnion₂.mp (hD₂_cov hyB) with ⟨b, hbD₂, hyb⟩
    exact mem_iUnion₂.mpr ⟨(a, b), mk_mem_prod haD₁ hbD₂,
      by rw [mem_closedBall, Prod.dist_eq]
         exact max_le (mem_closedBall.mp hxa) (mem_closedBall.mp hyb)⟩
  calc coveringNumber ε (A ×ˢ B)
    _ ≤ (D₁ ×ˢ D₂).encard := hcov.coveringNumber_le_encard (prod_mono hD₁A hD₂B)
    _ = D₁.encard * D₂.encard := encard_prod
    _ = coveringNumber ε A * coveringNumber ε B := by rw [hD₁_card, hD₂_card]

/-- Product subadditivity for `Metric.upperBoxDim`:
$\overline{\dim}_{\mathrm{B}}(A \times B) \le
\overline{\dim}_{\mathrm{B}}(A) + \overline{\dim}_{\mathrm{B}}(B)$. -/
theorem upperBoxDim_prod_le (A : Set X) (B : Set Y) :
    upperBoxDim (A ×ˢ B) ≤ upperBoxDim A + upperBoxDim B := by
  rw [upperBoxDim_def A, upperBoxDim_def B, ENNReal.iInf_add]
  refine le_iInf fun s₁ ↦ by
    rw [ENNReal.iInf_add]
    refine le_iInf fun ⟨C₁, hC₁⟩ ↦ by
      rw [ENNReal.add_iInf]
      refine le_iInf fun s₂ ↦ by
        rw [ENNReal.add_iInf]
        refine le_iInf fun ⟨C₂, hC₂⟩ ↦ ?_
        have hprod : HasBoxScaling (C₁ * C₂) (s₁ + s₂) (A ×ˢ B) :=
          hasBoxScaling_iff.mpr ⟨(hasBoxScaling_iff.mp hC₁).1.prod (hasBoxScaling_iff.mp hC₂).1,
            fun ε hε0 hε1 ↦ by
              have hcov : (coveringNumber ε (A ×ˢ B) : ℝ≥0∞) ≤
                  (coveringNumber ε A : ℝ≥0∞) * (coveringNumber ε B : ℝ≥0∞) := by
                simpa only [ENat.toENNReal_mul] using
                  ENat.toENNReal_mono (coveringNumber_prod_le ε A B)
              have hmul := mul_le_mul' ((hasBoxScaling_iff.mp hC₁).2 hε0 hε1)
                ((hasBoxScaling_iff.mp hC₂).2 hε0 hε1)
              have hscale : (C₁ * ε⁻¹ ^ (s₁ : ℝ)) * (C₂ * ε⁻¹ ^ (s₂ : ℝ)) =
                  (C₁ * C₂) * ε⁻¹ ^ ((s₁ + s₂ : ℝ≥0) : ℝ) := by
                rw [NNReal.coe_add, NNReal.rpow_add (inv_pos.mpr hε0).ne']; ring
              exact hcov.trans (hmul.trans_eq (by rw [← ENNReal.coe_mul, hscale]))⟩
        simpa only [ENNReal.coe_add] using upperBoxDim_le_of_hasBoxScaling hprod

/-- Product lower bound for `Metric.eUpperBoxDim` in the first factor: whenever $A \times B$ is
totally bounded and $B$ is nonempty, `eUpperBoxDim A ≤ eUpperBoxDim (A ×ˢ B)`. -/
theorem eUpperBoxDim_prod_ge_left {A : Set X} {B : Set Y}
    (hAB : TotallyBounded (A ×ˢ B)) (hB : B.Nonempty) :
    eUpperBoxDim A ≤ eUpperBoxDim (A ×ˢ B) := by
  have hA : TotallyBounded A := (fst_image_prod A hB) ▸ hAB.image uniformContinuous_fst
  rw [eUpperBoxDim_eq_coe_upperBoxDim hA, eUpperBoxDim_eq_coe_upperBoxDim hAB]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (upperBoxDim_prod_ge_left hB)

/-- Product lower bound for `Metric.eUpperBoxDim` in the second factor: whenever $A \times B$ is
totally bounded and $A$ is nonempty, `eUpperBoxDim B ≤ eUpperBoxDim (A ×ˢ B)`. -/
theorem eUpperBoxDim_prod_ge_right {A : Set X} {B : Set Y}
    (hAB : TotallyBounded (A ×ˢ B)) (hA : A.Nonempty) :
    eUpperBoxDim B ≤ eUpperBoxDim (A ×ˢ B) := by
  have hB : TotallyBounded B := (snd_image_prod hA B) ▸ hAB.image uniformContinuous_snd
  rw [eUpperBoxDim_eq_coe_upperBoxDim hB, eUpperBoxDim_eq_coe_upperBoxDim hAB]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (upperBoxDim_prod_ge_right hA)

/-- Combined product lower bound for `Metric.eUpperBoxDim` on totally bounded nonempty products. -/
theorem max_eUpperBoxDim_le_prod {A : Set X} {B : Set Y}
    (hAB : TotallyBounded (A ×ˢ B)) (hA : A.Nonempty) (hB : B.Nonempty) :
    max (eUpperBoxDim A) (eUpperBoxDim B) ≤ eUpperBoxDim (A ×ˢ B) :=
  max_le (eUpperBoxDim_prod_ge_left hAB hB) (eUpperBoxDim_prod_ge_right hAB hA)

/-- Product lower bound for `Metric.realUpperBoxDim` in the first factor under
`Metric.HasFiniteUpperBoxDim (A ×ˢ B)` and `B.Nonempty`. -/
theorem realUpperBoxDim_prod_ge_left {A : Set X} {B : Set Y}
    (hAB : HasFiniteUpperBoxDim (A ×ˢ B)) (hB : B.Nonempty) :
    realUpperBoxDim A ≤ realUpperBoxDim (A ×ˢ B) :=
  EReal.toReal_le_toReal (eUpperBoxDim_prod_ge_left hAB.totallyBounded hB)
    (ne_bot_of_le_ne_bot EReal.zero_ne_bot (eUpperBoxDim_nonneg A)) hAB.eUpperBoxDim_lt_top.ne

/-- Product lower bound for `Metric.realUpperBoxDim` in the second factor under
`Metric.HasFiniteUpperBoxDim (A ×ˢ B)` and `A.Nonempty`. -/
theorem realUpperBoxDim_prod_ge_right {A : Set X} {B : Set Y}
    (hAB : HasFiniteUpperBoxDim (A ×ˢ B)) (hA : A.Nonempty) :
    realUpperBoxDim B ≤ realUpperBoxDim (A ×ˢ B) :=
  EReal.toReal_le_toReal (eUpperBoxDim_prod_ge_right hAB.totallyBounded hA)
    (ne_bot_of_le_ne_bot EReal.zero_ne_bot (eUpperBoxDim_nonneg B)) hAB.eUpperBoxDim_lt_top.ne

/-- Combined product lower bound for `Metric.realUpperBoxDim` under
`Metric.HasFiniteUpperBoxDim (A ×ˢ B)` and nonempty factors. -/
theorem max_realUpperBoxDim_le_prod {A : Set X} {B : Set Y}
    (hAB : HasFiniteUpperBoxDim (A ×ˢ B)) (hA : A.Nonempty) (hB : B.Nonempty) :
    max (realUpperBoxDim A) (realUpperBoxDim B) ≤ realUpperBoxDim (A ×ˢ B) :=
  max_le (realUpperBoxDim_prod_ge_left hAB hB) (realUpperBoxDim_prod_ge_right hAB hA)

end ProductBounds

/-! ### Sum ($\ell^1$) Product Metric and Box-Dimension Invariance -/

section SumProdPseudoMetric

variable (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The $\ell^1$ sum product pseudometric space on `X × Y` with distance
$\mathrm{dist}((x_1, y_1), (x_2, y_2)) = \mathrm{dist}(x_1, x_2) + \mathrm{dist}(y_1, y_2)$,
preserving the canonical product uniformity, topology, and bornology. -/
@[instance_reducible]
def sumProdPseudoMetricSpace : PseudoMetricSpace (X × Y) :=
  let raw : PseudoMetricSpace (X × Y) :=
    { dist p q := dist p.1 q.1 + dist p.2 q.2
      dist_self p := by simp
      dist_comm p q := by rw [dist_comm p.1, dist_comm p.2]
      dist_triangle p q r := by linarith [dist_triangle p.1 q.1 r.1, dist_triangle p.2 q.2 r.2]
      edist p q := edist p.1 q.1 + edist p.2 q.2
      edist_dist p q := by rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, edist_dist, edist_dist] }
  have hunif : 𝓤[instUniformSpaceProd] = 𝓤[raw.toUniformSpace] :=
    (@Metric.uniformity_basis_dist (X × Y) Prod.pseudoMetricSpaceMax).ext
      (@Metric.uniformity_basis_dist (X × Y) raw)
      (fun ε hε ↦ ⟨ε, hε, fun ⟨p, q⟩ h ↦ by
        change dist p.1 q.1 + dist p.2 q.2 < ε at h
        change dist p.1 q.1 ⊔ dist p.2 q.2 < ε
        exact sup_lt_iff.mpr ⟨by linarith [dist_nonneg (x := p.2) (y := q.2)],
          by linarith [dist_nonneg (x := p.1) (y := q.1)]⟩⟩)
      (fun ε hε ↦ ⟨ε / 2, half_pos hε, fun ⟨p, q⟩ h ↦ by
        change dist p.1 q.1 ⊔ dist p.2 q.2 < ε / 2 at h
        change dist p.1 q.1 + dist p.2 q.2 < ε
        linarith [le_sup_left (a := dist p.1 q.1) (b := dist p.2 q.2),
          le_sup_right (a := dist p.1 q.1) (b := dist p.2 q.2)]⟩)
  have hbdd : ∀ s : Set (X × Y),
      @Bornology.IsBounded (X × Y) Prod.instBornology s ↔
        @Bornology.IsBounded (X × Y) raw.toBornology s := fun s ↦ by
    rw [@Metric.isBounded_iff (X × Y) Prod.pseudoMetricSpaceMax, @Metric.isBounded_iff (X × Y) raw]
    refine ⟨fun ⟨C, hC⟩ ↦ ⟨2 * C, fun p hp q hq ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun p hp q hq ↦ ?_⟩⟩
    · have h : dist p.1 q.1 ⊔ dist p.2 q.2 ≤ C := hC hp hq
      change dist p.1 q.1 + dist p.2 q.2 ≤ 2 * C
      linarith [le_sup_left (a := dist p.1 q.1) (b := dist p.2 q.2),
        le_sup_right (a := dist p.1 q.1) (b := dist p.2 q.2)]
    · have h : dist p.1 q.1 + dist p.2 q.2 ≤ C := hC hp hq
      change dist p.1 q.1 ⊔ dist p.2 q.2 ≤ C
      exact sup_le (by linarith [dist_nonneg (x := p.2) (y := q.2)])
        (by linarith [dist_nonneg (x := p.1) (y := q.1)])
  (raw.replaceUniformity hunif).replaceBornology hbdd

/-- The distance formula for `Metric.sumProdPseudoMetricSpace`. -/
@[simp, grind =]
theorem sumProdPseudoMetricSpace_dist (p q : X × Y) :
    @dist (X × Y) (sumProdPseudoMetricSpace X Y).toDist p q = dist p.1 q.1 + dist p.2 q.2 := rfl

/-- The extended distance formula for `Metric.sumProdPseudoMetricSpace`. -/
@[simp, grind =]
theorem sumProdPseudoMetricSpace_edist (p q : X × Y) :
    @edist (X × Y) (sumProdPseudoMetricSpace X Y).toEDist p q = edist p.1 q.1 + edist p.2 q.2 := rfl

/-- `Metric.sumProdPseudoMetricSpace` induces the canonical product `UniformSpace`. -/
@[simp]
theorem sumProdPseudoMetricSpace_toUniformSpace :
    (sumProdPseudoMetricSpace X Y).toUniformSpace = instUniformSpaceProd := rfl

/-- `Metric.sumProdPseudoMetricSpace` induces the canonical product `Bornology`. -/
@[simp]
theorem sumProdPseudoMetricSpace_toBornology :
    (sumProdPseudoMetricSpace X Y).toBornology = Prod.instBornology := rfl

/-- The identity map on `X × Y` is $(1, 2)$-bi-Lipschitz from the standard $\ell^\infty$ max
product metric to the $\ell^1$ sum product metric `Metric.sumProdPseudoMetricSpace`. -/
theorem biLipschitzWith_id_sumProdPseudoMetricSpace :
    @BiLipschitzWith (X × Y) (X × Y) Prod.pseudoMetricSpaceMax.toPseudoEMetricSpace
      (sumProdPseudoMetricSpace X Y).toPseudoEMetricSpace 1 2 id :=
  (@biLipschitzWith_iff (X × Y) (X × Y) Prod.pseudoMetricSpaceMax.toPseudoEMetricSpace
    (sumProdPseudoMetricSpace X Y).toPseudoEMetricSpace 1 2 id).mpr
    ⟨fun p q ↦ by
      change edist p.1 q.1 ⊔ edist p.2 q.2 ≤ (1 : ℝ≥0) * (edist p.1 q.1 + edist p.2 q.2)
      rw [ENNReal.coe_one, one_mul]; exact sup_le le_self_add le_add_self,
     fun p q ↦ by
      change edist p.1 q.1 + edist p.2 q.2 ≤ (2 : ℝ≥0) * (edist p.1 q.1 ⊔ edist p.2 q.2)
      rw [ENNReal.coe_ofNat, two_mul]; exact add_le_add le_sup_left le_sup_right⟩

/-- `Metric.upperBoxDim` is identical under the $\ell^1$ sum product metric and the standard
$\ell^\infty$ max product metric on `X × Y`. -/
theorem upperBoxDim_sumProd_eq (S : Set (X × Y)) :
    @upperBoxDim (X × Y) (sumProdPseudoMetricSpace X Y) S = upperBoxDim S := by
  have hbi : @BiLipschitzOnWith (X × Y) (X × Y) Prod.pseudoMetricSpaceMax.toPseudoEMetricSpace
      (sumProdPseudoMetricSpace X Y).toPseudoEMetricSpace 1 2 id S :=
    @BiLipschitzWith.biLipschitzOnWith (X × Y) (X × Y)
      Prod.pseudoMetricSpaceMax.toPseudoEMetricSpace
      (sumProdPseudoMetricSpace X Y).toPseudoEMetricSpace 1 2 id S
      (biLipschitzWith_id_sumProdPseudoMetricSpace X Y)
  simpa only [image_id] using @BiLipschitzOnWith.upperBoxDim_image (X × Y) (X × Y)
    Prod.pseudoMetricSpaceMax (sumProdPseudoMetricSpace X Y) 1 2 id S hbi

/-- `Metric.HasFiniteUpperBoxDim` is equivalent under the $\ell^1$ sum product metric and the
standard $\ell^\infty$ max product metric on `X × Y`. -/
theorem hasFiniteUpperBoxDim_sumProd_iff (S : Set (X × Y)) :
    @HasFiniteUpperBoxDim (X × Y) (sumProdPseudoMetricSpace X Y) S ↔ HasFiniteUpperBoxDim S := by
  rw [@hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top (X × Y) (sumProdPseudoMetricSpace X Y),
    hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top, upperBoxDim_sumProd_eq]

/-- On any totally bounded subset $S \subseteq X \times Y$, `Metric.eUpperBoxDim` is identical under
the $\ell^1$ sum product metric and the standard $\ell^\infty$ max product metric. -/
theorem eUpperBoxDim_sumProd_eq {S : Set (X × Y)} (hS : TotallyBounded S) :
    @eUpperBoxDim (X × Y) (sumProdPseudoMetricSpace X Y) S = eUpperBoxDim S := by
  rw [@eUpperBoxDim_eq_coe_upperBoxDim (X × Y) (sumProdPseudoMetricSpace X Y) S hS,
    eUpperBoxDim_eq_coe_upperBoxDim hS, upperBoxDim_sumProd_eq]

/-- On any totally bounded subset $S \subseteq X \times Y$, `Metric.realUpperBoxDim` is identical
under the $\ell^1$ sum product metric and the standard $\ell^\infty$ max product metric. -/
theorem realUpperBoxDim_sumProd_eq {S : Set (X × Y)} (hS : TotallyBounded S) :
    @realUpperBoxDim (X × Y) (sumProdPseudoMetricSpace X Y) S = realUpperBoxDim S := by
  rw [@realUpperBoxDim_def (X × Y) (sumProdPseudoMetricSpace X Y), realUpperBoxDim_def,
    eUpperBoxDim_sumProd_eq X Y hS]

end SumProdPseudoMetric

section SumProdMetricSpace

/-- The $\ell^1$ sum product `MetricSpace` on `X × Y` when `X` and `Y` are metric spaces. -/
@[instance_reducible]
def sumProdMetricSpace (X Y : Type*) [MetricSpace X] [MetricSpace Y] : MetricSpace (X × Y) where
  __ := sumProdPseudoMetricSpace X Y
  eq_of_dist_eq_zero {p q} h := by
    have hsum : dist p.1 q.1 + dist p.2 q.2 = 0 := h
    exact Prod.ext
      (eq_of_dist_eq_zero (le_antisymm
        (by linarith [dist_nonneg (x := p.2) (y := q.2)]) dist_nonneg))
      (eq_of_dist_eq_zero (le_antisymm
        (by linarith [dist_nonneg (x := p.1) (y := q.1)]) dist_nonneg))

/-- The underlying `PseudoMetricSpace` of `Metric.sumProdMetricSpace` is
`Metric.sumProdPseudoMetricSpace`. -/
@[simp]
theorem sumProdMetricSpace_toPseudoMetricSpace (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    (sumProdMetricSpace X Y).toPseudoMetricSpace = sumProdPseudoMetricSpace X Y := rfl

/-- Concrete separation witness on $\mathbb{R} \times \mathbb{R}$: the $\ell^1$ sum distance from
$(0, 0)$ to $(1, 1)$ is $2$, strictly exceeding the $\ell^\infty$ max distance $1$. -/
theorem sumProdMetricSpace_dist_real_witness :
    @dist (ℝ × ℝ) (sumProdMetricSpace ℝ ℝ).toDist (0, 0) (1, 1) = 2 ∧
      dist ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) = 1 :=
  ⟨by rw [show @dist (ℝ × ℝ) (sumProdMetricSpace ℝ ℝ).toDist (0, 0) (1, 1) =
        dist (0 : ℝ) 1 + dist (0 : ℝ) 1 from rfl]; norm_num,
   by rw [Prod.dist_eq]; norm_num⟩

end SumProdMetricSpace

/-! ### Sharp Lower-Bound Obstruction and Wei--Wen--Wen Exact Realization -/

section WeiWenWen

/-- Sharp lower-bound obstruction: if $\lambda < \max(\beta, \gamma)$, no pair of nonempty compact
metric spaces $(E, F)$ can realize $\overline{\dim}_{\mathrm{B}}(E) = \gamma$,
$\overline{\dim}_{\mathrm{B}}(F) = \beta$, and $\overline{\dim}_{\mathrm{B}}(E \times F) = \lambda$
(establishing sharpness of the lower bound $\max(\beta, \gamma) \le \lambda$). -/
theorem not_exists_prod_dim_lt_max {β γ lam : ℝ} (h : lam < max β γ) :
    ¬ ∃ (E F : Type) (_ : MetricSpace E) (_ : CompactSpace E) (_ : Nonempty E)
        (_ : MetricSpace F) (_ : CompactSpace F) (_ : Nonempty F),
        eUpperBoxDim (univ : Set E) = (γ : EReal) ∧
        eUpperBoxDim (univ : Set F) = (β : EReal) ∧
        eUpperBoxDim (univ : Set (E × F)) = (lam : EReal) := by
  rintro ⟨E, F, _, _, _, _, _, _, hE, hF, hEF⟩
  have hge := max_eUpperBoxDim_le_prod
    (by rw [univ_prod_univ]; exact isCompact_univ.totallyBounded)
    (univ_nonempty (α := E)) (univ_nonempty (α := F))
  rw [univ_prod_univ, hE, hF, hEF] at hge
  have hmax_le : max β γ ≤ lam :=
    max_le (EReal.coe_le_coe_iff.mp ((le_max_right _ _).trans hge))
      (EReal.coe_le_coe_iff.mp ((le_max_left _ _).trans hge))
  linarith

/-! #### Ultrametric Sequence Space Construction -/

private def scaleT : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ (k + 1) * scaleT k

private lemma scaleT_pos : ∀ k, 0 < scaleT k
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (pow_pos (by norm_num) _) (scaleT_pos k)

private lemma scaleT_succ_ge (k : ℕ) : scaleT k + 1 ≤ scaleT (k + 1) := by
  have h1 : 1 ≤ scaleT k := scaleT_pos k
  have h2 : 2 ≤ 2 ^ (k + 1) := by
    simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_pos k)
  have hmul : 2 * scaleT k ≤ 2 ^ (k + 1) * scaleT k := Nat.mul_le_mul_right _ h2
  change scaleT k + 1 ≤ 2 ^ (k + 1) * scaleT k; omega

private lemma scaleT_strictMono : StrictMono scaleT :=
  strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (scaleT_succ_ge k)

private noncomputable def scaleR (k : ℕ) : ℝ := (2 : ℝ) ^ (-(scaleT k : ℝ))

private lemma scaleR_pos (k : ℕ) : 0 < scaleR k := Real.rpow_pos_of_pos two_pos _

private lemma scaleR_strictAnti : StrictAnti scaleR := fun _ _ hij ↦
  Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    (neg_lt_neg (Nat.cast_lt.mpr (scaleT_strictMono hij)))

private lemma tendsto_scaleR_zero : Tendsto scaleR atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (scaleR_pos k).le) (fun k ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have htk : (k : ℝ) ≤ (scaleT k : ℝ) := by
    exact_mod_cast scaleT_strictMono.id_le k
  calc scaleR k
    _ ≤ (2 : ℝ) ^ (-(k : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = (1 / 2 : ℝ) ^ k := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]

private lemma scaleR_half_mem (m : ℕ) :
    scaleR (m + 1) ≤ scaleR m / 2 ∧ scaleR m / 2 < scaleR m := by
  refine ⟨?_, half_lt_self (scaleR_pos m)⟩
  have h1 : scaleR m / 2 = (2 : ℝ) ^ (-((scaleT m : ℝ) + 1)) := by
    dsimp [scaleR]
    rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add two_pos]; congr 1; ring
  have hle : (scaleT m : ℝ) + 1 ≤ (scaleT (m + 1) : ℝ) := by exact_mod_cast scaleT_succ_ge m
  exact h1 ▸ Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

private noncomputable def scaleDist (a : ℕ → ℕ) (x y : ∀ k : ℕ, Fin (a k)) : ℝ := by
  classical exact if h : x = y then 0 else scaleR (Nat.find (Function.ne_iff.mp h))

private lemma scaleDist_eq_of_ne (a : ℕ → ℕ) {x y : ∀ k, Fin (a k)} (h : x ≠ y) :
    scaleDist a x y = scaleR (Nat.find (Function.ne_iff.mp h)) := by
  classical simp [scaleDist, h]

private lemma scaleDist_nonneg (a : ℕ → ℕ) (x y : ∀ k, Fin (a k)) : 0 ≤ scaleDist a x y := by
  classical by_cases h : x = y <;> simp [scaleDist, h, (scaleR_pos _).le]

private lemma scaleDist_le_of_agree {a : ℕ → ℕ} {x y : ∀ k, Fin (a k)} {N : ℕ}
    (h : ∀ k < N, x k = y k) : scaleDist a x y ≤ scaleR N := by
  by_cases hxy : x = y
  · classical simp [scaleDist, hxy, (scaleR_pos N).le]
  · rw [scaleDist_eq_of_ne a hxy]
    exact scaleR_strictAnti.antitone
      (by by_contra! hlt; exact Nat.find_spec (Function.ne_iff.mp hxy) (h _ hlt))

private lemma scaleR_le_scaleDist_of_ne {a : ℕ → ℕ} {x y : ∀ k, Fin (a k)} {k : ℕ}
    (h : x k ≠ y k) : scaleR k ≤ scaleDist a x y := by
  have hxy : x ≠ y := fun heq ↦ h (congrFun heq k)
  rw [scaleDist_eq_of_ne a hxy]
  exact scaleR_strictAnti.antitone (Nat.find_min' (Function.ne_iff.mp hxy) h)

@[instance_reducible]
private noncomputable def scaleMetricSpaceRaw (a : ℕ → ℕ) : MetricSpace (∀ k, Fin (a k)) where
  dist := scaleDist a
  dist_self x := by classical simp [scaleDist]
  dist_comm x y := by
    by_cases h : x = y
    · subst h; rfl
    · rw [scaleDist_eq_of_ne a h, scaleDist_eq_of_ne a (Ne.symm h)]
      exact congrArg scaleR (Nat.find_congr' (by intro _; exact ne_comm))
  dist_triangle x y z := by
    have hultra : scaleDist a x z ≤ max (scaleDist a x y) (scaleDist a y z) := by
      by_cases hxz : x = z
      · subst hxz; rw [show scaleDist a x x = 0 by classical simp [scaleDist]]
        exact le_max_of_le_left (scaleDist_nonneg a x y)
      · rw [scaleDist_eq_of_ne a hxz]
        set k := Nat.find (Function.ne_iff.mp hxz)
        have hne : x k ≠ z k := Nat.find_spec (Function.ne_iff.mp hxz)
        by_cases hxy : x k = y k
        · exact (scaleR_le_scaleDist_of_ne (hxy ▸ hne)).trans (le_max_right _ _)
        · exact (scaleR_le_scaleDist_of_ne hxy).trans (le_max_left _ _)
    exact hultra.trans (max_le (le_add_of_nonneg_right (scaleDist_nonneg a y z))
      (le_add_of_nonneg_left (scaleDist_nonneg a x y)))
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne; rw [scaleDist_eq_of_ne a hne] at h; exact (scaleR_pos _).ne' h

private lemma scaleMetricSpaceRaw_topology_eq (a : ℕ → ℕ) :
    (Pi.topologicalSpace : TopologicalSpace (∀ k, Fin (a k))) =
      (scaleMetricSpaceRaw a).toUniformSpace.toTopologicalSpace := by
  refine TopologicalSpace.ext_nhds fun x ↦ Filter.ext fun U ↦ ?_
  have hpi : U ∈ @nhds _ Pi.topologicalSpace x ↔
      ∃ I : Finset ℕ, {y : ∀ k, Fin (a k) | ∀ k ∈ I, y k = x k} ⊆ U := by
    rw [nhds_pi, Filter.mem_pi']
    exact ⟨fun ⟨I, t, ht, hsub⟩ ↦ ⟨I, fun y hy ↦ hsub fun k hk ↦ hy k hk ▸ mem_of_mem_nhds (ht k)⟩,
      fun ⟨I, hsub⟩ ↦ ⟨I, fun k ↦ {x k}, fun k ↦ by rw [nhds_discrete]; exact mem_pure.mpr rfl,
        fun y hy ↦ hsub fun k hk ↦ hy k hk⟩⟩
  have hmet : U ∈ @nhds _ (scaleMetricSpaceRaw a).toUniformSpace.toTopologicalSpace x ↔
      ∃ ε > 0, ∀ y : ∀ k, Fin (a k), scaleDist a y x < ε → y ∈ U := by
    let _ : MetricSpace (∀ k, Fin (a k)) := scaleMetricSpaceRaw a
    exact Metric.mem_nhds_iff.trans (by simp [subset_def, Metric.mem_ball]; rfl)
  rw [hpi, hmet]
  refine ⟨fun ⟨I, hI⟩ ↦ ⟨scaleR (I.sup id + 1), scaleR_pos _, fun y hy ↦ hI fun k hk ↦ by
      by_contra hne
      have hkN : k < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
      linarith [scaleR_le_scaleDist_of_ne hne, scaleR_strictAnti hkN]⟩,
    fun ⟨ε, hε, hU⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := (tendsto_scaleR_zero.eventually (Iio_mem_nhds hε)).exists
  exact ⟨Finset.range N, fun y hy ↦
    hU y ((scaleDist_le_of_agree fun k hk ↦ hy k (Finset.mem_range.mpr hk)).trans_lt hN)⟩

@[instance_reducible]
private noncomputable def scaleMetricSpace (a : ℕ → ℕ) : MetricSpace (∀ k, Fin (a k)) :=
  (scaleMetricSpaceRaw a).replaceTopology (scaleMetricSpaceRaw_topology_eq a)

private lemma scaleMetricSpace_diamCoveringNumber (a : ℕ → ℕ) (ha : ∀ k, 0 < a k) (m : ℕ)
    {s : ℝ} (hs_lo : scaleR (m + 1) ≤ s) (hs_hi : s < scaleR m) :
    @diamCoveringNumber (∀ k, Fin (a k)) (scaleMetricSpace a).toPseudoMetricSpace s univ =
      ∏ k ∈ Finset.range (m + 1), a k := by
  let _ : MetricSpace (∀ k, Fin (a k)) := scaleMetricSpace a
  have : CompactSpace (∀ k, Fin (a k)) := Pi.compactSpace
  let P : Type := ∀ k : Fin (m + 1), Fin (a k.val)
  have hcard : Fintype.card P = ∏ k ∈ Finset.range (m + 1), a k := by
    dsimp [P]; rw [Fintype.card_pi]; simp only [Fintype.card_fin]
    exact Fin.prod_univ_eq_prod_range a (m + 1)
  rw [← hcard]
  refine le_antisymm ?_ ?_
  · let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
    refine diamCoveringNumber_le_of_hasDiamCover
      ⟨fun i ↦ {x | ∀ k : Fin (m + 1), x k.val = e.symm i k},
       fun x _ ↦ mem_iUnion.mpr ⟨e (fun k : Fin (m + 1) ↦ x k.val), fun k ↦ by simp⟩, fun i ↦ ?_⟩
    have hdist : ∀ u ∈ {x : ∀ k, Fin (a k) | ∀ k : Fin (m + 1), x k.val = e.symm i k},
        ∀ v ∈ {x : ∀ k, Fin (a k) | ∀ k : Fin (m + 1), x k.val = e.symm i k}, dist u v ≤ s :=
      fun u hu v hv ↦ (scaleDist_le_of_agree fun k hk ↦
        (hu ⟨k, hk⟩).trans (hv ⟨k, hk⟩).symm).trans hs_lo
    exact ⟨isBounded_iff.mpr ⟨s, hdist⟩,
      diam_le_of_forall_dist_le ((scaleR_pos (m + 1)).le.trans hs_lo) hdist⟩
  · rcases hasDiamCover_diamCoveringNumber_of_totallyBounded
      (isCompact_univ (X := ∀ k, Fin (a k))).totallyBounded
      ((scaleR_pos (m + 1)).trans_le hs_lo) with ⟨U, hU_cov, hU_diam⟩
    let rep : P → (∀ k, Fin (a k)) := fun w k ↦ if hk : k < m + 1 then w ⟨k, hk⟩ else ⟨0, ha k⟩
    choose g hg using fun w : P ↦ mem_iUnion.mp (hU_cov (mem_univ (rep w)))
    have hg_inj : Function.Injective g := fun w₁ w₂ hEq ↦ by
      have hdist_le : dist (rep w₁) (rep w₂) ≤ s :=
        (dist_le_diam_of_mem (hU_diam (g w₁)).1 (hg w₁) (hEq ▸ hg w₂)).trans (hU_diam (g w₁)).2
      funext k
      have hagree : rep w₁ k.val = rep w₂ k.val := by
        by_contra hne
        have hge : scaleR m ≤ dist (rep w₁) (rep w₂) :=
          (scaleR_strictAnti.antitone (Nat.le_of_lt_succ k.isLt)).trans
              (scaleR_le_scaleDist_of_ne hne)
        linarith
      simpa only [rep, k.isLt, ↓reduceDIte] using hagree
    simpa using Fintype.card_le_of_injective g hg_inj

private lemma scaleMetricSpace_prod_isometry (a b : ℕ → ℕ) :
    let _ : MetricSpace (∀ k, Fin (a k)) := scaleMetricSpace a
    let _ : MetricSpace (∀ k, Fin (b k)) := scaleMetricSpace b
    let _ : MetricSpace (∀ k, Fin (a k * b k)) := scaleMetricSpace (fun k ↦ a k * b k)
    Isometry (fun p : (∀ k, Fin (a k)) × (∀ k, Fin (b k)) ↦
      (fun k ↦ finProdFinEquiv (p.1 k, p.2 k))) := by
  let _ : MetricSpace (∀ k, Fin (a k)) := scaleMetricSpace a
  let _ : MetricSpace (∀ k, Fin (b k)) := scaleMetricSpace b
  let _ : MetricSpace (∀ k, Fin (a k * b k)) := scaleMetricSpace (fun k ↦ a k * b k)
  refine isometry_iff_dist_eq.mpr fun p q ↦ ?_
  let φ : (∀ k, Fin (a k)) × (∀ k, Fin (b k)) → (∀ k, Fin (a k * b k)) :=
    fun r k ↦ finProdFinEquiv (r.1 k, r.2 k)
  have hφ_iff : ∀ k, φ p k = φ q k ↔ p.1 k = q.1 k ∧ p.2 k = q.2 k := fun k ↦ by
    dsimp [φ]; rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hφne : φ p ≠ φ q := fun h ↦ hpq (Prod.ext
      (funext fun k ↦ ((hφ_iff k).mp (congrFun h k)).1)
      (funext fun k ↦ ((hφ_iff k).mp (congrFun h k)).2))
    let k₀ : ℕ := Nat.find (Function.ne_iff.mp hφne)
    have hagree : ∀ j < k₀, p.1 j = q.1 j ∧ p.2 j = q.2 j := fun j hj ↦ (hφ_iff j).mp (by
      by_contra hne; exact absurd (Nat.find_min' (Function.ne_iff.mp hφne) hne) (not_le.mpr hj))
    have hdiff : p.1 k₀ ≠ q.1 k₀ ∨ p.2 k₀ ≠ q.2 k₀ := by
      have hne : φ p k₀ ≠ φ q k₀ := Nat.find_spec (Function.ne_iff.mp hφne)
      rwa [ne_eq, hφ_iff, not_and_or] at hne
    rw [show dist (φ p) (φ q) = scaleR k₀ from scaleDist_eq_of_ne _ hφne, Prod.dist_eq]
    refine le_antisymm ?_ (max_le (scaleDist_le_of_agree fun j hj ↦ (hagree j hj).1)
      (scaleDist_le_of_agree fun j hj ↦ (hagree j hj).2))
    rcases hdiff with h1 | h2
    · exact (scaleR_le_scaleDist_of_ne h1).trans (le_max_left _ _)
    · exact (scaleR_le_scaleDist_of_ne h2).trans (le_max_right _ _)

private lemma tendsto_scaleErr_zero (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    Tendsto (fun m : ℕ ↦
      ((m + 1 : ℝ) * K₁ + K₂ * ∑ k ∈ Finset.range m, (scaleT k : ℝ)) / (scaleT m : ℝ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
  have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_pow_const_div_const_pow_of_one_lt 0 one_lt_two
  have hmaj : Tendsto (fun m : ℕ ↦ (K₁ + K₂) * (((m : ℝ) / (2 : ℝ) ^ m) + (1 : ℝ) / (2 : ℝ) ^ m))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul (h1.add h2)
  refine squeeze_zero' (Eventually.of_forall fun m ↦
    div_nonneg (add_nonneg (mul_nonneg (by positivity) hK₁)
      (mul_nonneg hK₂ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))) (Nat.cast_nonneg _))
    ?_ hmaj
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  have hsum : ∑ k ∈ Finset.range (n + 1), (scaleT k : ℝ) ≤ (n + 1 : ℝ) * (scaleT n : ℝ) :=
    (Finset.sum_le_sum fun k hk ↦ (Nat.cast_le (α := ℝ)).mpr
      (scaleT_strictMono.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))).trans (by simp)
  have htm_eq : (scaleT (n + 1) : ℝ) = (2 : ℝ) ^ (n + 1) * (scaleT n : ℝ) := by simp [scaleT]
  have htn_pos : (0 : ℝ) < (scaleT n : ℝ) := by exact_mod_cast scaleT_pos n
  have htm_ge : (2 : ℝ) ^ (n + 1) ≤ (scaleT (n + 1) : ℝ) :=
    htm_eq ▸ le_mul_of_one_le_right (by positivity) (by exact_mod_cast scaleT_pos n)
  have hterm1 : (((n + 1 : ℕ) : ℝ) + 1) * K₁ / (scaleT (n + 1) : ℝ) ≤
      K₁ * (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) + 1 / (2 : ℝ) ^ (n + 1)) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) htm_ge).trans_eq (by ring)
  have hterm2 : K₂ * (∑ k ∈ Finset.range (n + 1), (scaleT k : ℝ)) / (scaleT (n + 1) : ℝ) ≤
      K₂ * (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) + 1 / (2 : ℝ) ^ (n + 1)) := by
    calc K₂ * (∑ k ∈ Finset.range (n + 1), (scaleT k : ℝ)) / (scaleT (n + 1) : ℝ)
      _ ≤ K₂ * ((n + 1 : ℝ) * (scaleT n : ℝ)) / ((2 : ℝ) ^ (n + 1) * (scaleT n : ℝ)) := by
          rw [htm_eq]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hK₂) (by positivity)
      _ = K₂ * (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) := by push_cast; field_simp [htn_pos.ne']
      _ ≤ K₂ * (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) + 1 / (2 : ℝ) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hK₂
  change ((((n + 1 : ℕ) : ℝ) + 1) * K₁ + K₂ * ∑ k ∈ Finset.range (n + 1), (scaleT k : ℝ)) /
      (scaleT (n + 1) : ℝ) ≤
    (K₁ + K₂) * (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) + 1 / (2 : ℝ) ^ (n + 1))
  rw [add_div]; linarith

private lemma scaleMetricSpace_eUpperBoxDim_le (a : ℕ → ℕ) (ha : ∀ k, 0 < a k)
    (L C : ℝ) (hL : 0 ≤ L) (hC : 1 ≤ C)
    (hhi : ∀ k, (a k : ℝ) ≤ C * (2 : ℝ) ^ (L * (scaleT k : ℝ))) :
    @eUpperBoxDim (∀ k, Fin (a k)) (scaleMetricSpace a).toPseudoMetricSpace univ ≤ (L : EReal) := by
  let _ : MetricSpace (∀ k, Fin (a k)) := scaleMetricSpace a
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  rcases lt_or_ge y ⊤ with hy_top | hy_top
  · have hy_bot : y ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot L) hy.le
    have hy_lt : L < y.toReal := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hy_top.ne hy_bot]; exact hy
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_scaleErr_zero (Real.log C / Real.log 2) L
      (div_nonneg (Real.log_nonneg hC) hlog2_pos.le) hL).eventually
      (Iio_mem_nhds (sub_pos.mpr hy_lt)))
    rw [eUpperBoxDim_def]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (scaleR_pos M)] with s hs
    have hs_lt_r0 : s < scaleR 0 := hs.2.trans_le (scaleR_strictAnti.antitone (Nat.zero_le M))
    have hex : ∃ n, scaleR n ≤ s := (tendsto_scaleR_zero.eventually (Iic_mem_nhds hs.1)).exists
    classical
    set n := Nat.find hex
    have hn_spec : scaleR n ≤ s := Nat.find_spec hex
    have hn_ne : n ≠ 0 := fun h0 ↦ by rw [h0] at hn_spec; linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    have hm_lo : scaleR (m + 1) ≤ s := by simpa only [hm_eq] using hn_spec
    have hm_hi : s < scaleR m := by by_contra! hle; exact absurd (Nat.find_min' hex hle) (by omega)
    have hM_le_m : M ≤ m := by
      by_contra! hlt; linarith [scaleR_strictAnti.antitone (show m + 1 ≤ M from hlt), hs.2]
    have hlog_prod : Real.log ((∏ k ∈ Finset.range (m + 1), a k : ℕ) : ℝ) ≤
        ((m + 1 : ℝ) * Real.log C + L * (∑ k ∈ Finset.range m, (scaleT k : ℝ)) * Real.log 2) +
          L * (scaleT m : ℝ) * Real.log 2 := by
      rw [Nat.cast_prod, Real.log_prod fun k _ ↦ by exact_mod_cast (ha k).ne']
      calc ∑ k ∈ Finset.range (m + 1), Real.log (a k : ℝ)
        _ ≤ ∑ k ∈ Finset.range (m + 1), (Real.log C + L * (scaleT k : ℝ) * Real.log 2) :=
            Finset.sum_le_sum fun k _ ↦ (Real.log_le_log (by exact_mod_cast ha k) (hhi k)).trans_eq
              (by rw [Real.log_mul (zero_lt_one.trans_le hC).ne'
                (Real.rpow_pos_of_pos two_pos _).ne', Real.log_rpow two_pos])
        _ = ((m + 1 : ℝ) * Real.log C + L * (∑ k ∈ Finset.range m, (scaleT k : ℝ)) * Real.log 2) +
              L * (scaleT m : ℝ) * Real.log 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Finset.sum_range_succ, ← Finset.sum_mul, ← Finset.mul_sum]; push_cast; ring
    have htm_pos : (0 : ℝ) < (scaleT m : ℝ) := by exact_mod_cast scaleT_pos m
    have hnlog_ge : (scaleT m : ℝ) * Real.log 2 ≤ -Real.log s := by
      rw [show (scaleT m : ℝ) * Real.log 2 = -Real.log (scaleR m) by
        dsimp [scaleR]; rw [Real.log_rpow two_pos]; ring]
      exact neg_le_neg (Real.log_le_log hs.1 hm_hi.le)
    rw [boxDimScaleRatio_apply, scaleMetricSpace_diamCoveringNumber a ha m hm_lo hm_hi,
      ← EReal.coe_toReal hy_top.ne hy_bot, EReal.coe_le_coe_iff]
    calc Real.log ((∏ k ∈ Finset.range (m + 1), a k : ℕ) : ℝ) / -Real.log s
      _ ≤ Real.log ((∏ k ∈ Finset.range (m + 1), a k : ℕ) : ℝ) / ((scaleT m : ℝ) * Real.log 2) :=
          div_le_div_of_nonneg_left
            (Real.log_nonneg (by exact_mod_cast Finset.one_le_prod fun k _ ↦ ha k))
            (mul_pos htm_pos hlog2_pos) hnlog_ge
      _ ≤ (((m + 1 : ℝ) * Real.log C + L * (∑ k ∈ Finset.range m, (scaleT k : ℝ)) * Real.log 2) +
            L * (scaleT m : ℝ) * Real.log 2) / ((scaleT m : ℝ) * Real.log 2) :=
          div_le_div_of_nonneg_right hlog_prod (mul_pos htm_pos hlog2_pos).le
      _ = L + ((m + 1 : ℝ) * (Real.log C / Real.log 2) +
            L * ∑ k ∈ Finset.range m, (scaleT k : ℝ)) / (scaleT m : ℝ) := by
          field_simp [htm_pos.ne', hlog2_pos.ne']; ring
      _ ≤ y.toReal := by linarith [hM m hM_le_m]
  · exact le_top.trans hy_top

private lemma scaleMetricSpace_eUpperBoxDim_ge (a : ℕ → ℕ) (ha : ∀ k, 0 < a k)
    (L : ℝ) (j₀ : Fin 3)
    (hlo : ∀ n, (2 : ℝ) ^ (L * (scaleT (3 * n + j₀.val) : ℝ)) ≤ (a (3 * n + j₀.val) : ℝ)) :
    (L : EReal) ≤
      @eUpperBoxDim (∀ k, Fin (a k)) (scaleMetricSpace a).toPseudoMetricSpace univ := by
  let _ : MetricSpace (∀ k, Fin (a k)) := scaleMetricSpace a
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let idx : ℕ → ℕ := fun n ↦ 3 * n + j₀.val
  have hidx_top : Tendsto idx atTop atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.le_add_right _ _)
      (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 3 h) fun b ↦ ⟨b, by omega⟩)
  have hseq_tendsto : Tendsto (fun n ↦ scaleR (idx n) / 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_scaleR_zero.comp hidx_top).div_const 2,
      Eventually.of_forall fun n ↦ half_pos (scaleR_pos (idx n))⟩
  have hratio_lim : Tendsto
      (fun n : ℕ ↦ ((L * ((scaleT (idx n) : ℝ) / ((scaleT (idx n) : ℝ) + 1)) : ℝ) : EReal))
      atTop (𝓝 (L : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto L).comp ?_
    have hT_top : Tendsto (fun n ↦ (scaleT (idx n) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp scaleT_strictMono.tendsto_atTop).comp hidx_top
    have hsub : Tendsto (fun n ↦ (1 : ℝ) - 1 / ((scaleT (idx n) : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (hT_top.atTop_add tendsto_const_nhds))
    have hdiv_lim : Tendsto (fun n ↦ (scaleT (idx n) : ℝ) / ((scaleT (idx n) : ℝ) + 1))
        atTop (𝓝 1) := hsub.congr' (Eventually.of_forall fun n ↦ by
      have hpos : (0 : ℝ) < (scaleT (idx n) : ℝ) + 1 := by positivity
      field_simp [hpos.ne']; ring)
    simpa only [mul_one] using tendsto_const_nhds.mul hdiv_lim
  have hcomp_ge : ∀ n : ℕ,
      ((L * ((scaleT (idx n) : ℝ) / ((scaleT (idx n) : ℝ) + 1)) : ℝ) : EReal) ≤
        boxDimScaleRatio (diamCoveringNumber · (univ : Set (∀ k, Fin (a k))))
          (scaleR (idx n) / 2) := fun n ↦ by
    have hhalf := scaleR_half_mem (idx n)
    have hnlog : -Real.log (scaleR (idx n) / 2) = ((scaleT (idx n) : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_div (scaleR_pos (idx n)).ne' two_ne_zero]
      dsimp [scaleR]; rw [Real.log_rpow two_pos]; ring
    rw [boxDimScaleRatio_apply, scaleMetricSpace_diamCoveringNumber a ha (idx n) hhalf.1 hhalf.2,
      hnlog, EReal.coe_le_coe_iff]
    have hlog_ge : L * (scaleT (idx n) : ℝ) * Real.log 2 ≤
        Real.log ((∏ k ∈ Finset.range (idx n + 1), a k : ℕ) : ℝ) := by
      rw [← Real.log_rpow two_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos two_pos _) ((hlo n).trans (by
        exact_mod_cast Finset.single_le_prod (fun k _ ↦ ha k)
          (Finset.mem_range.mpr (Nat.lt_succ_self _))))
    calc L * ((scaleT (idx n) : ℝ) / ((scaleT (idx n) : ℝ) + 1))
      _ = (L * (scaleT (idx n) : ℝ) * Real.log 2) / (((scaleT (idx n) : ℝ) + 1) * Real.log 2) := by
          field_simp [hlog2_pos.ne']
      _ ≤ Real.log ((∏ k ∈ Finset.range (idx n + 1), a k : ℕ) : ℝ) /
            (((scaleT (idx n) : ℝ) + 1) * Real.log 2) :=
          div_le_div_of_nonneg_right hlog_ge (by positivity)
  calc (L : EReal)
    _ = limsup (fun n : ℕ ↦
          ((L * ((scaleT (idx n) : ℝ) / ((scaleT (idx n) : ℝ) + 1)) : ℝ) : EReal)) atTop :=
        hratio_lim.limsup_eq.symm
    _ ≤ limsup (boxDimScaleRatio (diamCoveringNumber · (univ : Set (∀ k, Fin (a k)))) ∘
          fun n ↦ scaleR (idx n) / 2) atTop := limsup_le_limsup (Eventually.of_forall hcomp_ge)
    _ ≤ eUpperBoxDim (univ : Set (∀ k, Fin (a k))) := hseq_tendsto.limsup_comp_le_limsup

private lemma scaleMetricSpace_eUpperBoxDim (a : ℕ → ℕ) (ha : ∀ k, 0 < a k)
    (f : Fin 3 → ℝ) (L C : ℝ) (hL : 0 ≤ L) (hC : 1 ≤ C)
    (hf_le : ∀ j, f j ≤ L) (j₀ : Fin 3) (hj₀ : f j₀ = L)
    (hlo : ∀ k, (2 : ℝ) ^ (f ⟨k % 3, Nat.mod_lt k (by norm_num)⟩ * (scaleT k : ℝ)) ≤ (a k : ℝ))
    (hhi : ∀ k,
      (a k : ℝ) ≤ C * (2 : ℝ) ^ (f ⟨k % 3, Nat.mod_lt k (by norm_num)⟩ * (scaleT k : ℝ))) :
    @eUpperBoxDim (∀ k, Fin (a k)) (scaleMetricSpace a).toPseudoMetricSpace univ = (L : EReal) :=
  le_antisymm
    (scaleMetricSpace_eUpperBoxDim_le a ha L C hL hC fun k ↦
      (hhi k).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_right (hf_le _) (Nat.cast_nonneg _))) (zero_le_one.trans hC)))
    (scaleMetricSpace_eUpperBoxDim_ge a ha L j₀ fun n ↦ by
      have hmod : (⟨(3 * n + j₀.val) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = j₀ := by
        ext; simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt j₀.isLt]
      simpa only [hmod, hj₀] using hlo (3 * n + j₀.val))

private lemma ceil_two_rpow_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 < ⌈(2 : ℝ) ^ x⌉₊ ∧ (2 : ℝ) ^ x ≤ (⌈(2 : ℝ) ^ x⌉₊ : ℝ) ∧
      (⌈(2 : ℝ) ^ x⌉₊ : ℝ) ≤ 2 * (2 : ℝ) ^ x := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ x := Real.one_le_rpow one_le_two hx
  exact ⟨Nat.ceil_pos.mpr (zero_lt_one.trans_le h1), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (zero_le_one.trans h1)]⟩

/-- Wei--Wen--Wen exact product upper box-counting dimension realization theorem: for any real
numbers $\beta, \gamma \ge 0$ and $\lambda \in [\max(\beta, \gamma), \gamma + \beta]$, there exist
nonempty compact metric spaces $E$ and $F$ of finite upper box-counting dimension satisfying
$\overline{\dim}_{\mathrm{B}}(E) = \gamma$, $\overline{\dim}_{\mathrm{B}}(F) = \beta$, and
$\overline{\dim}_{\mathrm{B}}(E \times F) = \lambda$ (in the standard $\ell^\infty$ max product
metric). -/
theorem exists_compactSpace_realUpperBoxDim_prod_eq {β γ lam : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hmax : max β γ ≤ lam) (hle : lam ≤ γ + β) :
    ∃ (E F : Type) (_ : MetricSpace E) (_ : CompactSpace E) (_ : Nonempty E)
      (_ : MetricSpace F) (_ : CompactSpace F) (_ : Nonempty F),
      HasFiniteUpperBoxDim (univ : Set E) ∧
      HasFiniteUpperBoxDim (univ : Set F) ∧
      HasFiniteUpperBoxDim (univ : Set (E × F)) ∧
      realUpperBoxDim (univ : Set E) = γ ∧
      realUpperBoxDim (univ : Set F) = β ∧
      realUpperBoxDim (univ : Set (E × F)) = lam := by
  let fE : Fin 3 → ℝ := ![γ, 0, lam - β]
  let fF : Fin 3 → ℝ := ![0, β, β]
  let fP : Fin 3 → ℝ := ![γ, β, lam]
  have hlam_ge_β : β ≤ lam := (le_max_left β γ).trans hmax
  have hlam_ge_γ : γ ≤ lam := (le_max_right β γ).trans hmax
  let idx3 : ℕ → Fin 3 := fun k ↦ ⟨k % 3, Nat.mod_lt k (by norm_num)⟩
  let a : ℕ → ℕ := fun k ↦ ⌈(2 : ℝ) ^ (fE (idx3 k) * (scaleT k : ℝ))⌉₊
  let b : ℕ → ℕ := fun k ↦ ⌈(2 : ℝ) ^ (fF (idx3 k) * (scaleT k : ℝ))⌉₊
  have ha := fun k ↦ ceil_two_rpow_bounds (x := fE (idx3 k) * (scaleT k : ℝ))
    (mul_nonneg (by generalize idx3 k = j; fin_cases j <;> simp [fE, hγ, sub_nonneg.mpr hlam_ge_β])
      (Nat.cast_nonneg _))
  have hb := fun k ↦ ceil_two_rpow_bounds (x := fF (idx3 k) * (scaleT k : ℝ))
    (mul_nonneg (by generalize idx3 k = j; fin_cases j <;> simp [fF, hβ]) (Nat.cast_nonneg _))
  have hf_sum : ∀ j : Fin 3, fE j + fF j = fP j := fun j ↦ by fin_cases j <;> simp [fE, fF, fP]
  let E : Type := ∀ k, Fin (a k)
  let F : Type := ∀ k, Fin (b k)
  let mE : MetricSpace E := scaleMetricSpace a
  let mF : MetricSpace F := scaleMetricSpace b
  have hCE : CompactSpace E := Pi.compactSpace
  have hCF : CompactSpace F := Pi.compactSpace
  have hdimE : eUpperBoxDim (univ : Set E) = (γ : EReal) :=
    scaleMetricSpace_eUpperBoxDim a (fun k ↦ (ha k).1) fE γ 2 hγ one_le_two
      (fun j ↦ by fin_cases j <;> simp [fE] <;> linarith) 0 (by simp [fE])
      (fun k ↦ (ha k).2.1) (fun k ↦ (ha k).2.2)
  have hdimF : eUpperBoxDim (univ : Set F) = (β : EReal) :=
    scaleMetricSpace_eUpperBoxDim b (fun k ↦ (hb k).1) fF β 2 hβ one_le_two
      (fun j ↦ by fin_cases j <;> simp [fF, hβ]) 1 (by simp [fF])
      (fun k ↦ (hb k).2.1) (fun k ↦ (hb k).2.2)
  have hdimEF : eUpperBoxDim (univ : Set (E × F)) = (lam : EReal) := by
    let _ : MetricSpace (∀ k, Fin (a k * b k)) := scaleMetricSpace (fun k ↦ a k * b k)
    let φ : E × F → (∀ k, Fin (a k * b k)) := fun p k ↦ finProdFinEquiv (p.1 k, p.2 k)
    have hφ_surj : Function.Surjective φ := fun z ↦
      ⟨(fun k ↦ (finProdFinEquiv.symm (z k)).1, fun k ↦ (finProdFinEquiv.symm (z k)).2),
        funext fun k ↦ finProdFinEquiv.apply_symm_apply (z k)⟩
    have heq := (scaleMetricSpace_prod_isometry a b).biLipschitzOnWith.eUpperBoxDim_image
      (A := (univ : Set (E × F))) isCompact_univ.totallyBounded
    rw [image_univ, hφ_surj.range_eq] at heq; rw [← heq]
    refine scaleMetricSpace_eUpperBoxDim (fun k ↦ a k * b k)
      (fun k ↦ Nat.mul_pos (ha k).1 (hb k).1) fP lam 4 (hβ.trans hlam_ge_β) (by norm_num)
      (fun j ↦ by fin_cases j <;> simp [fP, hlam_ge_β, hlam_ge_γ]) 2 (by simp [fP])
      (fun k ↦ by
        rw [Nat.cast_mul, ← hf_sum _, add_mul, Real.rpow_add two_pos]
        exact mul_le_mul (ha k).2.1 (hb k).2.1 (Real.rpow_nonneg two_pos.le _) (Nat.cast_nonneg _))
      (fun k ↦ by
        rw [Nat.cast_mul, ← hf_sum _, add_mul, Real.rpow_add two_pos]
        calc (a k : ℝ) * (b k : ℝ)
          _ ≤ (2 * (2 : ℝ) ^ (fE (idx3 k) * (scaleT k : ℝ))) *
              (2 * (2 : ℝ) ^ (fF (idx3 k) * (scaleT k : ℝ))) :=
              mul_le_mul (ha k).2.2 (hb k).2.2 (Nat.cast_nonneg _) (by positivity)
          _ = 4 * ((2 : ℝ) ^ (fE (idx3 k) * (scaleT k : ℝ)) *
                (2 : ℝ) ^ (fF (idx3 k) * (scaleT k : ℝ))) := by ring)
  exact ⟨E, F, mE, hCE, ⟨fun k ↦ ⟨0, (ha k).1⟩⟩, mF, hCF, ⟨fun k ↦ ⟨0, (hb k).1⟩⟩,
    hasFiniteUpperBoxDim_iff.mpr ⟨isCompact_univ.totallyBounded, hdimE ▸ EReal.coe_lt_top γ⟩,
    hasFiniteUpperBoxDim_iff.mpr ⟨isCompact_univ.totallyBounded, hdimF ▸ EReal.coe_lt_top β⟩,
    hasFiniteUpperBoxDim_iff.mpr ⟨isCompact_univ.totallyBounded, hdimEF ▸ EReal.coe_lt_top lam⟩,
    by rw [realUpperBoxDim_def, hdimE, EReal.toReal_coe],
    by rw [realUpperBoxDim_def, hdimF, EReal.toReal_coe],
    by rw [realUpperBoxDim_def, hdimEF, EReal.toReal_coe]⟩

/-- Wei--Wen--Wen exact realization theorem with the product $E \times F$ equipped with the
$\ell^1$ sum metric `Metric.sumProdMetricSpace E F`. -/
theorem exists_compactSpace_sumProd_realUpperBoxDim_prod_eq {β γ lam : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hmax : max β γ ≤ lam) (hle : lam ≤ γ + β) :
    ∃ (E F : Type) (_ : MetricSpace E) (_ : CompactSpace E) (_ : Nonempty E)
      (_ : MetricSpace F) (_ : CompactSpace F) (_ : Nonempty F),
      HasFiniteUpperBoxDim (univ : Set E) ∧ HasFiniteUpperBoxDim (univ : Set F) ∧
      @HasFiniteUpperBoxDim (E × F) (sumProdMetricSpace E F).toPseudoMetricSpace univ ∧
      realUpperBoxDim (univ : Set E) = γ ∧ realUpperBoxDim (univ : Set F) = β ∧
      @realUpperBoxDim (E × F) (sumProdMetricSpace E F).toPseudoMetricSpace univ = lam := by
  obtain ⟨E, F, mE, hCE, hNE, mF, hCF, hNF, hfinE, hfinF, hfinEF, hE, hF, hEF⟩ :=
    exists_compactSpace_realUpperBoxDim_prod_eq hβ hγ hmax hle
  exact ⟨E, F, mE, hCE, hNE, mF, hCF, hNF, hfinE, hfinF,
    by rw [sumProdMetricSpace_toPseudoMetricSpace, hasFiniteUpperBoxDim_sumProd_iff]; exact hfinEF,
    hE, hF,
    by rw [sumProdMetricSpace_toPseudoMetricSpace,
      realUpperBoxDim_sumProd_eq E F hfinEF.totallyBounded, hEF]⟩

/-- Wei--Wen--Wen exact realization theorem formulated for `Metric.upperBoxDim` in
$\mathbb{R}_{\ge 0\infty}$ (simultaneously for both the $\ell^\infty$ max and $\ell^1$ sum product
metrics). -/
theorem exists_compactSpace_upperBoxDim_prod_eq {β γ lam : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hmax : max β γ ≤ lam) (hle : lam ≤ γ + β) :
    ∃ (E F : Type) (_ : MetricSpace E) (_ : CompactSpace E) (_ : Nonempty E)
      (_ : MetricSpace F) (_ : CompactSpace F) (_ : Nonempty F),
      upperBoxDim (univ : Set E) = ENNReal.ofReal γ ∧
      upperBoxDim (univ : Set F) = ENNReal.ofReal β ∧
      upperBoxDim (univ : Set (E × F)) = ENNReal.ofReal lam ∧
      @upperBoxDim (E × F) (sumProdMetricSpace E F).toPseudoMetricSpace univ =
        ENNReal.ofReal lam := by
  obtain ⟨E, F, mE, hCE, hNE, mF, hCF, hNF, hfinE, hfinF, hfinEF, hE, hF, hEF⟩ :=
    exists_compactSpace_realUpperBoxDim_prod_eq hβ hγ hmax hle
  exact ⟨E, F, mE, hCE, hNE, mF, hCF, hNF,
    by rw [upperBoxDim_eq_ofReal_realUpperBoxDim hfinE, hE],
    by rw [upperBoxDim_eq_ofReal_realUpperBoxDim hfinF, hF],
    by rw [upperBoxDim_eq_ofReal_realUpperBoxDim hfinEF, hEF],
    by rw [sumProdMetricSpace_toPseudoMetricSpace, upperBoxDim_sumProd_eq,
      upperBoxDim_eq_ofReal_realUpperBoxDim hfinEF, hEF]⟩

/-- Strict product subadditivity witness: there exist nonempty compact metric spaces $E, F$ of
finite upper box-counting dimension such that
$\overline{\dim}_{\mathrm{B}}(E \times F) < \overline{\dim}_{\mathrm{B}}(E) +
\overline{\dim}_{\mathrm{B}}(F)$ (under both the max and $\ell^1$ sum product metrics). -/
theorem exists_compactSpace_realUpperBoxDim_prod_lt_add :
    ∃ (E F : Type) (_ : MetricSpace E) (_ : CompactSpace E) (_ : Nonempty E)
      (_ : MetricSpace F) (_ : CompactSpace F) (_ : Nonempty F),
      HasFiniteUpperBoxDim (univ : Set E) ∧ HasFiniteUpperBoxDim (univ : Set F) ∧
      HasFiniteUpperBoxDim (univ : Set (E × F)) ∧
      realUpperBoxDim (univ : Set (E × F)) <
        realUpperBoxDim (univ : Set E) + realUpperBoxDim (univ : Set F) ∧
      @realUpperBoxDim (E × F) (sumProdMetricSpace E F).toPseudoMetricSpace univ <
        realUpperBoxDim (univ : Set E) + realUpperBoxDim (univ : Set F) := by
  obtain ⟨E, F, mE, hCE, hNE, mF, hCF, hNF, hfinE, hfinF, hfinEF, hE, hF, hEF⟩ :=
    exists_compactSpace_realUpperBoxDim_prod_eq (β := 1) (γ := 1) (lam := 1)
      zero_le_one zero_le_one (by norm_num) (by norm_num)
  exact ⟨E, F, mE, hCE, hNE, mF, hCF, hNF, hfinE, hfinF, hfinEF, by linarith,
    by rw [sumProdMetricSpace_toPseudoMetricSpace,
      realUpperBoxDim_sumProd_eq E F hfinEF.totallyBounded]; linarith⟩

end WeiWenWen

end Metric

end
