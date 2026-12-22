module

public import PaperLib.Analysis.Sobolev.LocalField.VladimirovOperator
public import PaperLib.Analysis.HarmonicAnalysis.LocalField.InversionJacobian

/-!
# Unramified Field Reduction, Field Kelvin Transform, and Vladimirov Kelvin Invariance

This module identifies the Vladimirov--Taibleson hypersingular integral operator $D^\alpha$ on
$K^n$ with the intrinsic one-dimensional Vladimirov operator $D_L^{\alpha/n}$ on any degree-$n$
unramified extension $L / K$ via residue-lifted integral coordinates, introduces the field Kelvin
transform and Riesz potential on $L$ with its inversion identity, proves radial power
cancellation and Kelvin invariance of $D_L^\gamma$ for all $\gamma > 0$ via the inversion
Jacobian $|z|_L^{-2}$, transfers Kelvin invariance to $D^\alpha$ on $K^n$ (on general
integrable functions, $\mathcal{H}_\infty(K^n)$, and $\mathcal{D}(K^n \setminus \{0\})$), and
verifies a concrete witness on $\mathbb{Q}_2(\zeta_3)$ over $\mathbb{Q}_2$, all under standard
Lean axioms.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Kelvin Transformation*,
  arXiv:2511.02858 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LocalFieldAnalysis

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise

/-! ### Private Measure, Valuation-Shell, and Scaling Helpers on $L$ -/

section PrivateHelpers

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

private lemma residueCardL_gt_one_real : (1 : ℝ) < Nat.card 𝓀[L] := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[L])

private lemma residueCardL_pos_real : (0 : ℝ) < Nat.card 𝓀[L] :=
  zero_lt_one.trans residueCardL_gt_one_real

private lemma one_sub_residueCardL_inv_pos : 0 < 1 - (Nat.card 𝓀[L] : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ residueCardL_gt_one_real)

private lemma normalizedAbsoluteValue_neg (z : L) :
    normalizedAbsoluteValue L (-z) = normalizedAbsoluteValue L z := by
  rw [← neg_one_mul, map_mul, (normalizedAbsoluteValue_eq_one_iff (-1 : L)).mpr (by simp),
    one_mul]

private lemma continuous_normalizedAbsoluteValue_real :
    Continuous (fun z : L ↦ (normalizedAbsoluteValue L z : ℝ)) := by
  let _ := normalizedNormedField L
  have htop : normalizedNormedFieldTopology L = ‹TopologicalSpace L› :=
    normalizedNormedField_topology_eq L
  have hfn : (fun z : L ↦ (normalizedAbsoluteValue L z : ℝ)) = fun z : L ↦ ‖z‖ :=
    funext fun z ↦ (normalizedNormedField_norm_def (K := L) z).symm
  have hcont : @Continuous L ℝ (normalizedNormedFieldTopology L) _ (fun z : L ↦ ‖z‖) :=
    continuous_norm
  rw [htop] at hcont; rwa [hfn]

private lemma measurable_normalizedAbsoluteValue_real [MeasurableSpace L] [BorelSpace L] :
    Measurable (fun z : L ↦ (normalizedAbsoluteValue L z : ℝ)) :=
  continuous_normalizedAbsoluteValue_real.measurable

private lemma valuationBall_antitone_aux : Antitone (valuationBall L) := fun _ _ hmn _ hx ↦ by
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[L] := Nat.one_lt_cast.mpr Finite.one_lt_card
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx ⊢
  exact hx.trans ((zpow_le_zpow_iff_right₀ hq1).mpr (by omega))

private lemma isOpen_valuationBall_aux (k : ℤ) : IsOpen (valuationBall L k) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := L) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ k ▸ Valuation.isOpen_integer.smul₀ ((ϖ ^ k : Lˣ).ne_zero)

private lemma measurableSet_valuationBall_aux [MeasurableSpace L] [BorelSpace L] (k : ℤ) :
    MeasurableSet (valuationBall L k) := (isOpen_valuationBall_aux k).measurableSet

private lemma measurableSet_valuationSphere_aux [MeasurableSpace L] [BorelSpace L] (k : ℤ) :
    MeasurableSet (valuationSphere L k) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := L) (.ofAdd 1)
  have hcomp : IsCompact (valuationBall L (k + 1)) := by
    rw [valuationBall_eq_smul_integer hϖ (k + 1)]
    exact (IsNonarchimedeanLocalField.isCompact_closedBall L 1).image (continuous_const_smul _)
  rw [valuationSphere_eq_sdiff]
  exact ((isOpen_valuationBall_aux k).sdiff hcomp.isClosed).measurableSet

private lemma pairwiseDisjoint_valuationSphere_aux :
    Pairwise (Function.onFun Disjoint (valuationSphere L)) :=
  fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦ hmn (WithZero.exp_injective (hm.symm.trans hn))

private lemma exists_mem_valuationSphere_of_ne_zero {z : L} (hz : z ≠ 0) :
    ∃ r : ℤ, z ∈ valuationSphere L r := by
  have h := normalizedValuationWithZero_coe (Units.mk0 z hz)
  rw [Units.val_mk0] at h
  exact ⟨(normalizedValuation L (Units.mk0 z hz)).toAdd, by
    rw [mem_valuationSphere_iff, h, WithZero.exp, ofAdd_toAdd]⟩

private lemma normalizedAbsoluteValue_rpow_of_mem_valuationSphere {k : ℤ} {z : L}
    (hz : z ∈ valuationSphere L k) (s : ℝ) :
    (normalizedAbsoluteValue L z : ℝ) ^ s = (Nat.card 𝓀[L] : ℝ) ^ (-(k : ℝ) * s) := by
  rw [mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hz, NNRat.cast_zpow,
    NNRat.cast_natCast, ← Real.rpow_intCast (Nat.card 𝓀[L] : ℝ),
    ← Real.rpow_mul residueCardL_pos_real.le]
  push_cast; rfl

private lemma valuationBall_sdiff_zero_eq_iUnion (k₀ : ℤ) :
    valuationBall L k₀ \ {0} = ⋃ m : ℕ, valuationSphere L (k₀ + m) := by
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[L] := Nat.one_lt_cast.mpr Finite.one_lt_card
  ext z; rw [Set.mem_sdiff, Set.mem_singleton_iff,
    mem_valuationBall_iff_normalizedAbsoluteValue_le, Set.mem_iUnion]
  refine ⟨fun ⟨hle, hne⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨by
    rw [mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hm, zpow_le_zpow_iff_right₀ hq1]
    omega, fun h0 ↦ zero_notMem_valuationSphere (k₀ + m) (h0 ▸ hm)⟩⟩
  obtain ⟨r, hr⟩ := exists_mem_valuationSphere_of_ne_zero hne
  have hreq := mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hr
  rw [hreq, zpow_le_zpow_iff_right₀ hq1] at hle
  exact ⟨(r - k₀).toNat, by
    rw [mem_valuationSphere_iff_normalizedAbsoluteValue_eq, hreq]; congr 1; omega⟩

private lemma compl_valuationBall_eq_iUnion (k₀ : ℤ) :
    (valuationBall L k₀)ᶜ = ⋃ m : ℕ, valuationSphere L (k₀ - 1 - m) := by
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[L] := Nat.one_lt_cast.mpr Finite.one_lt_card
  ext z; rw [Set.mem_compl_iff, mem_valuationBall_iff_normalizedAbsoluteValue_le, not_le,
    Set.mem_iUnion]
  refine ⟨fun hlt ↦ ?_, fun ⟨m, hm⟩ ↦ by
    rw [mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hm, zpow_lt_zpow_iff_right₀ hq1]
    omega⟩
  have hz : z ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hlt; exact not_le_of_gt hlt zero_le
  obtain ⟨r, hr⟩ := exists_mem_valuationSphere_of_ne_zero hz
  have hreq := mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hr
  rw [hreq, zpow_lt_zpow_iff_right₀ hq1] at hlt
  exact ⟨(k₀ - 1 - r).toNat, by
    rw [mem_valuationSphere_iff_normalizedAbsoluteValue_eq, hreq]; congr 1; omega⟩

private lemma localAddHaar_real_valuationBall [MeasurableSpace L] [BorelSpace L] (k : ℤ) :
    (localAddHaar L).real (valuationBall L k) = (Nat.card 𝓀[L] : ℝ) ^ (-k) := by
  have hq0 : (Nat.card 𝓀[L] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [Measure.real, localAddHaar_valuationBall, ← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq0,
    ENNReal.coe_toReal]; push_cast; rfl

private lemma localAddHaar_real_valuationSphere [MeasurableSpace L] [BorelSpace L] (k : ℤ) :
    (localAddHaar L).real (valuationSphere L k) =
      (1 - (Nat.card 𝓀[L] : ℝ)⁻¹) * (Nat.card 𝓀[L] : ℝ) ^ (-k) := by
  have hq0 : (Nat.card 𝓀[L] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hle1 : (Nat.card 𝓀[L] : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.card_pos)
  rw [Measure.real, localAddHaar_valuationSphere, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq0, ENNReal.coe_toReal]
  push_cast; rfl

private lemma integrableOn_and_integral_iUnion_valuationSphere_rpow [MeasurableSpace L]
    [BorelSpace L] {f : ℕ → ℤ} (hf : Function.Injective f) {s a b : ℝ} (hb : b < 0)
    (hexp : ∀ m : ℕ, -((f m : ℝ) * (1 + s)) = a + (m : ℝ) * b) :
    IntegrableOn (fun z : L ↦ (normalizedAbsoluteValue L z : ℝ) ^ s)
        (⋃ m : ℕ, valuationSphere L (f m)) (localAddHaar L) ∧
      ∫ z in ⋃ m : ℕ, valuationSphere L (f m),
          (normalizedAbsoluteValue L z : ℝ) ^ s ∂(localAddHaar L) =
        (1 - (Nat.card 𝓀[L] : ℝ)⁻¹) * (Nat.card 𝓀[L] : ℝ) ^ a /
          (1 - (Nat.card 𝓀[L] : ℝ) ^ b) := by
  let S : ℕ → Set L := fun m ↦ valuationSphere L (f m)
  have hS_meas (m : ℕ) : MeasurableSet (S m) := measurableSet_valuationSphere_aux _
  have hS_fin (m : ℕ) : localAddHaar L (S m) ≠ ∞ := by
    change localAddHaar L (valuationSphere L (f m)) ≠ ∞; rw [localAddHaar_valuationSphere]
    exact (ENNReal.mul_lt_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
      (ENNReal.zpow_lt_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
        (ENNReal.natCast_ne_top _) _)).ne
  have hconst (m : ℕ) : Set.EqOn (fun z : L ↦ (normalizedAbsoluteValue L z : ℝ) ^ s)
      (fun _ ↦ (Nat.card 𝓀[L] : ℝ) ^ (-((f m : ℝ) * s))) (S m) := fun z hz ↦ by
    dsimp only; rw [normalizedAbsoluteValue_rpow_of_mem_valuationSphere hz s, neg_mul]
  have hterm_val (m : ℕ) :
      ∫ z in S m, (normalizedAbsoluteValue L z : ℝ) ^ s ∂(localAddHaar L) =
        ((1 - (Nat.card 𝓀[L] : ℝ)⁻¹) * (Nat.card 𝓀[L] : ℝ) ^ a) *
          ((Nat.card 𝓀[L] : ℝ) ^ b) ^ m := by
    rw [setIntegral_congr_fun (hS_meas m) (hconst m), setIntegral_const,
      localAddHaar_real_valuationSphere, smul_eq_mul, mul_assoc, mul_assoc]; congr 1
    rw [← Real.rpow_intCast (Nat.card 𝓀[L] : ℝ), ← Real.rpow_natCast ((Nat.card 𝓀[L] : ℝ) ^ b) m,
      ← Real.rpow_mul residueCardL_pos_real.le, ← Real.rpow_add residueCardL_pos_real,
      ← Real.rpow_add residueCardL_pos_real]
    congr 1; push_cast; rw [mul_comm b _, ← hexp m]; ring
  have hr0 : 0 ≤ (Nat.card 𝓀[L] : ℝ) ^ b := Real.rpow_nonneg residueCardL_pos_real.le _
  have hr1 : (Nat.card 𝓀[L] : ℝ) ^ b < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg residueCardL_gt_one_real hb
  have hint := integrableOn_iUnion_of_summable_integral_norm
    (fun m ↦ (integrableOn_const (hS_fin m)).congr_fun (fun z hz ↦ (hconst m hz).symm)
      (hS_meas m))
    (by simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _), hterm_val]
        exact (summable_geometric_of_lt_one hr0 hr1).mul_left _)
  refine ⟨hint, ?_⟩
  rw [integral_iUnion hS_meas (fun _ _ h ↦ pairwiseDisjoint_valuationSphere_aux (hf.ne h)) hint]
  simp_rw [hterm_val]; rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv]

private lemma integrableOn_and_integral_valuationBall_rpow [MeasurableSpace L] [BorelSpace L]
    (k₀ : ℤ) {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun z : L ↦ (normalizedAbsoluteValue L z : ℝ) ^ s)
        (valuationBall L k₀) (localAddHaar L) ∧
      ∫ z in valuationBall L k₀, (normalizedAbsoluteValue L z : ℝ) ^ s ∂(localAddHaar L) =
        (1 - (Nat.card 𝓀[L] : ℝ)⁻¹) * (Nat.card 𝓀[L] : ℝ) ^ (-((k₀ : ℝ) * (1 + s))) /
          (1 - (Nat.card 𝓀[L] : ℝ) ^ (-(1 + s))) := by
  have hsdiff : valuationBall L k₀ \ {0} =ᵐ[localAddHaar L] valuationBall L k₀ :=
    sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
      (addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField (localAddHaar L) 0))
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_iUnion_valuationSphere_rpow (L := L)
    (f := fun m : ℕ ↦ k₀ + m) (fun _ _ h ↦ Nat.cast_injective (add_left_cancel h))
    (s := s) (a := -((k₀ : ℝ) * (1 + s))) (b := -(1 + s)) (by linarith)
    fun m ↦ by push_cast; ring
  rw [← valuationBall_sdiff_zero_eq_iUnion k₀] at hint hval
  exact ⟨hint.congr_set_ae hsdiff.symm, by rw [← setIntegral_congr_set hsdiff, hval]⟩

private lemma integrableOn_and_integral_compl_valuationBall_rpow [MeasurableSpace L]
    [BorelSpace L] (k₀ : ℤ) {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun z : L ↦ (normalizedAbsoluteValue L z : ℝ) ^ (-s))
        (valuationBall L k₀)ᶜ (localAddHaar L) ∧
      ∫ z in (valuationBall L k₀)ᶜ, (normalizedAbsoluteValue L z : ℝ) ^ (-s) ∂(localAddHaar L) =
        (1 - (Nat.card 𝓀[L] : ℝ)⁻¹) * (Nat.card 𝓀[L] : ℝ) ^ (((k₀ : ℝ) - 1) * (s - 1)) /
          (1 - (Nat.card 𝓀[L] : ℝ) ^ (-(s - 1))) := by
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_iUnion_valuationSphere_rpow (L := L)
    (f := fun m : ℕ ↦ k₀ - 1 - m) (fun _ _ h ↦ Nat.cast_injective (sub_right_inj.mp h))
    (s := -s) (a := ((k₀ : ℝ) - 1) * (s - 1)) (b := -(s - 1)) (by linarith)
    fun m ↦ by push_cast; ring
  rw [← compl_valuationBall_eq_iUnion k₀] at hint hval; exact ⟨hint, hval⟩

private lemma normalizedAbsoluteValue_coe_ne_zero {w : L} (hw : w ≠ 0) :
    (normalizedAbsoluteValue L w : ℝ≥0∞) ≠ 0 := by
  change ((normalizedAbsoluteValue L w : ℝ≥0) : ℝ≥0∞) ≠ 0
  exact ENNReal.coe_ne_zero.mpr (by exact_mod_cast ((normalizedAbsoluteValue L).pos hw).ne')

private lemma map_mulLeft_localAddHaar [MeasurableSpace L] [BorelSpace L] {w : L} (hw : w ≠ 0) :
    Measure.map (Homeomorph.mulLeft₀ w hw) (localAddHaar L) =
      (normalizedAbsoluteValue L w : ℝ≥0∞)⁻¹ • localAddHaar L := by
  let e : L ≃ₜ L := Homeomorph.mulLeft₀ w hw
  let eAdd : L ≃+ L :=
    { toFun := e.symm, invFun := e, left_inv := e.right_inv, right_inv := e.left_inv,
      map_add' := fun a b ↦ by simp [e, mul_add] }
  have _ := eAdd.isAddHaarMeasure_map (localAddHaar L) e.symm.continuous e.continuous
  have huniq := addHaarMeasure_unique (Measure.map e.symm (localAddHaar L))
    (integerPositiveCompacts L)
  have hpre : e.symm ⁻¹' (𝒪[L] : Set L) = ((Units.mk0 w hw : Lˣ) : L) • (𝒪[L] : Set L) := by
    ext t; simp only [mem_preimage, mem_smul_set, smul_eq_mul, Units.val_mk0, e]
    exact ⟨fun ht ↦ ⟨w⁻¹ * t, ht, by simp [hw]⟩, fun ⟨u, hu, h⟩ ↦ by simpa [hw, ← h] using hu⟩
  rw [coe_integerPositiveCompacts, ← localAddHaar_def] at huniq
  rw [Measure.map_apply e.symm.continuous.measurable
      (Valuation.isOpen_integer (R := L)).measurableSet, hpre,
    addHaar_smul_units (localAddHaar L), Units.val_mk0, localAddHaar_integer, mul_one] at huniq
  have h := congrArg (((normalizedAbsoluteValue L w : ℝ≥0∞)⁻¹) • Measure.map e ·) huniq
  rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
    show (e ∘ e.symm) = id from funext fun z ↦ e.apply_symm_apply z, Measure.map_id,
    Measure.map_smul _ e.continuous.aemeasurable, smul_smul,
    ENNReal.inv_mul_cancel (normalizedAbsoluteValue_coe_ne_zero hw) ENNReal.coe_lt_top.ne,
    one_smul] at h
  exact h.symm

private lemma integrable_mul_left_iff_localAddHaar {E : Type*} [MeasurableSpace L] [BorelSpace L]
    [NormedAddCommGroup E] {w : L} (hw : w ≠ 0) (g : L → E) :
    Integrable (fun t : L ↦ g (w * t)) (localAddHaar L) ↔ Integrable g (localAddHaar L) := by
  let e : L ≃ₜ L := Homeomorph.mulLeft₀ w hw
  have h1 : (normalizedAbsoluteValue L w : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr
    (by change ((normalizedAbsoluteValue L w : ℝ≥0) : ℝ≥0∞) ≠ ∞; exact ENNReal.coe_lt_top.ne)
  have h2 : (normalizedAbsoluteValue L w : ℝ≥0∞)⁻¹ ≠ ∞ := by
    rw [ne_eq, ENNReal.inv_eq_top]; exact normalizedAbsoluteValue_coe_ne_zero hw
  change Integrable (g ∘ e.toMeasurableEquiv) (localAddHaar L) ↔ _
  rw [← integrable_map_equiv e.toMeasurableEquiv g]
  change Integrable g (Measure.map e (localAddHaar L)) ↔ _
  rw [map_mulLeft_localAddHaar hw, integrable_smul_measure h1 h2]

private lemma integral_mul_left_localAddHaar {E : Type*} [MeasurableSpace L] [BorelSpace L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {w : L} (hw : w ≠ 0) (g : L → E) :
    ∫ z : L, g z ∂(localAddHaar L) =
      (normalizedAbsoluteValue L w : ℝ) • ∫ t : L, g (w * t) ∂(localAddHaar L) := by
  let e : L ≃ₜ L := Homeomorph.mulLeft₀ w hw
  have h1 : ∫ t : L, g (w * t) ∂(localAddHaar L) =
      ∫ z : L, g z ∂(Measure.map e (localAddHaar L)) := by
    change ∫ t : L, g (e.toMeasurableEquiv t) ∂(localAddHaar L) = _
    rw [← integral_map_equiv e.toMeasurableEquiv g]; rfl
  have hreal : ((normalizedAbsoluteValue L w : ℝ≥0∞)⁻¹).toReal =
      (normalizedAbsoluteValue L w : ℝ)⁻¹ := by
    change (((normalizedAbsoluteValue L w : ℝ≥0) : ℝ≥0∞)⁻¹).toReal = _
    rw [ENNReal.toReal_inv, ENNReal.coe_toReal]; rfl
  rw [h1, map_mulLeft_localAddHaar hw, integral_smul_measure, smul_smul, hreal,
    mul_inv_cancel₀ (NNRat.cast_pos.mpr ((normalizedAbsoluteValue L).pos hw)).ne', one_smul]

end PrivateHelpers

/-! ### Field Vladimirov Constant and Hypersingular Operator on $L$ -/

section FieldVladimirov

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

variable (L) in
/-- The intrinsic Vladimirov--Taibleson normalizing constant on a nonarchimedean local field $L$:
$c_{L,\gamma} = (q_L^\gamma - 1) / (1 - q_L^{-(1 + \gamma)})$. -/
noncomputable def vladimirovFieldConst (γ : ℝ) : ℝ :=
  ((Nat.card 𝓀[L] : ℝ) ^ γ - 1) / (1 - (Nat.card 𝓀[L] : ℝ) ^ (-(1 : ℝ) - γ))

/-- Defining formula for `vladimirovFieldConst`. -/
theorem vladimirovFieldConst_def (γ : ℝ) :
    vladimirovFieldConst L γ =
      ((Nat.card 𝓀[L] : ℝ) ^ γ - 1) / (1 - (Nat.card 𝓀[L] : ℝ) ^ (-(1 : ℝ) - γ)) := by rfl

/-- Positivity of `vladimirovFieldConst L γ` for $\gamma > 0$. -/
theorem vladimirovFieldConst_pos {γ : ℝ} (hγ : 0 < γ) : 0 < vladimirovFieldConst L γ :=
  div_pos (sub_pos.mpr (Real.one_lt_rpow residueCardL_gt_one_real hγ))
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg residueCardL_gt_one_real (by linarith)))

/-- Sign-reversed form of `vladimirovFieldConst L γ`:
$-c_{L,\gamma} = (1 - q_L^\gamma) / (1 - q_L^{-(1 + \gamma)})$. -/
theorem vladimirovFieldConst_neg_mul_eq (γ : ℝ) :
    -vladimirovFieldConst L γ =
      (1 - (Nat.card 𝓀[L] : ℝ) ^ γ) / (1 - (Nat.card 𝓀[L] : ℝ) ^ (-(1 : ℝ) - γ)) := by
  rw [vladimirovFieldConst_def, ← neg_div, neg_sub]

variable (L) in
/-- The intrinsic hypersingular Vladimirov--Taibleson integral operator on a nonarchimedean local
field $L$:
$D_L^\gamma f(x) = c_{L,\gamma} \int_L |x - z|_L^{-(1 + \gamma)} (f(x) - f(z))\,d\mu_L(z)$. -/
noncomputable def vladimirovFieldOp [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ)
    (x : L) : ℂ :=
  vladimirovFieldConst L γ •
    ∫ z : L, ((normalizedAbsoluteValue L (x - z) : ℝ) ^ (-(1 + γ : ℝ))) • (f x - f z)
      ∂(localAddHaar L)

/-- Defining formula for `vladimirovFieldOp`. -/
theorem vladimirovFieldOp_def [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ) :
    vladimirovFieldOp L γ f = fun x ↦ vladimirovFieldConst L γ •
      ∫ z : L, ((normalizedAbsoluteValue L (x - z) : ℝ) ^ (-(1 + γ : ℝ))) • (f x - f z)
        ∂(localAddHaar L) := by rfl

/-- Pointwise evaluation formula for `vladimirovFieldOp`. -/
@[simp, grind =]
theorem vladimirovFieldOp_apply [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ) (x : L) :
    vladimirovFieldOp L γ f x = vladimirovFieldConst L γ •
      ∫ z : L, ((normalizedAbsoluteValue L (x - z) : ℝ) ^ (-(1 + γ : ℝ))) • (f x - f z)
        ∂(localAddHaar L) := by rfl

/-- Additivity of `vladimirovFieldOp` when both hypersingular integrands are integrable. -/
theorem vladimirovFieldOp_add [MeasurableSpace L] [BorelSpace L] (γ : ℝ) {f g : L → ℂ} {x : L}
    (hf : Integrable (fun z ↦
      ((normalizedAbsoluteValue L (x - z) : ℝ) ^ (-(1 + γ : ℝ))) • (f x - f z))
      (localAddHaar L))
    (hg : Integrable (fun z ↦
      ((normalizedAbsoluteValue L (x - z) : ℝ) ^ (-(1 + γ : ℝ))) • (g x - g z))
      (localAddHaar L)) :
    vladimirovFieldOp L γ (f + g) x =
      vladimirovFieldOp L γ f x + vladimirovFieldOp L γ g x := by
  simp only [vladimirovFieldOp_apply, Pi.add_apply]
  rw [← smul_add, ← integral_add hf hg]; congr 2; ext z
  rw [← smul_add, show f x + g x - (f z + g z) = (f x - f z) + (g x - g z) by ring]

/-- Complex scalar homogeneity of `vladimirovFieldOp`. -/
theorem vladimirovFieldOp_smul [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (c : ℂ) (f : L → ℂ)
    (x : L) : vladimirovFieldOp L γ (c • f) x = c • vladimirovFieldOp L γ f x := by
  simp only [vladimirovFieldOp_apply, Pi.smul_apply]
  rw [show (fun z : L ↦
      ((normalizedAbsoluteValue L (x - z) : ℝ) ^ (-(1 + γ : ℝ))) • (c • f x - c • f z)) =
      fun z ↦ c • (((normalizedAbsoluteValue L (x - z) : ℝ) ^ (-(1 + γ : ℝ))) • (f x - f z)) from
      funext fun z ↦ by simp only [Complex.real_smul, smul_eq_mul]; ring,
    integral_smul, smul_comm]

end FieldVladimirov

/-! ### Unramified Reduction Theorem -/

section Reduction

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

/-- In a degree-$n$ unramified extension $L / K$, the intrinsic normalizing constant
`vladimirovFieldConst L (α / n)` equals `vladimirovConst K n α`. -/
theorem vladimirovFieldConst_unramified_eq {n : ℕ} (hn : Module.finrank K L = n) (α : ℝ) :
    vladimirovFieldConst L (α / n) = vladimirovConst K n α := by
  have := finite_of_valuativeExtension K L
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (hn ▸ Module.finrank_pos (R := K) (M := L)).ne'
  rw [vladimirovFieldConst_def, vladimirovConst_def,
    show (Nat.card 𝓀[L] : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ n by
      rw [natCard_residueField K L, IsUnramified.inertiaDegree_eq_finrank, hn, Nat.cast_pow],
    ← Real.rpow_natCast (Nat.card 𝓀[K] : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ α hn0,
    show (n : ℝ) * (-(1 : ℝ) - α / n) = -α - n by field_simp [hn0]; ring]

private lemma rpow_normalizedAbsoluteValue_coordEquiv_sub {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x y : Fin n → K) (α : ℝ) :
    (normalizedAbsoluteValue L (Unramified.coordEquiv B x - Unramified.coordEquiv B y) : ℝ) ^
        (-(1 + α / n : ℝ)) =
      (localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (by have := Unramified.one_le_of_integerBasis B; omega : n ≠ 0)
  rw [← map_sub, Unramified.normalizedAbsoluteValue_coordEquiv, NNRat.cast_pow,
    ← Real.rpow_natCast _ n, ← Real.rpow_mul (NNRat.cast_nonneg _)]
  congr 1; field_simp [hn0]

/-- **Unramified kernel integrability equivalence:** the $K^n$ hypersingular integrand of order
$\alpha$ for $u$ at $x$ is $\mu_{K^n}$-integrable if and only if the $L$-field hypersingular
integrand of order $\alpha / n$ for $u \circ \mathcal{U}_B^{-1}$ at $\mathcal{U}_B x$ is
$\mu_L$-integrable. -/
theorem integrable_vladimirovKernel_iff_field {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] [MeasurableSpace L] [BorelSpace L]
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (u : (Fin n → K) → ℂ) (x : Fin n → K) (α : ℝ) :
    Integrable (fun y : Fin n → K ↦
        ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y))
      (localVecHaar K n) ↔
      Integrable (fun z : L ↦
        ((normalizedAbsoluteValue L (Unramified.coordEquiv B x - z) : ℝ) ^
          (-(1 + α / n : ℝ))) •
          (u ((Unramified.coordEquiv B).symm (Unramified.coordEquiv B x)) -
            u ((Unramified.coordEquiv B).symm z)))
        (localAddHaar L) := by
  rw [← Unramified.integrable_coordEquiv_iff B]
  exact integrable_congr (.of_forall fun y ↦ by
    dsimp only; rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      rpow_normalizedAbsoluteValue_coordEquiv_sub B x y α])

/-- **Unramified reduction theorem for $D^\alpha$:** in any degree-$n$ unramified extension $L/K$
with integral basis $B$,
$D^\alpha u(x) = D_L^{\alpha/n}(u \circ \mathcal{U}_B^{-1})(\mathcal{U}_B x)$. -/
theorem vladimirovSingularOp_eq_vladimirovFieldOp {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] [MeasurableSpace L] [BorelSpace L]
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (u : (Fin n → K) → ℂ) (x : Fin n → K) (α : ℝ) :
    vladimirovSingularOp K n α u x =
      vladimirovFieldOp L (α / n) (fun w ↦ u ((Unramified.coordEquiv B).symm w))
        (Unramified.coordEquiv B x) := by
  rw [vladimirovSingularOp_apply, vladimirovFieldOp_apply,
    vladimirovFieldConst_unramified_eq (Unramified.finrank_eq_of_integerBasis B) α,
    Unramified.integral_coordEquiv B]
  congr 1; exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      rpow_normalizedAbsoluteValue_coordEquiv_sub B x y α])

end Reduction

/-! ### Field Kelvin Transform and Riesz Potential on $L$ -/

section FieldKelvinAndRiesz

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

variable (L) in
/-- The field Kelvin transform on $L$ of order $\gamma$:
$(\mathcal{K}_{L,\gamma} f)(z) = |z|_L^{\gamma - 1} f(z^{-1})$ for $z \ne 0$, and $0$ at $0$. -/
noncomputable def fieldKelvinTransform (γ : ℝ) (f : L → ℂ) (z : L) : ℂ := by
  classical exact if z = 0 then 0 else ((normalizedAbsoluteValue L z : ℝ) ^ (γ - 1)) • f z⁻¹

/-- Defining formula for `fieldKelvinTransform`. -/
theorem fieldKelvinTransform_def (γ : ℝ) (f : L → ℂ) :
    fieldKelvinTransform L γ f = fun z ↦ by
      classical exact
        if z = 0 then 0 else ((normalizedAbsoluteValue L z : ℝ) ^ (γ - 1)) • f z⁻¹ := by rfl

/-- Pointwise evaluation formula for `fieldKelvinTransform`. -/
theorem fieldKelvinTransform_apply (γ : ℝ) (f : L → ℂ) (z : L) :
    fieldKelvinTransform L γ f z = by
      classical exact
        if z = 0 then 0 else ((normalizedAbsoluteValue L z : ℝ) ^ (γ - 1)) • f z⁻¹ := by rfl

/-- `fieldKelvinTransform` vanishes at $0$. -/
@[simp, grind =]
theorem fieldKelvinTransform_zero (γ : ℝ) (f : L → ℂ) :
    fieldKelvinTransform L γ f 0 = 0 := by
  rw [fieldKelvinTransform_apply]; split_ifs with h <;> first | rfl | exact (h rfl).elim

/-- Evaluation of `fieldKelvinTransform` at a nonzero point $z \ne 0$. -/
theorem fieldKelvinTransform_of_ne_zero (γ : ℝ) (f : L → ℂ) {z : L} (hz : z ≠ 0) :
    fieldKelvinTransform L γ f z =
      ((normalizedAbsoluteValue L z : ℝ) ^ (γ - 1)) • f z⁻¹ := by
  rw [fieldKelvinTransform_apply]; split_ifs with h <;> first | rfl | exact (hz h).elim

/-- Involutivity of `fieldKelvinTransform` away from $0$. -/
@[simp, grind =]
theorem fieldKelvinTransform_fieldKelvinTransform_of_ne_zero (γ : ℝ) (f : L → ℂ) {z : L}
    (hz : z ≠ 0) : fieldKelvinTransform L γ (fieldKelvinTransform L γ f) z = f z := by
  rw [fieldKelvinTransform_of_ne_zero γ _ hz,
    fieldKelvinTransform_of_ne_zero γ f (inv_ne_zero hz), inv_inv, smul_smul, map_inv₀,
    NNRat.cast_inv]
  have hpos : (0 : ℝ) < (normalizedAbsoluteValue L z : ℝ) :=
    NNRat.cast_pos.mpr ((normalizedAbsoluteValue L).pos hz)
  rw [Real.inv_rpow hpos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos _).ne', one_smul]

/-- Additivity of `fieldKelvinTransform`. -/
theorem fieldKelvinTransform_add (γ : ℝ) (f g : L → ℂ) :
    fieldKelvinTransform L γ (f + g) =
      fieldKelvinTransform L γ f + fieldKelvinTransform L γ g := by
  ext z; by_cases hz : z = 0 <;> simp [fieldKelvinTransform_of_ne_zero, hz, smul_add]

/-- Complex scalar homogeneity of `fieldKelvinTransform`. -/
theorem fieldKelvinTransform_smul (γ : ℝ) (c : ℂ) (f : L → ℂ) :
    fieldKelvinTransform L γ (c • f) = c • fieldKelvinTransform L γ f := by
  ext z; by_cases hz : z = 0 <;>
    simp [fieldKelvinTransform_of_ne_zero, hz, Complex.real_smul, mul_left_comm]

variable (L) in
/-- Normalizing constant of the Riesz potential of order $\gamma$ on $L$:
$(1 - q_L^{-\gamma}) / (1 - q_L^{\gamma - 1})$. -/
noncomputable def rieszPotentialConst (γ : ℝ) : ℝ :=
  (1 - (Nat.card 𝓀[L] : ℝ) ^ (-γ)) / (1 - (Nat.card 𝓀[L] : ℝ) ^ (γ - 1))

/-- Defining formula for `rieszPotentialConst`. -/
theorem rieszPotentialConst_def (γ : ℝ) :
    rieszPotentialConst L γ =
      (1 - (Nat.card 𝓀[L] : ℝ) ^ (-γ)) / (1 - (Nat.card 𝓀[L] : ℝ) ^ (γ - 1)) := by rfl

/-- Nonvanishing of `rieszPotentialConst L γ` for $\gamma > 0$ with $\gamma \ne 1$. -/
theorem rieszPotentialConst_ne_zero {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) :
    rieszPotentialConst L γ ≠ 0 := by
  exact div_ne_zero
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg residueCardL_gt_one_real (by linarith))).ne'
    (by
      rcases lt_trichotomy γ 1 with hlt | rfl | hgt
      · exact (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg residueCardL_gt_one_real
          (by linarith))).ne'
      · exact (hγ1 rfl).elim
      · exact (sub_neg.mpr (Real.one_lt_rpow residueCardL_gt_one_real (by linarith))).ne)

/-- In a degree-$n$ unramified extension $L / K$,
`rieszPotentialConst L γ = (1 - q^{-n\gamma}) / (1 - q^{n(\gamma - 1)})`. -/
theorem rieszPotentialConst_unramified_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K L] [ValuativeExtension K L]
    [IsUnramified K L] {n : ℕ} (hn : Module.finrank K L = n) (γ : ℝ) :
    rieszPotentialConst L γ =
      (1 - (Nat.card 𝓀[K] : ℝ) ^ (-((n : ℝ) * γ))) /
        (1 - (Nat.card 𝓀[K] : ℝ) ^ ((n : ℝ) * (γ - 1))) := by
  rw [rieszPotentialConst_def,
    show (Nat.card 𝓀[L] : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ n by
      rw [natCard_residueField K L, IsUnramified.inertiaDegree_eq_finrank, hn, Nat.cast_pow],
    ← Real.rpow_natCast (Nat.card 𝓀[K] : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_neg]

variable (L) in
/-- The Riesz potential operator of order $\gamma$ on $L$:
$I_L^\gamma f(x) = \frac{1 - q_L^{-\gamma}}{1 - q_L^{\gamma - 1}}
\int_L |x - y|_L^{\gamma - 1} f(y)\,d\mu_L(y)$. -/
noncomputable def rieszPotential [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ)
    (x : L) : ℂ :=
  rieszPotentialConst L γ •
    ∫ y : L, ((normalizedAbsoluteValue L (x - y) : ℝ) ^ (γ - 1)) • f y ∂(localAddHaar L)

/-- Defining formula for `rieszPotential`. -/
theorem rieszPotential_def [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ) :
    rieszPotential L γ f = fun x ↦ rieszPotentialConst L γ •
      ∫ y : L, ((normalizedAbsoluteValue L (x - y) : ℝ) ^ (γ - 1)) • f y ∂(localAddHaar L) := by
  rfl

/-- Pointwise evaluation formula for `rieszPotential`. -/
@[simp, grind =]
theorem rieszPotential_apply [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ) (x : L) :
    rieszPotential L γ f x = rieszPotentialConst L γ •
      ∫ y : L, ((normalizedAbsoluteValue L (x - y) : ℝ) ^ (γ - 1)) • f y ∂(localAddHaar L) := by
  rfl

private lemma rieszPotential_inv_integrand_ae_eq [MeasurableSpace L] [BorelSpace L]
    (γ : ℝ) (f : L → ℂ) {x : L} (hx : x ≠ 0) :
    (fun z : L ↦ ((normalizedAbsoluteValue L z : ℝ)⁻¹ ^ 2) •
        (((normalizedAbsoluteValue L (x⁻¹ - z⁻¹) : ℝ) ^ (γ - 1)) • f z)) =ᵐ[localAddHaar L]
      fun z : L ↦
        ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ)) *
          (normalizedAbsoluteValue L (x⁻¹ * z - 1) : ℝ) ^ (γ - 1)) • f z := by
  have hne0 : ∀ᵐ z : L ∂(localAddHaar L), z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne0] with z hz
  have hz0 : (0 : ℝ) < (normalizedAbsoluteValue L z : ℝ) :=
    NNRat.cast_pos.mpr ((normalizedAbsoluteValue L).pos hz)
  rw [smul_smul, show x⁻¹ - z⁻¹ = (x⁻¹ * z - 1) * z⁻¹ by field_simp [hx, hz], map_mul, map_inv₀,
    NNRat.cast_mul, NNRat.cast_inv, Real.mul_rpow (NNRat.cast_nonneg _) (inv_nonneg.mpr hz0.le),
    Real.inv_rpow hz0.le, ← Real.rpow_neg hz0.le,
    show ((normalizedAbsoluteValue L z : ℝ)⁻¹ ^ 2) = (normalizedAbsoluteValue L z : ℝ) ^ (-2 : ℝ)
      by rw [← Real.rpow_natCast _ 2, Real.inv_rpow hz0.le, ← Real.rpow_neg hz0.le]; norm_num,
    ← mul_assoc, mul_right_comm _ ((normalizedAbsoluteValue L (x⁻¹ * z - 1) : ℝ) ^ (γ - 1)) _,
    ← Real.rpow_add hz0, show (-2 : ℝ) + -(γ - 1) = -(1 + γ) by ring]

private lemma rieszPotential_weight_eq (γ : ℝ) (f : L → ℂ) {x : L} (hx : x ≠ 0) (z : L) :
    ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ)) *
        (normalizedAbsoluteValue L (x⁻¹ * z - 1) : ℝ) ^ (γ - 1)) • f z =
      ((normalizedAbsoluteValue L x⁻¹ : ℝ) ^ (γ - 1)) •
        (((normalizedAbsoluteValue L (x - z) : ℝ) ^ (γ - 1)) •
          (((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ))) • f z)) := by
  rw [show x⁻¹ * z - 1 = -(x⁻¹ * (x - z)) by field_simp [hx]; ring, normalizedAbsoluteValue_neg,
    map_mul, NNRat.cast_mul, Real.mul_rpow (NNRat.cast_nonneg _) (NNRat.cast_nonneg _),
    smul_smul, smul_smul]
  congr 1; ring

/-- Equivalence of integrability across both forms of the Kelvin-inverted Riesz potential
integral for $x \ne 0$. -/
theorem integrable_rieszPotential_fieldKelvin_iff [MeasurableSpace L] [BorelSpace L]
    (γ : ℝ) (f : L → ℂ) {x : L} (hx : x ≠ 0) :
    Integrable (fun y : L ↦ ((normalizedAbsoluteValue L (x⁻¹ - y) : ℝ) ^ (γ - 1)) • f y⁻¹)
        (localAddHaar L) ↔
      Integrable (fun z : L ↦
        ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ)) *
          (normalizedAbsoluteValue L (x⁻¹ * z - 1) : ℝ) ^ (γ - 1)) • f z)
        (localAddHaar L) := by
  let g : L → ℂ := fun w ↦ ((normalizedAbsoluteValue L (x⁻¹ - w⁻¹) : ℝ) ^ (γ - 1)) • f w
  rw [show (fun y : L ↦ ((normalizedAbsoluteValue L (x⁻¹ - y) : ℝ) ^ (γ - 1)) • f y⁻¹) =
      fun y ↦ g y⁻¹ from funext fun y ↦ by dsimp only [g]; rw [inv_inv],
    integrable_inv_iff_localAddHaar g]
  exact integrable_congr (rieszPotential_inv_integrand_ae_eq γ f hx)

/-- **Riesz potential Kelvin inversion identity on $L$:** for $x \ne 0$,
$I_L^\gamma(f \circ (\cdot)^{-1})(x^{-1}) =
|x^{-1}|_L^{\gamma - 1} I_L^\gamma(|\cdot|_L^{-(1+\gamma)} f)(x)$. -/
theorem rieszPotential_fieldKelvin_eq [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ)
    {x : L} (hx : x ≠ 0) :
    rieszPotential L γ (fun y ↦ f y⁻¹) x⁻¹ =
      ((normalizedAbsoluteValue L x⁻¹ : ℝ) ^ (γ - 1)) •
        rieszPotential L γ (fun z ↦ ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ))) • f z)
          x := by
  let g : L → ℂ := fun w ↦ ((normalizedAbsoluteValue L (x⁻¹ - w⁻¹) : ℝ) ^ (γ - 1)) • f w
  rw [rieszPotential_apply, rieszPotential_apply,
    show (fun y : L ↦ ((normalizedAbsoluteValue L (x⁻¹ - y) : ℝ) ^ (γ - 1)) • f y⁻¹) =
      fun y ↦ g y⁻¹ from funext fun y ↦ by dsimp only [g]; rw [inv_inv],
    integral_inv_localAddHaar g, integral_congr_ae (rieszPotential_inv_integrand_ae_eq γ f hx)]
  simp_rw [rieszPotential_weight_eq γ f hx]; rw [integral_smul, smul_comm]

/-- Weighted integrability of the Kelvin-inverted Riesz potential integrand for every
$f \in C_c^\infty(L \setminus \{0\})$ when $\gamma > 0$ and $x \ne 0$. -/
theorem integrable_rieszPotential_fieldKelvin_of_puncturedLocalSchwartz [MeasurableSpace L]
    [BorelSpace L] {γ : ℝ} (hγ : 0 < γ) {f : L → ℂ} (hf : f ∈ puncturedLocalSchwartz L)
    {x : L} (hx : x ≠ 0) :
    Integrable (fun z : L ↦
      ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ)) *
        (normalizedAbsoluteValue L (x⁻¹ * z - 1) : ℝ) ^ (γ - 1)) • f z)
      (localAddHaar L) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  obtain ⟨δ, -, hδ⟩ := (IsValuativeTopology.hasBasis_nhds_zero L).mem_iff.mp
    (hf.1.2.isClosed.isOpen_compl.mem_nhds hf.2)
  obtain ⟨k₁, hk₁⟩ :=
    exists_pow_lt₀ (Valuation.integer.v_irreducible_lt_one (v := valuation L) hϖ) δ
  have hlow : ∀ z ∈ tsupport f,
      (Nat.card 𝓀[L] : ℝ) ^ (-(k₁ : ℝ)) < (normalizedAbsoluteValue L z : ℝ) := fun z hz ↦ by
    have hnot : z ∉ valuationBall L (k₁ : ℤ) := fun hmem ↦ hδ (by
      rw [← image_maximalIdeal_pow_eq_valuationBall k₁] at hmem; rcases hmem with ⟨y, hy, rfl⟩
      exact ((hϖ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation L) k₁).le hy).trans_lt
        hk₁) hz
    rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, not_le] at hnot
    have hlt := (NNRat.cast_strictMono (K := ℝ)).imp hnot
    rwa [NNRat.cast_zpow, NNRat.cast_natCast, zpow_neg, zpow_natCast,
      ← Real.rpow_natCast (Nat.card 𝓀[L] : ℝ), ← Real.rpow_neg residueCardL_pos_real.le] at hlt
  obtain ⟨M, hM⟩ := hf.1.2.exists_bound_of_continuousOn hf.1.1.continuous.continuousOn
  obtain ⟨R, hR⟩ :=
    hf.1.2.exists_bound_of_continuousOn continuous_normalizedAbsoluteValue_real.continuousOn
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt
    (max R (normalizedAbsoluteValue L x : ℝ)) (residueCardL_gt_one_real (L := L))
  have hball : ∀ z ∈ insert x (tsupport f), z ∈ valuationBall L (-(N : ℤ)) := fun z hz ↦ by
    rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg, zpow_natCast,
      ← NNRat.cast_le (K := ℝ), NNRat.cast_pow, NNRat.cast_natCast]
    rcases Set.mem_insert_iff.mp hz with rfl | hzK
    · exact (le_max_right R _).trans hN.le
    · simpa [Real.norm_of_nonneg (NNRat.cast_nonneg _)] using
        (hR z hzK).trans ((le_max_left R _).trans hN.le)
  let C := ((Nat.card 𝓀[L] : ℝ) ^ (-(k₁ : ℝ))) ^ (-(1 + γ)) *
    ((normalizedAbsoluteValue L x⁻¹ : ℝ) ^ (γ - 1)) * max M 0
  have hint0 : Integrable ((valuationBall L (-(N : ℤ))).indicator
      (fun w : L ↦ (normalizedAbsoluteValue L w : ℝ) ^ (γ - 1))) (localAddHaar L) :=
    (integrable_indicator_iff (measurableSet_valuationBall_aux _)).mpr
      (integrableOn_and_integral_valuationBall_rpow (-(N : ℤ)) (by linarith)).1
  have hasm : AEStronglyMeasurable (fun z : L ↦
      ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ)) *
        (normalizedAbsoluteValue L (x⁻¹ * z - 1) : ℝ) ^ (γ - 1)) • f z) (localAddHaar L) :=
    ((measurable_normalizedAbsoluteValue_real.pow_const _).mul
      ((continuous_normalizedAbsoluteValue_real.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).measurable.pow_const
          _)).aestronglyMeasurable.smul hf.1.1.continuous.aestronglyMeasurable
  refine ((((Measure.measurePreserving_sub_left (localAddHaar L) x).integrable_comp
    hint0.1).mpr hint0).const_mul C).mono' hasm (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ tsupport f
  · have hxz_mem : x - z ∈ valuationBall L (-(N : ℤ)) :=
      (valuationBallAddSubgroup L (-(N : ℤ))).sub_mem
        (hball x (Set.mem_insert _ _)) (hball z (Set.mem_insert_of_mem _ hz))
    have hpow_le : (normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ)) ≤
        ((Nat.card 𝓀[L] : ℝ) ^ (-(k₁ : ℝ))) ^ (-(1 + γ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos residueCardL_pos_real _) (hlow z hz).le
        (by linarith)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _)
        (Real.rpow_nonneg (NNRat.cast_nonneg _) _)),
      show x⁻¹ * z - 1 = -(x⁻¹ * (x - z)) by field_simp [hx]; ring, normalizedAbsoluteValue_neg,
      map_mul, NNRat.cast_mul, Real.mul_rpow (NNRat.cast_nonneg _) (NNRat.cast_nonneg _)]
    dsimp only [Function.comp_def]; rw [Set.indicator_of_mem hxz_mem]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hpow_le (by positivity))
      ((hM z hz).trans (le_max_left M 0)) (norm_nonneg _) (by positivity)).trans_eq (by
        dsimp only [C]; ring)
  · rw [image_eq_zero_of_notMem_tsupport hz, smul_zero, norm_zero]
    exact mul_nonneg (by positivity)
      (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (NNRat.cast_nonneg _) _) _)

/-- **Riesz potential Kelvin inversion on $C_c^\infty(L \setminus \{0\})$:** for $\gamma > 0$,
$\gamma \ne 1$, $x \ne 0$, and $f \in C_c^\infty(L \setminus \{0\})$, the Riesz potential
normalizing constant is nonzero, the Kelvin-inverted Riesz integrand is integrable, and
$I_L^\gamma(f \circ (\cdot)^{-1})(x^{-1}) =
|x^{-1}|_L^{\gamma - 1} I_L^\gamma(|\cdot|_L^{-(1+\gamma)} f)(x)$. -/
theorem rieszPotential_fieldKelvin_eq_of_puncturedLocalSchwartz [MeasurableSpace L] [BorelSpace L]
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) {f : L → ℂ} (hf : f ∈ puncturedLocalSchwartz L)
    {x : L} (hx : x ≠ 0) :
    rieszPotentialConst L γ ≠ 0 ∧
      Integrable (fun y : L ↦ ((normalizedAbsoluteValue L (x⁻¹ - y) : ℝ) ^ (γ - 1)) • f y⁻¹)
        (localAddHaar L) ∧
      rieszPotential L γ (fun y ↦ f y⁻¹) x⁻¹ =
        ((normalizedAbsoluteValue L x⁻¹ : ℝ) ^ (γ - 1)) •
          rieszPotential L γ (fun z ↦ ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ))) • f z)
            x :=
  ⟨rieszPotentialConst_ne_zero hγ hγ1,
    (integrable_rieszPotential_fieldKelvin_iff γ f hx).mpr
      (integrable_rieszPotential_fieldKelvin_of_puncturedLocalSchwartz hγ hf hx),
    rieszPotential_fieldKelvin_eq γ f hx⟩

end FieldKelvinAndRiesz

/-! ### Radial Power Cancellation and Field Kelvin Invariance on $L$ -/

section FieldKelvinInvariance

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

private lemma normalizedAbsoluteValue_sub_one_of_mem_valuationBall_one {t : L}
    (ht : t ∈ valuationBall L 1) : normalizedAbsoluteValue L (t - 1) = 1 := by
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[L] := Nat.one_lt_cast.mpr Finite.one_lt_card
  have hlt : normalizedAbsoluteValue L t < 1 :=
    (mem_valuationBall_iff_normalizedAbsoluteValue_le.mp ht).trans_lt
      (by rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ hq1)
  have hne : normalizedAbsoluteValue L t ≠ normalizedAbsoluteValue L (-1 : L) := by
    rw [normalizedAbsoluteValue_neg, map_one]; exact hlt.ne
  have heq := IsNonarchimedean.add_eq_max_of_ne normalizedAbsoluteValue_neg
    isNonarchimedean_normalizedAbsoluteValue hne
  rwa [← sub_eq_add_neg, normalizedAbsoluteValue_neg, map_one, max_eq_right hlt.le] at heq

private lemma normalizedAbsoluteValue_sub_one_of_notMem_valuationBall_zero {t : L}
    (ht : t ∈ (valuationBall L 0)ᶜ) :
    normalizedAbsoluteValue L (t - 1) = normalizedAbsoluteValue L t := by
  have hgt : 1 < normalizedAbsoluteValue L t := by
    rwa [mem_compl_iff, mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero,
      not_le] at ht
  have hne : normalizedAbsoluteValue L t ≠ normalizedAbsoluteValue L (-1 : L) := by
    rw [normalizedAbsoluteValue_neg, map_one]; exact hgt.ne'
  have heq := IsNonarchimedean.add_eq_max_of_ne normalizedAbsoluteValue_neg
    isNonarchimedean_normalizedAbsoluteValue hne
  rwa [← sub_eq_add_neg, normalizedAbsoluteValue_neg, map_one, max_eq_left hgt.le] at heq

private lemma integrable_and_integral_radial_rpow_kernel_unit [MeasurableSpace L] [BorelSpace L]
    {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun t : L ↦
        (normalizedAbsoluteValue L (t - 1) : ℝ) ^ (-(1 + γ)) *
          ((normalizedAbsoluteValue L t : ℝ) ^ (γ - 1) - 1)) (localAddHaar L) ∧
      ∫ t : L, (normalizedAbsoluteValue L (t - 1) : ℝ) ^ (-(1 + γ)) *
        ((normalizedAbsoluteValue L t : ℝ) ^ (γ - 1) - 1) ∂(localAddHaar L) = 0 := by
  let μ := localAddHaar L
  let Φ : L → ℝ := fun t ↦ (normalizedAbsoluteValue L (t - 1) : ℝ) ^ (-(1 + γ)) *
    ((normalizedAbsoluteValue L t : ℝ) ^ (γ - 1) - 1)
  let B₁ := valuationBall L 1; let S₀ := valuationSphere L 0; let B₀ := valuationBall L 0
  have hpart1_eq : Set.EqOn Φ (fun t ↦ (normalizedAbsoluteValue L t : ℝ) ^ (γ - 1) - 1) B₁ :=
    fun t ht ↦ by dsimp only [Φ]; rw [normalizedAbsoluteValue_sub_one_of_mem_valuationBall_one ht,
      NNRat.cast_one, Real.one_rpow, one_mul]
  have hB₁_fin : μ B₁ ≠ ∞ := by
    change μ (valuationBall L 1) ≠ ∞; rw [localAddHaar_valuationBall]
    exact (ENNReal.zpow_lt_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (ENNReal.natCast_ne_top _) _).ne
  have hB₁_pow :=
    integrableOn_and_integral_valuationBall_rpow (L := L) 1 (s := γ - 1) (by linarith)
  have hB₁_int : IntegrableOn Φ B₁ μ := (hB₁_pow.1.sub (integrableOn_const hB₁_fin)).congr_fun
    (fun t ht ↦ (hpart1_eq ht).symm) (measurableSet_valuationBall_aux 1)
  have hS₀_eq : Set.EqOn Φ (fun _ ↦ 0) S₀ := fun t ht ↦ by
    have ht1 : normalizedAbsoluteValue L t = 1 := by
      simpa using mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp ht
    dsimp only [Φ]; rw [ht1, NNRat.cast_one, Real.one_rpow, sub_self, mul_zero]
  have hS₀_int : IntegrableOn Φ S₀ μ :=
    (integrableOn_zero (μ := μ) (s := S₀)).congr_fun (fun t ht ↦ (hS₀_eq ht).symm)
      (measurableSet_valuationSphere_aux 0)
  have hpart3_eq : Set.EqOn Φ (fun t ↦ (normalizedAbsoluteValue L t : ℝ) ^ (-2 : ℝ) -
      (normalizedAbsoluteValue L t : ℝ) ^ (-(1 + γ))) B₀ᶜ := fun t ht ↦ by
    have ht_gt : (1 : ℝ) < (normalizedAbsoluteValue L t : ℝ) := by
      rw [mem_compl_iff, mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero,
        not_le] at ht; exact_mod_cast ht
    dsimp only [Φ]
    rw [normalizedAbsoluteValue_sub_one_of_notMem_valuationBall_zero ht, mul_sub, mul_one,
      ← Real.rpow_add (zero_lt_one.trans ht_gt), show -(1 + γ) + (γ - 1) = -2 by ring]
  have hB₀c_2 :=
    integrableOn_and_integral_compl_valuationBall_rpow (L := L) 0 (s := 2) (by norm_num)
  have hB₀c_γ :=
    integrableOn_and_integral_compl_valuationBall_rpow (L := L) 0 (s := 1 + γ) (by linarith)
  have hB₀c_int : IntegrableOn Φ B₀ᶜ μ := (hB₀c_2.1.sub hB₀c_γ.1).congr_fun
    (fun t ht ↦ (hpart3_eq ht).symm) (measurableSet_valuationBall_aux 0).compl
  have hB₀_union : B₁ ∪ S₀ = B₀ := by
    rw [show S₀ = B₀ \ B₁ from valuationSphere_eq_sdiff 0]
    exact Set.union_sdiff_cancel (valuationBall_antitone_aux (by omega))
  have h_all_int : Integrable Φ μ := by
    rw [← integrableOn_univ, ← Set.union_compl_self B₀]
    exact (hB₀_union ▸ hB₁_int.union hS₀_int).union hB₀c_int
  refine ⟨h_all_int, ?_⟩
  rw [← integral_add_compl (measurableSet_valuationBall_aux 0) h_all_int,
    setIntegral_congr_fun (measurableSet_valuationBall_aux 0).compl hpart3_eq,
    integral_sub hB₀c_2.1 hB₀c_γ.1, hB₀c_2.2, hB₀c_γ.2,
    show valuationBall L 0 = B₀ from rfl, ← hB₀_union, setIntegral_union (by
      rw [valuationSphere_eq_sdiff 0]; exact disjoint_sdiff_self_right)
      (measurableSet_valuationSphere_aux 0) hB₁_int hS₀_int,
    setIntegral_congr_fun (measurableSet_valuationBall_aux 1) hpart1_eq,
    integral_sub hB₁_pow.1 (integrableOn_const hB₁_fin), hB₁_pow.2, setIntegral_const,
    localAddHaar_real_valuationBall 1, smul_eq_mul, mul_one, zpow_neg_one, Int.cast_one,
    show 1 + (γ - 1) = γ by ring, one_mul,
    setIntegral_congr_fun (measurableSet_valuationSphere_aux 0) hS₀_eq, integral_zero,
    Int.cast_zero, show (0 : ℝ) - 1 = -1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
    show 1 + γ - 1 = γ by ring, neg_one_mul, neg_one_mul]
  simp only [Real.rpow_neg residueCardL_pos_real.le, Real.rpow_one]
  rw [mul_div_cancel_left₀ _ one_sub_residueCardL_inv_pos.ne']; ring

private lemma radial_rpow_scale (γ : ℝ) {w : L} (hw : w ≠ 0) (t : L) :
    (normalizedAbsoluteValue L (w * t - w) : ℝ) ^ (-(1 + γ)) *
        ((normalizedAbsoluteValue L (w * t) : ℝ) ^ (γ - 1) -
          (normalizedAbsoluteValue L w : ℝ) ^ (γ - 1)) =
      (normalizedAbsoluteValue L w : ℝ) ^ (-2 : ℝ) *
        ((normalizedAbsoluteValue L (t - 1) : ℝ) ^ (-(1 + γ)) *
          ((normalizedAbsoluteValue L t : ℝ) ^ (γ - 1) - 1)) := by
  have hw0 : (0 : ℝ) < (normalizedAbsoluteValue L w : ℝ) :=
    NNRat.cast_pos.mpr ((normalizedAbsoluteValue L).pos hw)
  rw [show w * t - w = w * (t - 1) by ring, map_mul, map_mul, NNRat.cast_mul, NNRat.cast_mul,
    Real.mul_rpow hw0.le (NNRat.cast_nonneg _), Real.mul_rpow hw0.le (NNRat.cast_nonneg _),
    ← mul_sub_one, mul_mul_mul_comm, ← Real.rpow_add hw0,
    show -(1 + γ) + (γ - 1) = -2 by ring]

/-- Integrability of the radial power difference kernel
$z \mapsto |z - w|_L^{-(1+\gamma)} (|z|_L^{\gamma-1} - |w|_L^{\gamma-1})$ on $L$ for
$\gamma > 0$ and $w \ne 0$. -/
theorem integrable_radial_rpow_kernel [MeasurableSpace L] [BorelSpace L] {γ : ℝ} (hγ : 0 < γ)
    {w : L} (hw : w ≠ 0) :
    Integrable (fun z : L ↦
      (normalizedAbsoluteValue L (z - w) : ℝ) ^ (-(1 + γ)) *
        ((normalizedAbsoluteValue L z : ℝ) ^ (γ - 1) -
          (normalizedAbsoluteValue L w : ℝ) ^ (γ - 1))) (localAddHaar L) := by
  rw [← integrable_mul_left_iff_localAddHaar hw]; simp_rw [radial_rpow_scale γ hw]
  exact (integrable_and_integral_radial_rpow_kernel_unit hγ).1.const_mul _

/-- **Radial power cancellation identity:** for every $\gamma > 0$ and $w \ne 0$ in $L$,
$\int_L |z - w|_L^{-(1+\gamma)} (|z|_L^{\gamma-1} - |w|_L^{\gamma-1})\,d\mu_L(z) = 0$. -/
theorem integral_radial_rpow_kernel_eq_zero [MeasurableSpace L] [BorelSpace L] {γ : ℝ}
    (hγ : 0 < γ) {w : L} (hw : w ≠ 0) :
    ∫ z : L, (normalizedAbsoluteValue L (z - w) : ℝ) ^ (-(1 + γ)) *
      ((normalizedAbsoluteValue L z : ℝ) ^ (γ - 1) -
        (normalizedAbsoluteValue L w : ℝ) ^ (γ - 1)) ∂(localAddHaar L) = 0 := by
  rw [integral_mul_left_localAddHaar hw]; simp_rw [radial_rpow_scale γ hw]
  rw [integral_const_mul, (integrable_and_integral_radial_rpow_kernel_unit hγ).2, mul_zero,
    smul_zero]

private lemma fieldKelvin_vladimirov_integrand_ae_eq [MeasurableSpace L] [BorelSpace L]
    (γ : ℝ) (f : L → ℂ) {x : L} (hx : x ≠ 0) :
    (fun z : L ↦ ((normalizedAbsoluteValue L z : ℝ)⁻¹ ^ 2) •
        (((normalizedAbsoluteValue L (x - z⁻¹) : ℝ) ^ (-(1 + γ : ℝ))) •
          (fieldKelvinTransform L γ f x - fieldKelvinTransform L γ f z⁻¹))) =ᵐ[localAddHaar L]
      fun z : L ↦ ((normalizedAbsoluteValue L x : ℝ) ^ (-(1 + γ))) •
        (((normalizedAbsoluteValue L (x⁻¹ - z) : ℝ) ^ (-(1 + γ : ℝ))) • (f x⁻¹ - f z) +
          (((normalizedAbsoluteValue L x : ℝ) ^ (γ - 1)) • f x⁻¹) *
            (((normalizedAbsoluteValue L (z - x⁻¹) : ℝ) ^ (-(1 + γ)) *
              ((normalizedAbsoluteValue L z : ℝ) ^ (γ - 1) -
                (normalizedAbsoluteValue L x⁻¹ : ℝ) ^ (γ - 1)) : ℝ) : ℂ)) := by
  have hne0 : ∀ᵐ z : L ∂(localAddHaar L), z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne0] with z hz
  have hx0 : (0 : ℝ) < (normalizedAbsoluteValue L x : ℝ) :=
    NNRat.cast_pos.mpr ((normalizedAbsoluteValue L).pos hx)
  have hz0 : (0 : ℝ) < (normalizedAbsoluteValue L z : ℝ) :=
    NNRat.cast_pos.mpr ((normalizedAbsoluteValue L).pos hz)
  have hcancel (u : L) (hu : 0 < (normalizedAbsoluteValue L u : ℝ)) :
      (((normalizedAbsoluteValue L u : ℝ) ^ (γ - 1) : ℝ) : ℂ) *
        (((normalizedAbsoluteValue L u : ℝ)⁻¹ ^ (γ - 1) : ℝ) : ℂ) = 1 := by
    have h : (normalizedAbsoluteValue L u : ℝ) ^ (γ - 1) *
        (normalizedAbsoluteValue L u : ℝ)⁻¹ ^ (γ - 1) = 1 := by
      rw [Real.inv_rpow hu.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hu _).ne']
    exact_mod_cast h
  rw [fieldKelvinTransform_of_ne_zero γ f hx,
    fieldKelvinTransform_of_ne_zero γ f (inv_ne_zero hz), inv_inv,
    show x - z⁻¹ = x * z⁻¹ * (z - x⁻¹) by field_simp [hx, hz], map_mul, map_mul, map_inv₀,
    NNRat.cast_mul, NNRat.cast_mul, NNRat.cast_inv, smul_smul,
    Real.mul_rpow (mul_nonneg hx0.le (inv_nonneg.mpr hz0.le)) (NNRat.cast_nonneg _),
    Real.mul_rpow hx0.le (inv_nonneg.mpr hz0.le), Real.inv_rpow hz0.le, ← Real.rpow_neg hz0.le,
    show (normalizedAbsoluteValue L z : ℝ)⁻¹ ^ 2 = (normalizedAbsoluteValue L z : ℝ) ^ (-2 : ℝ)
      by rw [← Real.rpow_natCast _ 2, Real.inv_rpow hz0.le, ← Real.rpow_neg hz0.le]; norm_num,
    neg_neg, show (normalizedAbsoluteValue L (z - x⁻¹) : ℝ) =
        (normalizedAbsoluteValue L (x⁻¹ - z) : ℝ)
      by rw [← neg_sub x⁻¹ z, normalizedAbsoluteValue_neg],
    mul_right_comm ((normalizedAbsoluteValue L x : ℝ) ^ _),
    mul_left_comm ((normalizedAbsoluteValue L z : ℝ) ^ (-2 : ℝ)), ← mul_assoc,
    mul_assoc _ _ ((normalizedAbsoluteValue L z : ℝ) ^ (1 + γ)), ← Real.rpow_add hz0,
    show (-2 : ℝ) + (1 + γ) = γ - 1 by ring]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, map_inv₀, NNRat.cast_inv]
  linear_combination
    (f x⁻¹) * (((normalizedAbsoluteValue L (x⁻¹ - z) : ℝ) ^ (-(1 + γ)) : ℝ) : ℂ) *
      (((normalizedAbsoluteValue L x : ℝ) ^ (-(1 + γ)) : ℝ) : ℂ) * hcancel x hx0 -
    (f z) * (((normalizedAbsoluteValue L (x⁻¹ - z) : ℝ) ^ (-(1 + γ)) : ℝ) : ℂ) *
      (((normalizedAbsoluteValue L x : ℝ) ^ (-(1 + γ)) : ℝ) : ℂ) * hcancel z hz0

private lemma integrable_radial_rpow_complex [MeasurableSpace L] [BorelSpace L] {γ : ℝ}
    (hγ : 0 < γ) (f : L → ℂ) {x : L} (hx : x ≠ 0) :
    Integrable (fun z : L ↦
      (((normalizedAbsoluteValue L x : ℝ) ^ (γ - 1)) • f x⁻¹) *
        (((normalizedAbsoluteValue L (z - x⁻¹) : ℝ) ^ (-(1 + γ)) *
          ((normalizedAbsoluteValue L z : ℝ) ^ (γ - 1) -
            (normalizedAbsoluteValue L x⁻¹ : ℝ) ^ (γ - 1)) : ℝ) : ℂ))
      (localAddHaar L) :=
  (integrable_radial_rpow_kernel hγ (inv_ne_zero hx)).ofReal.const_mul _

/-- **Kelvin integrability equivalence on $L$:** for $\gamma > 0$ and $x \ne 0$, the
hypersingular integrand of $\mathcal{K}_{L,\gamma} f$ at $x$ is $\mu_L$-integrable if and only if
the hypersingular integrand of $f$ at $x^{-1}$ is $\mu_L$-integrable. -/
theorem integrable_vladimirovFieldKernel_fieldKelvinTransform_iff [MeasurableSpace L]
    [BorelSpace L] {γ : ℝ} (hγ : 0 < γ) (f : L → ℂ) {x : L} (hx : x ≠ 0) :
    Integrable (fun y : L ↦
      ((normalizedAbsoluteValue L (x - y) : ℝ) ^ (-(1 + γ : ℝ))) •
        (fieldKelvinTransform L γ f x - fieldKelvinTransform L γ f y)) (localAddHaar L) ↔
      Integrable (fun z : L ↦
        ((normalizedAbsoluteValue L (x⁻¹ - z) : ℝ) ^ (-(1 + γ : ℝ))) • (f x⁻¹ - f z))
        (localAddHaar L) := by
  let g : L → ℂ := fun w ↦
    ((normalizedAbsoluteValue L (x - w⁻¹) : ℝ) ^ (-(1 + γ : ℝ))) •
      (fieldKelvinTransform L γ f x - fieldKelvinTransform L γ f w⁻¹)
  rw [show (fun y : L ↦ ((normalizedAbsoluteValue L (x - y) : ℝ) ^ (-(1 + γ : ℝ))) •
      (fieldKelvinTransform L γ f x - fieldKelvinTransform L γ f y)) = fun y ↦ g y⁻¹ from
      funext fun y ↦ by dsimp only [g]; rw [inv_inv],
    integrable_inv_iff_localAddHaar g,
    integrable_congr (fieldKelvin_vladimirov_integrand_ae_eq γ f hx)]
  have hx0 : (0 : ℝ) < (normalizedAbsoluteValue L x : ℝ) :=
    NNRat.cast_pos.mpr ((normalizedAbsoluteValue L).pos hx)
  change Integrable (((normalizedAbsoluteValue L x : ℝ) ^ (-(1 + γ))) • fun z : L ↦
      ((normalizedAbsoluteValue L (x⁻¹ - z) : ℝ) ^ (-(1 + γ : ℝ))) • (f x⁻¹ - f z) +
        (((normalizedAbsoluteValue L x : ℝ) ^ (γ - 1)) • f x⁻¹) *
          (((normalizedAbsoluteValue L (z - x⁻¹) : ℝ) ^ (-(1 + γ)) *
            ((normalizedAbsoluteValue L z : ℝ) ^ (γ - 1) -
              (normalizedAbsoluteValue L x⁻¹ : ℝ) ^ (γ - 1)) : ℝ) : ℂ))
      (localAddHaar L) ↔ _
  rw [integrable_smul_iff (Real.rpow_pos_of_pos hx0 _).ne']
  have hrad := integrable_radial_rpow_complex hγ f hx
  exact ⟨fun h ↦ (h.sub hrad).congr (.of_forall fun z ↦ by simp only [Pi.sub_apply]; ring),
    fun h ↦ h.add hrad⟩

/-- Integrability of the hypersingular integrand of `fieldKelvinTransform L γ f` at $x \ne 0$
from integrability of the hypersingular integrand of $f$ at $x^{-1}$. -/
theorem integrable_vladimirovFieldKernel_fieldKelvinTransform [MeasurableSpace L] [BorelSpace L]
    {γ : ℝ} (hγ : 0 < γ) {f : L → ℂ} {x : L} (hx : x ≠ 0)
    (hf : Integrable (fun z : L ↦
      ((normalizedAbsoluteValue L (x⁻¹ - z) : ℝ) ^ (-(1 + γ : ℝ))) • (f x⁻¹ - f z))
      (localAddHaar L)) :
    Integrable (fun y : L ↦
      ((normalizedAbsoluteValue L (x - y) : ℝ) ^ (-(1 + γ : ℝ))) •
        (fieldKelvinTransform L γ f x - fieldKelvinTransform L γ f y)) (localAddHaar L) :=
  (integrable_vladimirovFieldKernel_fieldKelvinTransform_iff hγ f hx).mpr hf

/-- **Field Kelvin invariance of $D_L^\gamma$ on $L$:** for every $\gamma > 0$, $x \ne 0$, and
any function $f : L \to \mathbb{C}$ whose hypersingular integrand at $x^{-1}$ is
$\mu_L$-integrable,
$D_L^\gamma(\mathcal{K}_{L,\gamma} f)(x) = |x|_L^{-(1 + \gamma)} D_L^\gamma f(x^{-1})$. -/
theorem vladimirovFieldOp_fieldKelvinTransform [MeasurableSpace L] [BorelSpace L]
    {γ : ℝ} (hγ : 0 < γ) {f : L → ℂ} {x : L} (hx : x ≠ 0)
    (hf : Integrable (fun z : L ↦
      ((normalizedAbsoluteValue L (x⁻¹ - z) : ℝ) ^ (-(1 + γ : ℝ))) • (f x⁻¹ - f z))
      (localAddHaar L)) :
    vladimirovFieldOp L γ (fieldKelvinTransform L γ f) x =
      ((normalizedAbsoluteValue L x : ℝ) ^ (-(1 + γ))) • vladimirovFieldOp L γ f x⁻¹ := by
  let g : L → ℂ := fun w ↦
    ((normalizedAbsoluteValue L (x - w⁻¹) : ℝ) ^ (-(1 + γ : ℝ))) •
      (fieldKelvinTransform L γ f x - fieldKelvinTransform L γ f w⁻¹)
  rw [vladimirovFieldOp_apply, vladimirovFieldOp_apply,
    show (fun y : L ↦ ((normalizedAbsoluteValue L (x - y) : ℝ) ^ (-(1 + γ : ℝ))) •
        (fieldKelvinTransform L γ f x - fieldKelvinTransform L γ f y)) = fun y ↦ g y⁻¹ from
      funext fun y ↦ by dsimp only [g]; rw [inv_inv],
    integral_inv_localAddHaar g,
    integral_congr_ae (fieldKelvin_vladimirov_integrand_ae_eq γ f hx),
    integral_smul, integral_add hf (integrable_radial_rpow_complex hγ f hx),
    integral_const_mul, integral_complex_ofReal,
    integral_radial_rpow_kernel_eq_zero hγ (inv_ne_zero hx), Complex.ofReal_zero, mul_zero,
    add_zero, smul_comm]

/-- Hypersingular integrability on $L$ for any measurable bounded function that is locally
$\beta$-Hölder at $x$ ($\beta > \gamma > 0$). -/
theorem integrable_vladimirovFieldKernel_of_holder_bounded [MeasurableSpace L] [BorelSpace L]
    {γ β r C M : ℝ} (hγ : 0 < γ) (hβ : γ < β) (hr : 0 < r) {f : L → ℂ} {x : L}
    (hf_meas : AEStronglyMeasurable f (localAddHaar L)) (hf_bdd : ∀ y, ‖f y‖ ≤ M)
    (hf_holder : ∀ y, (normalizedAbsoluteValue L (x - y) : ℝ) < r →
      ‖f x - f y‖ ≤ C * (normalizedAbsoluteValue L (x - y) : ℝ) ^ β) :
    Integrable (fun y : L ↦
      ((normalizedAbsoluteValue L (x - y) : ℝ) ^ (-(1 + γ : ℝ))) • (f x - f y))
      (localAddHaar L) := by
  let μ := localAddHaar L
  have hsm_z : AEStronglyMeasurable (fun z : L ↦
      ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ : ℝ))) • (f x - f (x - z))) μ :=
    (measurable_normalizedAbsoluteValue_real.pow_const _).aestronglyMeasurable.smul
      (aestronglyMeasurable_const.sub
        (hf_meas.comp_measurePreserving (Measure.measurePreserving_sub_left μ x)))
  obtain ⟨k₀, hk₀⟩ :=
    exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ (residueCardL_gt_one_real (L := L)))
  let B : Set L := valuationBall L (k₀ : ℤ)
  have hint_in : IntegrableOn (fun z : L ↦
      ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ : ℝ))) • (f x - f (x - z))) B μ := by
    refine ((integrableOn_and_integral_valuationBall_rpow (L := L) (k₀ : ℤ)
      (s := β - (1 + γ : ℝ)) (by linarith)).1.const_mul (max C 0)).mono' hsm_z.restrict
      (ae_restrict_of_forall_mem (measurableSet_valuationBall_aux _) fun z hz ↦ ?_)
    have h1 := (NNRat.cast_le (K := ℝ)).mpr
      (mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hz)
    rw [NNRat.cast_zpow, NNRat.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow] at h1
    have hhold := hf_holder (x - z) (by simpa only [sub_sub_cancel] using h1.trans_lt hk₀)
    rw [sub_sub_cancel] at hhold
    have hr0 : (0 : ℝ) ≤ (normalizedAbsoluteValue L z : ℝ) := NNRat.cast_nonneg _
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr0 _)]
    refine (mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg hr0 _))) (Real.rpow_nonneg hr0 _)).trans ?_
    by_cases hz0 : z = 0
    · subst hz0
      simp only [map_zero, NNRat.cast_zero, Real.zero_rpow (by linarith : -(1 + γ : ℝ) ≠ 0),
        zero_mul]
      exact mul_nonneg (le_max_right C 0) (Real.rpow_nonneg le_rfl _)
    · rw [mul_left_comm,
        ← Real.rpow_add (NNRat.cast_pos.mpr ((normalizedAbsoluteValue L).pos hz0)),
        show -(1 + γ : ℝ) + β = β - (1 + γ : ℝ) by ring]
  have hint_out : IntegrableOn (fun z : L ↦
      ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ : ℝ))) • (f x - f (x - z))) Bᶜ μ := by
    refine ((integrableOn_and_integral_compl_valuationBall_rpow (L := L) (k₀ : ℤ)
      (s := 1 + γ) (by linarith)).1.const_mul (‖f x‖ + max M 0)).mono' hsm_z.restrict
      (ae_restrict_of_forall_mem (measurableSet_valuationBall_aux _).compl fun z _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add le_rfl ((hf_bdd (x - z)).trans (le_max_left M 0))))
      (Real.rpow_nonneg (NNRat.cast_nonneg _) _)
  simpa only [Function.comp_def, sub_sub_cancel] using
    ((Measure.measurePreserving_sub_left μ x).integrable_comp hsm_z).mpr
      (by rw [← integrableOn_univ, ← Set.union_compl_self B]; exact hint_in.union hint_out)

/-- Field Kelvin invariance of `vladimirovFieldOp` for any bounded measurable $f$ locally
$\beta$-Hölder at $x^{-1}$ ($\beta > \gamma > 0$). -/
theorem vladimirovFieldOp_fieldKelvinTransform_of_holder_bounded [MeasurableSpace L]
    [BorelSpace L] {γ β r C M : ℝ} (hγ : 0 < γ) (hβ : γ < β) (hr : 0 < r) {f : L → ℂ}
    {x : L} (hx : x ≠ 0) (hf_meas : AEStronglyMeasurable f (localAddHaar L))
    (hf_bdd : ∀ y, ‖f y‖ ≤ M) (hf_holder : ∀ y, (normalizedAbsoluteValue L (x⁻¹ - y) : ℝ) < r →
      ‖f x⁻¹ - f y‖ ≤ C * (normalizedAbsoluteValue L (x⁻¹ - y) : ℝ) ^ β) :
    vladimirovFieldOp L γ (fieldKelvinTransform L γ f) x =
      ((normalizedAbsoluteValue L x : ℝ) ^ (-(1 + γ))) • vladimirovFieldOp L γ f x⁻¹ :=
  vladimirovFieldOp_fieldKelvinTransform hγ hx
    (integrable_vladimirovFieldKernel_of_holder_bounded hγ hβ hr hf_meas hf_bdd hf_holder)

end FieldKelvinInvariance

/-! ### Unramified Vector Kelvin Transform and Invariance on $K^n$ -/

namespace Unramified

section VectorKelvinTransform

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- The vector Kelvin transform on $K^n$ of order $\alpha$ attached to an integral basis $B$:
$(\mathcal{K}_{B,\alpha} u)(x) = \|x\|_K^{\alpha - n} u(\mathcal{K}_B(x))$ for $x \ne 0$, and $0$
at $0$. -/
noncomputable def kelvinTransform {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ)
    (u : (Fin n → K) → ℂ) (x : Fin n → K) : ℂ := by
  classical exact
    if x = 0 then 0 else ((localVecNorm K x : ℝ) ^ (α - (n : ℝ))) • u (kelvinInversion B x)

/-- Defining formula for `kelvinTransform`. -/
theorem kelvinTransform_def {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ)
    (u : (Fin n → K) → ℂ) :
    kelvinTransform B α u = fun x ↦ by
      classical exact
        if x = 0 then 0 else ((localVecNorm K x : ℝ) ^ (α - (n : ℝ))) • u (kelvinInversion B x) :=
  by rfl

/-- Pointwise evaluation formula for `kelvinTransform`. -/
theorem kelvinTransform_apply {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ)
    (u : (Fin n → K) → ℂ) (x : Fin n → K) :
    kelvinTransform B α u x = by
      classical exact
        if x = 0 then 0 else ((localVecNorm K x : ℝ) ^ (α - (n : ℝ))) • u (kelvinInversion B x) :=
  by rfl

/-- `kelvinTransform` vanishes at $0 \in K^n$. -/
@[simp, grind =]
theorem kelvinTransform_zero {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ)
    (u : (Fin n → K) → ℂ) : kelvinTransform B α u 0 = 0 := by
  rw [kelvinTransform_apply]; split_ifs with h <;> first | rfl | exact (h rfl).elim

/-- Evaluation of `kelvinTransform` at a nonzero vector $x \ne 0$. -/
theorem kelvinTransform_of_ne_zero {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ)
    (u : (Fin n → K) → ℂ) {x : Fin n → K} (hx : x ≠ 0) :
    kelvinTransform B α u x =
      ((localVecNorm K x : ℝ) ^ (α - (n : ℝ))) • u (kelvinInversion B x) := by
  rw [kelvinTransform_apply]; split_ifs with h <;> first | rfl | exact (hx h).elim

/-- Additivity of `kelvinTransform`. -/
theorem kelvinTransform_add {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ)
    (u v : (Fin n → K) → ℂ) :
    kelvinTransform B α (u + v) = kelvinTransform B α u + kelvinTransform B α v := by
  ext x; by_cases hx : x = 0 <;> simp [kelvinTransform_of_ne_zero, hx, smul_add]

/-- Complex scalar homogeneity of `kelvinTransform`. -/
theorem kelvinTransform_smul {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) (c : ℂ)
    (u : (Fin n → K) → ℂ) :
    kelvinTransform B α (c • u) = c • kelvinTransform B α u := by
  ext x; by_cases hx : x = 0 <;>
    simp [kelvinTransform_of_ne_zero, hx, Complex.real_smul, mul_left_comm]

end VectorKelvinTransform

section VectorKelvinInvariance

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

/-- Involutivity of `kelvinTransform` away from $0 \in K^n$. -/
@[simp, grind =]
theorem kelvinTransform_kelvinTransform_of_ne_zero {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) (u : (Fin n → K) → ℂ)
    {x : Fin n → K} (hx : x ≠ 0) :
    kelvinTransform B α (kelvinTransform B α u) x = u x := by
  have hx_inv : kelvinInversion B x ≠ 0 := kelvinInversion_ne_zero B hx
  rw [kelvinTransform_of_ne_zero B α _ hx, kelvinTransform_of_ne_zero B α u hx_inv,
    kelvinInversion_kelvinInversion, localVecNorm_kelvinInversion, NNRat.cast_inv, smul_smul]
  have hpos : (0 : ℝ) < (localVecNorm K x : ℝ) :=
    NNRat.cast_pos.mpr (localVecNorm_pos_iff.mpr hx)
  rw [Real.inv_rpow hpos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos _).ne', one_smul]

/-- Coordinate identification between `kelvinTransform B α u` and
`fieldKelvinTransform L (α / n)`. -/
theorem kelvinTransform_comp_coordEquiv_symm {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    (α : ℝ) (u : (Fin n → K) → ℂ) :
    (fun z : L ↦ kelvinTransform B α u ((coordEquiv B).symm z)) =
      fieldKelvinTransform L (α / n) (fun w ↦ u ((coordEquiv B).symm w)) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have hpos := one_le_of_integerBasis B; exact_mod_cast (by omega : n ≠ 0)
  ext z; by_cases hz : z = 0
  · subst hz; simp
  · have hxz : (coordEquiv B).symm z ≠ 0 :=
      (map_ne_zero_iff (coordEquiv B).symm (coordEquiv B).symm.injective).mpr hz
    rw [kelvinTransform_of_ne_zero B α u hxz, fieldKelvinTransform_of_ne_zero _ _ hz,
      kelvinInversion_apply, LinearEquiv.apply_symm_apply,
      ← normalizedAbsoluteValue_coordEquiv_rpow B ((coordEquiv B).symm z),
      LinearEquiv.apply_symm_apply, ← Real.rpow_mul (NNRat.cast_nonneg _)]
    congr 2; field_simp [hn0]

/-- **Vector Kelvin integrability equivalence on $K^n$:** for $\alpha > 0$ and $x \ne 0$, the
hypersingular integrand of $\mathcal{K}_{B,\alpha} u$ at $x$ is $\mu_{K^n}$-integrable iff the
hypersingular integrand of $u$ at $\mathcal{K}_B(x)$ is $\mu_{K^n}$-integrable. -/
theorem integrable_vladimirovKernel_kelvinTransform_iff {n : ℕ}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) {α : ℝ} (hα : 0 < α) (u : (Fin n → K) → ℂ)
    {x : Fin n → K} (hx : x ≠ 0) :
    Integrable (fun y : Fin n → K ↦
        ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) •
          (kelvinTransform B α u x - kelvinTransform B α u y)) (localVecHaar K n) ↔
      Integrable (fun y : Fin n → K ↦
        ((localVecNorm K (kelvinInversion B x - y) : ℝ) ^ (-(n + α : ℝ))) •
          (u (kelvinInversion B x) - u y)) (localVecHaar K n) := by
  let _ : MeasurableSpace L := borel L; have _ : BorelSpace L := ⟨rfl⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast one_le_of_integerBasis B
  let xL := coordEquiv B x
  let fL : L → ℂ := fun w ↦ u ((coordEquiv B).symm w)
  have hxL : xL ≠ 0 := (map_ne_zero_iff (coordEquiv B) (coordEquiv B).injective).mpr hx
  have hinv_eq : coordEquiv B (kelvinInversion B x) = xL⁻¹ := by
    rw [kelvinInversion_apply, LinearEquiv.apply_symm_apply]
  have hL := integrable_vladimirovKernel_iff_field B (kelvinTransform B α u) x α
  have hR := integrable_vladimirovKernel_iff_field B u (kelvinInversion B x) α
  have hcomp := kelvinTransform_comp_coordEquiv_symm B α u
  rw [LinearEquiv.symm_apply_apply] at hL hR
  rw [hL, show (fun z : L ↦
      ((normalizedAbsoluteValue L (xL - z) : ℝ) ^ (-(1 + α / n : ℝ))) •
        (kelvinTransform B α u x - kelvinTransform B α u ((coordEquiv B).symm z))) =
      fun z : L ↦ ((normalizedAbsoluteValue L (xL - z) : ℝ) ^ (-(1 + α / n : ℝ))) •
        (fieldKelvinTransform L (α / n) fL xL - fieldKelvinTransform L (α / n) fL z) from
      funext fun z ↦ by
        have h1 := congrFun hcomp xL
        rw [LinearEquiv.symm_apply_apply] at h1; rw [h1, congrFun hcomp z],
    integrable_vladimirovFieldKernel_fieldKelvinTransform_iff (div_pos hα hn_pos) fL hxL,
    show (fun z : L ↦
      ((normalizedAbsoluteValue L (xL⁻¹ - z) : ℝ) ^ (-(1 + α / n : ℝ))) • (fL xL⁻¹ - fL z)) =
      fun z : L ↦ ((normalizedAbsoluteValue L (xL⁻¹ - z) : ℝ) ^ (-(1 + α / n : ℝ))) •
        (u (kelvinInversion B x) - u ((coordEquiv B).symm z)) from
      funext fun z ↦ by dsimp only [fL]; rw [← kelvinInversion_apply B x], ← hinv_eq, ← hR]

/-- Hypersingular integrability of `kelvinTransform B α u.toC0` at every $x \ne 0$ for every
smooth Sobolev element $u \in \mathcal{H}_\infty(K^n)$ and every $\alpha > 0$. -/
theorem integrable_vladimirovKernel_kelvinTransform_of_smooth {n : ℕ}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {χ : AddChar K ℂ}
    {hχ : IsRankZeroAddChar K χ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) {α : ℝ} (hα : 0 < α)
    (u : LocalVecSmoothSobolev K n χ hχ) {x : Fin n → K} (hx : x ≠ 0) :
    Integrable (fun y : Fin n → K ↦
      ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) •
        (kelvinTransform B α u.toC0 x - kelvinTransform B α u.toC0 y))
      (localVecHaar K n) :=
  (integrable_vladimirovKernel_kelvinTransform_iff B hα u.toC0 hx).mpr
    (u.integrable_vladimirovKernel (one_le_of_integerBasis B) hα (kelvinInversion B x))

/-- **Kelvin invariance of $D^\alpha$ on $K^n$ (general integrable case):** for $\alpha > 0$,
$x \ne 0$, and any $u : K^n \to \mathbb{C}$ whose hypersingular integrand at $\mathcal{K}_B(x)$
is $\mu_{K^n}$-integrable,
$D^\alpha(\mathcal{K}_{B,\alpha} u)(x) = \|x\|_K^{-(\alpha + n)} D^\alpha u(\mathcal{K}_B(x))$.
-/
theorem vladimirovSingularOp_kelvinTransform {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) {α : ℝ} (hα : 0 < α)
    {u : (Fin n → K) → ℂ} {x : Fin n → K} (hx : x ≠ 0)
    (hu : Integrable (fun y : Fin n → K ↦
      ((localVecNorm K (kelvinInversion B x - y) : ℝ) ^ (-(n + α : ℝ))) •
        (u (kelvinInversion B x) - u y)) (localVecHaar K n)) :
    vladimirovSingularOp K n α (kelvinTransform B α u) x =
      ((localVecNorm K x : ℝ) ^ (-(α + n))) •
        vladimirovSingularOp K n α u (kelvinInversion B x) := by
  let _ : MeasurableSpace L := borel L; have _ : BorelSpace L := ⟨rfl⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast one_le_of_integerBasis B
  let xL := coordEquiv B x
  let fL : L → ℂ := fun w ↦ u ((coordEquiv B).symm w)
  have hxL : xL ≠ 0 := (map_ne_zero_iff (coordEquiv B) (coordEquiv B).injective).mpr hx
  have hinv_eq : coordEquiv B (kelvinInversion B x) = xL⁻¹ := by
    rw [kelvinInversion_apply, LinearEquiv.apply_symm_apply]
  have huL : Integrable (fun z : L ↦
      ((normalizedAbsoluteValue L (xL⁻¹ - z) : ℝ) ^ (-(1 + α / n : ℝ))) • (fL xL⁻¹ - fL z))
      (localAddHaar L) := by
    have hR := (integrable_vladimirovKernel_iff_field B u (kelvinInversion B x) α).mp hu
    rw [LinearEquiv.symm_apply_apply, hinv_eq] at hR
    simpa only [fL, xL, ← kelvinInversion_apply B x] using hR
  have h1 := vladimirovSingularOp_eq_vladimirovFieldOp B (kelvinTransform B α u) x α
  have h3 := vladimirovSingularOp_eq_vladimirovFieldOp B u (kelvinInversion B x) α
  rw [kelvinTransform_comp_coordEquiv_symm B α u] at h1; rw [hinv_eq] at h3
  rw [h1, vladimirovFieldOp_fieldKelvinTransform (div_pos hα hn_pos) hxL huL, ← h3,
    normalizedAbsoluteValue_coordEquiv, NNRat.cast_pow, ← Real.rpow_natCast _ n,
    ← Real.rpow_mul (NNRat.cast_nonneg _),
    show (n : ℝ) * (-(1 + α / n)) = -(α + n) by field_simp [hn_pos.ne']; ring]

/-- **Kelvin invariance of $D^\alpha$ on $\mathcal{H}_\infty(K^n)$:** for every $\alpha > 0$,
every $u \in \mathcal{H}_\infty(K^n)$, and every $x \ne 0$ in $K^n$,
$D^\alpha(\mathcal{K}_{B,\alpha} \widetilde{u})(x) =
\|x\|_K^{-(\alpha + n)} D^\alpha \widetilde{u}(\mathcal{K}_B(x))$. -/
theorem vladimirovSingularOp_kelvinTransform_of_smooth {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) {α : ℝ} (hα : 0 < α)
    (u : LocalVecSmoothSobolev K n χ hχ) {x : Fin n → K} (hx : x ≠ 0) :
    vladimirovSingularOp K n α (kelvinTransform B α u.toC0) x =
      ((localVecNorm K x : ℝ) ^ (-(α + n))) •
        vladimirovSingularOp K n α u.toC0 (kelvinInversion B x) :=
  vladimirovSingularOp_kelvinTransform B hα hx
    (u.integrable_vladimirovKernel (one_le_of_integerBasis B) hα (kelvinInversion B x))

/-- Equivalent multiplied form of Kelvin invariance on $\mathcal{H}_\infty(K^n)$:
$D^\alpha \widetilde{u}(\mathcal{K}_B(x)) =
\|x\|_K^{\alpha + n} D^\alpha(\mathcal{K}_{B,\alpha} \widetilde{u})(x)$. -/
theorem vladimirovSingularOp_kelvinTransform_mul {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) {α : ℝ} (hα : 0 < α)
    (u : LocalVecSmoothSobolev K n χ hχ) {x : Fin n → K} (hx : x ≠ 0) :
    vladimirovSingularOp K n α u.toC0 (kelvinInversion B x) =
      ((localVecNorm K x : ℝ) ^ (α + n)) •
        vladimirovSingularOp K n α (kelvinTransform B α u.toC0) x := by
  have hpos : (0 : ℝ) < (localVecNorm K x : ℝ) :=
    NNRat.cast_pos.mpr (localVecNorm_pos_iff.mpr hx)
  rw [vladimirovSingularOp_kelvinTransform_of_smooth B hα u hx, smul_smul,
    ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_smul]

/-- The vector Kelvin transform preserves the punctured Schwartz--Bruhat space
$C_c^\infty(K^n \setminus \{0\})$. -/
theorem kelvinTransform_mem_puncturedLocalSchwartz {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) {φ : (Fin n → K) → ℂ}
    (hφ : φ ∈ puncturedLocalSchwartz (Fin n → K)) :
    kelvinTransform B α φ ∈ puncturedLocalSchwartz (Fin n → K) := by
  have hcont_at : ∀ x : Fin n → K, x ≠ 0 → ContinuousAt (kelvinInversion B) x := fun x hx ↦ by
    have hxL : coordHomeomorph B x ≠ 0 := by
      rw [coordHomeomorph_apply]
      exact (map_ne_zero_iff (coordEquiv B) (coordEquiv B).injective).mpr hx
    rw [show kelvinInversion B = fun y ↦ (coordHomeomorph B).symm (coordHomeomorph B y)⁻¹ from
      funext fun y ↦ by rw [kelvinInversion_apply, coordHomeomorph_apply,
        coordHomeomorph_symm_apply]]
    exact (coordHomeomorph B).symm.continuous.continuousAt.comp
      ((continuousAt_inv₀ hxL).comp (coordHomeomorph B).continuous.continuousAt)
  let S' : Set (Fin n → K) := kelvinInversion B '' tsupport φ
  have hS_sub : tsupport φ ⊆ ({0}ᶜ : Set (Fin n → K)) := fun y hy h0 ↦ hφ.2 (h0 ▸ hy)
  have hS'_comp : IsCompact S' :=
    hφ.1.2.image_of_continuousOn fun y hy ↦ (hcont_at y (hS_sub hy)).continuousWithinAt
  have h0_notMem_S' : (0 : Fin n → K) ∉ S' := fun ⟨y, hy, h0⟩ ↦ hS_sub hy (by
    have h' := congrArg (kelvinInversion B) h0
    rwa [kelvinInversion_kelvinInversion, kelvinInversion_zero] at h')
  have hsupp_sub : Function.support (kelvinTransform B α φ) ⊆ S' := fun x hx ↦ by
    rw [Function.mem_support, ne_eq] at hx
    have hx0 : x ≠ 0 := fun h0 ↦ hx (by simp [h0])
    exact ⟨kelvinInversion B x, subset_tsupport φ fun h0 ↦ hx (by
      rw [kelvinTransform_of_ne_zero B α φ hx0, h0, smul_zero]),
      kelvinInversion_kelvinInversion B x⟩
  have hloc : IsLocallyConstant (kelvinTransform B α φ) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    by_cases hx0 : x = 0
    · subst hx0; filter_upwards [hS'_comp.isClosed.isOpen_compl.mem_nhds h0_notMem_S'] with y hy
      rw [kelvinTransform_zero]
      by_contra hne; exact hy (hsupp_sub (Function.mem_support.mpr hne))
    · have hne : x ∈ ({0} : Set (Fin n → K))ᶜ := hx0
      rw [compl_singleton_zero_eq_iUnion_localVecSphere, mem_iUnion] at hne; obtain ⟨r, hr⟩ := hne
      filter_upwards [(isOpen_localVecSphere n r).mem_nhds hr,
        (hcont_at x hx0).eventually (hφ.1.1.eventually_eq (kelvinInversion B x))] with y hy_s hy_p
      have hy0 : y ≠ 0 := fun h0 ↦ zero_notMem_localVecSphere n r (h0 ▸ hy_s)
      rw [kelvinTransform_of_ne_zero B α φ hy0, kelvinTransform_of_ne_zero B α φ hx0,
        mem_localVecSphere_iff.mp hy_s, mem_localVecSphere_iff.mp hr, hy_p]
  exact ⟨⟨hloc, HasCompactSupport.of_support_subset_isCompact hS'_comp hsupp_sub⟩,
    fun h0 ↦ h0_notMem_S' (closure_minimal hsupp_sub hS'_comp.isClosed h0)⟩

/-- The vector Kelvin transform maps every punctured Schwartz--Bruhat function in
$C_c^\infty(K^n \setminus \{0\})$ into $C_c^\infty(K^n)$. -/
theorem kelvinTransform_mem_localSchwartz {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    (α : ℝ) {φ : (Fin n → K) → ℂ} (hφ : φ ∈ puncturedLocalSchwartz (Fin n → K)) :
    kelvinTransform B α φ ∈ localSchwartz (Fin n → K) :=
  (kelvinTransform_mem_puncturedLocalSchwartz B α hφ).1

end VectorKelvinInvariance

/-! ### Concrete Non-Vacuity Witness on $\mathbb{Q}_2(\zeta_3)$ over $\mathbb{Q}_2$ -/

section ConcreteWitness

/-- Concrete non-vacuity witness on $K = \mathbb{Q}_2$, $n = 2$, $\alpha = 2$, and
$L = \mathbb{Q}_2(\zeta_3)$ (`TauCeti.UnramifiedQuadratic`): verifies
$c_{L,1} = c_{2,2} = 16/5$, explicit Riesz-potential Kelvin inversion at $\gamma = 2$, and
nonvanishing numerical values for $\varphi = \mathbf{1}_{S_{\mathbb{Q}_2}^2(0)} \in
\mathcal{D}(\mathbb{Q}_2^2 \setminus \{0\})$: $(D^{2,2}\varphi)(x_0) = -3/20$ and
$(D^{2,2}\varphi)(\mathcal{K}_B(x_0)) = -12/5 =
\|x_0\|_{\mathbb{Q}_2}^4 (D^{2,2}(\mathcal{K}_{B,2}\varphi))(x_0)$ at $x_0 = (2, 2^{-1})$. -/
theorem unramifiedQuadratic_vladimirov_kelvin_witness :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let _ : MeasurableSpace UnramifiedQuadratic := borel UnramifiedQuadratic
    have _ : BorelSpace UnramifiedQuadratic := ⟨rfl⟩
    let χ := padicStdAddChar 2
    have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
    let φ : (Fin 2 → ℚ_[2]) → ℂ := (localVecSphere ℚ_[2] 2 0).indicator 1
    have hφ_sch : φ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
      localSchwartz_indicator_isCompact_isOpen (isCompact_localVecSphere 2 0)
        (isOpen_localVecSphere 2 0) 1
    let u : LocalVecSmoothSobolev ℚ_[2] 2 χ hχ :=
      LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨φ, hφ_sch⟩
    let x₀ : Fin 2 → ℚ_[2] := ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹]
    ∃ B : Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic],
      vladimirovFieldConst UnramifiedQuadratic 1 = 16 / 5 ∧
      vladimirovConst ℚ_[2] 2 2 = 16 / 5 ∧
      vladimirovFieldConst UnramifiedQuadratic (2 / 2) = vladimirovConst ℚ_[2] 2 2 ∧
      φ ∈ puncturedLocalSchwartz (Fin 2 → ℚ_[2]) ∧
      kelvinTransform B 2 φ ∈ puncturedLocalSchwartz (Fin 2 → ℚ_[2]) ∧
      kelvinTransform B 2 φ = φ ∧
      vladimirovSingularOp ℚ_[2] 2 2 u.toC0 (kelvinInversion B x₀) =
        ((localVecNorm ℚ_[2] x₀ : ℝ) ^ (2 + (2 : ℕ) : ℝ)) •
          vladimirovSingularOp ℚ_[2] 2 2 (kelvinTransform B 2 u.toC0) x₀ ∧
      vladimirovSingularOp ℚ_[2] 2 2 φ x₀ = (-3 / 20 : ℂ) ∧
      vladimirovSingularOp ℚ_[2] 2 2 φ (kelvinInversion B x₀) = (-12 / 5 : ℂ) ∧
      (∀ (f : UnramifiedQuadratic → ℂ), f ∈ puncturedLocalSchwartz UnramifiedQuadratic →
        ∀ w : UnramifiedQuadratic, w ≠ 0 →
          rieszPotential UnramifiedQuadratic 2 (fun y ↦ f y⁻¹) w⁻¹ =
            ((normalizedAbsoluteValue UnramifiedQuadratic w⁻¹ : ℝ) ^ (2 - 1 : ℝ)) •
              rieszPotential UnramifiedQuadratic 2
                (fun z ↦ ((normalizedAbsoluteValue UnramifiedQuadratic z : ℝ) ^ (-(1 + 2 : ℝ))) •
                  f z) w) := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let _ : MeasurableSpace UnramifiedQuadratic := borel UnramifiedQuadratic
  have _ : BorelSpace UnramifiedQuadratic := ⟨rfl⟩
  let χ := padicStdAddChar 2
  have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
  let S : Set (Fin 2 → ℚ_[2]) := localVecSphere ℚ_[2] 2 0
  let φ : (Fin 2 → ℚ_[2]) → ℂ := S.indicator 1
  have hφ_sch : φ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
    localSchwartz_indicator_isCompact_isOpen (isCompact_localVecSphere 2 0)
      (isOpen_localVecSphere 2 0) 1
  have hφ_punc : φ ∈ puncturedLocalSchwartz (Fin 2 → ℚ_[2]) :=
    (mem_puncturedLocalSchwartz_iff_apply_zero hφ_sch).mpr
      (Set.indicator_of_notMem (zero_notMem_localVecSphere 2 0) _)
  let u := LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨φ, hφ_sch⟩
  let x₀ : Fin 2 → ℚ_[2] := ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹]
  obtain ⟨_, B, _⟩ := exists_integerRing_basis_fin (K := ℚ_[2]) (L := UnramifiedQuadratic)
    UnramifiedQuadratic.finrank_eq_two
  obtain ⟨_, _, _, _, _, hx₀_norm, _⟩ := localVecNorm_padic_two_witness
  change localVecNorm ℚ_[2] x₀ = 2 at hx₀_norm
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by rw [h0, localVecNorm_zero] at hx₀_norm; norm_num at hx₀_norm
  have hcL : vladimirovFieldConst UnramifiedQuadratic 1 = 16 / 5 := by
    rw [vladimirovFieldConst_def, natCard_residueField ℚ_[2] UnramifiedQuadratic,
      IsUnramified.inertiaDegree_eq_finrank, UnramifiedQuadratic.finrank_eq_two,
      _root_.Padic.natCard_residueField 2]; norm_num
  have hcK : vladimirovConst ℚ_[2] 2 2 = 16 / 5 := by
    rw [vladimirovConst_def, _root_.Padic.natCard_residueField 2]; norm_num
  have hke_eq : kelvinTransform B 2 φ = φ := by
    ext x; by_cases hx : x = 0
    · subst hx; rw [kelvinTransform_zero]
      exact (Set.indicator_of_notMem (zero_notMem_localVecSphere 2 0) _).symm
    · rw [kelvinTransform_of_ne_zero B 2 φ hx, show (2 : ℝ) - (2 : ℕ) = 0 by norm_num,
        Real.rpow_zero, one_smul]
      have hmem : kelvinInversion B x ∈ S ↔ x ∈ S := by
        simp [S, mem_localVecSphere_iff, localVecNorm_kelvinInversion]
      by_cases h : x ∈ S <;> simp [φ, h, hmem.mpr, mt hmem.mp]
  have heval {w : Fin 2 → ℚ_[2]} {d : ℚ≥0} (hd : ∀ y ∈ S, localVecNorm ℚ_[2] (w - y) = d)
      (hw : w ∉ S) : vladimirovSingularOp ℚ_[2] 2 2 φ w =
        (12 / 5 : ℂ) * -(((d : ℂ) ^ 4)⁻¹) := by
    have hwφ : φ w = 0 := Set.indicator_of_notMem hw _
    have hfun : (fun y : Fin 2 → ℚ_[2] ↦
        ((localVecNorm ℚ_[2] (w - y) : ℝ) ^ (-((2 : ℕ) + 2 : ℝ))) • (φ w - φ y)) =
        S.indicator (fun _ ↦ -(((d : ℂ) ^ 4)⁻¹)) := by
      ext y; by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy, hd y hy, hwφ, show φ y = 1 from Set.indicator_of_mem hy _,
          zero_sub, Complex.real_smul, mul_neg_one,
          show -((2 : ℕ) + 2 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (NNRat.cast_nonneg _), Real.rpow_natCast]; push_cast; rfl
      · simp [hy, hwφ, φ]
    rw [vladimirovSingularOp_apply, hcK, hfun,
      integral_indicator_const _ (measurableSet_localVecSphere 2 0), Complex.real_smul,
      Complex.real_smul, localVecHaar_real_localVecSphere, _root_.Padic.natCard_residueField 2]
    norm_num; ring
  have hval_x₀ : vladimirovSingularOp ℚ_[2] 2 2 φ x₀ = (-3 / 20 : ℂ) := by
    rw [heval (fun y hy ↦ by
      have hy_n : localVecNorm ℚ_[2] y = 1 := by simpa using mem_localVecSphere_iff.mp hy
      rw [sub_eq_add_neg, localVecNorm_eq_of_lt
        (by rw [localVecNorm_neg, hy_n, hx₀_norm]; norm_num), hx₀_norm])
      (by rw [mem_localVecSphere_iff, hx₀_norm]; norm_num)]
    simp only [NNRat.cast_ofNat]; norm_num
  have hval_Jx₀ : vladimirovSingularOp ℚ_[2] 2 2 φ (kelvinInversion B x₀) = (-12 / 5 : ℂ) := by
    have hJn : localVecNorm ℚ_[2] (kelvinInversion B x₀) = 2⁻¹ := by
      rw [localVecNorm_kelvinInversion, hx₀_norm]
    rw [heval (fun y hy ↦ by
      have hy_n : localVecNorm ℚ_[2] y = 1 := by simpa using mem_localVecSphere_iff.mp hy
      rw [sub_eq_add_neg, add_comm, localVecNorm_eq_of_lt
        (by rw [localVecNorm_neg, hy_n, hJn]; norm_num), localVecNorm_neg, hy_n])
      (by rw [mem_localVecSphere_iff, hJn]; norm_num)]
    simp only [NNRat.cast_one]; norm_num
  refine ⟨B, hcL, hcK,
    vladimirovFieldConst_unramified_eq UnramifiedQuadratic.finrank_eq_two 2, hφ_punc,
    kelvinTransform_mem_puncturedLocalSchwartz B 2 hφ_punc, hke_eq,
    vladimirovSingularOp_kelvinTransform_mul B (by norm_num) u hx₀_ne, hval_x₀, hval_Jx₀,
    fun f hf w hw ↦ (rieszPotential_fieldKelvin_eq_of_puncturedLocalSchwartz (by norm_num)
      (by norm_num) hf hw).2.2⟩

end ConcreteWitness

end Unramified

end LocalFieldAnalysis
