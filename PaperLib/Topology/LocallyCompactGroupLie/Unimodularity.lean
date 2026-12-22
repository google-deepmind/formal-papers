module

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin

/-!
# Unimodularity Permanence under Isomorphisms, Direct Products, and Cocompact Subgroups

This module establishes (under standard Lean axioms) unimodularity permanence theorems for locally
compact topological
groups built on `MeasureTheory.IsUnimodularGroup` from
`PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin`:

- `MeasureTheory.isUnimodularGroup_of_continuousMulEquiv` and
  `MeasureTheory.isUnimodularGroup_congr`: transport and invariance of unimodularity under
  topological group isomorphisms `G ≃ₜ* H`.
- `MeasureTheory.modularCharacter_prod_apply` and `MeasureTheory.isUnimodularGroup_prod_iff`
  (Nachbin 1965): multiplicativity of the modular character across direct products
  `Δ_{G × H}(g, h) = Δ_G(g) Δ_H(h)`, whence `G × H` is unimodular if and only if both `G` and `H`
  are unimodular.
- `MeasureTheory.isUnimodularGroup_of_isCocompact_isUnimodularGroup`
  (Bekka–de la Harpe–Valette, *Kazhdan's Property (T)*, Corollary B.1.8): if `H ≤ G` is a closed
  cocompact subgroup of a locally compact Hausdorff topological group `G` whose induced locally
  compact group structure is unimodular, then `G` is unimodular.
- `MeasureTheory.isUnimodularGroup_of_discreteTopology`: every discrete topological group is
  unimodular.

## Main declarations

- `MeasureTheory.isUnimodularGroup_of_continuousMulEquiv`
- `MeasureTheory.isUnimodularGroup_congr`
- `MeasureTheory.modularCharacter_prod_apply`
- `MeasureTheory.isUnimodularGroup_prod_iff`
- `MeasureTheory.isUnimodularGroup_of_isCocompact_isUnimodularGroup`
- `MeasureTheory.isUnimodularGroup_of_discreteTopology`

## References

* Nicola Cavallucci, *GH-convergence of CAT$(0)$-spaces: stability of the Euclidean factor*,
  arXiv:2309.14762 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology TauCeti
open scoped CompactlySupported ENNReal NNReal Pointwise

namespace MeasureTheory

/-- Transporting unimodularity along a continuous multiplicative equivalence `e : G ≃ₜ* H`. -/
theorem isUnimodularGroup_of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] (e : G ≃ₜ* H) (hG : IsUnimodularGroup G) :
    IsUnimodularGroup H := by
  intro h; borelize G H
  let μG : Measure G := Measure.haar
  let μH : Measure H := μG.map e
  have : μH.IsHaarMeasure := e.isHaarMeasure_map μG
  obtain ⟨⟨f, hf_cont⟩, hf_comp, hf_nn, hf_one⟩ := exists_continuous_nonneg_pos (1 : H)
  have hf0 : ∫ y, f y ∂μH ≠ 0 :=
    (hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf_comp hf_nn hf_one).ne'
  have he_meas : Measurable e := e.continuous.measurable
  have h1 : ∫ y, f (y * h) ∂μH = ∫ x, (f ∘ e) (x * e.symm h) ∂μG := by
    have hmul : ∫ y, f (y * h) ∂μH = ∫ x, f (e x * h) ∂μG :=
      integral_map he_meas.aemeasurable
        (hf_cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    rw [hmul]; congr with x; simp
  have h2 : ∫ y, f y ∂μH = ∫ x, f (e x) ∂μG :=
    integral_map he_meas.aemeasurable hf_cont.aestronglyMeasurable
  have hf_comp_e : HasCompactSupport (f ∘ e) := hf_comp.comp_homeomorph e.toHomeomorph
  apply NNReal.eq
  rw [TauCeti.modularCharacter_eq_integral_div hf_cont hf_comp hf0 h, h1,
    TauCeti.integral_mul_right_eq_modularCharacter_smul (f := f ∘ e)
      (hf_cont.comp e.continuous) hf_comp_e (e.symm h), hG (e.symm h), NNReal.coe_one, one_smul]
  change (∫ x, f (e x) ∂μG) / ∫ y, f y ∂μH = 1
  rw [← h2, div_self hf0]

/-- Invariance of `MeasureTheory.IsUnimodularGroup` under `G ≃ₜ* H`. -/
theorem isUnimodularGroup_congr {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] (e : G ≃ₜ* H) : IsUnimodularGroup G ↔ IsUnimodularGroup H :=
  ⟨isUnimodularGroup_of_continuousMulEquiv e, isUnimodularGroup_of_continuousMulEquiv e.symm⟩

private lemma continuous_slice_integral_snd {G H : Type*} [TopologicalSpace G]
    [LocallyCompactSpace G] [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {μH : Measure H} [IsFiniteMeasureOnCompacts μH] {F : G × H → ℝ} (hF : Continuous F)
    {K : Set H} (hK : IsCompact K) (hsupp : ∀ x y, y ∉ K → F (x, y) = 0) :
    Continuous fun x : G ↦ ∫ y, F (x, y) ∂μH :=
  continuous_iff_continuousAt.mpr fun x₀ ↦
    let ⟨_, _, hU⟩ := exists_compact_mem_nhds x₀
    (continuousOn_integral_of_compact_support (μ := μH) (f := fun x y ↦ F (x, y))
      hK hF.continuousOn fun x y _ hy ↦ hsupp x y hy).continuousAt hU

private lemma iterated_haar_double_swap {G H P : Type*} [TopologicalSpace G] [LocallyCompactSpace G]
    [R1Space G] [MeasurableSpace G] [OpensMeasurableSpace G] [TopologicalSpace H]
    [R1Space H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [TopologicalSpace P] [LocallyCompactSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG] (μH : Measure H) [IsFiniteMeasureOnCompacts μH]
    (μP : Measure P) [IsFiniteMeasureOnCompacts μP]
    {F : P → G → H → ℝ} (hF : Continuous fun r : P × G × H ↦ F r.1 r.2.1 r.2.2)
    {Mz : Set P} (hMz : IsCompact Mz) (hMz_cl : IsClosed Mz) {K : Set (G × H)} (hK : IsCompact K)
    (hzero : ∀ z x y, z ∉ Mz ∨ (x, y) ∉ K → F z x y = 0) :
    ∫ x, (∫ y, (∫ z, F z x y ∂μP) ∂μH) ∂μG = ∫ z, (∫ x, (∫ y, F z x y ∂μH) ∂μG) ∂μP := by
  have hKx : IsCompact (closure (Prod.fst '' K)) := (hK.image continuous_fst).closure
  have hKy : IsCompact (closure (Prod.snd '' K)) := (hK.image continuous_snd).closure
  calc ∫ x, (∫ y, (∫ z, F z x y ∂μP) ∂μH) ∂μG
      = ∫ x, (∫ z, (∫ y, F z x y ∂μH) ∂μP) ∂μG := by
        congr with x
        exact (integral_integral_swap_of_hasCompactSupport (f := fun z y ↦ F z x y)
          (hF.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
          (HasCompactSupport.intro' (hMz.prod hKy) (hMz_cl.prod isClosed_closure) fun ⟨z, y⟩ hzy ↦
            hzero z x y ((Classical.em ((x, y) ∈ K)).elim
              (fun hxy ↦ Or.inl fun hz ↦ hzy ⟨hz, subset_closure ⟨(x, y), hxy, rfl⟩⟩) Or.inr))).symm
    _ = ∫ z, (∫ x, (∫ y, F z x y ∂μH) ∂μG) ∂μP :=
        integral_integral_swap_of_hasCompactSupport (f := fun x z ↦ ∫ y, F z x y ∂μH)
          (continuous_slice_integral_snd
            (hF.comp (continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd)))
            hKy fun ⟨x, z⟩ y hy ↦
              hzero z x y (Or.inr fun hm ↦ hy (subset_closure ⟨(x, y), hm, rfl⟩)))
          (HasCompactSupport.intro' (hKx.prod hMz) (isClosed_closure.prod hMz_cl)
            fun ⟨x, z⟩ hxz ↦ by
              have h0 : ∀ y, F z x y = 0 := fun y ↦ hzero z x y ((Classical.em ((x, y) ∈ K)).elim
                (fun hxy ↦ Or.inl fun hz ↦ hxz ⟨subset_closure ⟨(x, y), hxy, rfl⟩, hz⟩) Or.inr)
              simp [h0])

private lemma exists_pos_proportional_iterated_haar_integral {G H : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (G × H)] [BorelSpace (G × H)]
    (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
    (μP : Measure (G × H)) [μP.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ φ : G × H → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ x, (∫ y, φ (x, y) ∂μH) ∂μG = c * ∫ q, φ q ∂μP := by
  let μPinv : Measure (G × H) := μP.inv
  obtain ⟨⟨g, hg_cont⟩, hg_comp, hg_nn, hg_one⟩ := exists_continuous_nonneg_pos (1 : G × H)
  have hg_pos : 0 < ∫ q, g q ∂μP :=
    hg_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg_comp hg_nn hg_one
  have hKx'_comp : IsCompact (closure (Prod.fst '' tsupport g)) :=
    (hg_comp.image continuous_fst).closure
  have hKy'_comp : IsCompact (closure (Prod.snd '' tsupport g)) :=
    (hg_comp.image continuous_snd).closure
  have hg_zero_y : ∀ x y, y ∉ closure (Prod.snd '' tsupport g) → g (x, y) = 0 := fun x y hy ↦
    image_eq_zero_of_notMem_tsupport (f := g) fun hm ↦ hy (subset_closure ⟨(x, y), hm, rfl⟩)
  let Ig : ℝ := ∫ x, (∫ y, g (x, y) ∂μH) ∂μG
  have hIg_pos : 0 < Ig := (continuous_slice_integral_snd hg_cont hKy'_comp hg_zero_y)
    |>.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.intro' hKx'_comp isClosed_closure fun x hx ↦ by
        simp [fun y ↦ image_eq_zero_of_notMem_tsupport (f := g) fun hm ↦
          hx (subset_closure ⟨(x, y), hm, rfl⟩)])
      (fun x ↦ integral_nonneg fun y ↦ hg_nn (x, y))
      (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μH)
        (hg_cont.comp (continuous_const.prodMk continuous_id))
        (HasCompactSupport.intro' hKy'_comp isClosed_closure (hg_zero_y 1))
        (fun y ↦ hg_nn (1, y)) (show g (1, 1) ≠ 0 from hg_one)).ne'
  refine ⟨Ig / ∫ q, g q ∂μP, div_pos hIg_pos hg_pos, fun f hf_cont hf_comp ↦ ?_⟩
  let D : G × H → ℝ := fun p ↦ ∫ z, g (z⁻¹ * p) ∂μPinv
  have hD_cont : Continuous D := continuous_integral_apply_inv_mul hg_cont hg_comp
  have hD_pos : ∀ p, 0 < D p := fun p ↦ by
    have hC : Continuous fun z : G × H ↦ g (z⁻¹ * p) :=
      hg_cont.comp (continuous_inv.mul continuous_const)
    exact (integral_pos_iff_support_of_nonneg (fun z ↦ hg_nn (z⁻¹ * p))
      (hC.integrable_of_hasCompactSupport
        (hg_comp.comp_homeomorph ((Homeomorph.inv (G × H)).trans (Homeomorph.mulRight p))))).mpr
      (hC.isOpen_support.measure_pos μPinv ⟨p, by simpa using hg_one⟩)
  let F1 : (G × H) → G → H → ℝ := fun z x y ↦ f (x, y) * (D (x, y))⁻¹ * g (z⁻¹ * (x, y))
  let F2 : (G × H) → G → H → ℝ :=
    fun z x y ↦ f (z.1 * x, z.2 * y) * (D (z.1 * x, z.2 * y))⁻¹ * g (x, y)
  have hF1_cont : Continuous fun r : (G × H) × G × H ↦ F1 r.1 r.2.1 r.2.2 :=
    ((hf_cont.comp continuous_snd).mul
      ((hD_cont.comp continuous_snd).inv₀ fun _ ↦ (hD_pos _).ne')).mul
      (hg_cont.comp (continuous_fst.inv.mul continuous_snd))
  have hF2_cont : Continuous fun r : (G × H) × G × H ↦ F2 r.1 r.2.1 r.2.2 :=
    ((hf_cont.comp (continuous_fst.mul continuous_snd)).mul
      ((hD_cont.comp (continuous_fst.mul continuous_snd)).inv₀ fun _ ↦ (hD_pos _).ne')).mul
      (hg_cont.comp continuous_snd)
  let Mz : Set (G × H) :=
    closure ((fun r : (G × H) × (G × H) ↦ r.1 * r.2⁻¹) '' (tsupport f ×ˢ tsupport g))
  have hMz_comp : IsCompact Mz :=
    ((hf_comp.prod hg_comp).image (continuous_fst.mul continuous_snd.inv)).closure
  have hF1_zero : ∀ z x y, z ∉ Mz ∨ (x, y) ∉ tsupport f → F1 z x y = 0 := fun z x y h ↦ by
    rcases h with hz | hxy
    · by_cases hxy : (x, y) ∈ tsupport f
      · simp [F1, image_eq_zero_of_notMem_tsupport (f := g) fun hgz ↦
          hz (subset_closure ⟨((x, y), z⁻¹ * (x, y)), ⟨hxy, hgz⟩, by group⟩)]
      · simp [F1, image_eq_zero_of_notMem_tsupport (f := f) hxy]
    · simp [F1, image_eq_zero_of_notMem_tsupport (f := f) hxy]
  have hF2_zero : ∀ z x y, z ∉ Mz ∨ (x, y) ∉ tsupport g → F2 z x y = 0 := fun z x y h ↦ by
    rcases h with hz | hxy
    · by_cases hxy : (x, y) ∈ tsupport g
      · have hf0 : f (z.1 * x, z.2 * y) = 0 := image_eq_zero_of_notMem_tsupport (f := f) fun hfz ↦
          hz (subset_closure ⟨(z * (x, y), (x, y)), ⟨hfz, hxy⟩, by group⟩)
        simp [F2, hf0]
      · simp [F2, image_eq_zero_of_notMem_tsupport (f := g) hxy]
    · simp [F2, image_eq_zero_of_notMem_tsupport (f := g) hxy]
  have hswap1 : ∫ x, (∫ y, f (x, y) ∂μH) ∂μG = (∫ z, f z * (D z)⁻¹ ∂μPinv) * Ig := by
    calc ∫ x, (∫ y, f (x, y) ∂μH) ∂μG
        = ∫ x, (∫ y, (∫ z, F1 z x y ∂μPinv) ∂μH) ∂μG := by
          congr with x; congr with y; simp only [F1, integral_const_mul]
          change f (x, y) = f (x, y) * (D (x, y))⁻¹ * D (x, y)
          rw [mul_assoc, inv_mul_cancel₀ (hD_pos (x, y)).ne', mul_one]
      _ = ∫ z, (∫ x, (∫ y, F1 z x y ∂μH) ∂μG) ∂μPinv :=
          iterated_haar_double_swap μG μH μPinv hF1_cont hMz_comp isClosed_closure hf_comp hF1_zero
      _ = ∫ z, (∫ x, (∫ y, F2 z x y ∂μH) ∂μG) ∂μPinv := by
          congr with z
          have h1 : ∀ x : G, ∫ y, F1 z x y ∂μH =
              ∫ y, f (x, z.2 * y) * (D (x, z.2 * y))⁻¹ * g (z.1⁻¹ * x, y) ∂μH := fun x ↦ by
            rw [← integral_mul_left_eq_self _ z.2]; congr with y; simp [F1, Prod.mul_def]
          simp_rw [h1]; rw [← integral_mul_left_eq_self _ z.1]
          congr with x; congr with y; simp [F2]
      _ = ∫ x, (∫ y, (∫ z, F2 z x y ∂μPinv) ∂μH) ∂μG :=
          (iterated_haar_double_swap μG μH μPinv hF2_cont hMz_comp isClosed_closure hg_comp
            hF2_zero).symm
      _ = (∫ z, f z * (D z)⁻¹ ∂μPinv) * Ig := by
          have hrw : ∀ x y, ∫ z, F2 z x y ∂μPinv =
              (∫ z, f z * (D z)⁻¹ ∂μPinv) * g (x, y) := fun x y ↦ by
            simp only [F2, integral_mul_const]; congr 1
            simpa [Prod.mul_def] using
              integral_mul_right_eq_self (μ := μPinv) (fun z ↦ f z * (D z)⁻¹) (x, y)
          simp_rw [hrw, integral_const_mul, Ig]
  rw [hswap1, Measure.integral_isMulLeftInvariant_isMulRightInvariant_combo
    (μ := μP) (ν := μPinv) hf_cont hf_comp hg_cont hg_comp hg_nn hg_one]
  change (∫ z, f z * (D z)⁻¹ ∂μPinv) * Ig = (Ig / ∫ q, g q ∂μP) *
    ((∫ y, f y * (D y)⁻¹ ∂μPinv) * ∫ x, g x ∂μP)
  field_simp [hg_pos.ne']

/-- Modular character evaluation on a direct product $G \times H$ of locally compact topological
groups (`[Nac65]`). -/
theorem modularCharacter_prod_apply {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] (p : G × H) :
    Measure.modularCharacter p = Measure.modularCharacter p.1 * Measure.modularCharacter p.2 := by
  borelize G H (G × H)
  let μG : Measure G := Measure.haar
  let μH : Measure H := Measure.haar
  let μP : Measure (G × H) := Measure.haar
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_proportional_iterated_haar_integral μG μH μP
  obtain ⟨⟨fG, hfG_cont⟩, hfG_comp, hfG_nn, hfG_one⟩ := exists_continuous_nonneg_pos (1 : G)
  obtain ⟨⟨fH, hfH_cont⟩, hfH_comp, hfH_nn, hfH_one⟩ := exists_continuous_nonneg_pos (1 : H)
  have hfG_pos : 0 < ∫ x, fG x ∂μG :=
    hfG_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfG_comp hfG_nn hfG_one
  have hfH_pos : 0 < ∫ y, fH y ∂μH :=
    hfH_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfH_comp hfH_nn hfH_one
  let φ : G × H → ℝ := fun q ↦ fG q.1 * fH q.2
  have hφ_cont : Continuous φ := (hfG_cont.comp continuous_fst).mul (hfH_cont.comp continuous_snd)
  have hφ_comp : HasCompactSupport φ := HasCompactSupport.intro' (hfG_comp.prod hfH_comp)
    ((isClosed_tsupport fG).prod (isClosed_tsupport fH)) fun ⟨x, y⟩ hxy ↦ by
      by_cases hx : x ∈ tsupport fG
      · simp [φ, image_eq_zero_of_notMem_tsupport (f := fH) fun hy ↦ hxy ⟨hx, hy⟩]
      · simp [φ, image_eq_zero_of_notMem_tsupport (f := fG) hx]
  have hφ_pos : 0 < ∫ q, φ q ∂μP :=
    hφ_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφ_comp
      (fun q ↦ mul_nonneg (hfG_nn q.1) (hfH_nn q.2))
      (show φ (1, 1) ≠ 0 from mul_ne_zero hfG_one hfH_one)
  have hφ_prod : c * ∫ q, φ q ∂μP = (∫ x, fG x ∂μG) * ∫ y, fH y ∂μH := by
    rw [← hc_eq φ hφ_cont hφ_comp]; simp_rw [φ, integral_const_mul, integral_mul_const]
  have hφ_tr : c * ∫ q, φ (q * p) ∂μP = (∫ x, fG (x * p.1) ∂μG) * ∫ y, fH (y * p.2) ∂μH := by
    rw [← hc_eq (fun q ↦ φ (q * p)) (hφ_cont.comp (continuous_id.mul continuous_const))
      (hφ_comp.comp_homeomorph (Homeomorph.mulRight p))]
    simp_rw [φ, Prod.mul_def, integral_const_mul, integral_mul_const]
  apply NNReal.eq
  rw [NNReal.coe_mul, TauCeti.modularCharacter_eq_integral_div hφ_cont hφ_comp hφ_pos.ne' p,
    TauCeti.modularCharacter_eq_integral_div hfG_cont hfG_comp hfG_pos.ne' p.1,
    TauCeti.modularCharacter_eq_integral_div hfH_cont hfH_comp hfH_pos.ne' p.2,
    ← mul_div_mul_left (∫ q, φ (q * p) ∂μP) (∫ q, φ q ∂μP) hc_pos.ne',
    hφ_tr, hφ_prod, mul_div_mul_comm]

@[simp]
theorem modularCharacterFun_prod_apply {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] (p : G × H) :
    Measure.modularCharacterFun p = Measure.modularCharacterFun p.1 *
      Measure.modularCharacterFun p.2 := by
  simpa only [TauCeti.modularCharacter_apply] using modularCharacter_prod_apply p

/-- A direct product $G \times H$ of locally compact topological groups is unimodular if and only if
both $G$ and $H$ are unimodular (`[Nac65]`). -/
theorem isUnimodularGroup_prod_iff {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] :
    IsUnimodularGroup (G × H) ↔ IsUnimodularGroup G ∧ IsUnimodularGroup H :=
  ⟨fun hGH ↦ ⟨fun g ↦ by simpa [modularCharacter_prod_apply] using hGH (g, 1),
      fun h ↦ by simpa [modularCharacter_prod_apply] using hGH (1, h)⟩,
    fun ⟨hG, hH⟩ ⟨g, h⟩ ↦ by simp [modularCharacter_prod_apply, hG g, hH h]⟩

private lemma nnreal_eq_one_of_bdd {G : Type*} [Group G] (χ : G →* ℝ≥0)
    (hpos : ∀ g, 0 < (χ g : ℝ)) {B : ℝ} (hB : ∀ g, (χ g : ℝ) ≤ B) (g₀ : G) : χ g₀ = 1 := by
  by_contra hne
  rcases lt_trichotomy (χ g₀ : ℝ) 1 with hlt | heq | hgt
  · obtain ⟨n, hn⟩ := (tendsto_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ (hpos g₀)).mpr hlt)) (max B 0 + 1)).exists
    have hle := hB ((g₀⁻¹) ^ n)
    rw [map_pow, map_inv, NNReal.coe_pow, NNReal.coe_inv] at hle
    linarith [le_max_left B 0]
  · exact hne (NNReal.eq heq)
  · obtain ⟨n, hn⟩ := (tendsto_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt hgt) (max B 0 + 1)).exists
    have hle := hB (g₀ ^ n)
    rw [map_pow, NNReal.coe_pow] at hle
    linarith [le_max_left B 0]

/-- **Cocompact-subgroup unimodularity** (Bekka–de la Harpe–Valette): if $G$ is a locally
compact Hausdorff topological group and $H \le G$ is a closed cocompact subgroup whose induced
locally compact group structure is unimodular, then $G$ is unimodular. -/
theorem isUnimodularGroup_of_isCocompact_isUnimodularGroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (H : Subgroup G) (hH_closed : IsClosed (H : Set G)) [H.IsCocompact]
    (hH_uni : @IsUnimodularGroup ↥H _ _ _ hH_closed.locallyCompactSpace) :
    IsUnimodularGroup G := by
  have : LocallyCompactSpace ↥H := hH_closed.locallyCompactSpace
  borelize G ↥H
  let μG : Measure G := Measure.haar
  let μH : Measure H := Measure.haar
  obtain ⟨KT, hKT_comp, hKT_cover⟩ := Subgroup.IsCocompact.exists_isCompact_coe_mul_eq_univ H
  have hKT1_comp : IsCompact (KT ∪ {1}) := hKT_comp.union isCompact_singleton
  obtain ⟨⟨ψ, hψ_cont⟩, hψ_KT1, -, hψ_comp, hψ_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hKT1_comp isClosed_empty (disjoint_empty _)
  have hψ_nn : 0 ≤ ψ := fun x ↦ (hψ_Icc x).1
  have hψ_one : ψ 1 ≠ 0 := by have h1 : ψ 1 = 1 := hψ_KT1 (Or.inr rfl); simp [h1]
  have hψ_pos : 0 < ∫ x, ψ x ∂μG :=
    hψ_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hψ_comp hψ_nn hψ_one
  have hemb : Topology.IsClosedEmbedding (Subtype.val : H → G) :=
    hH_closed.isClosedEmbedding_subtypeVal
  have hslice_comp : ∀ g : G, HasCompactSupport fun h : H ↦ ψ ((h : G) * g) := fun g ↦
    HasCompactSupport.intro'
      (hemb.isCompact_preimage (hψ_comp.mul (isCompact_singleton (x := g⁻¹))))
      ((hψ_comp.mul (isCompact_singleton (x := g⁻¹))).isClosed.preimage continuous_subtypeVal)
      fun h hh ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
        hh ⟨(h : G) * g, hmem, g⁻¹, rfl, by group⟩
  let Ψ : G → ℝ := fun g ↦ ∫ h : H, ψ ((h : G) * g) ∂μH
  have hΨ_cont : Continuous Ψ := continuous_iff_continuousAt.mpr fun g₀ ↦ by
    obtain ⟨U, hU_comp, hU_nhds⟩ := exists_compact_mem_nhds g₀
    refine (continuousOn_integral_of_compact_support (μ := μH)
      (f := fun g (h : H) ↦ ψ ((h : G) * g))
      (hemb.isCompact_preimage (hψ_comp.mul hU_comp.inv))
      (hψ_cont.comp ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst)).continuousOn
      fun g h hg hh ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
        hh ⟨(h : G) * g, hmem, g⁻¹, Set.mem_inv.mpr (by simpa using hg), by group⟩).continuousAt
      hU_nhds
  have hΨ_inv : ∀ (h₀ : H) (g : G), Ψ ((h₀ : G) * g) = Ψ g := fun h₀ g ↦ by
    have hfun : (fun h : H ↦ ψ ((h : G) * ((h₀ : G) * g))) =
        fun h : H ↦ ψ (((h * h₀ : H) : G) * g) := funext fun h ↦ by simp [mul_assoc]
    dsimp only [Ψ]
    rw [hfun, TauCeti.integral_mul_right_eq_modularCharacter_smul
      (f := fun h : H ↦ ψ ((h : G) * g))
      (hψ_cont.comp (continuous_subtypeVal.mul continuous_const)) (hslice_comp g) h₀,
      hH_uni h₀, NNReal.coe_one, one_smul]
  have hΨ_pos : ∀ g : G, 0 < Ψ g := fun g ↦ by
    obtain ⟨x, hxH, k, hkKT, hxk⟩ := Set.mem_mul.mp (hKT_cover ▸ Set.mem_univ g)
    have hfg_cont : Continuous fun h : H ↦ ψ ((h : G) * g) :=
      hψ_cont.comp (continuous_subtypeVal.mul continuous_const)
    refine (integral_pos_iff_support_of_nonneg (fun h : H ↦ hψ_nn ((h : G) * g))
      (hfg_cont.integrable_of_hasCompactSupport (hslice_comp g))).mpr
      (hfg_cont.isOpen_support.measure_pos μH ⟨⟨x⁻¹, H.inv_mem hxH⟩, ?_⟩)
    simp [show ψ (x⁻¹ * g) = 1 by rw [← hxk, inv_mul_cancel_left]; exact hψ_KT1 (Or.inl hkKT)]
  obtain ⟨k_min, _, hk_min⟩ := hKT1_comp.exists_isMinOn ⟨1, Or.inr rfl⟩ hΨ_cont.continuousOn
  obtain ⟨k_max, _, hk_max⟩ := hKT1_comp.exists_isMaxOn ⟨1, Or.inr rfl⟩ hΨ_cont.continuousOn
  let c : ℝ := Ψ k_min
  let M : ℝ := Ψ k_max
  have hc_pos : 0 < c := hΨ_pos k_min
  have hΨ_bounds : ∀ g : G, c ≤ Ψ g ∧ Ψ g ≤ M := fun g ↦ by
    obtain ⟨x, hxH, k, hkKT, hxk⟩ := Set.mem_mul.mp (hKT_cover ▸ Set.mem_univ g)
    rw [show Ψ g = Ψ k by rw [← hxk]; exact hΨ_inv ⟨x, hxH⟩ k]
    exact ⟨hk_min (Or.inl hkKT), hk_max (Or.inl hkKT)⟩
  refine nnreal_eq_one_of_bdd Measure.modularCharacter
    (fun g ↦ NNReal.coe_pos.mpr
      (TauCeti.modularCharacter_apply g ▸ Measure.modularCharacterFun_pos g))
    (B := M / c) (fun g₀ ↦ ?_)
  have htr_cont : Continuous fun x : G ↦ ψ (x * g₀) :=
    hψ_cont.comp (continuous_id.mul continuous_const)
  have htr_comp : HasCompactSupport fun x : G ↦ ψ (x * g₀) :=
    hψ_comp.comp_homeomorph (Homeomorph.mulRight g₀)
  have hlow : c * ((Measure.modularCharacter g₀ : ℝ) * ∫ x, ψ x ∂μG) ≤
      ∫ x, ψ (x * g₀) * Ψ x ∂μG := by
    have hmul :=
      (TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μG) hψ_cont hψ_comp g₀).symm
    rw [smul_eq_mul] at hmul
    rw [hmul, ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun x ↦ mul_nonneg hc_pos.le (hψ_nn (x * g₀)))
      ((htr_cont.mul hΨ_cont).integrable_of_hasCompactSupport htr_comp.mul_right)
      (ae_of_all _ fun x ↦ by
        simpa [mul_comm] using mul_le_mul_of_nonneg_right (hΨ_bounds x).1 (hψ_nn (x * g₀)))
  have heq_int : ∫ x, ψ (x * g₀) * Ψ x ∂μG = ∫ x, ψ x * Ψ (x * g₀) ∂μG := by
    calc ∫ x, ψ (x * g₀) * Ψ x ∂μG
        = ∫ x, (∫ h : H, ψ (x * g₀) * ψ ((h : G) * x) ∂μH) ∂μG := by simp_rw [Ψ, integral_const_mul]
      _ = ∫ h : H, (∫ x, ψ (x * g₀) * ψ ((h : G) * x) ∂μG) ∂μH :=
          integral_integral_swap_of_hasCompactSupport
            ((htr_cont.comp continuous_fst).mul
              (hψ_cont.comp ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst)))
            (HasCompactSupport.intro'
              (htr_comp.prod (hemb.isCompact_preimage (hψ_comp.mul htr_comp.inv)))
              ((isClosed_tsupport _).prod
                ((hψ_comp.mul htr_comp.inv).isClosed.preimage continuous_subtypeVal))
              fun ⟨x, h⟩ hxh ↦ by
                by_cases hx : x ∈ tsupport (fun x : G ↦ ψ (x * g₀))
                · simp [image_eq_zero_of_notMem_tsupport (f := ψ) fun hm ↦
                    hxh ⟨hx, ⟨(h : G) * x, hm, x⁻¹, Set.mem_inv.mpr (by simpa using hx),
                      by group⟩⟩]
                · simp [image_eq_zero_of_notMem_tsupport (f := fun x ↦ ψ (x * g₀)) hx])
      _ = ∫ h : H, (∫ x, ψ ((h : G)⁻¹ * x * g₀) * ψ x ∂μG) ∂μH := by
          congr with h; rw [← integral_mul_left_eq_self _ (h : G)⁻¹]; congr with x; simp [mul_assoc]
      _ = ∫ x, (∫ h : H, ψ ((h : G)⁻¹ * x * g₀) * ψ x ∂μH) ∂μG :=
          (integral_integral_swap_of_hasCompactSupport
            ((hψ_cont.comp (((continuous_subtypeVal.comp continuous_snd).inv.mul
              continuous_fst).mul continuous_const)).mul (hψ_cont.comp continuous_fst))
            (HasCompactSupport.intro'
              (hψ_comp.prod (hemb.isCompact_preimage
                (hψ_comp.mul ((isCompact_singleton (x := g₀)).mul hψ_comp.inv))))
              ((isClosed_tsupport _).prod
                ((hψ_comp.mul ((isCompact_singleton (x := g₀)).mul hψ_comp.inv)).isClosed.preimage
                  continuous_subtypeVal)) fun ⟨x, h⟩ hxh ↦ by
                by_cases hx : x ∈ tsupport ψ
                · simp [image_eq_zero_of_notMem_tsupport (f := ψ) fun hm ↦ hxh ⟨hx, ⟨x, hx,
                    g₀ * ((h : G)⁻¹ * x * g₀)⁻¹, ⟨g₀, rfl, ((h : G)⁻¹ * x * g₀)⁻¹,
                      Set.mem_inv.mpr (by simpa using hm), by simp⟩, by group⟩⟩]
                · simp [image_eq_zero_of_notMem_tsupport (f := ψ) hx])).symm
      _ = ∫ x, ψ x * Ψ (x * g₀) ∂μG := by
          congr with x; simp_rw [mul_comm _ (ψ x), integral_const_mul]; congr 1
          have huni : ∀ h : ↥H, Measure.modularCharacter h = 1 := hH_uni
          simpa [Ψ, mul_assoc, huni] using TauCeti.integral_inv_eq_integral_modularCharacter_smul
            (μ := μH) (f := fun h : H ↦ ψ ((h : G) * (x * g₀)))
            (hψ_cont.comp (continuous_subtypeVal.mul continuous_const)) (hslice_comp (x * g₀))
  have hupp : ∫ x, ψ x * Ψ (x * g₀) ∂μG ≤ M * ∫ x, ψ x ∂μG := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun x ↦ mul_nonneg (hψ_nn x) (hΨ_pos (x * g₀)).le)
      (hψ_cont.integrable_of_hasCompactSupport hψ_comp |>.const_mul M) (ae_of_all _ fun x ↦ by
        simpa [mul_comm] using mul_le_mul_of_nonneg_right (hΨ_bounds (x * g₀)).2 (hψ_nn x))
  rw [le_div_iff₀ hc_pos, mul_comm]
  exact le_of_mul_le_mul_right (by simpa [mul_assoc] using (hlow.trans_eq heq_int).trans hupp)
    hψ_pos

/-- Every discrete topological group is unimodular. -/
theorem isUnimodularGroup_of_discreteTopology (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] : IsUnimodularGroup G := by
  intro g₀
  borelize G
  let μ : Measure G := Measure.haar
  let f : G → ℝ := Set.indicator {(1 : G)} 1
  have hf_cont : Continuous f := continuous_of_discreteTopology
  have hf_comp : HasCompactSupport f :=
    HasCompactSupport.intro isCompact_singleton fun x hx ↦ Set.indicator_of_notMem hx _
  have hf_nn : 0 ≤ f := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_one : f 1 ≠ 0 := by simp [f]
  have hf0 : ∫ x, f x ∂μ ≠ 0 :=
    (hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf_comp hf_nn hf_one).ne'
  have htr : (fun x : G ↦ f (x * g₀)) = fun x : G ↦ f (g₀ * x) := by
    ext x
    by_cases hx : x = g₀⁻¹
    · subst hx; simp [f]
    · have h1 : x * g₀ ≠ 1 := fun h ↦ hx (eq_inv_of_mul_eq_one_left h)
      have h2 : g₀ * x ≠ 1 := fun h ↦ hx (eq_inv_of_mul_eq_one_right h)
      simp [f, h1, h2]
  apply NNReal.eq
  rw [TauCeti.modularCharacter_eq_integral_div hf_cont hf_comp hf0 g₀, htr,
    integral_mul_left_eq_self f g₀, div_self hf0, NNReal.coe_one]

end MeasureTheory
