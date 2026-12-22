module

public import PaperLib.Analysis.HarmonicAnalysis.AtomicHardy
public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund

import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Calderón–Zygmund Corollaries: Atomic Hardy, Weighted Extensions, and Exponential $A_p$ Weights

Standard atomic-Hardy, weighted $L^p(w)$, and John–Nirenberg exponential-weight consequences of
Calderón–Zygmund singular integral theory and Hytönen's sharp $A_2$ theorem on canonical
`MeasureTheory`, `TauCeti`, and `PaperLib` carriers:

1. **Under standard Lean axioms, atomic Hardy boundedness ($H^1_{\mathrm{at}} \to L^1$)**: uniform
   $L^1$ bounds on
   `(1, q)`-atoms (`2 ≤ q ≤ ∞`) for every Calderón–Zygmund operator and the Hilbert transform.
2. **Under standard Lean axioms, weighted $L^p(w)$ extensions and specializations**: bounded
   extensions to `Lp (ofReal p) (volume.withDensity w)` for $w \in A_p$ ($1 < p < \infty$), sharp
   $A_2$ and $A_p$ bounds for Riesz transforms, power-weight $|x|^\alpha$ ($-1 < \alpha < p - 1$)
   bounds, and two-sided weighted norm equivalence for the Hilbert transform.
3. **standard Lean axioms John–Nirenberg exponential $A_p$ weights**: exponential $A_p$ weights
   $x \mapsto \exp(t b(x))$ for $b \in \mathrm{BMO}(V)$ with uniform $A_p$ characteristic bounds.

## Main declarations

* `MeasureTheory.IsBallHardyAtom.memLp_two`,
  `MeasureTheory.IsCalderonZygmundOperator.exists_lintegral_enorm_le_of_isBallHardyAtom`,
  `MeasureTheory.hilbertTransform_lintegral_enorm_le_of_isBallHardyAtom`
* `MeasureTheory.IsCalderonZygmundOperator.exists_weighted_strongTypeExtension`,
  `MeasureTheory.rieszTransform_weighted_A2_bound`,
  `MeasureTheory.rieszTransform_weighted_Lp_bound`,
  `MeasureTheory.hilbertTransform_weighted_Lp_bound_realPowerWeight`,
  `MeasureTheory.hilbertTransform_weighted_Lp_norm_equiv`
* `MeasureTheory.exists_isMuckenhouptWeight_exp_mul_of_bmoSeminorm_le`
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. standard Lean axioms Atomic Hardy $H^1_{\mathrm{at}} \to L^1$ Boundedness -/

section AtomicHardyCZ

/-- Every `(1, q)`-atom with `2 ≤ q` belongs to `L²`. -/
theorem IsBallHardyAtom.memLp_two {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {q : ℝ≥0∞} (hq : 2 ≤ q)
    {a : X → F} (ha : IsBallHardyAtom μ q a) : MemLp a 2 μ := by
  obtain ⟨_, c, r, _, hB0, hBtop, _, _, hnorm⟩ :=
    ha.mono_exponent (by norm_num : (0 : ℝ≥0∞) < 2) hq
  exact (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr <|
    hnorm.trans_lt (ENNReal.rpow_ne_top_of_nonneg' hB0 hBtop.ne).lt_top

private lemma volume_closedBall_eq_volume_ball {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (c : V) {r : ℝ} (hr : 0 < r) :
    (volume : Measure V) (closedBall c r) = (volume : Measure V) (ball c r) := by
  by_cases hnt : Nontrivial V
  · have : Nontrivial V := hnt
    refine le_antisymm ((measure_mono (t := ball c r ∪ sphere c r) fun x hx ↦
      (em (x ∈ ball c r)).imp_right fun h ↦ by rw [← closedBall_sdiff_ball]; exact ⟨hx, h⟩).trans <|
        (measure_union_le _ _).trans_eq <| by rw [Measure.addHaar_sphere, add_zero])
      (measure_mono ball_subset_closedBall)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    congr 1; ext x; simp [mem_closedBall, mem_ball, Subsingleton.elim x c, hr, hr.le]

/-- **standard Lean axioms Calderón–Zygmund $H^1_{\mathrm{at}}(V) \to L^1(V)$ Boundedness**:
every
Calderón–Zygmund operator `T` maps all `(1, q)`-atoms (`2 ≤ q ≤ ∞`) uniformly into `L¹(V)` with a
constant `M : ℝ≥0` depending only on `T`, `K`, and `V`. -/
theorem IsCalderonZygmundOperator.exists_lintegral_enorm_le_of_isBallHardyAtom
    {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K) :
    ∃ M : ℝ≥0, ∀ {q : ℝ≥0∞} (hq : 2 ≤ q) {a : V → H}
      (ha : IsBallHardyAtom (volume : Measure V) q a),
      ∫⁻ x, ‖T ((ha.memLp_two hq).toLp a) x‖ₑ ≤ M := by
  rcases hT with ⟨⟨_, C₁, δ, _, hm, hδ, _, hs₂, _⟩, hrep, _⟩
  set n := Module.finrank ℝ V
  let A : ℝ≥0∞ := volume (ball (0 : V) 1)
  let B : ℝ≥0∞ := C₁ * A * ENNReal.ofReal (2 ^ (n : ℝ) / (2 ^ δ - 1))
  have hB_fin : B ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne)
      ENNReal.ofReal_ne_top
  let M₀ : ℝ≥0∞ := ‖T‖ₑ * ((2 : ℝ≥0∞) ^ n) ^ ((1 : ℝ) / 2) + B
  have hM₀_fin : M₀ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top eNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness)), hB_fin⟩
  have hHorm : ∀ y y' : V, ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ≤ B :=
    fun y y' ↦ TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow
      (fun r hr ↦ by rw [Measure.addHaar_closedBall volume y' hr.le, Real.rpow_natCast, mul_comm])
      hδ (fun x hx ↦ hs₂ x y y' hx)
  refine ⟨M₀.toNNReal, fun {q} hq {a} ha ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hM₀_fin]
  obtain ⟨ha_int, c, r, hr, hB0, hBtop, hsupp, hmean, hnorm⟩ :=
    ha.mono_exponent (by norm_num : (0 : ℝ≥0∞) < 2) hq
  let a₂ : Lp H 2 (volume : Measure V) := (ha.memLp_two hq).toLp a
  have ha₂_ae : (a₂ : V → H) =ᵐ[volume] a := (ha.memLp_two hq).coeFn_toLp
  rw [← lintegral_add_compl _ measurableSet_closedBall (s := closedBall c (2 * r))]
  refine add_le_add ?_ ?_
  · have hvol2 : (volume : Measure V) (closedBall c (2 * r)) =
        (2 : ℝ≥0∞) ^ n * (volume : Measure V) (ball c r) := by
      rw [Measure.addHaar_closedBall_mul volume c zero_le_two hr.le,
        ← Measure.addHaar_closedBall_center volume c, ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, volume_closedBall_eq_volume_ball c hr]
    rw [show (1 / (2 : ℝ≥0∞)).toReal - 1 = -((1 : ℝ) / 2) by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num] at hnorm
    calc ∫⁻ x in closedBall c (2 * r), ‖T a₂ x‖ₑ
        ≤ eLpNorm (T a₂) 2 (volume.restrict (closedBall c (2 * r))) *
            (volume.restrict (closedBall c (2 * r))) univ ^
              (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
            (eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _).restrict).symm.trans_le <|
              eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
                (Lp.aestronglyMeasurable _).restrict
      _ ≤ ‖T a₂‖ₑ * volume (closedBall c (2 * r)) ^ ((1 : ℝ) / 2) := by
            rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
              show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num, Lp.eNorm_def]
            exact mul_le_mul_left (eLpNorm_restrict_le _ _ _ _) _
      _ ≤ (‖T‖ₑ * volume (ball c r) ^ (-((1 : ℝ) / 2))) *
            (((2 : ℝ≥0∞) ^ n) ^ ((1 : ℝ) / 2) * volume (ball c r) ^ ((1 : ℝ) / 2)) := by
            rw [hvol2, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
            refine mul_le_mul_left ((T.le_opENorm a₂).trans ?_) _
            gcongr; rw [Lp.eNorm_def, eLpNorm_congr_ae ha₂_ae]; exact hnorm
      _ = ‖T‖ₑ * ((2 : ℝ≥0∞) ^ n) ^ ((1 : ℝ) / 2) := by
            rw [mul_mul_mul_comm, ← ENNReal.rpow_add _ _ hB0.ne' hBtop.ne, neg_add_cancel,
              ENNReal.rpow_zero, mul_one]
  · have hvan : ∀ᵐ y : V, y ∉ closedBall c r → a₂ y = 0 :=
      ha₂_ae.mono fun y hy hyB ↦ hy.trans (hsupp y fun h ↦ hyB (ball_subset_closedBall h))
    have hrep_a : ∀ᵐ x : V, x ∉ closedBall c r → T a₂ x = ∫ y, K x y (a y) := by
      filter_upwards [hrep a₂ (closedBall c r) (isCompact_closedBall c r) hvan] with x hx hxB
      rw [hx hxB]; exact integral_congr_ae (ha₂_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    refine (TauCeti.setLIntegral_compl_closedBall_enorm_le_of_hormander hm hHorm ha_int
      (.of_forall fun y hy ↦ hsupp y fun h ↦ hy (ball_subset_closedBall h)) hmean hrep_a).trans
      (mul_le_of_le_one_right zero_le ?_)
    rw [← eLpNorm_one_eq_lintegral_eNorm ha_int.aestronglyMeasurable]
    exact ha.eLpNorm_one_le (one_le_two.trans hq)

/-- **standard Lean axioms Hilbert Transform $H^1_{\mathrm{at}}(\mathbb{R}) \to
L^1(\mathbb{R})$ Boundedness**:
the Hilbert transform maps all `(1, q)`-atoms (`2 ≤ q ≤ ∞`) uniformly into `L¹(ℝ)`. -/
theorem hilbertTransform_lintegral_enorm_le_of_isBallHardyAtom :
    ∃ M : ℝ≥0, ∀ {q : ℝ≥0∞} (hq : 2 ≤ q) {a : ℝ → ℂ}
      (ha : IsBallHardyAtom (volume : Measure ℝ) q a),
      ∫⁻ x, ‖hilbertTransform ((ha.memLp_two hq).toLp a) x‖ₑ ≤ M :=
  isCalderonZygmundOperator_hilbertTransform.exists_lintegral_enorm_le_of_isBallHardyAtom

end AtomicHardyCZ

/-! ### 2. Weighted $L^p(w)$ Strong-Type Extension, Riesz Transforms, and Power-Weight Hilbert -/

section WeightedExtensionsAndSpecializations

private lemma volume_absolutelyContinuous_withDensity {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) : μ ≪ μ.withDensity w := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [withDensity_apply _ hs, lintegral_congr_ae (ae_restrict_of_ae hw_meas.ae_eq_mk),
    lintegral_eq_zero_iff hw_meas.measurable_mk] at h0
  have h0' : ∀ᵐ x ∂μ.restrict s, hw_meas.mk w x = 0 := h0
  rw [ae_restrict_iff' hs] at h0'
  refine measure_mono_null
    (t := {x | ¬ (0 < w x ∧ w x = hw_meas.mk w x ∧ (x ∈ s → hw_meas.mk w x = 0))})
    (fun x hxs ⟨hpos, heq, hzero⟩ ↦ lt_irrefl (0 : ℝ≥0∞) (by rwa [heq, hzero hxs] at hpos)) ?_
  exact ae_iff.mp (by
    filter_upwards [hw_pos, hw_meas.ae_eq_mk, h0'] with x h1 h2 h3; exact ⟨h1, h2, h3⟩)

private lemma eLpNorm_withDensity_eq_lintegral_mul {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    {p : ℝ} (hp : 0 < p) {f : X → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) (μ.withDensity w) =
      (∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      (hf.mono_ac (withDensity_absolutelyContinuous μ w)), ENNReal.toReal_ofReal hp.le,
    lintegral_withDensity_eq_lintegral_mul₀ hw_meas (hf.eNorm.pow_const p)]
  congr 1; exact lintegral_congr fun x ↦ mul_comm _ _

/-- **Weighted $L^p(w)$ Strong-Type Extension of Calderón–Zygmund Operators**: for every
Calderón–Zygmund operator `T`, exponent `1 < p < ∞`, and Muckenhoupt weight `w ∈ A_p(V)`, `T`
extends to a bounded real-linear operator `S : Lp H (ofReal p) (volume.withDensity w) →L[ℝ]
Lp G (ofReal p) (volume.withDensity w)` agreeing a.e. with `T` on `L²(volume) ∩ L^p(w)`. -/
theorem IsCalderonZygmundOperator.exists_weighted_strongTypeExtension
    {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {w : V → ℝ≥0∞} (hw : IsMuckenhouptWeight (volume : Measure V) p w) :
    ∃ (C : ℝ≥0) (S : Lp H (ENNReal.ofReal p) ((volume : Measure V).withDensity w) →L[ℝ]
        Lp G (ENNReal.ofReal p) ((volume : Measure V).withDensity w)),
      ‖S‖ ≤ C ∧ ∀ (f : Lp H 2 (volume : Measure V))
        (hf : MemLp f (ENNReal.ofReal p) ((volume : Measure V).withDensity w)),
        (S (hf.toLp f) : V → G) =ᵐ[(volume : Measure V).withDensity w] T f := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let ν : Measure V := (volume : Measure V).withDensity w; let q : ℝ≥0∞ := ENNReal.ofReal p
  have hvol_ac : (volume : Measure V) ≪ ν :=
    volume_absolutelyContinuous_withDensity hw.1 (hw.2.1.mono fun _ h ↦ h.1)
  have hν_ac : ν ≪ (volume : Measure V) := withDensity_absolutelyContinuous volume w
  obtain ⟨C, hC⟩ := hT.exists_weighted_Lp_bound_of_isMuckenhouptWeight hp hw
  have hC_eLp : ∀ f : Lp H 2 (volume : Measure V),
      eLpNorm (T f) q ν ≤ C * eLpNorm f q ν := fun f ↦ by
    rw [eLpNorm_withDensity_eq_lintegral_mul hw.1 hp_pos (Lp.aestronglyMeasurable (T f)),
      eLpNorm_withDensity_eq_lintegral_mul hw.1 hp_pos (Lp.aestronglyMeasurable f)]
    exact hC f
  let D : Submodule ℝ (Lp H q ν) :=
    { carrier := {f | MemLp (f : V → H) 2 (volume : Measure V)}
      zero_mem' := (MemLp.zero : MemLp (0 : V → H) 2 volume).ae_eq
        (hvol_ac.ae_eq (Lp.coeFn_zero H q ν)).symm
      add_mem' := fun hf hg ↦ (hf.add hg).ae_eq (hvol_ac.ae_eq (Lp.coeFn_add _ _)).symm
      smul_mem' := fun c _ hf ↦ (hf.const_smul c).ae_eq (hvol_ac.ae_eq (Lp.coeFn_smul c _)).symm }
  let toL2 : D →ₗ[ℝ] Lp H 2 (volume : Measure V) :=
    { toFun := fun f ↦ f.property.toLp (f.val : V → H)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(f + g).property.coeFn_toLp, f.property.coeFn_toLp, g.property.coeFn_toLp,
          hvol_ac.ae_eq (Lp.coeFn_add f.val g.val),
          Lp.coeFn_add (f.property.toLp _) (g.property.toLp _)] with x h1 h2 h3 h4 h5
        exact h1.trans (h4.trans (by simp only [Pi.add_apply, ← h2, ← h3]; exact h5.symm))
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(c • f).property.coeFn_toLp, f.property.coeFn_toLp,
          hvol_ac.ae_eq (Lp.coeFn_smul c f.val),
          Lp.coeFn_smul c (f.property.toLp _)] with x h1 h2 h3 h4
        exact h1.trans (h3.trans (by simp only [Pi.smul_apply, ← h2]; exact h4.symm)) }
  have htoL2_ae : ∀ f : D, (toL2 f : V → H) =ᵐ[ν] (f.val : V → H) := fun f ↦
    hν_ac.ae_eq f.property.coeFn_toLp
  have hmemLp_T : ∀ f : D, MemLp (T (toL2 f)) q ν := fun f ↦
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp_pos)).mpr <|
      (hC_eLp (toL2 f)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        ((Lp.memLp f.val).ae_eq (htoL2_ae f).symm).eLpNorm_lt_top)
  let TD : D →ₗ[ℝ] Lp G q ν :=
    { toFun := fun f ↦ (hmemLp_T f).toLp (T (toL2 f))
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(hmemLp_T (f + g)).coeFn_toLp, (hmemLp_T f).coeFn_toLp,
          (hmemLp_T g).coeFn_toLp, hν_ac.ae_eq (Lp.coeFn_add (T (toL2 f)) (T (toL2 g))),
          Lp.coeFn_add ((hmemLp_T f).toLp _) ((hmemLp_T g).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, map_add, map_add, h4, Pi.add_apply, ← h2, ← h3, h5]; rfl
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(hmemLp_T (c • f)).coeFn_toLp, (hmemLp_T f).coeFn_toLp,
          hν_ac.ae_eq (Lp.coeFn_smul c (T (toL2 f))),
          Lp.coeFn_smul c ((hmemLp_T f).toLp _)] with x h1 h2 h3 h4
        rw [h1, map_smul, map_smul, h3, Pi.smul_apply, ← h2]; exact h4.symm }
  have hTD_norm : ∀ f : D, ‖TD f‖ ≤ (C : ℝ) * ‖(f : Lp H q ν)‖ := fun f ↦ by
    have hfq : MemLp (toL2 f) q ν := (Lp.memLp f.val).ae_eq (htoL2_ae f).symm
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hfq.eLpNorm_ne_top) (hC_eLp (toL2 f))
    change ‖(hmemLp_T f).toLp (T (toL2 f))‖ ≤ (C : ℝ) * ‖(f : Lp H q ν)‖
    rw [Lp.norm_toLp, Lp.norm_def]
    simpa [eLpNorm_congr_ae (htoL2_ae f), ENNReal.toReal_mul] using h
  have hD_dense : Dense (D : Set (Lp H q ν)) := by
    intro g; rw [mem_closure_iff_seq_limit]
    let g₀ := (Lp.aestronglyMeasurable g).mk g
    have hg₀_m := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
    have hg₀_ae : (g : V → H) =ᵐ[ν] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
    let E : ℕ → Set V := fun n ↦ ball (0 : V) (n + 1) ∩ {x | ‖g₀ x‖ ≤ (n + 1 : ℝ)}
    have hEm : ∀ n, MeasurableSet (E n) := fun n ↦
      measurableSet_ball.inter (measurableSet_le hg₀_m.norm.measurable measurable_const)
    have hmem_ν : ∀ n, MemLp ((E n).indicator g₀) q ν := fun n ↦
      ((Lp.memLp g).ae_eq hg₀_ae).indicator (hEm n).nullMeasurableSet
    refine ⟨fun n ↦ (hmem_ν n).toLp ((E n).indicator g₀), fun n ↦ ?_, ?_⟩
    · refine (show MemLp ((E n).indicator g₀) 2 volume by
        rw [memLp_iff_eLpNorm_of_pos (by norm_num),
          eLpNorm_indicator_eq_eLpNorm_restrict (hEm n).nullMeasurableSet]
        exact (eLpNorm_le_of_ae_bound hg₀_m.aestronglyMeasurable.restrict
          ((ae_restrict_mem (hEm n)).mono fun _ hx ↦ hx.2)).trans_lt <| ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by
              rw [Measure.restrict_apply_univ]
              exact ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne))
            ENNReal.ofReal_lt_top).ae_eq (hvol_ac.ae_eq (hmem_ν n).coeFn_toLp).symm
    · refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ g).mpr <|
        TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofReal_ne_top
          (.of_forall fun _ ↦ Lp.aestronglyMeasurable _) (Lp.memLp g) (C := 1)
          (.of_forall fun n ↦ by
            filter_upwards [(hmem_ν n).coeFn_toLp, hg₀_ae] with x h1 h2
            rw [h1, h2, ENNReal.coe_one, one_mul]; by_cases hx : x ∈ E n <;> simp [hx]) ?_
      filter_upwards [ae_all_iff.mpr fun n ↦ (hmem_ν n).coeFn_toLp, hg₀_ae] with x hx hgx
      obtain ⟨N, hN⟩ := exists_nat_gt (max (dist x 0) ‖g₀ x‖)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [hx n, indicator_of_mem (show x ∈ E n from
        ⟨mem_ball.mpr (by linarith [le_max_left (dist x 0) ‖g₀ x‖]),
          by change ‖g₀ x‖ ≤ (n : ℝ) + 1; linarith [le_max_right (dist x 0) ‖g₀ x‖]⟩), ← hgx]
  have hdense_sub : DenseRange (D.subtype) := denseRange_subtypeVal.2 hD_dense
  let S : Lp H q ν →L[ℝ] Lp G q ν := TD.extendOfNorm D.subtype
  refine ⟨C, S, LinearMap.opNorm_extendOfNorm_le hdense_sub C.coe_nonneg
    (fun f ↦ by simpa only [Submodule.coe_subtype] using hTD_norm f), fun f hf ↦ ?_⟩
  have hfD : hf.toLp f ∈ D := (Lp.memLp f).ae_eq (hvol_ac.ae_eq hf.coeFn_toLp).symm
  have hS_eq : S (hf.toLp f) = TD ⟨hf.toLp f, hfD⟩ := LinearMap.extendOfNorm_eq hdense_sub
    ⟨C, fun g ↦ by simpa only [Submodule.coe_subtype] using hTD_norm g⟩ ⟨hf.toLp f, hfD⟩
  have htoL2_eq : toL2 ⟨hf.toLp f, hfD⟩ = f :=
    Lp.ext (hfD.coeFn_toLp.trans (hvol_ac.ae_eq hf.coeFn_toLp))
  rw [hS_eq]
  exact (hmemLp_T ⟨hf.toLp f, hfD⟩).coeFn_toLp.mono fun x hx ↦ by
    dsimp only [TD, LinearMap.coe_mk, AddHom.coe_mk]; rw [hx, htoL2_eq]

/-- **Sharp $A_2$ Weighted Bound for Riesz Transforms**: linear-$[w]_{A_2}$ weighted $L^2(w)$
estimate for `TauCeti.rieszTransform F v`. -/
theorem rieszTransform_weighted_A2_bound
    {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (v : V) :
    ∃ C : ℝ≥0, ∀ (w : V → ℝ≥0∞), IsMuckenhouptWeight (volume : Measure V) 2 w →
      ∀ f : Lp F 2 (volume : Measure V),
        (∫⁻ x, ‖TauCeti.rieszTransform F v f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) ≤
          (C : ℝ≥0∞) * muckenhouptConst (volume : Measure V) 2 w *
            (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) := by
  let := InnerProductSpace.rclikeToReal ℂ F
  exact hytonen_sharp_A2_calderonZygmund ((TauCeti.rieszTransform F v).restrictScalars ℝ)
    (isCalderonZygmundOperator_rieszTransform v)

/-- **Coifman–Fefferman Weighted $A_p$ Bound for Riesz Transforms** (`1 < p < ∞`). -/
theorem rieszTransform_weighted_Lp_bound
    {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (v : V) {p : ℝ} (hp : 1 < p) :
    ∃ N : ℝ≥0 → ℝ≥0, Monotone N ∧
      ∀ (w : V → ℝ≥0∞) (κ : ℝ≥0), IsMuckenhouptWeight (volume : Measure V) p w →
        muckenhouptConst (volume : Measure V) p w ≤ κ →
        ∀ f : Lp F 2 (volume : Measure V),
          (∫⁻ x, ‖TauCeti.rieszTransform F v f x‖ₑ ^ p * w x) ^ (1 / p) ≤
            (N κ : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p * w x) ^ (1 / p) := by
  let := InnerProductSpace.rclikeToReal ℂ F
  exact (isCalderonZygmundOperator_rieszTransform v).exists_weighted_Lp_bound hp

/-- **Power-Weight Boundedness of the Hilbert Transform** (Hardy–Littlewood / Babenko /
Hunt–Muckenhoupt–Wheeden): for `1 < p` and `-1 < α < p - 1`, `hilbertTransform` is bounded on
`L^p(ℝ, |x|^α dx)`. -/
theorem hilbertTransform_weighted_Lp_bound_realPowerWeight {p α : ℝ} (hp : 1 < p)
    (hα_lo : -1 < α) (hα_hi : α < p - 1) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      (∫⁻ x, ‖hilbertTransform f x‖ₑ ^ p * realPowerWeight α x) ^ (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p * realPowerWeight α x) ^ (1 / p) :=
  isCalderonZygmundOperator_hilbertTransform.exists_weighted_Lp_bound_of_isMuckenhouptWeight hp
    (isMuckenhouptWeight_realPowerWeight hp hα_lo hα_hi)

/-- **Two-Sided Weighted $L^p(w)$ Norm Equivalence for the Hilbert Transform**: for every
`1 < p < ∞` and `w ∈ A_p(ℝ)`, `‖H f‖_{L^p(w)}` is equivalent to `‖f‖_{L^p(w)}` via `H ∘ H = -id`. -/
theorem hilbertTransform_weighted_Lp_norm_equiv {p : ℝ} (hp : 1 < p)
    {w : ℝ → ℝ≥0∞} (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) :
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      (c : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p * w x) ^ (1 / p) ≤
        (∫⁻ x, ‖hilbertTransform f x‖ₑ ^ p * w x) ^ (1 / p) ∧
      (∫⁻ x, ‖hilbertTransform f x‖ₑ ^ p * w x) ^ (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p * w x) ^ (1 / p) := by
  obtain ⟨C₀, hC₀⟩ :=
    isCalderonZygmundOperator_hilbertTransform.exists_weighted_Lp_bound_of_isMuckenhouptWeight hp hw
  let C : ℝ≥0 := C₀ + 1
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos zero_le one_pos
  have hC_ub : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      (∫⁻ x, ‖hilbertTransform f x‖ₑ ^ p * w x) ^ (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p * w x) ^ (1 / p) := fun f ↦
    (hC₀ f).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr le_self_add) _)
  refine ⟨C⁻¹, C, inv_pos.mpr hC_pos, fun f ↦ ⟨?_, hC_ub f⟩⟩
  have hHH : hilbertTransform (hilbertTransform f) = -f := by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun L ↦ L f) hilbertTransform_comp_hilbertTransform
  have hstep := hC_ub (hilbertTransform f)
  rw [show ∫⁻ x, ‖hilbertTransform (hilbertTransform f) x‖ₑ ^ p * w x =
        ∫⁻ x, ‖f x‖ₑ ^ p * w x by
      rw [hHH]; exact lintegral_congr_ae <| (Lp.coeFn_neg f).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.neg_apply, eNorm_neg]] at hstep
  exact (mul_le_mul_right hstep _).trans_eq (by
    rw [← mul_assoc, ENNReal.coe_inv hC_pos.ne',
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hC_pos.ne') ENNReal.coe_ne_top, one_mul])

end WeightedExtensionsAndSpecializations

/-! ### 3. standard Lean axioms John–Nirenberg Exponential $A_p$ Weights -/

section ExponentialApWeights

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma johnNirenberg_exp_innerProductSpace :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ≥0, ∀ {b : V → ℝ} {M : ℝ≥0} {σ : ℝ},
      LocallyIntegrable b volume → TauCeti.bmoSeminorm b volume ≤ M → σ * M ≤ A →
      ∀ (x₀ : V) (r : ℝ),
        ∫⁻ x in ball x₀ r,
            ENNReal.ofReal (Real.exp (σ * ‖b x - ⨍ y in ball x₀ r, b y ∂volume‖)) ≤
          C * volume (ball x₀ r) := by
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := (stdOrthonormalBasis ℝ V).repr
  have he_symm_mp : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have hme := e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hball_pre : ∀ (x₀ : V) (r : ℝ), e.symm ⁻¹' ball x₀ r = ball (e x₀) r := fun x₀ r ↦ by
    ext y; simp only [mem_preimage, mem_ball]
    rw [← e.dist_map (e.symm y) x₀, e.apply_symm_apply]
  obtain ⟨A, hA, C, hJN⟩ :=
    TauCeti.exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le_of_bmoSeminorm_le
      (ι := Fin (Module.finrank ℝ V))
  refine ⟨A, hA, C, fun {b M σ} hb hM hσ x₀ r ↦ ?_⟩
  let b' : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) → ℝ := b ∘ e.symm
  have hb'_loc : LocallyIntegrable b' volume := fun y ↦ by
    obtain ⟨U, hU, hUint⟩ := hb (e.symm y)
    exact ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds hU,
      (he_symm_mp.integrableOn_comp_preimage hme).mpr hUint⟩
  have havg_eq : ∀ (c : V) (ρ : ℝ), ⨍ y in ball (e c) ρ, b' y ∂volume =
      ⨍ y in ball c ρ, b y ∂volume := fun c ρ ↦ by
    simp only [setAverage_eq, Measure.real, ← hball_pre c ρ,
      he_symm_mp.measure_preimage measurableSet_ball.nullMeasurableSet]
    congr 1; exact he_symm_mp.setIntegral_preimage_emb hme b (ball c ρ)
  have hb'_bmo : TauCeti.bmoSeminorm b' volume ≤ M := by
    refine TauCeti.bmoSeminorm_le fun y₀ ρ ↦ ?_
    rw [← e.apply_symm_apply y₀, havg_eq (e.symm y₀) ρ, ← hball_pre (e.symm y₀) ρ, setLAverage_eq,
      he_symm_mp.measure_preimage measurableSet_ball.nullMeasurableSet,
      show (∫⁻ z in e.symm ⁻¹' ball (e.symm y₀) ρ,
        ‖b' z - ⨍ y in ball (e.symm y₀) ρ, b y ∂volume‖ₑ) =
        ∫⁻ x in ball (e.symm y₀) ρ, ‖b x - ⨍ y in ball (e.symm y₀) ρ, b y ∂volume‖ₑ from
        he_symm_mp.setLIntegral_comp_preimage_emb hme
          (fun x ↦ ‖b x - ⨍ y in ball (e.symm y₀) ρ, b y ∂volume‖ₑ) (ball (e.symm y₀) ρ),
      ← setLAverage_eq]
    exact (TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b volume (e.symm y₀) ρ).trans hM
  have hres := hJN hb'_loc hb'_bmo hσ (e x₀) r
  rw [havg_eq x₀ r, ← hball_pre x₀ r,
    he_symm_mp.measure_preimage measurableSet_ball.nullMeasurableSet] at hres
  exact (he_symm_mp.setLIntegral_comp_preimage_emb hme
    (fun x ↦ ENNReal.ofReal (Real.exp (σ * ‖b x - ⨍ y in ball x₀ r, b y ∂volume‖)))
    (ball x₀ r)).symm.trans_le hres

/-- **standard Lean axioms John–Nirenberg Exponential $A_p$ Weights**: on any
finite-dimensional real inner
product space `V` and exponent `1 < p`, there exist `A > 0` and `K : ℝ≥0` such that whenever
`b : V → ℝ` is locally integrable with `‖b‖_{BMO} ≤ M` and `|t| * M ≤ A`, the exponential weight
`x ↦ exp (t * b x)` belongs to $A_p(V)$ with characteristic at most `K`. -/
theorem exists_isMuckenhouptWeight_exp_mul_of_bmoSeminorm_le {p : ℝ} (hp : 1 < p) :
    ∃ A : ℝ, 0 < A ∧ ∃ K : ℝ≥0, ∀ {b : V → ℝ} {M : ℝ≥0} {t : ℝ},
      LocallyIntegrable b volume → TauCeti.bmoSeminorm b volume ≤ M → |t| * M ≤ A →
      IsMuckenhouptWeight (volume : Measure V) p (fun x ↦ ENNReal.ofReal (Real.exp (t * b x))) ∧
      muckenhouptConst (volume : Measure V) p
        (fun x ↦ ENNReal.ofReal (Real.exp (t * b x))) ≤ K := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨A₀, hA₀, C₀, hJN⟩ := johnNirenberg_exp_innerProductSpace (V := V)
  let α : ℝ := max 1 (1 / (p - 1)); have hα_pos : 0 < α := zero_lt_one.trans_le (le_max_left _ _)
  let A : ℝ := A₀ / α; have hA : 0 < A := div_pos hA₀ hα_pos
  let K : ℝ≥0 := C₀ * C₀ ^ (p - 1)
  refine ⟨A, hA, K, fun {b M t} hb hM ht ↦ ?_⟩
  let w : V → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (t * b x))
  have hw_meas : AEMeasurable w volume :=
    ((hb.aestronglyMeasurable.aemeasurable.const_mul t).exp).ennreal_ofReal
  have hw_pos : ∀ᵐ x ∂(volume : Measure V), 0 < w x ∧ w x < ∞ :=
    .of_forall fun _ ↦ ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩
  have ht1 : |t| * M ≤ A₀ := ht.trans (div_le_self hA₀.le (le_max_left _ _))
  have ht2 : (|t| / (p - 1)) * M ≤ A₀ := by
    calc (|t| / (p - 1)) * M = |t| * M * (1 / (p - 1)) := by ring
      _ ≤ A * α := mul_le_mul ht (le_max_right 1 (1 / (p - 1))) (by positivity) hA.le
      _ = A₀ := div_mul_cancel₀ A₀ hα_pos.ne'
  have hAp : muckenhouptConst (volume : Measure V) p w ≤ K := by
    refine muckenhouptConst_le_iff.mpr fun x₀ r hr ↦ ?_
    set B := ball x₀ r; set c : ℝ := ⨍ y in B, b y ∂volume
    have hB0 : (volume : Measure V) B ≠ 0 :=
      (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hr⟩).ne'
    have havg : ∀ τ : ℝ, |τ| * M ≤ A₀ →
        ⨍⁻ x in B, ENNReal.ofReal (Real.exp (τ * b x)) ≤
          ENNReal.ofReal (Real.exp (τ * c)) * C₀ := fun τ hτ ↦ by
      rw [setLAverage_eq, ENNReal.div_le_iff hB0 measure_ball_lt_top.ne]
      calc ∫⁻ x in B, ENNReal.ofReal (Real.exp (τ * b x))
          ≤ ∫⁻ x in B, ENNReal.ofReal (Real.exp (τ * c)) *
              ENNReal.ofReal (Real.exp (|τ| * ‖b x - c‖)) := lintegral_mono fun x ↦ by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            rw [show τ * b x = τ * c + τ * (b x - c) by ring, Real.norm_eq_abs, ← abs_mul]
            exact add_le_add_right (le_abs_self _) (τ * c)
        _ ≤ ENNReal.ofReal (Real.exp (τ * c)) * ((C₀ : ℝ≥0∞) * volume B) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr; exact hJN hb hM hτ x₀ r
        _ = ENNReal.ofReal (Real.exp (τ * c)) * C₀ * volume B := by ring
    have h2 : ⨍⁻ x in B, w x ^ (-(1 / (p - 1))) ≤
        ENNReal.ofReal (Real.exp (-(t / (p - 1)) * c)) * C₀ := by
      rw [show (fun x ↦ w x ^ (-(1 / (p - 1)))) =
          fun x ↦ ENNReal.ofReal (Real.exp (-(t / (p - 1)) * b x)) by
        ext x; rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring]
      exact havg (-(t / (p - 1))) (by rwa [abs_neg, abs_div, abs_of_pos hp1])
    calc (⨍⁻ x in B, w x) * (⨍⁻ x in B, w x ^ (-(1 / (p - 1)))) ^ (p - 1)
        ≤ (ENNReal.ofReal (Real.exp (t * c)) * C₀) *
            (ENNReal.ofReal (Real.exp (-(t / (p - 1)) * c)) * C₀) ^ (p - 1) := by
          gcongr; exact havg t ht1
      _ = K := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, mul_mul_mul_comm,
            ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            show t * c + -(t / (p - 1)) * c * (p - 1) = 0 by field_simp [hp1.ne']; ring,
            Real.exp_zero, ENNReal.ofReal_one, one_mul]
          simp [K, ENNReal.coe_rpow_of_nonneg _ hp1.le]
  exact ⟨⟨hw_meas, hw_pos, hAp.trans_lt ENNReal.coe_lt_top⟩, hAp⟩

end ExponentialApWeights

end MeasureTheory

end
