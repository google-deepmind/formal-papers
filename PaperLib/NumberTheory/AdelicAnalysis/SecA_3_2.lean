/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_2.IdeleRestrictedProduct
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact

/-!
# Tamagawa Measures on the Idele Group and Idele Class Group

For a number field $K$, this module formalizes the multiplicative Tamagawa measures on the idele
group $\mathrm{GL}_1(\mathbb{A}_K) = \mathbb{I}_K$, the idele class group
$C_K = \mathbb{I}_K / K^\times$, and the compact norm-one idele class group $C_K^1$, together
with the identification of the global Tamagawa measure $\mu$ on $\mathbb{I}_K$ as the restricted
product $\bigotimes_v \mu_v$ of the local multiplicative Tamagawa measures. All results are proved
under standard Lean axioms.

The global Tamagawa volume constant is
$$V_K = \frac{2^{r_1} (2\pi)^{r_2} h_K R_K}{\lvert d_K \rvert^{1/2} w_K}.$$
The measure $\mu_1$ on $C_K^1$ is the unique Haar measure with total mass $V_K$. Equipping
$\mathbb{R}_{>0}$ with $\mathrm{d}t / t$ yields a canonical Haar measure $\bar{\mu}$ on $C_K$
compatible with every topological splitting $C_K \simeq C_K^1 \times \mathbb{R}_{>0}$, and a
unique Haar measure $\mu$ on $\mathbb{I}_K$ compatible with $\bar{\mu}$ and counting measure on
$K^\times$ via `MeasureTheory.QuotientMeasureEqMeasurePreimage`. Independently, assembling the
restricted product $\bigotimes_v \mu_v$ from the local measures and evaluating it on an explicit
measurable fundamental domain for $K^\times$ in $\mathbb{I}_K$ proves $\mu = \bigotimes_v \mu_v$.

## Main declarations

* `GlobalNumberFields.posRealMulHaar`, `GlobalNumberFields.posRealMulHaar_def`,
  `GlobalNumberFields.map_posRealMulHaar_coe`,
  `GlobalNumberFields.measurePreserving_posRealMulHaar_coe`: the Haar measure $\mathrm{d}t / t$ on
  $\mathbb{R}_{\ge 0}^\times$ and its measure-preserving bridge to `TauCeti.multHaar`.
* `GlobalNumberFields.normOneTamagawa`, `GlobalNumberFields.ideleClassTamagawa`,
  `GlobalNumberFields.ideleTamagawa`: the global Tamagawa measures $\mu_1$, $\bar{\mu}$, and
  $\mu$, with quotient compatibility (`quotientMeasureEqMeasurePreimage_ideleTamagawa`,
  `map_ideleClassNorm_ideleClassTamagawa`), integral unfolding and disintegration
  (`lintegral_ideleTamagawa_eq_lintegral_tsum`, `lintegral_ideleClassTamagawa_eq_iterated`), and
  uniqueness (`eq_normOneTamagawa_of_measure_univ`, `eq_ideleClassTamagawa_of_unitShell`,
  `eq_ideleTamagawa_of_quotientMeasure`).
* `GlobalNumberFields.ideleTamagawa_eq_restrictedProduct`,
  `GlobalNumberFields.ideleTamagawa_box`: identification $\mu = \bigotimes_v \mu_v$ and its
  explicit box factorization.
* `GlobalNumberFields.normOneTamagawa_rat_univ`: concrete evaluation over $\mathbb{Q}$.
-/

public section

open Filter IsDedekindDomain MeasureTheory MeasureTheory.Measure NumberField
  NumberField.InfinitePlace NumberField.Units Set TauCeti.GlobalNumberFields Topology
  TopologicalSpace
open scoped ENNReal Function NNReal NumberField Pointwise Real RestrictedProduct

namespace GlobalNumberFields

open scoped GlobalNumberFields

/-! ### Multiplicative Haar measure $\mathrm{d}t / t$ on $\mathbb{R}_{\ge 0}^\times$ -/

section PosRealMulHaar

private lemma borelSpace_posRealUnits : BorelSpace ℝ≥0ˣ :=
  ⟨by change MeasurableSpace.comap (_root_.Units.val : ℝ≥0ˣ → ℝ≥0) inferInstance = borel ℝ≥0ˣ
      rw [BorelSpace.measurable_eq (α := ℝ≥0), ← borel_comap,
        (_root_.Units.isEmbedding_val₀ (G₀ := ℝ≥0)).eq_induced]⟩

private noncomputable def mkPosRealUnit {r : ℝ} (hr : 0 < r) : ℝ≥0ˣ :=
  _root_.Units.mk0 ⟨r, hr.le⟩ (by intro h; exact hr.ne' (congrArg NNReal.toReal h))

private lemma range_posRealUnits_coe :
    Set.range (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) = Set.Ioi (0 : ℝ) :=
  Set.ext fun _ ↦
    ⟨fun ⟨t, ht⟩ ↦ ht ▸ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero),
      fun hr ↦ ⟨mkPosRealUnit hr, rfl⟩⟩

private lemma isOpenEmbedding_posRealUnits_coe :
    IsOpenEmbedding (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) := by
  refine ⟨NNReal.isEmbedding_coe.comp (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ≥0)).isEmbedding,
    ?_⟩
  rw [range_posRealUnits_coe]
  exact isOpen_Ioi

private lemma secondCountable_posRealUnits : SecondCountableTopology ℝ≥0ˣ :=
  isOpenEmbedding_posRealUnits_coe.isEmbedding.secondCountableTopology

/-- The canonical multiplicative Haar measure $\mathrm{d}t / t$ on $\mathbb{R}_{\ge 0}^\times$,
obtained by pulling back `TauCeti.multHaar` along the open embedding
$t \mapsto ((t : \mathbb{R}_{\ge 0}) : \mathbb{R})$. -/
noncomputable def posRealMulHaar : Measure ℝ≥0ˣ :=
  TauCeti.multHaar.comap (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ))

/-- Definitional expansion of `posRealMulHaar` as the pullback of `TauCeti.multHaar` along the
canonical inclusion `ℝ≥0ˣ → ℝ`. -/
theorem posRealMulHaar_def :
    posRealMulHaar = TauCeti.multHaar.comap (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) := by
  rw [posRealMulHaar]

/-- Pushing `posRealMulHaar` forward along the canonical inclusion `ℝ≥0ˣ → ℝ` recovers
`TauCeti.multHaar`. -/
theorem map_posRealMulHaar_coe :
    posRealMulHaar.map (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) = TauCeti.multHaar := by
  have _hb_pos : BorelSpace ℝ≥0ˣ := borelSpace_posRealUnits
  ext s hs
  rw [Measure.map_apply isOpenEmbedding_posRealUnits_coe.continuous.measurable hs, posRealMulHaar,
    isOpenEmbedding_posRealUnits_coe.measurableEmbedding.comap_apply,
    Set.image_preimage_eq_inter_range, range_posRealUnits_coe]
  have hunion : s = (s ∩ Set.Ioi (0 : ℝ)) ∪ (s ∩ Set.Iic (0 : ℝ)) := by
    ext r
    simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Iic]
    exact ⟨fun hr ↦ (lt_or_ge 0 r).imp (fun h ↦ ⟨hr, h⟩) (fun h ↦ ⟨hr, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (s ∩ Set.Ioi (0 : ℝ)) (s ∩ Set.Iic (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ lt_irrefl (0 : ℝ) (lt_of_lt_of_le h1 h2)
  have hnull : TauCeti.multHaar (s ∩ Set.Iic (0 : ℝ)) = 0 :=
    measure_mono_null Set.inter_subset_right TauCeti.multHaar_Iic_zero
  conv_rhs => rw [hunion]
  rw [measure_union hdisj (hs.inter measurableSet_Iic), hnull, add_zero]

/-- The canonical inclusion `ℝ≥0ˣ → ℝ` is measure-preserving from `posRealMulHaar` to
`TauCeti.multHaar`. -/
theorem measurePreserving_posRealMulHaar_coe :
    MeasurePreserving (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) posRealMulHaar TauCeti.multHaar := by
  have _hb_pos : BorelSpace ℝ≥0ˣ := borelSpace_posRealUnits
  exact ⟨isOpenEmbedding_posRealUnits_coe.continuous.measurable, map_posRealMulHaar_coe⟩

/-- `posRealMulHaar` gives an interval shell `a < t ≤ b` (`0 < a ≤ b`) measure
`log b - log a`. -/
theorem posRealMulHaar_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    posRealMulHaar {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) ∈ Set.Ioc a b} =
      ENNReal.ofReal (Real.log b - Real.log a) := by
  have _hb_pos : BorelSpace ℝ≥0ˣ := borelSpace_posRealUnits
  rw [posRealMulHaar, isOpenEmbedding_posRealUnits_coe.measurableEmbedding.comap_apply,
    show (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) '' {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) ∈ Set.Ioc a b} =
      Set.Ioc a b from Set.ext fun r ↦ ⟨fun ⟨_, ht, h⟩ ↦ h ▸ ht, fun ⟨har, hrb⟩ ↦
        ⟨mkPosRealUnit (ha.trans har), ⟨har, hrb⟩, rfl⟩⟩,
    ← TauCeti.map_volume_exp, Measure.map_apply Real.measurable_exp measurableSet_Ioc,
    show Real.exp ⁻¹' Set.Ioc a b = Set.Ioc (Real.log a) (Real.log b) from Set.ext fun u ↦ by
      simp [Real.log_lt_iff_lt_exp ha, Real.le_log_iff_exp_le (ha.trans_le hab)], Real.volume_Ioc]

/-- `posRealMulHaar` gives the unit shell `1 < t ≤ exp 1` measure `1`. -/
theorem posRealMulHaar_unitShell :
    posRealMulHaar {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)} = 1 := by
  rw [posRealMulHaar_Ioc zero_lt_one (Real.one_le_exp zero_le_one), Real.log_exp, Real.log_one,
    sub_zero, ENNReal.ofReal_one]

/-- `posRealMulHaar` is a multiplicative Haar measure on `ℝ≥0ˣ`. -/
instance instIsHaarMeasurePosRealMulHaar : posRealMulHaar.IsHaarMeasure := by
  have _hb_pos : BorelSpace ℝ≥0ˣ := borelSpace_posRealUnits
  have hopen := isOpenEmbedding_posRealUnits_coe; have hemb := hopen.measurableEmbedding
  refine
    { lt_top_of_isCompact := fun C hC ↦ ?_
      map_mul_left_eq_self := fun c ↦ ?_
      open_pos := fun U hU hUne ↦ ?_ }
  · rw [posRealMulHaar, hemb.comap_apply]
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · simp
    · have hC_img : IsCompact ((fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) '' C) := hC.image hopen.continuous
      obtain ⟨_, ⟨ta, _, rfl⟩, ha_min⟩ := hC_img.exists_isMinOn (hCne.image _) continuousOn_id
      obtain ⟨_, ⟨tb, htb, rfl⟩, hb_max⟩ := hC_img.exists_isMaxOn (hCne.image _) continuousOn_id
      have ha_pos : 0 < ((ta : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ta.ne_zero)
      have hsub_Icc : (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) '' C ⊆
          Set.Icc ((ta : ℝ≥0) : ℝ) ((tb : ℝ≥0) : ℝ) :=
        fun _ hx ↦ ⟨ha_min hx, hb_max hx⟩
      refine lt_of_le_of_lt (measure_mono hsub_Icc) ?_
      have hab : ((ta : ℝ≥0) : ℝ) ≤ ((tb : ℝ≥0) : ℝ) := ha_min ⟨tb, htb, rfl⟩
      rw [TauCeti.multHaar_Icc ha_pos hab]; exact ENNReal.ofReal_lt_top
  · ext E hE; rw [Measure.map_apply (continuous_const_mul c).measurable hE,
      posRealMulHaar, hemb.comap_apply, hemb.comap_apply]
    have hc : 0 < ((c : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr c.ne_zero)
    have hpre : (((c : ℝ≥0) : ℝ) * ·) ⁻¹' ((fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) '' E) =
        (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) '' ((c * ·) ⁻¹' E) := by
      ext r; simp only [mem_preimage, mem_image]; constructor
      · rintro ⟨t, ht, hrt⟩
        have hr0 : 0 < r := by
          have ht0 : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)
          nlinarith
        have hcu : c * mkPosRealUnit hr0 = t := _root_.Units.ext (NNReal.eq (by exact hrt.symm))
        exact ⟨mkPosRealUnit hr0, by simpa [hcu] using ht, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨c * u, hu, rfl⟩
    have hmap := congrArg (fun m ↦ m ((fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) '' E))
      (TauCeti.map_multHaar_mul_left hc)
    rwa [Measure.map_apply (measurable_const_mul _) (hemb.measurableSet_image.mpr hE), hpre] at hmap
  · rw [posRealMulHaar, hemb.comap_apply]
    rcases hUne with ⟨u, hu⟩
    have hu_pos : 0 < ((u : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr u.ne_zero)
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (hopen.isOpenMap _ hU) ((u : ℝ≥0) : ℝ) ⟨u, hu, rfl⟩
    let δ : ℝ := min (ε / 2) (((u : ℝ≥0) : ℝ) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hu_pos)
    have hsub : Set.Icc ((u : ℝ≥0) : ℝ) (((u : ℝ≥0) : ℝ) + δ) ⊆
        (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) '' U := fun r hr ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
      have := min_le_left (ε / 2) (((u : ℝ≥0) : ℝ) / 2); linarith [hr.2]
    intro hzero; have hle0 := measure_mono_null hsub hzero
    rw [TauCeti.multHaar_Icc hu_pos (by linarith)] at hle0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.log_lt_log hu_pos (by linarith)))).ne' hle0

private lemma sigmaFinite_posRealMulHaar : SigmaFinite posRealMulHaar := by
  have _hb_pos : BorelSpace ℝ≥0ˣ := borelSpace_posRealUnits
  have _hsc_pos : SecondCountableTopology ℝ≥0ˣ := secondCountable_posRealUnits
  have _hlc_pos : LocallyCompactSpace ℝ≥0ˣ := isOpenEmbedding_posRealUnits_coe.locallyCompactSpace
  infer_instance

end PosRealMulHaar

/-! ### Global Tamagawa measures on $C_K^1$, $C_K$, and $\mathbb{I}_K$ -/

section GlobalTamagawaMeasures

variable (K : Type*) [Field K] [NumberField K]

namespace IdeleGroup

/-- The idele group of a number field is a Polish space. -/
scoped instance instPolishSpace : PolishSpace (IdeleGroup (𝓞 K) K) := by
  let _ : UniformSpace (IdeleGroup (𝓞 K) K) :=
    IsTopologicalGroup.rightUniformSpace (IdeleGroup (𝓞 K) K)
  have _hug : IsUniformGroup (IdeleGroup (𝓞 K) K) := isUniformGroup_of_commGroup
  have _hcs : CompleteSpace (IdeleGroup (𝓞 K) K) :=
    IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace (IdeleGroup (𝓞 K) K)
  have _hcg1 : (nhds (1 : IdeleGroup (𝓞 K) K)).IsCountablyGenerated := inferInstance
  have _hcgu : (uniformity (IdeleGroup (𝓞 K) K)).IsCountablyGenerated :=
    IsUniformGroup.uniformity_countably_generated
  exact PolishSpace.mk

end IdeleGroup

open scoped IdeleGroup

private lemma borelSpace_normOne_prod_posReal
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] :
    BorelSpace (IdeleClassGroup.normOne K × ℝ≥0ˣ) := by
  have _hb_pos : BorelSpace ℝ≥0ˣ := borelSpace_posRealUnits
  have _hsc_pos : SecondCountableTopology ℝ≥0ˣ := secondCountable_posRealUnits
  exact Prod.borelSpace

/-- The Tamagawa measure $\mu_1$ on the compact norm-one idele class group
`IdeleClassGroup.normOne K`, normalized to have total volume
`NumberField.dedekindZeta_residue K`. -/
noncomputable def normOneTamagawa
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] :
    Measure (IdeleClassGroup.normOne K) :=
  ENNReal.ofReal (NumberField.dedekindZeta_residue K) •
    Measure.haarMeasure (⊤ : PositiveCompacts (IdeleClassGroup.normOne K))

/-- `normOneTamagawa K` is a Haar measure on `IdeleClassGroup.normOne K`. -/
instance instIsHaarMeasureNormOneTamagawa
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] :
    (normOneTamagawa K).IsHaarMeasure :=
  IsHaarMeasure.smul _ (ENNReal.ofReal_pos.mpr (dedekindZeta_residue_pos K)).ne'
    ENNReal.ofReal_ne_top

/-- Total volume of the norm-one idele class group under `normOneTamagawa K`:
$$\mu_1(C_K^1) = \frac{2^{r_1} (2\pi)^{r_2} h_K R_K}{\lvert d_K \rvert^{1/2} w_K}.$$ -/
@[simp]
theorem normOneTamagawa_univ
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] :
    normOneTamagawa K Set.univ = ENNReal.ofReal (NumberField.dedekindZeta_residue K) := by
  rw [normOneTamagawa, _root_.smul_apply, smul_eq_mul, ← PositiveCompacts.coe_top,
    Measure.haarMeasure_self, mul_one]

/-- `normOneTamagawa K` is a finite measure on `IdeleClassGroup.normOne K`. -/
instance instIsFiniteMeasureNormOneTamagawa
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] :
    IsFiniteMeasure (normOneTamagawa K) :=
  ⟨by rw [normOneTamagawa_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Real-valued total volume of the norm-one idele class group under `normOneTamagawa K`. -/
theorem normOneTamagawa_real_univ
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] :
    (normOneTamagawa K).real Set.univ = NumberField.dedekindZeta_residue K := by
  rw [Measure.real, normOneTamagawa_univ,
    ENNReal.toReal_ofReal (dedekindZeta_residue_pos K).le]

/-- Uniqueness of `normOneTamagawa K`: any Haar measure on `IdeleClassGroup.normOne K` with total
mass `ENNReal.ofReal (NumberField.dedekindZeta_residue K)` equals `normOneTamagawa K`. -/
theorem eq_normOneTamagawa_of_measure_univ
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ : Measure (IdeleClassGroup.normOne K)) [μ.IsHaarMeasure]
    (hμ : μ Set.univ = ENNReal.ofReal (NumberField.dedekindZeta_residue K)) :
    μ = normOneTamagawa K := by
  rw [Measure.haarMeasure_unique μ (⊤ : PositiveCompacts (IdeleClassGroup.normOne K)),
    PositiveCompacts.coe_top, hμ]; rfl

/-- Over $\mathbb{Q}$, the norm-one idele class group has Tamagawa measure $1$. -/
theorem normOneTamagawa_rat_univ :
    let _ : MeasurableSpace (IdeleClassGroup.normOne ℚ) := borel (IdeleClassGroup.normOne ℚ)
    have _ : BorelSpace (IdeleClassGroup.normOne ℚ) := ⟨rfl⟩
    normOneTamagawa ℚ Set.univ = 1 := by
  intro _ _; rw [normOneTamagawa_univ, TauCeti.dedekindZeta_residue_rat, ENNReal.ofReal_one]

private lemma isHaarMeasure_normOne_prod_posReal
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] :
    ((normOneTamagawa K).prod posRealMulHaar).IsHaarMeasure := by
  have _hsf : SigmaFinite posRealMulHaar := sigmaFinite_posRealMulHaar
  have _hb_pos : BorelSpace ℝ≥0ˣ := borelSpace_posRealUnits
  have _hsc_pos : SecondCountableTopology ℝ≥0ˣ := secondCountable_posRealUnits
  infer_instance

private noncomputable def ideleClassTamagawaWith
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)]
    (m1 : MeasurableSpace (IdeleClassGroup.normOne K))
    (b1 : BorelSpace (IdeleClassGroup.normOne K)) (w : InfinitePlace K) :
    Measure (IdeleClassGroup (𝓞 K) K) :=
  let _ := m1; let _ := b1
  ((normOneTamagawa K).prod posRealMulHaar).map (normOneProdEquiv w).symm

/-- The Tamagawa measure $\bar{\mu}$ on the idele class group `IdeleClassGroup (𝓞 K) K`,
obtained from `normOneTamagawa K` on $C_K^1$ and `posRealMulHaar` ($\mathrm{d}t/t$) on
$\mathbb{R}_{\ge 0}^\times$ via the splitting `normOneProdEquiv`. -/
noncomputable def ideleClassTamagawa
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)] :
    Measure (IdeleClassGroup (𝓞 K) K) :=
  @ideleClassTamagawaWith K _ _ _ Subtype.instMeasurableSpace inferInstance
    (Classical.arbitrary (InfinitePlace K))

private lemma ideleClassTamagawaWith_eq_of_place
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    (m1 : MeasurableSpace (IdeleClassGroup.normOne K))
    (b1 : BorelSpace (IdeleClassGroup.normOne K)) (w₁ w₂ : InfinitePlace K) :
    ideleClassTamagawaWith K m1 b1 w₁ = ideleClassTamagawaWith K m1 b1 w₂ := by
  let _ := m1; let _ := b1
  have _hbp := borelSpace_normOne_prod_posReal K
  have _hhp := isHaarMeasure_normOne_prod_posReal K
  let I_pos : Set ℝ≥0ˣ := {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) ∈ Set.Icc (1 : ℝ) (Real.exp 1)}
  have hI_comp : IsCompact I_pos :=
    isOpenEmbedding_posRealUnits_coe.isInducing.isCompact_preimage' isCompact_Icc
      fun _ hr ↦ ⟨mkPosRealUnit (zero_lt_one.trans_le hr.1), rfl⟩
  have hI_int : (interior I_pos).Nonempty := by
    have h1lt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hmid_pos : (0 : ℝ) < (1 + Real.exp 1) / 2 := by positivity
    let U : Set ℝ≥0ˣ := {t | ((t : ℝ≥0) : ℝ) ∈ Set.Ioo (1 : ℝ) (Real.exp 1)}
    refine ⟨mkPosRealUnit hmid_pos, interior_maximal (s := I_pos) (t := U)
      (fun _ ht ↦ Set.Ioo_subset_Icc_self ht)
      (isOpen_Ioo.preimage isOpenEmbedding_posRealUnits_coe.continuous) ?_⟩
    change (1 + Real.exp 1) / 2 ∈ Set.Ioo (1 : ℝ) (Real.exp 1)
    exact ⟨by linarith, by linarith⟩
  let K₀ : PositiveCompacts (IdeleClassGroup (𝓞 K) K) :=
    ((⊤ : PositiveCompacts (IdeleClassGroup.normOne K)) ×ˢ ⟨⟨I_pos, hI_comp⟩, hI_int⟩).map
      (normOneProdEquiv w₂).symm (normOneProdEquiv w₂).symm.continuous
      (normOneProdEquiv w₂).symm.isOpenMap
  have heval (w' : InfinitePlace K) : ideleClassTamagawaWith K m1 b1 w' K₀ =
      ENNReal.ofReal (NumberField.dedekindZeta_residue K) * posRealMulHaar I_pos := by
    let e := (normOneProdEquiv w').symm.toHomeomorph.toMeasurableEquiv
    change ((normOneTamagawa K).prod posRealMulHaar).map e (K₀ : Set _) = _
    rw [e.map_apply]
    have hpre : e ⁻¹' (K₀ : Set _) = Set.univ ×ˢ I_pos := by
      ext ⟨u, t⟩
      simp only [K₀, PositiveCompacts.coe_map, PositiveCompacts.coe_prod,
        PositiveCompacts.coe_top, PositiveCompacts.coe_mk, Compacts.coe_mk, mem_preimage,
        mem_image, mem_prod, mem_univ, true_and]
      constructor
      · rintro ⟨⟨u', t'⟩, ht', hEq⟩
        have hnorm := congrArg ideleClassNorm hEq
        change ideleClassNorm ((normOneProdEquiv w₂).symm (u', t')) =
          ideleClassNorm ((normOneProdEquiv w').symm (u, t)) at hnorm
        simp only [normOneProdEquiv_symm_apply, map_mul,
          IdeleClassGroup.mem_normOne_iff.mp u.property,
          IdeleClassGroup.mem_normOne_iff.mp u'.property,
          one_mul, ideleClassNorm_ideleClassNormSection] at hnorm
        rwa [← hnorm]
      · intro ht
        have hmem : e (u, t) * (ideleClassNormSection K w₂ t)⁻¹ ∈ IdeleClassGroup.normOne K := by
          rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv]
          change ideleClassNorm ((normOneProdEquiv w').symm (u, t)) * _ = 1
          rw [normOneProdEquiv_symm_apply, map_mul, IdeleClassGroup.mem_normOne_iff.mp u.property,
            one_mul, ideleClassNorm_ideleClassNormSection, ideleClassNorm_ideleClassNormSection,
            mul_inv_cancel]
        exact ⟨(⟨e (u, t) * (ideleClassNormSection K w₂ t)⁻¹, hmem⟩, t), ht,
          by rw [normOneProdEquiv_symm_apply]; simp⟩
    rw [hpre, Measure.prod_prod, normOneTamagawa_univ]
  have _h1 : (ideleClassTamagawaWith K m1 b1 w₁).IsHaarMeasure :=
    (normOneProdEquiv w₁).symm.toMulEquiv.isHaarMeasure_map _
      (normOneProdEquiv w₁).symm.continuous (normOneProdEquiv w₁).continuous
  have _h2 : (ideleClassTamagawaWith K m1 b1 w₂).IsHaarMeasure :=
    (normOneProdEquiv w₂).symm.toMulEquiv.isHaarMeasure_map _
      (normOneProdEquiv w₂).symm.continuous (normOneProdEquiv w₂).continuous
  calc ideleClassTamagawaWith K m1 b1 w₁ =
        ideleClassTamagawaWith K m1 b1 w₁ K₀ • Measure.haarMeasure K₀ :=
          Measure.haarMeasure_unique _ K₀
    _ = ideleClassTamagawaWith K m1 b1 w₂ K₀ • Measure.haarMeasure K₀ := by
        rw [heval w₁, heval w₂]
    _ = ideleClassTamagawaWith K m1 b1 w₂ := (Measure.haarMeasure_unique _ K₀).symm

/-- **Place-independence of `ideleClassTamagawa K`**: for every infinite place `w`,
`ideleClassTamagawa K` is the pushforward of `(normOneTamagawa K).prod posRealMulHaar` along
`(normOneProdEquiv w).symm`. -/
theorem ideleClassTamagawa_eq_map_normOneProdEquiv
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    [m1 : MeasurableSpace (IdeleClassGroup.normOne K)]
    [b1 : BorelSpace (IdeleClassGroup.normOne K)] (w : InfinitePlace K) :
    ideleClassTamagawa K =
      ((normOneTamagawa K).prod posRealMulHaar).map (normOneProdEquiv w).symm := by
  have hsub : (Subtype.instMeasurableSpace : MeasurableSpace (IdeleClassGroup.normOne K)) = m1 :=
    (@Subtype.borelSpace (IdeleClassGroup (𝓞 K) K) _ _ _ _).measurable_eq.trans
      b1.measurable_eq.symm
  subst hsub
  have hb : (@Subtype.borelSpace (IdeleClassGroup (𝓞 K) K) _ _ _ _ :
      BorelSpace (IdeleClassGroup.normOne K)) = b1 := Subsingleton.elim _ _
  subst hb
  exact ideleClassTamagawaWith_eq_of_place K Subtype.instMeasurableSpace inferInstance
    (Classical.arbitrary (InfinitePlace K)) w

/-- `ideleClassTamagawa K` is a Haar measure on `IdeleClassGroup (𝓞 K) K`. -/
instance instIsHaarMeasureIdeleClassTamagawa
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)] :
    (ideleClassTamagawa K).IsHaarMeasure := by
  have _hbp := borelSpace_normOne_prod_posReal K
  have _hhp := isHaarMeasure_normOne_prod_posReal K
  let w : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  rw [ideleClassTamagawa_eq_map_normOneProdEquiv K w]
  exact (normOneProdEquiv w).symm.toMulEquiv.isHaarMeasure_map _
    (normOneProdEquiv w).symm.continuous (normOneProdEquiv w).continuous

/-- The pushforward of `ideleClassTamagawa K` along the splitting `normOneProdEquiv w` is the
product measure `(normOneTamagawa K).prod posRealMulHaar`. -/
theorem map_normOneProdEquiv_ideleClassTamagawa
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (w : InfinitePlace K) :
    (ideleClassTamagawa K).map (normOneProdEquiv w) =
      (normOneTamagawa K).prod posRealMulHaar := by
  have _hbp := borelSpace_normOne_prod_posReal K
  have hf : Measurable ⇑(normOneProdEquiv w) := (normOneProdEquiv w).continuous.measurable
  have hg : Measurable ⇑(normOneProdEquiv w).symm :=
    (normOneProdEquiv w).symm.continuous.measurable
  rw [ideleClassTamagawa_eq_map_normOneProdEquiv K w, Measure.map_map hf hg]
  change Measure.map ((normOneProdEquiv w : IdeleClassGroup (𝓞 K) K → _) ∘
      (normOneProdEquiv w).symm) ((normOneTamagawa K).prod posRealMulHaar) = _
  rw [show ((normOneProdEquiv w : IdeleClassGroup (𝓞 K) K → _) ∘
      (normOneProdEquiv w).symm) = id from funext fun p ↦ (normOneProdEquiv w).apply_symm_apply p,
    Measure.map_id]

/-- Exact norm-shell volume of `ideleClassTamagawa K`:
$$\bar{\mu}(\{c \in C_K : a < \lVert c \rVert \le b\}) = V_K \cdot (\log b - \log a).$$ -/
theorem ideleClassTamagawa_norm_shell
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ideleClassTamagawa K {c : IdeleClassGroup (𝓞 K) K |
      ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Ioc a b} =
      ENNReal.ofReal (NumberField.dedekindZeta_residue K) *
        ENNReal.ofReal (Real.log b - Real.log a) := by
  have _hbp := borelSpace_normOne_prod_posReal K
  have _hsf := sigmaFinite_posRealMulHaar
  let w : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  let e := (normOneProdEquiv w).symm.toHomeomorph.toMeasurableEquiv
  rw [ideleClassTamagawa_eq_map_normOneProdEquiv K w]
  change ((normOneTamagawa K).prod posRealMulHaar).map e _ = _
  rw [e.map_apply]
  have hpre :
      e ⁻¹' {c : IdeleClassGroup (𝓞 K) K | ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Ioc a b} =
        Set.univ ×ˢ {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) ∈ Set.Ioc a b} := by
    ext ⟨u, t⟩; simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, true_and]
    change ((ideleClassNorm ((normOneProdEquiv w).symm (u, t)) : ℝ≥0) : ℝ) ∈ Set.Ioc a b ↔ _
    rw [normOneProdEquiv_symm_apply, map_mul, IdeleClassGroup.mem_normOne_iff.mp u.property,
      one_mul, ideleClassNorm_ideleClassNormSection]
  rw [hpre, Measure.prod_prod, normOneTamagawa_univ, posRealMulHaar_Ioc ha hab]

/-- Exact unit norm-shell volume of `ideleClassTamagawa K`:
$$\bar{\mu}(\{c \in C_K : 1 < \lVert c \rVert \le e\}) = V_K.$$ -/
theorem ideleClassTamagawa_unitShell
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)] :
    ideleClassTamagawa K {c : IdeleClassGroup (𝓞 K) K |
      ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)} =
      ENNReal.ofReal (NumberField.dedekindZeta_residue K) := by
  rw [ideleClassTamagawa_norm_shell K zero_lt_one (Real.one_le_exp zero_le_one),
    Real.log_exp, Real.log_one, sub_zero, ENNReal.ofReal_one, mul_one]

/-- Quotient integral formula for $1 \to C_K^1 \to C_K \to \mathbb{R}_{>0} \to 1$: integrating any
measurable function $f : C_K \to [0, \infty]$ against `ideleClassTamagawa K` reduces to the
product integral against `(normOneTamagawa K).prod posRealMulHaar`. -/
theorem lintegral_ideleClassTamagawa
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (w : InfinitePlace K) {f : IdeleClassGroup (𝓞 K) K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ c, f c ∂ideleClassTamagawa K =
      ∫⁻ p : IdeleClassGroup.normOne K × ℝ≥0ˣ,
        f ((normOneProdEquiv w).symm p) ∂((normOneTamagawa K).prod posRealMulHaar) := by
  have _hbp := borelSpace_normOne_prod_posReal K
  have hg : Measurable ⇑(normOneProdEquiv w).symm :=
    (normOneProdEquiv w).symm.continuous.measurable
  rw [ideleClassTamagawa_eq_map_normOneProdEquiv K w]
  change ∫⁻ c, f c ∂Measure.map ⇑(normOneProdEquiv w).symm
    ((normOneTamagawa K).prod posRealMulHaar) = _
  rw [lintegral_map hf hg]

/-- **Quotient disintegration formula** for `ideleClassTamagawa K` along the short exact sequence
$1 \to C_K^1 \to C_K \xrightarrow{\lVert\cdot\rVert} \mathbb{R}_{>0} \to 1$:
$$\int_{C_K} f(c)\,\mathrm{d}\bar{\mu}(c)
  = \int_{\mathbb{R}_{>0}} \left(\int_{C_K^1} f(u \cdot s_w(t))\,\mathrm{d}\mu_1(u)\right)
    \frac{\mathrm{d}t}{t}.$$ -/
theorem lintegral_ideleClassTamagawa_eq_iterated
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (w : InfinitePlace K) {f : IdeleClassGroup (𝓞 K) K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ c, f c ∂ideleClassTamagawa K =
      ∫⁻ t : ℝ≥0ˣ,
        (∫⁻ u : IdeleClassGroup.normOne K,
          f ((u : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w t)
            ∂normOneTamagawa K)
        ∂posRealMulHaar := by
  have _hbp := borelSpace_normOne_prod_posReal K
  have _hsf := sigmaFinite_posRealMulHaar
  have hcomp : Measurable fun p : IdeleClassGroup.normOne K × ℝ≥0ˣ ↦
      f ((normOneProdEquiv w).symm p) :=
    hf.comp (normOneProdEquiv w).symm.continuous.measurable
  rw [lintegral_ideleClassTamagawa K w hf, MeasureTheory.lintegral_prod_symm _ hcomp.aemeasurable]
  refine lintegral_congr fun t ↦ lintegral_congr fun u ↦ ?_
  rw [normOneProdEquiv_symm_apply]

/-- **Uniqueness of `ideleClassTamagawa K`**: any Haar measure `μ` on `IdeleClassGroup (𝓞 K) K`
giving the unit norm shell `{c | 1 < ‖c‖ ≤ exp 1}` measure
`ENNReal.ofReal (NumberField.dedekindZeta_residue K)` equals `ideleClassTamagawa K`. -/
theorem eq_ideleClassTamagawa_of_unitShell
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    (μ : Measure (IdeleClassGroup (𝓞 K) K)) [μ.IsHaarMeasure]
    (hμ : μ {c : IdeleClassGroup (𝓞 K) K |
        ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)} =
      ENNReal.ofReal (NumberField.dedekindZeta_residue K)) :
    μ = ideleClassTamagawa K := by
  let S : Set (IdeleClassGroup (𝓞 K) K) :=
    {c | ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)}
  have hS : ideleClassTamagawa K S = ENNReal.ofReal (NumberField.dedekindZeta_residue K) :=
    ideleClassTamagawa_unitShell K
  have hS0 : ideleClassTamagawa K S ≠ 0 := by
    rw [hS]; exact (ENNReal.ofReal_pos.mpr (dedekindZeta_residue_pos K)).ne'
  have hStop : ideleClassTamagawa K S ≠ ∞ := by rw [hS]; exact ENNReal.ofReal_ne_top
  rw [measure_eq_div_smul μ (ideleClassTamagawa K) hS0 hStop, hμ, hS,
    ENNReal.div_self (ENNReal.ofReal_pos.mpr (dedekindZeta_residue_pos K)).ne'
      ENNReal.ofReal_ne_top, one_smul]

/-- **Quotient compatibility along $C_K / C_K^1 \simeq \mathbb{R}_{>0}$**: pushing
`ideleClassTamagawa K` forward along `ideleClassNorm` gives `V_K • posRealMulHaar`. -/
theorem map_ideleClassNorm_ideleClassTamagawa
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)] :
    (ideleClassTamagawa K).map ideleClassNorm =
      ENNReal.ofReal (NumberField.dedekindZeta_residue K) • posRealMulHaar := by
  have _hbp := borelSpace_normOne_prod_posReal K
  have _hb_pos : BorelSpace ℝ≥0ˣ := borelSpace_posRealUnits
  have _hsf := sigmaFinite_posRealMulHaar
  let w : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  have hg : Measurable ⇑(normOneProdEquiv w).symm :=
    (normOneProdEquiv w).symm.continuous.measurable
  have hnorm_eq : (ideleClassNorm (K := K)) ∘ (normOneProdEquiv w).symm = Prod.snd := by
    funext ⟨u, t⟩
    simp [IdeleClassGroup.mem_normOne_iff.mp u.property]
  rw [ideleClassTamagawa_eq_map_normOneProdEquiv K w,
    Measure.map_map continuous_ideleClassNorm.measurable hg,
    hnorm_eq, Measure.map_snd_prod, normOneTamagawa_univ]

private noncomputable def ideleRefHaar
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)] :
    Measure (IdeleGroup (𝓞 K) K) :=
  Measure.haarMeasure (Classical.arbitrary (PositiveCompacts (IdeleGroup (𝓞 K) K)))

private lemma isHaarMeasure_ideleRefHaar
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)] :
    (ideleRefHaar K).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

private lemma ideleRefHaar_unitShell_ne_zero_ne_top
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)] :
    let S := ideleFundamentalDomain K ∩ {x : IdeleGroup (𝓞 K) K |
      ((ideleNorm x : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)}
    ideleRefHaar K S ≠ 0 ∧ ideleRefHaar K S ≠ ∞ := by
  have _hhaar := isHaarMeasure_ideleRefHaar K
  let K₀ : PositiveCompacts (IdeleGroup (𝓞 K) K) := Classical.arbitrary _
  have hK₀_ref0 : ideleRefHaar K K₀ ≠ 0 :=
    (lt_of_lt_of_le (isOpen_interior.measure_pos _ K₀.interior_nonempty)
      (measure_mono interior_subset)).ne'
  have hK₀_rp0 : ideleRestrictedProductTamagawa K K₀ ≠ 0 :=
    (lt_of_lt_of_le (isOpen_interior.measure_pos _ K₀.interior_nonempty)
      (measure_mono interior_subset)).ne'
  have hK₀_reftop : ideleRefHaar K K₀ ≠ ∞ := K₀.isCompact.measure_lt_top.ne
  have hK₀_rptop : ideleRestrictedProductTamagawa K K₀ ≠ ∞ := K₀.isCompact.measure_lt_top.ne
  have hmeas_eq := measure_eq_div_smul (ideleRefHaar K) (ideleRestrictedProductTamagawa K)
    (s := (K₀ : Set (IdeleGroup (𝓞 K) K))) hK₀_rp0 hK₀_rptop
  have heq : ideleRefHaar K (ideleFundamentalDomain K ∩ {x : IdeleGroup (𝓞 K) K |
        ((ideleNorm x : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)}) =
      (ideleRefHaar K K₀ / ideleRestrictedProductTamagawa K K₀) *
        ENNReal.ofReal (NumberField.dedekindZeta_residue K) := by
    conv_lhs => rw [hmeas_eq]
    rw [_root_.smul_apply, smul_eq_mul,
      ideleRestrictedProductTamagawa_ideleFundamentalDomain_unitShell]
  dsimp only; rw [heq]
  exact ⟨mul_ne_zero (ENNReal.div_pos hK₀_ref0 hK₀_rptop).ne'
      (ENNReal.ofReal_pos.mpr (dedekindZeta_residue_pos K)).ne',
    ENNReal.mul_ne_top (ENNReal.div_ne_top hK₀_reftop hK₀_rp0) ENNReal.ofReal_ne_top⟩

/-- The global Tamagawa measure $\mu$ on `IdeleGroup (𝓞 K) K`, defined purely from the quotient
normalization against `ideleClassTamagawa K` and counting measure on $K^\times$ (without reference
to the local Tamagawa measures). -/
noncomputable def ideleTamagawa
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)] :
    Measure (IdeleGroup (𝓞 K) K) :=
  (ENNReal.ofReal (NumberField.dedekindZeta_residue K) /
    ideleRefHaar K
      (ideleFundamentalDomain K ∩ {x : IdeleGroup (𝓞 K) K |
        ((ideleNorm x : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)})) •
    ideleRefHaar K

/-- `ideleTamagawa K` is a Haar measure on `IdeleGroup (𝓞 K) K`. -/
instance instIsHaarMeasureIdeleTamagawa
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)] :
    (ideleTamagawa K).IsHaarMeasure := by
  have _hhaar := isHaarMeasure_ideleRefHaar K
  exact IsHaarMeasure.smul (ideleRefHaar K)
    (ENNReal.div_pos (ENNReal.ofReal_pos.mpr (dedekindZeta_residue_pos K)).ne'
      (ideleRefHaar_unitShell_ne_zero_ne_top K).2).ne'
    (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ideleRefHaar_unitShell_ne_zero_ne_top K).1)

/-- `ideleTamagawa K` gives the unit logarithmic shell in `ideleFundamentalDomain K` measure
`ENNReal.ofReal (NumberField.dedekindZeta_residue K)`. -/
theorem ideleTamagawa_ideleFundamentalDomain_unitShell
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)] :
    ideleTamagawa K
      (ideleFundamentalDomain K ∩ {x : IdeleGroup (𝓞 K) K |
        ((ideleNorm x : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)}) =
      ENNReal.ofReal (NumberField.dedekindZeta_residue K) := by
  rw [ideleTamagawa, _root_.smul_apply, smul_eq_mul,
    ENNReal.div_mul_cancel (ideleRefHaar_unitShell_ne_zero_ne_top K).1
      (ideleRefHaar_unitShell_ne_zero_ne_top K).2]

/-- **Quotient compatibility**: with the quotient measurable structure on
`IdeleClassGroup (𝓞 K) K` (which coincides with its Borel σ-algebra), `ideleTamagawa K` and
`ideleClassTamagawa K` satisfy `MeasureTheory.QuotientMeasureEqMeasurePreimage`. -/
theorem quotientMeasureEqMeasurePreimage_ideleTamagawa
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)] :
    have _ : IsClosed (IdeleGroup.principalSubgroup (𝓞 K) K : Set (IdeleGroup (𝓞 K) K)) :=
      IdeleGroup.isClosed_principalSubgroup K
    QuotientMeasureEqMeasurePreimage (ideleTamagawa K) (ideleClassTamagawa K) := by
  have _hcl := IdeleGroup.isClosed_principalSubgroup K
  have hFD := isFundamentalDomain_ideleFundamentalDomain K (ideleTamagawa K)
  let V : Set (IdeleClassGroup (𝓞 K) K) :=
    {c | ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)}
  have hV_meas : MeasurableSet V := measurableSet_Ioc.preimage
    (NNReal.continuous_coe.comp (_root_.Units.continuous_val.comp
      continuous_ideleClassNorm)).measurable
  have hV_pre :
      (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) ⁻¹' V ∩
        ideleFundamentalDomain K =
      ideleFundamentalDomain K ∩
        {x : IdeleGroup (𝓞 K) K | ((ideleNorm x : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)} := by
    ext x; simp only [Set.mem_inter_iff, mem_preimage, V, mem_ofPred_eq, ideleClassNorm_mk]
    exact and_comm
  refine Measure.IsMulLeftInvariant.quotientMeasureEqMeasurePreimage_of_set
    (ν := ideleTamagawa K) (μ := ideleClassTamagawa K) hFD hV_meas ?_ ?_ ?_
  · rw [ideleClassTamagawa_unitShell K]
    exact (ENNReal.ofReal_pos.mpr (dedekindZeta_residue_pos K)).ne'
  · rw [hV_pre, ideleClassTamagawa_unitShell K, ideleTamagawa_ideleFundamentalDomain_unitShell K]
  · rw [ideleClassTamagawa_unitShell K]; exact ENNReal.ofReal_ne_top

/-- **Uniqueness of `ideleTamagawa K`**: any Haar measure `ν` on `IdeleGroup (𝓞 K) K` satisfying
`QuotientMeasureEqMeasurePreimage ν (ideleClassTamagawa K)` equals `ideleTamagawa K`. -/
theorem eq_ideleTamagawa_of_quotientMeasure
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]
    (ν : Measure (IdeleGroup (𝓞 K) K)) [ν.IsHaarMeasure]
    (hquot :
      have _ : IsClosed (IdeleGroup.principalSubgroup (𝓞 K) K : Set (IdeleGroup (𝓞 K) K)) :=
        IdeleGroup.isClosed_principalSubgroup K
      QuotientMeasureEqMeasurePreimage ν (ideleClassTamagawa K)) :
    ν = ideleTamagawa K := by
  have _hcl := IdeleGroup.isClosed_principalSubgroup K
  have _hq : QuotientMeasureEqMeasurePreimage ν (ideleClassTamagawa K) := hquot
  let S : Set (IdeleGroup (𝓞 K) K) := ideleFundamentalDomain K ∩
    {x : IdeleGroup (𝓞 K) K | ((ideleNorm x : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)}
  let V : Set (IdeleClassGroup (𝓞 K) K) :=
    {c | ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)}
  have hV_meas : MeasurableSet V := measurableSet_Ioc.preimage
    (NNReal.continuous_coe.comp (_root_.Units.continuous_val.comp
      continuous_ideleClassNorm)).measurable
  have hV_pre :
      (Quotient.mk (MulAction.orbitRel (IdeleGroup.principalSubgroup (𝓞 K) K).op
        (IdeleGroup (𝓞 K) K))) ⁻¹' V ∩ ideleFundamentalDomain K = S := by
    ext x
    change ((ideleClassNorm (x : IdeleClassGroup (𝓞 K) K) : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1) ∧
      x ∈ ideleFundamentalDomain K ↔
      x ∈ ideleFundamentalDomain K ∧ ((ideleNorm x : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)
    rw [ideleClassNorm_mk]; exact and_comm
  have hν_S : ν S = ENNReal.ofReal (NumberField.dedekindZeta_residue K) := by
    have h := (isFundamentalDomain_ideleFundamentalDomain K ν).projection_respects_measure_apply
      (ideleClassTamagawa K) hV_meas
    rw [hV_pre, ideleClassTamagawa_unitShell K] at h; exact h.symm
  have hμ_S := ideleTamagawa_ideleFundamentalDomain_unitShell K
  have hS0 : ideleTamagawa K S ≠ 0 := by
    rw [hμ_S]; exact (ENNReal.ofReal_pos.mpr (dedekindZeta_residue_pos K)).ne'
  have hStop : ideleTamagawa K S ≠ ∞ := by rw [hμ_S]; exact ENNReal.ofReal_ne_top
  rw [measure_eq_div_smul ν (ideleTamagawa K) hS0 hStop, hν_S, hμ_S,
    ENNReal.div_self (ENNReal.ofReal_pos.mpr (dedekindZeta_residue_pos K)).ne'
      ENNReal.ofReal_ne_top, one_smul]

/-- **Fundamental-domain integral identity**: integrating a measurable function on
`IdeleClassGroup (𝓞 K) K` against `ideleClassTamagawa K` equals integrating its lift over
`ideleFundamentalDomain K` against `ideleTamagawa K`. -/
theorem lintegral_ideleClassTamagawa_eq_setLIntegral_ideleFundamentalDomain
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]
    [mC : MeasurableSpace (IdeleClassGroup (𝓞 K) K)]
    [bC : BorelSpace (IdeleClassGroup (𝓞 K) K)]
    {g : IdeleClassGroup (𝓞 K) K → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ c, g c ∂ideleClassTamagawa K =
      ∫⁻ x in ideleFundamentalDomain K, g (x : IdeleClassGroup (𝓞 K) K) ∂ideleTamagawa K := by
  have _hcl := IdeleGroup.isClosed_principalSubgroup K
  have hm : mC = QuotientGroup.measurableSpace (IdeleGroup.principalSubgroup (𝓞 K) K) :=
    bC.measurable_eq.trans (QuotientGroup.borelSpace.measurable_eq).symm
  subst hm
  have _hq := quotientMeasureEqMeasurePreimage_ideleTamagawa K
  rw [← (measurePreserving_quotientGroup_mk_of_QuotientMeasureEqMeasurePreimage
    (ideleTamagawa K) (isFundamentalDomain_ideleFundamentalDomain K (ideleTamagawa K))
    (ideleClassTamagawa K)).map_eq, lintegral_map hg QuotientGroup.measurable_coe]

/-- **Counting-measure quotient integral formula (unfolding)**: for every measurable
$f : \mathbb{I}_K \to [0, \infty]$,
$$\int_{\mathbb{I}_K} f(x)\,\mathrm{d}\mu(x)
  = \int_{C_K} \left(\sum_{\gamma \in K^\times} f(\tilde{c} \cdot \gamma)\right)
    \mathrm{d}\bar{\mu}(c).$$ -/
theorem lintegral_ideleTamagawa_eq_lintegral_tsum
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]
    [mC : MeasurableSpace (IdeleClassGroup (𝓞 K) K)]
    [bC : BorelSpace (IdeleClassGroup (𝓞 K) K)]
    {f : IdeleGroup (𝓞 K) K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂ideleTamagawa K =
      ∫⁻ c, (∑' γ : IdeleGroup.principalSubgroup (𝓞 K) K, f (Quotient.out c * γ))
        ∂ideleClassTamagawa K := by
  have _hcl := IdeleGroup.isClosed_principalSubgroup K
  have hm : mC = QuotientGroup.measurableSpace (IdeleGroup.principalSubgroup (𝓞 K) K) :=
    bC.measurable_eq.trans (QuotientGroup.borelSpace.measurable_eq).symm
  subst hm
  have hsum_inv (x : IdeleGroup (𝓞 K) K) :
      (∑' γ : IdeleGroup.principalSubgroup (𝓞 K) K,
          f (Quotient.out (x : IdeleClassGroup (𝓞 K) K) * γ)) =
        ∑' γ : IdeleGroup.principalSubgroup (𝓞 K) K, f (x * γ) := by
    let δ : IdeleGroup.principalSubgroup (𝓞 K) K :=
      ⟨_, QuotientGroup.eq.mp (Quotient.out_eq (x : IdeleClassGroup (𝓞 K) K))⟩
    refine ((Equiv.mulLeft δ).tsum_eq (fun γ : IdeleGroup.principalSubgroup (𝓞 K) K ↦
      f (Quotient.out (x : IdeleClassGroup (𝓞 K) K) * γ))).symm.trans (tsum_congr fun γ ↦ ?_)
    change f (Quotient.out (x : IdeleClassGroup (𝓞 K) K) *
      ((Quotient.out (x : IdeleClassGroup (𝓞 K) K))⁻¹ * x * γ)) = f (x * γ)
    rw [← mul_assoc, mul_inv_cancel_left]
  have hmeas_sum : Measurable (fun c : IdeleClassGroup (𝓞 K) K ↦
      ∑' γ : IdeleGroup.principalSubgroup (𝓞 K) K, f (Quotient.out c * γ)) := by
    rw [QuotientGroup.measurable_from_quotient,
      show ((fun c : IdeleClassGroup (𝓞 K) K ↦
          ∑' γ : IdeleGroup.principalSubgroup (𝓞 K) K, f (Quotient.out c * γ)) ∘
          ((↑) : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K)) =
          fun x ↦ ∑' γ : IdeleGroup.principalSubgroup (𝓞 K) K, f (x * γ) from funext hsum_inv]
    exact Measurable.tsum fun γ ↦
      hf.comp (continuous_mul_const (γ : IdeleGroup (𝓞 K) K)).measurable
  rw [lintegral_ideleClassTamagawa_eq_setLIntegral_ideleFundamentalDomain K hmeas_sum]
  simp_rw [hsum_inv]
  rw [(isFundamentalDomain_ideleFundamentalDomain K (ideleTamagawa K)).lintegral_eq_tsum'' f,
    ← lintegral_tsum (μ := (ideleTamagawa K).restrict (ideleFundamentalDomain K))
      (f := fun (g : (IdeleGroup.principalSubgroup (𝓞 K) K).op) (x : IdeleGroup (𝓞 K) K) ↦
        f (g • x))
      (fun g ↦ (hf.comp (continuous_mul_const g.val.unop).measurable).aemeasurable)]
  exact setLIntegral_congr_fun (measurableSet_ideleFundamentalDomain K) fun x _ ↦
    (((IdeleGroup.principalSubgroup (𝓞 K) K).equivOp).tsum_eq
      (fun γ : (IdeleGroup.principalSubgroup (𝓞 K) K).op ↦ f (γ • x))).symm

/-- **Product formula for the global Tamagawa measure**: the global Tamagawa measure $\mu$ on
$\mathrm{GL}_1(\mathbb{A}_K)$ equals the restricted product $\bigotimes_v \mu_v$ of the local
multiplicative Tamagawa measures. -/
theorem ideleTamagawa_eq_restrictedProduct
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)] :
    ideleTamagawa K = ideleRestrictedProductTamagawa K := by
  let S : Set (IdeleGroup (𝓞 K) K) := ideleFundamentalDomain K ∩
    {x : IdeleGroup (𝓞 K) K | ((ideleNorm x : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)}
  have hμ_S := ideleTamagawa_ideleFundamentalDomain_unitShell K
  have hρ_S :
      ideleRestrictedProductTamagawa K S = ENNReal.ofReal (NumberField.dedekindZeta_residue K) :=
    ideleRestrictedProductTamagawa_ideleFundamentalDomain_unitShell
  have hS0 : ideleRestrictedProductTamagawa K S ≠ 0 := by
    rw [hρ_S]; exact (ENNReal.ofReal_pos.mpr (dedekindZeta_residue_pos K)).ne'
  have hStop : ideleRestrictedProductTamagawa K S ≠ ∞ := by rw [hρ_S]; exact ENNReal.ofReal_ne_top
  rw [measure_eq_div_smul (ideleTamagawa K) (ideleRestrictedProductTamagawa K) hS0 hStop,
    hμ_S, hρ_S, ENNReal.div_self (ENNReal.ofReal_pos.mpr (dedekindZeta_residue_pos K)).ne'
      ENNReal.ofReal_ne_top, one_smul]

/-- **Explicit box-evaluation formula for the global Tamagawa measure `ideleTamagawa K`**: on any
adelic box cut out by sets `A_inf w` at the infinite places and `E_fin v` at the finite places with
`E_fin v = 𝒪_vˣ` outside a finite set `S`, the global Tamagawa measure factors into the product of
the local multiplicative Tamagawa measures. -/
theorem ideleTamagawa_box
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]
    [∀ w : InfinitePlace K, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace K, BorelSpace w.Completion]
    [∀ w : InfinitePlace K, MeasurableSpace w.Completionˣ]
    [∀ w : InfinitePlace K, BorelSpace w.Completionˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (A_inf : ∀ w : InfinitePlace K, Set w.Completionˣ)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (E_fin : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ)
    (hEout : ∀ v ∉ S, E_fin v = ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
      Set (v.adicCompletion K)ˣ)) :
    ideleTamagawa K
      {x : IdeleGroup (𝓞 K) K | (∀ w, w.ideleInfiniteCoord x ∈ A_inf w) ∧
        (∀ v, v.ideleFiniteCoord x ∈ E_fin v)} =
      (∏ w : InfinitePlace K, localInfMulTamagawa w (A_inf w)) *
        (∏ v ∈ S, localFiniteMulTamagawa v (E_fin v)) *
        ∏ᶠ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
          localFiniteMulTamagawa v.val
            ((Submonoid.ofClass (v.val.adicCompletionIntegers K)).units :
              Set (v.val.adicCompletion K)ˣ) := by
  rw [ideleTamagawa_eq_restrictedProduct K]
  exact ideleRestrictedProductTamagawa_box K A_inf S E_fin hEout

end GlobalTamagawaMeasures

end GlobalNumberFields
