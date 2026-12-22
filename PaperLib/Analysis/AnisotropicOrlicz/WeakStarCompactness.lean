module

public import PaperLib.Analysis.AnisotropicOrlicz.Separability

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.Normed.Module.WeakDual.Metric

/-!
# Sequential Weak-Star Compactness in Dual Anisotropic Orlicz Spaces

Sequential weak-star compactness of norm-bounded sequences in
`AnisoOrliczSpace E (realGConj φ) (volume.restrict (Set.Ioo 0 T))` via weak-star metrizability of
dual closed balls of the separable finite-element predual `anisoOrliczFiniteSubmodule E φ` and
vector-measure Radon–Nikodym representation.

## Main declarations

* `MeasureTheory.exists_anisoOrlicz_realGConj_rep_strongDual_Ioo`,
  `MeasureTheory.exists_subseq_weakStar_tendsto_anisoOrlicz_Ioo`.

## References

* Stefania M. Demaria, Fernando D. Mazzone, *Existence of periodic solutions for Hamiltonian
  inclusion systems using Clarke duality*, arXiv:2608.19289 (2026) (source licensed under CC BY
  4.0).
-/

open Bornology Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

public noncomputable section

section WeakStarCompactness

private lemma anisoModular_indicator_le_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} (hφ : IsRealGFunction φ) (A : Set ℝ) (u : ℝ → E)
    (μ : Measure ℝ) : anisoModular φ (A.indicator u) μ ≤ anisoModular φ u μ := by
  rw [anisoModular_apply, anisoModular_apply]
  refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx, hφ.map_zero, hφ.nonneg]

private lemma eventuallyEq_finsetSum {α β ι : Type*} [MeasurableSpace α] [AddCommMonoid β]
    {μ : Measure α} {s : Finset ι} {f g : ι → α → β}
    (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private def indFiniteSubmodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} [Fact (IsRealGFunction φ)] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {A : Set ℝ} (hA : MeasurableSet A) (v : E) : anisoOrliczFiniteSubmodule E φ μ :=
  ⟨AnisoOrliczSpace.indicatorConst (φ := φ) (μ := μ) hA (measure_ne_top μ A) v,
    mem_anisoOrliczFiniteSubmodule_of_memLp_top
      ((memLp_top_of_bound (aestronglyMeasurable_const.indicator hA) ‖v‖
        (Eventually.of_forall fun t ↦ by
          by_cases ht : t ∈ A
          · simp [indicator_of_mem ht]
          · simp [indicator_of_notMem ht])).ae_eq
        (AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) hA
          (measure_ne_top μ A) v).symm)⟩

private lemma indFiniteSubmodule_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} [Fact (IsRealGFunction φ)] {μ : Measure ℝ}
    [IsFiniteMeasure μ] {A : Set ℝ} (hA : MeasurableSet A) (v₁ v₂ : E) :
    indFiniteSubmodule (φ := φ) (μ := μ) hA (v₁ + v₂) =
      indFiniteSubmodule hA v₁ + indFiniteSubmodule hA v₂ := by
  ext1
  refine AnisoOrliczSpace.ext ?_
  filter_upwards [AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) hA
      (measure_ne_top μ A) (v₁ + v₂),
    AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) hA (measure_ne_top μ A) v₁,
    AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) hA (measure_ne_top μ A) v₂,
    AnisoOrliczSpace.coeFn_add
      (AnisoOrliczSpace.indicatorConst (φ := φ) (μ := μ) hA (measure_ne_top μ A) v₁)
      (AnisoOrliczSpace.indicatorConst (φ := φ) (μ := μ) hA (measure_ne_top μ A) v₂)] with
    t h12 h1 h2 hadd
  change (indFiniteSubmodule (φ := φ) (μ := μ) hA (v₁ + v₂)).val t =
    (AnisoOrliczSpace.indicatorConst (φ := φ) (μ := μ) hA (measure_ne_top μ A) v₁ +
      AnisoOrliczSpace.indicatorConst (φ := φ) (μ := μ) hA (measure_ne_top μ A) v₂) t
  dsimp only [indFiniteSubmodule]
  simp only [Pi.add_apply] at hadd
  rw [h12, hadd, h1, h2]
  by_cases ht : t ∈ A <;> simp [ht]

private lemma indFiniteSubmodule_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} [Fact (IsRealGFunction φ)] {μ : Measure ℝ}
    [IsFiniteMeasure μ] {A : Set ℝ} (hA : MeasurableSet A) (c : ℝ) (v : E) :
    indFiniteSubmodule (φ := φ) (μ := μ) hA (c • v) = c • indFiniteSubmodule hA v := by
  ext1
  refine AnisoOrliczSpace.ext ?_
  filter_upwards [AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) hA
      (measure_ne_top μ A) (c • v),
    AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) hA (measure_ne_top μ A) v,
    AnisoOrliczSpace.coeFn_smul c
      (AnisoOrliczSpace.indicatorConst (φ := φ) (μ := μ) hA (measure_ne_top μ A) v)] with
    t hcv hv hsmul
  change (indFiniteSubmodule (φ := φ) (μ := μ) hA (c • v)).val t =
    (c • AnisoOrliczSpace.indicatorConst (φ := φ) (μ := μ) hA (measure_ne_top μ A) v) t
  dsimp only [indFiniteSubmodule]
  simp only [Pi.smul_apply] at hsmul
  rw [hcv, hsmul, hv]
  by_cases ht : t ∈ A <;> simp [ht]

private lemma indFiniteSubmodule_norm_le_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)] {μ : Measure ℝ}
    [IsFiniteMeasure μ] {A : Set ℝ} (hA : MeasurableSet A) (v : E) :
    ‖indFiniteSubmodule (φ := φ) (μ := μ) hA v‖ ≤
      ‖indFiniteSubmodule (φ := φ) (μ := μ) MeasurableSet.univ v‖ := by
  change ‖(indFiniteSubmodule (φ := φ) (μ := μ) hA v).val‖ ≤
    ‖(indFiniteSubmodule (φ := φ) (μ := μ) MeasurableSet.univ v).val‖
  rw [AnisoOrliczSpace.norm_def, AnisoOrliczSpace.norm_def, anisoLuxemburgNorm_apply,
    anisoLuxemburgNorm_apply]
  refine ENNReal.toReal_mono (AnisoOrliczSpace.eLuxemburgNorm_ne_top _) ?_
  rw [anisoELuxemburgNorm_apply, anisoELuxemburgNorm_apply]
  refine iInf₂_mono fun r hr ↦ iInf_mono' fun hmod ↦ ⟨?_, le_rfl⟩
  have hcongr_A :
      (fun t ↦ (r : ℝ)⁻¹ •
        ((indFiniteSubmodule (φ := φ) (μ := μ) hA v).val : ℝ → E) t) =ᵐ[μ]
      A.indicator (fun _ ↦ (r : ℝ)⁻¹ • v) :=
    (AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) hA (measure_ne_top μ A) v).mono
      fun t ht ↦ by dsimp only [indFiniteSubmodule]; rw [ht]; by_cases htA : t ∈ A <;> simp [htA]
  have hcongr_U :
      (fun t ↦ (r : ℝ)⁻¹ •
        ((indFiniteSubmodule (φ := φ) (μ := μ) MeasurableSet.univ v).val : ℝ → E) t) =ᵐ[μ]
      fun _ ↦ (r : ℝ)⁻¹ • v :=
    (AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) MeasurableSet.univ
      (measure_ne_top μ Set.univ) v).mono fun t ht ↦ by
        dsimp only [indFiniteSubmodule]; rw [ht]; simp
  rw [anisoModular_congr_ae hcongr_A]
  rw [anisoModular_congr_ae hcongr_U] at hmod
  exact (anisoModular_indicator_le_left hφ.out A _ μ).trans hmod

private lemma indFiniteSubmodule_norm_tend {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)] {μ : Measure ℝ}
    [IsFiniteMeasure μ] {F : ℕ → Set ℝ} (hF_meas : ∀ n, MeasurableSet (F n))
    (hF_anti : Antitone F) (hF_inter : (⋂ n, F n) = ∅) (v : E) :
    Tendsto (fun n ↦ ‖indFiniteSubmodule (φ := φ) (μ := μ) (hF_meas n) v‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hμ_tend : Tendsto (fun n ↦ μ (F n)) atTop (𝓝 0) := by
    have h0 : μ (⋂ n, F n) = 0 := by simp [hF_inter]
    rw [← h0]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hF_meas n).nullMeasurableSet) hF_anti
      ⟨0, measure_ne_top μ (F 0)⟩
  have hmul_tend : Tendsto (fun n ↦ ENNReal.ofReal (φ (r⁻¹ • v)) * μ (F n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hμ_tend (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmul_tend.eventually (Iio_mem_nhds zero_lt_one))
  refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hcongr :
      (fun t ↦ r⁻¹ • ((indFiniteSubmodule (φ := φ) (μ := μ) (hF_meas n) v).val : ℝ → E) t) =ᵐ[μ]
      (F n).indicator (fun _ ↦ r⁻¹ • v) :=
    (AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) (hF_meas n)
      (measure_ne_top μ (F n)) v).mono fun t ht ↦ by
        dsimp only [indFiniteSubmodule]; rw [ht]; by_cases htF : t ∈ F n <;> simp [htF]
  have hmod : anisoModular φ
      (fun t ↦ r⁻¹ •
        ((indFiniteSubmodule (φ := φ) (μ := μ) (hF_meas n) v).val : ℝ → E) t) μ ≤ 1 := by
    rw [anisoModular_congr_ae hcongr, anisoModular_apply]
    calc ∫⁻ t, ENNReal.ofReal (φ ((F n).indicator (fun _ ↦ r⁻¹ • v) t)) ∂μ
        = ∫⁻ t, (F n).indicator (fun _ ↦ ENNReal.ofReal (φ (r⁻¹ • v))) t ∂μ :=
          lintegral_congr fun t ↦ by by_cases htF : t ∈ F n <;> simp [htF, hφ.out.map_zero]
      _ = ENNReal.ofReal (φ (r⁻¹ • v)) * μ (F n) := by
          rw [lintegral_indicator (hF_meas n), setLIntegral_const]
      _ ≤ 1 := (hN n hn).le
  have he : anisoELuxemburgNorm φ
      ((indFiniteSubmodule (φ := φ) (μ := μ) (hF_meas n) v).val : ℝ → E) μ ≤
      ENNReal.ofReal r :=
    (anisoELuxemburgNorm_le_ofReal_iff hφ.out (AnisoOrliczSpace.aestronglyMeasurable _) hr).2 hmod
  have hnorm_le : ‖indFiniteSubmodule (φ := φ) (μ := μ) (hF_meas n) v‖ ≤ r := by
    change ‖(indFiniteSubmodule (φ := φ) (μ := μ) (hF_meas n) v).val‖ ≤ r
    rw [AnisoOrliczSpace.norm_def, anisoLuxemburgNorm_apply]
    simpa [hr.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  linarith [show r < ε by dsimp [r]; linarith]

/-- **Radon–Nikodym representation of bounded functionals on `E^φ(0, T)`**: every continuous
linear functional `Λ : StrongDual ℝ (anisoOrliczFiniteSubmodule E φ (volume.restrict (Ioo 0 T)))`
is represented by some `w₀ ∈ AnisoOrliczSpace E (realGConj φ) (volume.restrict (Ioo 0 T))` with
`‖w₀‖ ≤ ‖Λ‖` and `Λ ⟨g, hg⟩ = ∫ t in Set.Ioo 0 T, ⟪w₀ t, g t⟫_ℝ` for all `g ∈ E^φ(0, T)`. -/
theorem exists_anisoOrlicz_realGConj_rep_strongDual_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} {T : ℝ}
    (hφ : IsRealGFunction φ) (hφ_conj : IsRealGFunction (realGConj φ))
    [Fact (IsRealGFunction φ)] [Fact (IsRealGFunction (realGConj φ))]
    (Λ : StrongDual ℝ (anisoOrliczFiniteSubmodule E φ (volume.restrict (Set.Ioo 0 T)))) :
    ∃ w₀ : AnisoOrliczSpace E (realGConj φ) (volume.restrict (Set.Ioo 0 T)),
      ‖w₀‖ ≤ ‖Λ‖ ∧
      ∀ (g : AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T)))
        (hg : g ∈ anisoOrliczFiniteSubmodule E φ (volume.restrict (Set.Ioo 0 T))),
        Λ ⟨g, hg⟩ = ∫ t in Set.Ioo 0 T, ⟪w₀ t, g t⟫_ℝ := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hfin : ∀ y : E, gConj (fun z ↦ (φ z : EReal)) y ≠ ⊤ :=
    gConj_ne_top_of_isRealGFunction_realGConj hφ hφ_conj
  let X := anisoOrliczFiniteSubmodule E φ μ
  let b := stdOrthonormalBasis ℝ E
  let s : Fin (Module.finrank ℝ E) → SignedMeasure ℝ := fun i ↦
    { measureOf' := fun A ↦ if hA : MeasurableSet A then Λ (indFiniteSubmodule hA (b i)) else 0
      empty' := by
        simp only [MeasurableSet.empty, ↓reduceDIte]
        have h0 : indFiniteSubmodule (φ := φ) (μ := μ) MeasurableSet.empty (b i) = 0 := by
          ext1; refine AnisoOrliczSpace.ext ?_
          filter_upwards [AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ)
              MeasurableSet.empty (measure_ne_top μ ∅) (b i),
            (AnisoOrliczSpace.coeFn_zero :
              ((0 : AnisoOrliczSpace E φ μ) : ℝ → E) =ᵐ[μ] 0)] with t ht h0t
          change (indFiniteSubmodule (φ := φ) (μ := μ) MeasurableSet.empty (b i)).val t =
            ((0 : X).val : ℝ → E) t
          rw [Submodule.coe_zero, h0t]
          dsimp only [indFiniteSubmodule]
          rw [ht]
          simp
        rw [h0, map_zero]
      not_measurable' := fun _ hA ↦ dite_eq_right hA
      m_iUnion' := fun f hf_meas hf_disj ↦ by
        simp only [MeasurableSet.iUnion hf_meas, ↓reduceDIte]
        have hdt : ∀ n,
            (if h : MeasurableSet (f n) then Λ (indFiniteSubmodule h (b i)) else 0) =
              Λ (indFiniteSubmodule (hf_meas n) (b i)) := fun n ↦
          dite_eq_left (hf_meas n)
        simp_rw [hdt]
        have hpart_eq : ∀ (F : Finset ℕ) (hF_meas : MeasurableSet (⋃ n ∈ F, f n)),
            ∑ n ∈ F, indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i) =
              indFiniteSubmodule (φ := φ) (μ := μ) hF_meas (b i) := by
          intro F hF_meas
          ext1; refine AnisoOrliczSpace.ext ?_
          have hsum_ae := AnisoOrliczSpace.coeFn_finsetSum F
            (fun n ↦ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i)).val)
          have hall_ae : ∀ n ∈ F,
              ((indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i)).val : ℝ → E) =ᵐ[μ]
                (f n).indicator (fun _ ↦ b i) := fun n _ ↦
            AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) (hf_meas n)
              (measure_ne_top μ _) (b i)
          have hall_sum := eventuallyEq_finsetSum hall_ae
          filter_upwards [hsum_ae, hall_sum,
            AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) hF_meas
              (measure_ne_top μ _) (b i)] with t hsum hf_sum hF_t
          change (∑ n ∈ F, indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i)).val t =
            (indFiniteSubmodule (φ := φ) (μ := μ) hF_meas (b i)).val t
          rw [Submodule.coe_sum, hsum, hf_sum, Finset.sum_apply]
          dsimp only [indFiniteSubmodule]
          rw [hF_t]
          by_cases htU : t ∈ ⋃ n ∈ F, f n
          · rw [indicator_of_mem htU]
            simp only [Set.mem_iUnion, exists_prop] at htU
            obtain ⟨n₀, hn₀F, htn₀⟩ := htU
            rw [Finset.sum_eq_single n₀]
            · simp [indicator_of_mem htn₀]
            · intro n _ hne
              have hnot : t ∉ f n := fun htn ↦ Set.disjoint_left.1 (hf_disj hne) htn htn₀
              simp [indicator_of_notMem hnot]
            · intro hnot; exact False.elim (hnot hn₀F)
          · rw [indicator_of_notMem htU]
            refine Finset.sum_eq_zero fun n hnF ↦ ?_
            have hnot : t ∉ f n := fun htn ↦
              htU (Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨hnF, htn⟩⟩)
            simp [indicator_of_notMem hnot]
        have hsumm :
            Summable (fun n ↦ Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i))) := by
          refine Summable.of_norm (summable_of_sum_range_le
            (c := 2 * ‖Λ‖ *
              ‖indFiniteSubmodule (φ := φ) (μ := μ) MeasurableSet.univ (b i)‖)
            (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
          let F : Finset ℕ := Finset.range k
          let Fp := F.filter fun n ↦
            0 ≤ Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i))
          let Fm := F.filter fun n ↦
            ¬(0 ≤ Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i)))
          have hFp_m : MeasurableSet (⋃ n ∈ Fp, f n) :=
            Finset.measurableSet_biUnion Fp fun n _ ↦ hf_meas n
          have hFm_m : MeasurableSet (⋃ n ∈ Fm, f n) :=
            Finset.measurableSet_biUnion Fm fun n _ ↦ hf_meas n
          have hsum_split :
              ∑ n ∈ F, ‖Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i))‖ =
                (∑ n ∈ Fp, Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i))) -
                  (∑ n ∈ Fm, Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i))) := by
            rw [← Finset.sum_filter_add_sum_filter_not F
              (fun n ↦ 0 ≤ Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i)))]
            have hp :
                ∑ n ∈ Fp, ‖Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i))‖ =
                  ∑ n ∈ Fp, Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i)) :=
              Finset.sum_congr rfl fun n hn ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (Finset.mem_filter.1 hn).2]
            have hm :
                ∑ n ∈ Fm, ‖Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i))‖ =
                  -∑ n ∈ Fm, Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i)) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun n hn ↦ by
                rw [Real.norm_eq_abs, abs_of_neg (not_le.1 (Finset.mem_filter.1 hn).2)]
            change (∑ n ∈ Fp, ‖Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i))‖) +
                (∑ n ∈ Fm, ‖Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i))‖) = _
            rw [hp, hm, sub_eq_add_neg]
          rw [show ∑ i_1 ∈ Finset.range k,
              ‖Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas i_1) (b i))‖ =
              ∑ n ∈ F, ‖Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i))‖ from rfl,
            hsum_split, ← map_sum, ← map_sum, hpart_eq Fp hFp_m, hpart_eq Fm hFm_m]
          have h1 : Λ (indFiniteSubmodule (φ := φ) (μ := μ) hFp_m (b i)) ≤
              ‖Λ‖ * ‖indFiniteSubmodule (φ := φ) (μ := μ) MeasurableSet.univ (b i)‖ :=
            (le_abs_self _).trans ((Λ.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (indFiniteSubmodule_norm_le_univ hFp_m (b i))
                (norm_nonneg Λ)))
          have h2 : -Λ (indFiniteSubmodule (φ := φ) (μ := μ) hFm_m (b i)) ≤
              ‖Λ‖ * ‖indFiniteSubmodule (φ := φ) (μ := μ) MeasurableSet.univ (b i)‖ :=
            (neg_le_abs _).trans ((Λ.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (indFiniteSubmodule_norm_le_univ hFm_m (b i))
                (norm_nonneg Λ)))
          linarith
        refine hsumm.hasSum_iff_tendsto_nat.2 ?_
        have hpart_tend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
            indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i)) atTop
            (𝓝 (indFiniteSubmodule (φ := φ) (μ := μ)
              (MeasurableSet.iUnion hf_meas) (b i))) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          let tail : ℕ → Set ℝ := fun N ↦ ⋃ n ∈ Set.Ici N, f n
          have htail_meas : ∀ N, MeasurableSet (tail N) := fun N ↦
            MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hf_meas n
          have htail_anti : Antitone tail := fun N₁ N₂ hN ↦
            Set.biUnion_mono (Set.Ici_subset_Ici.2 hN) fun _ _ ↦ Subset.rfl
          have htail_inter : (⋂ N, tail N) = ∅ := by
            ext t
            simp only [tail, Set.mem_iInter, Set.mem_iUnion, Set.mem_Ici, exists_prop,
              Set.mem_empty_iff_false, iff_false, not_forall, not_exists, not_and]
            by_cases hex : ∃ n, t ∈ f n
            · obtain ⟨n₀, htn₀⟩ := hex
              exact ⟨n₀ + 1, fun n hn htn ↦ Set.disjoint_left.1 (hf_disj (by omega)) htn₀ htn⟩
            · push Not at hex; exact ⟨0, fun n _ ↦ hex n⟩
          have hdiff_eq : ∀ N : ℕ,
              (∑ n ∈ Finset.range N, indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i)) -
                indFiniteSubmodule (φ := φ) (μ := μ) (MeasurableSet.iUnion hf_meas) (b i) =
              -indFiniteSubmodule (φ := φ) (μ := μ) (htail_meas N) (b i) := by
            intro N
            have hrange_m : MeasurableSet (⋃ n ∈ Finset.range N, f n) :=
              Finset.measurableSet_biUnion _ fun n _ ↦ hf_meas n
            rw [hpart_eq (Finset.range N) hrange_m]
            ext1; refine AnisoOrliczSpace.ext ?_
            filter_upwards [AnisoOrliczSpace.coeFn_sub
                (indFiniteSubmodule (φ := φ) (μ := μ) hrange_m (b i)).val
                (indFiniteSubmodule (φ := φ) (μ := μ)
                  (MeasurableSet.iUnion hf_meas) (b i)).val,
              AnisoOrliczSpace.coeFn_neg
                (indFiniteSubmodule (φ := φ) (μ := μ) (htail_meas N) (b i)).val,
              AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) hrange_m
                (measure_ne_top μ _) (b i),
              AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ)
                (MeasurableSet.iUnion hf_meas) (measure_ne_top μ _) (b i),
              AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ)
                (htail_meas N) (measure_ne_top μ _) (b i)] with t hsub hneg hr hall htail_t
            change (indFiniteSubmodule (φ := φ) (μ := μ) hrange_m (b i) -
              indFiniteSubmodule (φ := φ) (μ := μ)
                (MeasurableSet.iUnion hf_meas) (b i)).val t =
              (-indFiniteSubmodule (φ := φ) (μ := μ) (htail_meas N) (b i)).val t
            rw [Submodule.coe_sub, Submodule.coe_neg]
            simp only [Pi.sub_apply, Pi.neg_apply] at hsub hneg
            rw [hsub, hneg]
            dsimp only [indFiniteSubmodule]
            rw [hr, hall, htail_t]
            by_cases htU : t ∈ ⋃ n, f n
            · rw [indicator_of_mem htU]
              obtain ⟨n₀, htn₀⟩ := Set.mem_iUnion.1 htU
              by_cases hn₀N : n₀ < N
              · have htr : t ∈ ⋃ n ∈ Finset.range N, f n :=
                  Set.mem_iUnion.2 ⟨n₀, Set.mem_iUnion.2 ⟨Finset.mem_range.2 hn₀N, htn₀⟩⟩
                have htnot : t ∉ tail N := by
                  simp only [tail, Set.mem_iUnion, Set.mem_Ici, exists_prop, not_exists, not_and]
                  intro n hn htn; exact Set.disjoint_left.1 (hf_disj (by omega)) htn₀ htn
                rw [indicator_of_mem htr, indicator_of_notMem htnot]
                simp
              · have hnotr : t ∉ ⋃ n ∈ Finset.range N, f n := by
                  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and]
                  intro n hn htn; exact Set.disjoint_left.1 (hf_disj (by omega)) htn₀ htn
                have httail : t ∈ tail N :=
                  Set.mem_iUnion.2 ⟨n₀, Set.mem_iUnion.2 ⟨not_lt.1 hn₀N, htn₀⟩⟩
                rw [indicator_of_notMem hnotr, indicator_of_mem httail]
                simp
            · have hnotr : t ∉ ⋃ n ∈ Finset.range N, f n := fun h ↦ by
                simp only [Set.mem_iUnion, exists_prop] at h
                obtain ⟨n, _, htn⟩ := h; exact htU (Set.mem_iUnion.2 ⟨n, htn⟩)
              have htnot : t ∉ tail N := fun h ↦ by
                simp only [tail, Set.mem_iUnion, exists_prop] at h
                obtain ⟨n, _, htn⟩ := h; exact htU (Set.mem_iUnion.2 ⟨n, htn⟩)
              rw [indicator_of_notMem htU, indicator_of_notMem hnotr, indicator_of_notMem htnot]
              simp
          simp_rw [hdiff_eq, norm_neg]
          exact indFiniteSubmodule_norm_tend htail_meas htail_anti htail_inter (b i)
        have hcomp : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
            Λ (indFiniteSubmodule (φ := φ) (μ := μ) (hf_meas n) (b i))) atTop
            (𝓝 (Λ (indFiniteSubmodule (φ := φ) (μ := μ)
              (MeasurableSet.iUnion hf_meas) (b i)))) := by
          simpa only [Function.comp_def, map_sum] using
            Λ.continuous.continuousAt.tendsto.comp hpart_tend
        exact hcomp }
  have hs_ac : ∀ i, VectorMeasure.AbsolutelyContinuous (s i) μ.toENNRealVectorMeasure := by
    intro i A hμA
    simp only [Measure.toENNRealVectorMeasure_apply] at hμA
    by_cases hA : MeasurableSet A
    · simp only [hA, ↓reduceIte] at hμA
      have hs_val : s i A = Λ (indFiniteSubmodule hA (b i)) := by
        change (if h : MeasurableSet A then Λ (indFiniteSubmodule h (b i)) else 0) = _
        exact dite_eq_left hA
      rw [hs_val]
      have h0 : indFiniteSubmodule (φ := φ) (μ := μ) hA (b i) = 0 := by
        ext1; refine AnisoOrliczSpace.ext ?_
        refine (AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) hA
          (measure_ne_top μ A) (b i)).trans ?_
        refine EventuallyEq.trans ?_ AnisoOrliczSpace.coeFn_zero.symm
        rw [EventuallyEq, ae_iff]
        refine measure_mono_null (fun t ht ↦ ?_) hμA
        by_contra hnotA; simp [hnotA] at ht
      rw [h0, map_zero]
    · change (if h : MeasurableSet A then Λ (indFiniteSubmodule h (b i)) else 0) = 0
      exact dite_eq_right hA
  let w₀_fn : ℝ → E := fun t ↦ ∑ i, ((s i).rnDeriv μ t) • b i
  have hw₀_meas : Measurable w₀_fn :=
    Finset.measurable_sum _ fun i _ ↦ (SignedMeasure.measurable_rnDeriv (s i) μ).smul_const (b i)
  have hw₀_asm : AEStronglyMeasurable w₀_fn μ := hw₀_meas.aestronglyMeasurable
  have hw₀_int : Integrable w₀_fn μ :=
    integrable_finsetSum _ fun i _ ↦ (SignedMeasure.integrable_rnDeriv (s i) μ).smul_const (b i)
  have hΛ_ind : ∀ {A : Set ℝ} (hA : MeasurableSet A) (v : E),
      Λ (indFiniteSubmodule (φ := φ) (μ := μ) hA v) = ∫ t in A, ⟪w₀_fn t, v⟫_ℝ ∂μ := by
    intro A hA v
    have hv_repr : indFiniteSubmodule (φ := φ) (μ := μ) hA v =
        ∑ i, ⟪b i, v⟫_ℝ • indFiniteSubmodule (φ := φ) (μ := μ) hA (b i) := by
      let f : E →ₗ[ℝ] X :=
        { toFun := indFiniteSubmodule hA
          map_add' := indFiniteSubmodule_add hA
          map_smul' := fun c x ↦ by simp [indFiniteSubmodule_smul] }
      change f v = ∑ i, ⟪b i, v⟫_ℝ • f (b i)
      conv_lhs => rw [← b.sum_repr v]
      simp_rw [map_sum, map_smul, b.repr_apply_apply]
    rw [hv_repr, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    have h_rn : ∀ i, Λ (indFiniteSubmodule (φ := φ) (μ := μ) hA (b i)) =
        ∫ t in A, (s i).rnDeriv μ t ∂μ := by
      intro i
      have heq := SignedMeasure.withDensityᵥ_rnDeriv_eq (s i) μ (hs_ac i)
      have happ := congrFun (congrArg DFunLike.coe heq) A
      rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv (s i) μ) hA] at happ
      have hs_val : s i A = Λ (indFiniteSubmodule hA (b i)) := by
        change (if h : MeasurableSet A then Λ (indFiniteSubmodule h (b i)) else 0) = _
        exact dite_eq_left hA
      rw [← hs_val, happ]
    simp_rw [h_rn]
    have hinner_eq : ∀ t, ⟪w₀_fn t, v⟫_ℝ = ∑ i, ⟪b i, v⟫_ℝ * (s i).rnDeriv μ t := by
      intro t
      simp only [w₀_fn, sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simp_rw [hinner_eq]
    rw [integral_finsetSum _ fun i _ ↦
      ((SignedMeasure.integrable_rnDeriv (s i) μ).integrableOn).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
  have hΛ_bdd_fn :
      ∀ (ψ : ℝ → E) (hψ_asm : AEStronglyMeasurable ψ μ) (hψ_memLp : MemLp ψ ∞ μ),
      Λ ⟨(memAnisoOrlicz_of_memLp_top hψ_memLp).toAnisoOrliczSpace ψ,
        mem_anisoOrliczFiniteSubmodule_of_memLp_top
          (hψ_memLp.ae_eq (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _).symm)⟩ =
      ∫ t, ⟪w₀_fn t, ψ t⟫_ℝ ∂μ := by
    intro ψ hψ_asm hψ_memLp
    set M_ψ : ℝ := (eLpNormEssSup ψ μ).toReal
    have hM_ψ : 0 ≤ M_ψ := ENNReal.toReal_nonneg
    have hψ_ae_bd : ∀ᵐ t ∂μ, ‖ψ t‖ ≤ M_ψ := by
      filter_upwards [ae_le_eLpNormEssSup (f := ψ) (μ := μ)] with t ht
      have htop : eLpNormEssSup ψ μ ≠ ⊤ := by
        rw [← eLpNorm_exponent_top hψ_asm]; exact hψ_memLp.eLpNorm_ne_top
      simpa [M_ψ, eNorm_eq_nnNorm] using ENNReal.toReal_mono htop ht
    let ψ_m : ℝ → E := hψ_asm.mk ψ
    have hψ_mk_ae : ψ =ᵐ[μ] ψ_m := hψ_asm.ae_eq_mk
    have hψ_mk_meas : Measurable ψ_m := hψ_asm.stronglyMeasurable_mk.measurable
    have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) M_ψ := by simp [hM_ψ]
    let sn : ℕ → SimpleFunc ℝ E :=
      SimpleFunc.approxOn ψ_m hψ_mk_meas (Metric.closedBall (0 : E) M_ψ) 0 h0_mem
    have hsn_bd : ∀ n t, ‖sn n t‖ ≤ M_ψ := fun n t ↦ by
      simpa [dist_zero_right] using SimpleFunc.approxOn_mem hψ_mk_meas h0_mem n t
    have hsn_mem : ∀ n, MemAnisoOrlicz φ (sn n) μ := fun n ↦
      memAnisoOrlicz_of_bdd_support (sn n).measurable.aestronglyMeasurable MeasurableSet.univ
        (by simp [μ]) (hsn_bd n) (fun t ht ↦ False.elim (ht (Set.mem_univ t)))
    let sn_el : ℕ → X := fun n ↦
      ⟨(hsn_mem n).toAnisoOrliczSpace (sn n),
        mem_anisoOrliczFiniteSubmodule_of_memLp_top
          ((memLp_top_of_bound (sn n).measurable.aestronglyMeasurable M_ψ
            (Eventually.of_forall (hsn_bd n))).ae_eq
            (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace (hsn_mem n)).symm)⟩
    have hsn_eq : ∀ n, Λ (sn_el n) = ∫ t, ⟪w₀_fn t, sn n t⟫_ℝ ∂μ := by
      intro n
      have hdecomp : sn_el n = ∑ c ∈ (sn n).range,
          indFiniteSubmodule (φ := φ) (μ := μ) ((sn n).measurableSet_fiber c) c := by
        ext1; refine AnisoOrliczSpace.ext ?_
        have hsum_ae := AnisoOrliczSpace.coeFn_finsetSum (sn n).range
          (fun c ↦ (indFiniteSubmodule (φ := φ) (μ := μ) ((sn n).measurableSet_fiber c) c).val)
        have hall_c : ∀ c ∈ (sn n).range,
            ((indFiniteSubmodule (φ := φ) (μ := μ)
              ((sn n).measurableSet_fiber c) c).val : ℝ → E) =ᵐ[μ]
              ((sn n) ⁻¹' {c}).indicator (fun _ ↦ c) := fun c _ ↦
          AnisoOrliczSpace.coeFn_indicatorConst (φ := φ) (μ := μ) ((sn n).measurableSet_fiber c)
            (measure_ne_top μ _) c
        have hall_sum := eventuallyEq_finsetSum hall_c
        filter_upwards [AnisoOrliczSpace.coeFn_toAnisoOrliczSpace (hsn_mem n),
          hsum_ae, hall_sum] with t hsn_t hsum_t hc_t
        change (sn_el n).val t =
          (∑ c ∈ (sn n).range, indFiniteSubmodule (φ := φ) (μ := μ)
            ((sn n).measurableSet_fiber c) c).val t
        rw [Submodule.coe_sum, hsum_t, hc_t, Finset.sum_apply]
        rw [hsn_t, Finset.sum_eq_single (sn n t)]
        · simp
        · intro c _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (SimpleFunc.mem_range_self (sn n) t))
      rw [hdecomp, map_sum]
      simp_rw [hΛ_ind]
      have hint_ind : ∀ c ∈ (sn n).range,
          (∫ t in (sn n) ⁻¹' {c}, ⟪w₀_fn t, c⟫_ℝ ∂μ) =
            ∫ t, ((sn n) ⁻¹' {c}).indicator (fun t ↦ ⟪w₀_fn t, c⟫_ℝ) t ∂μ :=
        fun c _ ↦ (integral_indicator ((sn n).measurableSet_fiber c)).symm
      rw [Finset.sum_congr rfl hint_ind, ← integral_finsetSum _ fun c _ ↦
        (hw₀_int.norm.mul_const ‖c‖).mono'
          (((continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
            (hw₀_asm.prodMk aestronglyMeasurable_const)).indicator
            ((sn n).measurableSet_fiber c))
          (Eventually.of_forall fun t ↦ by
            by_cases ht : t ∈ (sn n) ⁻¹' {c}
            · simp only [indicator_of_mem ht, Real.norm_eq_abs]
              exact abs_real_inner_le_norm _ _
            · simp [indicator_of_notMem ht, mul_nonneg (norm_nonneg _) (norm_nonneg _)])]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Finset.sum_eq_single (sn n t)]
      · simp
      · intro c _ hne; simp [Ne.symm hne]
      · intro hnot; exact False.elim (hnot (SimpleFunc.mem_range_self (sn n) t))
    let ψ_el : X :=
      ⟨(memAnisoOrlicz_of_memLp_top hψ_memLp).toAnisoOrliczSpace ψ,
        mem_anisoOrliczFiniteSubmodule_of_memLp_top
          (hψ_memLp.ae_eq (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _).symm)⟩
    have hsn_tend_ψ : Tendsto sn_el atTop (𝓝 ψ_el) := by
      rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      set r : ℝ := ε / 2
      have hr : 0 < r := half_pos hε
      obtain ⟨Cφ, hCφ⟩ := hφ.bddAbove_closedBall (0 : E) (r⁻¹ * (2 * M_ψ))
      have hdom_tend : Tendsto (fun n ↦ ∫ t, φ (r⁻¹ • (sn n t - ψ_m t)) ∂μ) atTop (𝓝 0) := by
        have hdom_lim := tendsto_integral_of_dominated_convergence
          (fun _ ↦ max Cφ 0)
          (fun n ↦ hφ.continuous.comp_aestronglyMeasurable
            (((sn n).measurable.aestronglyMeasurable.sub
              hψ_mk_meas.aestronglyMeasurable).const_smul r⁻¹))
          (integrable_const _)
          (fun n ↦ by
            filter_upwards [hψ_ae_bd, hψ_mk_ae] with t ht_bd ht_ae
            rw [Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg _)]
            have hnorm : ‖r⁻¹ • (sn n t - ψ_m t)‖ ≤ r⁻¹ * (2 * M_ψ) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
              exact mul_le_mul_of_nonneg_left
                ((norm_sub_le _ _).trans (by linarith [hsn_bd n t, ht_ae ▸ ht_bd]))
                (inv_nonneg.2 hr.le)
            exact (hCφ ⟨_, by simpa [dist_zero_right] using hnorm, rfl⟩).trans
              (le_max_left Cφ 0))
          (by
            filter_upwards [hψ_ae_bd, hψ_mk_ae] with t ht_bd ht_ae
            have ht_tend := SimpleFunc.tendsto_approxOn hψ_mk_meas h0_mem
              (by simpa [dist_zero_right, ht_ae] using ht_bd)
            have hcont : Continuous (fun z : E ↦ φ (r⁻¹ • (z - ψ_m t))) :=
              hφ.continuous.comp
                ((continuous_const_smul r⁻¹).comp (continuous_id.sub continuous_const))
            have hlim : Tendsto (fun n ↦ φ (r⁻¹ • (sn n t - ψ_m t))) atTop
                (𝓝 (φ (r⁻¹ • (ψ_m t - ψ_m t)))) := hcont.continuousAt.tendsto.comp ht_tend
            simpa [sub_self, smul_zero, hφ.map_zero] using hlim)
        rwa [integral_zero] at hdom_lim
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hdom_tend.eventually (Iio_mem_nhds zero_lt_one))
      refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hcongr :
          (fun t ↦ r⁻¹ • ((sn_el n - ψ_el).val : ℝ → E) t) =ᵐ[μ]
          fun t ↦ r⁻¹ • (sn n t - ψ_m t) := by
        filter_upwards [AnisoOrliczSpace.coeFn_sub (sn_el n).val ψ_el.val,
          AnisoOrliczSpace.coeFn_toAnisoOrliczSpace (hsn_mem n),
          AnisoOrliczSpace.coeFn_toAnisoOrliczSpace (memAnisoOrlicz_of_memLp_top (φ := φ) hψ_memLp),
          hψ_mk_ae] with t hsub h1 h2 h3
        change r⁻¹ • (((sn_el n).val - ψ_el.val : AnisoOrliczSpace E φ μ) t) =
          r⁻¹ • (sn n t - ψ_m t)
        simp only [Pi.sub_apply] at hsub
        dsimp only [sn_el, ψ_el] at hsub ⊢
        rw [hsub, h1, h2, h3]
      have hmod : anisoModular φ (fun t ↦ r⁻¹ • ((sn_el n - ψ_el).val : ℝ → E) t) μ ≤ 1 := by
        have hint_n : Integrable (fun t ↦ φ (r⁻¹ • (sn n t - ψ_m t))) μ := by
          refine (integrable_const (max Cφ 0)).mono' ?_ ?_
          · exact hφ.continuous.comp_aestronglyMeasurable
              ((continuous_const_smul r⁻¹).comp_aestronglyMeasurable
                ((sn n).measurable.aestronglyMeasurable.sub hψ_mk_meas.aestronglyMeasurable))
          · filter_upwards [hψ_ae_bd, hψ_mk_ae] with t ht_bd ht_ae
            rw [Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg _)]
            have hnorm : ‖r⁻¹ • (sn n t - ψ_m t)‖ ≤ r⁻¹ * (2 * M_ψ) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
              exact mul_le_mul_of_nonneg_left
                ((norm_sub_le _ _).trans (by linarith [hsn_bd n t, ht_ae ▸ ht_bd]))
                (inv_nonneg.2 hr.le)
            exact (hCφ ⟨_, by simpa [dist_zero_right] using hnorm, rfl⟩).trans
              (le_max_left Cφ 0)
        rw [anisoModular_congr_ae hcongr, anisoModular_apply,
          ← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ ↦ hφ.nonneg _)]
        exact ENNReal.ofReal_le_one.2 (hN n hn).le
      have he := (anisoELuxemburgNorm_le_ofReal_iff hφ
        (AnisoOrliczSpace.aestronglyMeasurable _) hr).2 hmod
      have hnorm_le : ‖sn_el n - ψ_el‖ ≤ r := by
        change ‖(sn_el n - ψ_el).val‖ ≤ r
        rw [AnisoOrliczSpace.norm_def, anisoLuxemburgNorm_apply]
        simpa [hr.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he
      linarith [show r < ε by dsimp [r]; linarith]
    have hrhs_tend : Tendsto (fun n ↦ ∫ t, ⟪w₀_fn t, sn n t⟫_ℝ ∂μ) atTop
        (𝓝 (∫ t, ⟪w₀_fn t, ψ t⟫_ℝ ∂μ)) := by
      have hcongr : ∫ t, ⟪w₀_fn t, ψ t⟫_ℝ ∂μ = ∫ t, ⟪w₀_fn t, ψ_m t⟫_ℝ ∂μ :=
        integral_congr_ae (hψ_mk_ae.mono fun t ht ↦ by dsimp only; rw [ht])
      rw [hcongr]
      refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖w₀_fn t‖ * M_ψ)
        (fun n ↦ (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
          (hw₀_asm.prodMk (sn n).measurable.aestronglyMeasurable))
        (hw₀_int.norm.mul_const M_ψ)
        (fun n ↦ Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hsn_bd n t) (norm_nonneg _)))
        (by
          filter_upwards [hψ_ae_bd, hψ_mk_ae] with t ht_bd ht_ae
          have ht_tend := SimpleFunc.tendsto_approxOn hψ_mk_meas h0_mem
            (by simpa [dist_zero_right, ht_ae] using ht_bd)
          exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp ht_tend)
    have hlhs_tend : Tendsto (fun n ↦ Λ (sn_el n)) atTop (𝓝 (Λ ψ_el)) :=
      Λ.continuous.continuousAt.tendsto.comp hsn_tend_ψ
    simp_rw [hsn_eq] at hlhs_tend
    exact tendsto_nhds_unique hlhs_tend hrhs_tend
  have hpair_bd :
      ∀ (ψ : ℝ → E) (hψ_asm : AEStronglyMeasurable ψ μ) (hψ_memLp : MemLp ψ ∞ μ),
      |∫ t, ⟪w₀_fn t, ψ t⟫_ℝ ∂μ| ≤ ‖Λ‖ * anisoLuxemburgNorm φ ψ μ := by
    intro ψ hψ_asm hψ_memLp
    rw [← hΛ_bdd_fn ψ hψ_asm hψ_memLp]
    let ψ_el : X :=
      ⟨(memAnisoOrlicz_of_memLp_top hψ_memLp).toAnisoOrliczSpace ψ,
        mem_anisoOrliczFiniteSubmodule_of_memLp_top
          (hψ_memLp.ae_eq (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _).symm)⟩
    have hnorm_eq : ‖ψ_el‖ = anisoLuxemburgNorm φ ψ μ := by
      change ‖ψ_el.val‖ = _
      rw [AnisoOrliczSpace.norm_def,
        anisoLuxemburgNorm_congr_ae (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _)]
    calc |Λ ψ_el| ≤ ‖Λ‖ * ‖ψ_el‖ := Λ.le_opNorm ψ_el
      _ = ‖Λ‖ * anisoLuxemburgNorm φ ψ μ := by rw [hnorm_eq]
  rcases eq_or_lt_of_le (norm_nonneg Λ) with hΛ_zero | hΛ_pos
  · refine ⟨0, by simp [← hΛ_zero], fun g hg ↦ ?_⟩
    have hΛ0 : Λ = 0 := norm_eq_zero.1 hΛ_zero.symm
    have hzero_int :
        (∫ t in Set.Ioo 0 T, ⟪(0 : AnisoOrliczSpace E (realGConj φ) μ) t, g t⟫_ℝ) = 0 :=
      integral_eq_zero_of_ae (AnisoOrliczSpace.coeFn_zero.mono fun t ht ↦ by
        change ⟪(0 : AnisoOrliczSpace E (realGConj φ) μ) t, g t⟫_ℝ = 0
        rw [ht, Pi.zero_apply, inner_zero_left])
    rw [hΛ0, zero_apply]
    exact hzero_int.symm
  · have hw₀_mem : MemAnisoOrlicz (realGConj φ) w₀_fn μ :=
      memAnisoOrlicz_realGConj_of_abs_integral_inner_le hφ hφ_conj hw₀_asm hΛ_pos hpair_bd
    let w₀ : AnisoOrliczSpace E (realGConj φ) μ := hw₀_mem.toAnisoOrliczSpace w₀_fn
    have hw₀_norm : ‖w₀‖ ≤ ‖Λ‖ := by
      rw [AnisoOrliczSpace.norm_def,
        anisoLuxemburgNorm_congr_ae (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace hw₀_mem)]
      exact anisoLuxemburgNorm_realGConj_le_of_abs_integral_inner_le hφ hφ_conj hw₀_asm hΛ_pos
        hpair_bd
    refine ⟨w₀, hw₀_norm, fun g hg ↦ ?_⟩
    let Ψ : X →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ ∫ t, ⟪(w₀ : ℝ → E) t, (u.val : ℝ → E) t⟫_ℝ ∂μ
        map_add' := fun u₁ u₂ ↦ by
          have h1 : Integrable (fun t ↦ ⟪(w₀ : ℝ → E) t, (u₁.val : ℝ → E) t⟫_ℝ) μ := by
            simpa only [real_inner_comm] using AnisoOrliczSpace.integrable_inner hfin u₁.val w₀
          have h2 : Integrable (fun t ↦ ⟪(w₀ : ℝ → E) t, (u₂.val : ℝ → E) t⟫_ℝ) μ := by
            simpa only [real_inner_comm] using AnisoOrliczSpace.integrable_inner hfin u₂.val w₀
          have hcongr :
              (fun t ↦ ⟪(w₀ : ℝ → E) t, ((u₁ + u₂).val : ℝ → E) t⟫_ℝ) =ᵐ[μ]
              fun t ↦ ⟪(w₀ : ℝ → E) t, (u₁.val : ℝ → E) t + (u₂.val : ℝ → E) t⟫_ℝ :=
            (AnisoOrliczSpace.coeFn_add u₁.val u₂.val).mono fun t ht ↦ by
              change ⟪(w₀ : ℝ → E) t, (u₁.val + u₂.val : AnisoOrliczSpace E φ μ) t⟫_ℝ = _
              rw [ht, Pi.add_apply]
          rw [integral_congr_ae hcongr,
            integral_congr_ae (Eventually.of_forall fun t ↦ inner_add_right _ _ _),
            integral_add h1 h2]
        map_smul' := fun c u ↦ by
          have hcongr :
              (fun t ↦ ⟪(w₀ : ℝ → E) t, ((c • u).val : ℝ → E) t⟫_ℝ) =ᵐ[μ]
              fun t ↦ c * ⟪(w₀ : ℝ → E) t, (u.val : ℝ → E) t⟫_ℝ :=
            (AnisoOrliczSpace.coeFn_smul c u.val).mono fun t ht ↦ by
              change ⟪(w₀ : ℝ → E) t, (c • u.val : AnisoOrliczSpace E φ μ) t⟫_ℝ = _
              rw [ht, Pi.smul_apply, real_inner_smul_right]
          rw [integral_congr_ae hcongr, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    let Ψ_cont : StrongDual ℝ X :=
      Ψ.mkContinuous (2 * ‖w₀‖) fun u ↦ by
        rw [Real.norm_eq_abs]
        have habs := AnisoOrliczSpace.abs_integral_inner_le hfin u.val w₀
        have hcomm : ∫ t, ⟪(u.val : ℝ → E) t, (w₀ : ℝ → E) t⟫_ℝ ∂μ =
            ∫ t, ⟪(w₀ : ℝ → E) t, (u.val : ℝ → E) t⟫_ℝ ∂μ :=
          integral_congr_ae (Eventually.of_forall fun t ↦ real_inner_comm _ _)
        rw [hcomm] at habs
        calc |Ψ u| ≤ 2 * ‖u.val‖ * ‖w₀‖ := habs
          _ = 2 * ‖w₀‖ * ‖u‖ := by rw [Submodule.norm_coe]; ring
    have hagree : ∀ u : X, MemLp (u.val : ℝ → E) ∞ μ → Λ u = Ψ_cont u := by
      intro u hu_memLp
      have hu_eq : u = ⟨(memAnisoOrlicz_of_memLp_top hu_memLp).toAnisoOrliczSpace u.val,
          mem_anisoOrliczFiniteSubmodule_of_memLp_top
            (hu_memLp.ae_eq (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _).symm)⟩ := by
        ext1
        exact (AnisoOrliczSpace.toAnisoOrliczSpace_coeFn u.val).symm
      rw [hu_eq, hΛ_bdd_fn u.val (AnisoOrliczSpace.aestronglyMeasurable u.val) hu_memLp]
      simp only [Ψ_cont, Ψ, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      refine integral_congr_ae ?_
      filter_upwards [AnisoOrliczSpace.coeFn_toAnisoOrliczSpace hw₀_mem,
        AnisoOrliczSpace.coeFn_toAnisoOrliczSpace
          (memAnisoOrlicz_of_memLp_top (φ := φ) hu_memLp)] with t hw0 hu1
      rw [hw0, hu1]
    have hdiff_zero : (Λ - Ψ_cont) ⟨g, hg⟩ = 0 := by
      have happrox := mem_anisoOrliczFiniteSubmodule_iff.1 hg
      have hseq : ∀ k : ℕ, ∃ u : X,
          dist u ⟨g, hg⟩ < ((k : ℝ) + 1)⁻¹ ∧ (Λ - Ψ_cont) u = 0 := by
        intro k
        obtain ⟨f, hf_memLp, hf_dist⟩ := happrox ((k : ℝ) + 1)⁻¹ (by positivity)
        let u : X := ⟨f, mem_anisoOrliczFiniteSubmodule_of_memLp_top hf_memLp⟩
        refine ⟨u, ?_, sub_eq_zero.2 (hagree u hf_memLp)⟩
        rw [dist_eq_norm]
        change ‖f - g‖ < _
        rwa [norm_sub_rev]
      choose u hu_dist hu_zero using hseq
      have hu_tend : Tendsto u atTop (𝓝 ⟨g, hg⟩) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
        refine eventually_atTop.2 ⟨K, fun k hk ↦ (hu_dist k).trans_le ?_⟩
        have hk' : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
        exact ((inv_anti₀ (by positivity) hk').trans_eq (one_div _).symm).trans hK.le
      have h0_tend : Tendsto (fun k ↦ (Λ - Ψ_cont) (u k)) atTop (𝓝 ((Λ - Ψ_cont) ⟨g, hg⟩)) :=
        (Λ - Ψ_cont).continuous.continuousAt.tendsto.comp hu_tend
      have h0_const : (fun k ↦ (Λ - Ψ_cont) (u k)) = fun _ ↦ (0 : ℝ) := funext hu_zero
      rw [h0_const] at h0_tend
      exact tendsto_nhds_unique h0_tend tendsto_const_nhds
    have heq_val := sub_eq_zero.1 hdiff_zero
    simpa [Ψ_cont, Ψ, μ, LinearMap.mkContinuous_apply] using heq_val

/-- **Sequential weak-star compactness in dual anisotropic Orlicz spaces on `(0, T)`**: any
norm-bounded sequence in `AnisoOrliczSpace E (realGConj φ) (volume.restrict (Set.Ioo 0 T))`
admits a subsequence converging against every element of `anisoOrliczFiniteSubmodule E φ`. -/
theorem exists_subseq_weakStar_tendsto_anisoOrlicz_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} {T : ℝ} (hT : 0 < T)
    (hφ : IsRealGFunction φ) (hφ_conj : IsRealGFunction (realGConj φ))
    [Fact (IsRealGFunction φ)] [Fact (IsRealGFunction (realGConj φ))]
    {w : ℕ → AnisoOrliczSpace E (realGConj φ) (volume.restrict (Set.Ioo 0 T))} {M : ℝ}
    (hbdd : ∀ k, ‖w k‖ ≤ M) :
    ∃ (w₀ : AnisoOrliczSpace E (realGConj φ) (volume.restrict (Set.Ioo 0 T))) (ns : ℕ → ℕ),
      StrictMono ns ∧ ‖w₀‖ ≤ 2 * M ∧
      ∀ g ∈ anisoOrliczFiniteSubmodule E φ (volume.restrict (Set.Ioo 0 T)),
        Tendsto (fun j ↦ ∫ t in Set.Ioo 0 T, ⟪w (ns j) t, g t⟫_ℝ) atTop
          (𝓝 (∫ t in Set.Ioo 0 T, ⟪w₀ t, g t⟫_ℝ)) := by
  classical
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hfin : ∀ y : E, gConj (fun z ↦ (φ z : EReal)) y ≠ ⊤ :=
    gConj_ne_top_of_isRealGFunction_realGConj hφ hφ_conj
  let X := anisoOrliczFiniteSubmodule E φ μ
  have : TopologicalSpace.SeparableSpace X := separableSpace_anisoOrliczFiniteSubmodule_Ioo hT
  have hM0 : 0 ≤ M := (norm_nonneg (w 0)).trans (hbdd 0)
  set R : ℝ := 2 * M
  have hR0 : 0 ≤ R := by positivity
  let Φ_lin : ℕ → X →ₗ[ℝ] ℝ := fun k ↦
    { toFun := fun g ↦ ∫ t, ⟪(w k : ℝ → E) t, (g.val : ℝ → E) t⟫_ℝ ∂μ
      map_add' := fun g₁ g₂ ↦ by
        have hint₁ : Integrable (fun t ↦ ⟪(w k : ℝ → E) t, (g₁.val : ℝ → E) t⟫_ℝ) μ := by
          simpa only [real_inner_comm] using AnisoOrliczSpace.integrable_inner hfin g₁.val (w k)
        have hint₂ : Integrable (fun t ↦ ⟪(w k : ℝ → E) t, (g₂.val : ℝ → E) t⟫_ℝ) μ := by
          simpa only [real_inner_comm] using AnisoOrliczSpace.integrable_inner hfin g₂.val (w k)
        have hcongr :
            (fun t ↦ ⟪(w k : ℝ → E) t, ((g₁ + g₂).val : ℝ → E) t⟫_ℝ) =ᵐ[μ]
            fun t ↦ ⟪(w k : ℝ → E) t, (g₁.val : ℝ → E) t + (g₂.val : ℝ → E) t⟫_ℝ :=
          (AnisoOrliczSpace.coeFn_add g₁.val g₂.val).mono fun t ht ↦ by
            change ⟪(w k : ℝ → E) t, (g₁.val + g₂.val : AnisoOrliczSpace E φ μ) t⟫_ℝ = _
            rw [ht, Pi.add_apply]
        rw [integral_congr_ae hcongr,
          integral_congr_ae (Eventually.of_forall fun t ↦ inner_add_right _ _ _),
          integral_add hint₁ hint₂]
      map_smul' := fun c g ↦ by
        have hcongr :
            (fun t ↦ ⟪(w k : ℝ → E) t, ((c • g).val : ℝ → E) t⟫_ℝ) =ᵐ[μ]
            fun t ↦ c * ⟪(w k : ℝ → E) t, (g.val : ℝ → E) t⟫_ℝ :=
          (AnisoOrliczSpace.coeFn_smul c g.val).mono fun t ht ↦ by
            change ⟪(w k : ℝ → E) t, (c • g.val : AnisoOrliczSpace E φ μ) t⟫_ℝ = _
            rw [ht, Pi.smul_apply, real_inner_smul_right]
        rw [integral_congr_ae hcongr, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  let Φ : ℕ → StrongDual ℝ X := fun k ↦
    (Φ_lin k).mkContinuous R fun g ↦ by
      rw [Real.norm_eq_abs]
      have habs := AnisoOrliczSpace.abs_integral_inner_le hfin g.val (w k)
      have hcomm : ∫ t, ⟪(g.val : ℝ → E) t, (w k : ℝ → E) t⟫_ℝ ∂μ =
          ∫ t, ⟪(w k : ℝ → E) t, (g.val : ℝ → E) t⟫_ℝ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun t ↦ real_inner_comm _ _)
      rw [hcomm] at habs
      calc |Φ_lin k g| ≤ 2 * ‖g.val‖ * ‖w k‖ := habs
        _ ≤ 2 * ‖g‖ * M := mul_le_mul_of_nonneg_left (hbdd k) (by positivity)
        _ = R * ‖g‖ := by dsimp [R]; ring
  let B_ws : Set (WeakDual ℝ X) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) R
  have hB_comp : IsCompact B_ws := WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) R
  let seq_B : ℕ → B_ws := fun k ↦
    ⟨WeakDual.toStrongDual.symm (Φ k), by
      dsimp only [B_ws]
      rw [Set.mem_preimage, LinearEquiv.apply_symm_apply, Metric.mem_closedBall, dist_zero_right]
      exact LinearMap.mkContinuous_norm_le _ hR0 _⟩
  have hB_seq : IsSeqCompact (Set.univ : Set B_ws) := by
    have : Nonempty (Metric.closedBall (0 : X) 1) :=
      ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
    have : FirstCountableTopology B_ws :=
      (WeakDual.isEmbedding_eval_denseSeq hB_comp
        (TopologicalSpace.denseRange_denseSeq
          (Metric.closedBall (0 : X) 1))).firstCountableTopology
    exact (isCompact_iff_isCompact_univ.1 hB_comp).isSeqCompact
  obtain ⟨Λ₀, _, ns, hns_mono, hns_tend⟩ :=
    hB_seq (fun k ↦ Set.mem_univ (seq_B k))
  let Λ : StrongDual ℝ X := WeakDual.toStrongDual Λ₀.val
  have hΛ_norm : ‖Λ‖ ≤ R := by
    have hmem : WeakDual.toStrongDual Λ₀.val ∈ Metric.closedBall (0 : StrongDual ℝ X) R :=
        Λ₀.property
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hΛ_tend :
      ∀ g : X, Tendsto (fun j ↦ ∫ t in Set.Ioo 0 T, ⟪w (ns j) t, g.val t⟫_ℝ) atTop
        (𝓝 (Λ g)) := fun g ↦ by
    have hsub : Tendsto (fun x : B_ws ↦ x.val g) (𝓝 Λ₀) (𝓝 (Λ₀.val g)) :=
      (WeakDual.continuous_eval
        (continuous_subtypeVal : Continuous fun x : B_ws ↦ (x : WeakDual ℝ X))
        g).continuousAt.tendsto
    have htend : Tendsto (fun j ↦ (seq_B (ns j)).val g) atTop (𝓝 (Λ₀.val g)) :=
      hsub.comp hns_tend
    have hfn_eq : (fun j ↦ (seq_B (ns j)).val g) =
        fun j ↦ ∫ t in Set.Ioo 0 T, ⟪w (ns j) t, g.val t⟫_ℝ := by
      ext j
      rw [← WeakDual.toStrongDual_apply]
      dsimp only [seq_B]
      rw [LinearEquiv.apply_symm_apply]
      exact LinearMap.mkContinuous_apply (Φ_lin (ns j)) _ _ g
    have hlim_eq : Λ₀.val g = Λ g := (WeakDual.toStrongDual_apply Λ₀.val g).symm
    rw [hfn_eq, hlim_eq] at htend
    exact htend
  obtain ⟨w₀, hw₀_norm, hΛ_eq⟩ := exists_anisoOrlicz_realGConj_rep_strongDual_Ioo hφ hφ_conj Λ
  refine ⟨w₀, ns, hns_mono, hw₀_norm.trans hΛ_norm, fun g hg ↦ ?_⟩
  rw [← hΛ_eq g hg]
  exact hΛ_tend ⟨g, hg⟩

end WeakStarCompactness

end

end MeasureTheory
