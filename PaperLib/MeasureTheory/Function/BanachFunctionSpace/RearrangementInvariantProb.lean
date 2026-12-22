module

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.RearrangementInvariant

import PaperLib.MeasureTheory.Measure.AtomlessTransport
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Automatic `L¹` Integrability and Co-Monotone Realization on Resonant Probability Spaces

Over a probability space $(\Omega, \Sigma, \mu)$ satisfying `IsAtomless μ ∨ IsEqualMassAtomic μ`,
this module establishes the probability-measure theory of rearrangement-invariant Banach function

spaces under standard Lean axioms:
1. **Automatic `L¹(μ)` integrability and `L∞(μ) ↪ X(μ) ↪ L¹(μ)`**: cyclic-shift averaging over
   equal-mass partitions yields `(∫ ω, |f ω| ∂μ) * ‖1‖_X ≤ ‖f‖_X`, automatic
   `IsBanachFunctionSpace μ (AssociateSpace μ X)`, the continuous embedding
   `toLpOneCLM : X →L[ℝ] Lp ℝ 1 μ`, and norm-`≤ 1` constant-isometric embeddings
   `Lp ℝ ∞ μ →L[ℝ] X →L[ℝ] Lp ℝ 1 μ` whenever `‖1‖_X = 1`.
2. **Co-monotone rearrangement realization**: any two classes `u, v : Ω →ₘ[μ] ℝ` (or finite
   measurable profiles `Ω → ℝ≥0∞`) admit nonnegative norm-equimeasurable realizations `u', v'`
   whose product satisfies `(u' * v')^* = u^* * v^*` on `(0, ∞)`.

## Main declarations

- `MeasureTheory.norm_constOne_pos`,
  `MeasureTheory.integrable_toAEEqFun_and_integral_abs_mul_norm_constOne_le`,
  `MeasureTheory.integrable_toAEEqFun`,
  `MeasureTheory.integral_abs_toAEEqFun_mul_norm_constOne_le`,
  `MeasureTheory.isBanachFunctionSpace_associateSpace`, `MeasureTheory.toLpOneCLM`,
  `MeasureTheory.norm_ofLpTop_apply_le_of_norm_constOne_eq_one`,
  `MeasureTheory.norm_toLpOneCLM_apply_le_of_norm_constOne_eq_one`,
  `MeasureTheory.norm_ofLpTop_const_eq_abs`, `MeasureTheory.norm_toLpOneCLM_const_eq_abs`.
- `MeasureTheory.exists_comonotone_equimeasurableENorm`,
  `MeasureTheory.exists_comonotone_equimeasurable`.

## References

* Zoltán Léka, *Rearrangements and Leibniz-type rules of mean oscillations*, arXiv:1708.09263
  (2017) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Automatic `L¹(μ)` Integrability, Associate Banach Function Space, and `L∞ ↪ X ↪ L¹` -/

section ProbabilityAutomaticIntegrability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] [IsRearrangementInvariant μ X]

/-- On any probability space `(Ω, μ)`, the order unit `constOne μ X` has strictly positive norm. -/
theorem norm_constOne_pos : 0 < ‖KoetheFunctionSpace.constOne μ X‖ := by
  let _ := ‹IsRearrangementInvariant μ X›
  refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ ?_)
  have h1 : KoetheFunctionSpace.constOne μ X = 0 := norm_eq_zero.mp h0
  have h1' : KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.constOne μ X) =
      (0 : Ω →ₘ[μ] ℝ) := by rw [h1, map_zero]
  rw [KoetheFunctionSpace.toAEEqFun_constOne] at h1'
  have hae : (1 : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [AEEqFun.coeFn_const Ω (1 : ℝ),
      AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)] with ω h1a h0
    have h1a' : (AEEqFun.const Ω (1 : ℝ) : Ω → ℝ) ω = 1 := h1a
    have h0' : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω = 0 := h0
    change (1 : ℝ) = (0 : ℝ)
    rw [← h1a', h1', h0']
  have hnull : μ univ = 0 :=
    measure_mono_null (fun ω _ ↦ show (1 : ℝ) ≠ 0 by norm_num) (ae_iff.mp hae)
  simp at hnull

private lemma measure_setOf_lt_eq_of_ae_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ≥0∞} (hfg : f =ᵐ[ν] g) (c : ℝ≥0∞) :
    ν {x | c < f x} = ν {x | c < g x} := by
  refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) (ae_iff.mp hfg)
    intro heq; exact hx2 (by change c < g x; rw [← heq]; exact hx1)
  · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) (ae_iff.mp hfg)
    intro heq; exact hx2 (by change c < f x; rw [heq]; exact hx1)

private lemma integral_abs_mul_constOne_le_of_equalMassAtomic [IsEqualMassAtomic μ]
    (f : X) :
    (∫⁻ ω, ‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ω‖ₑ ∂μ) *
      ENNReal.ofReal ‖KoetheFunctionSpace.constOne μ X‖ ≤ ENNReal.ofReal ‖f‖ := by
  classical
  obtain ⟨n, a, A, hn1, ha_pos, ha_lt, hA_disj, hA_atom, hA_mass, hA_null, -⟩ :=
    IsEqualMassAtomic.exists_fin_isAtom_partition μ (IsProbabilityMeasure.ne_zero μ)
  have : NeZero n := ⟨Nat.ne_of_gt hn1⟩
  have hAm : ∀ i, MeasurableSet (A i) := fun i ↦ (hA_atom i).measurableSet
  have hna : (n : ℝ≥0∞) * a = 1 := by
    have hcov : univ = (⋃ i, A i) ∪ (univ \ ⋃ i, A i) :=
      (Set.union_sdiff_cancel (subset_univ _)).symm
    have h1 : μ univ = ∑ i : Fin n, μ (A i) := by
      conv_lhs => rw [hcov]
      rw [measure_union disjoint_sdiff_self_right
          (MeasurableSet.univ.diff (MeasurableSet.iUnion hAm)),
        hA_null, add_zero, measure_iUnion hA_disj hAm, tsum_fintype]
    rw [measure_univ] at h1
    simpa [hA_mass, Finset.sum_const, nsmul_eq_mul] using h1.symm
  let F := KoetheFunctionSpace.toAEEqFun (μ := μ) f
  have hconst : ∀ i : Fin n, ∃ c : ℝ, (F : Ω → ℝ) =ᵐ[μ.restrict (A i)] fun _ ↦ c := fun i ↦
    F.measurable.aemeasurable.restrict.exists_ae_eq_const_restrict_of_atom
      (measure_ne_top μ (A i)) (hA_atom i)
  choose c hc_ae using hconst
  let g_dom : Fin n → Ω →ₘ[μ] ℝ := fun k ↦
    AEEqFun.mk (fun ω ↦ ∑ i : Fin n, (A i).indicator (fun _ ↦ |c (i + k)|) ω)
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hAm i)).aestronglyMeasurable
  have hg_equi : ∀ k : Fin n, EquimeasurableENorm (g_dom k) μ F μ := fun k ↦
    equimeasurableENorm_iff.mpr fun d ↦ by
      have hF_split : μ {ω | d < ‖F ω‖ₑ} = ∑ i : Fin n, μ ({ω | d < ‖F ω‖ₑ} ∩ A i) := by
        have hdisj : Pairwise (fun i j : Fin n ↦ Disjoint ({ω | d < ‖F ω‖ₑ} ∩ A i)
            ({ω | d < ‖F ω‖ₑ} ∩ A j)) :=
          fun i j hij ↦ (hA_disj hij).mono inter_subset_right inter_subset_right
        have hmeas_F : MeasurableSet {ω | d < ‖F ω‖ₑ} :=
          measurableSet_lt measurable_const F.measurable.eNorm
        have hsum_eq : μ ({ω | d < ‖F ω‖ₑ} ∩ ⋃ i, A i) =
            ∑ i : Fin n, μ ({ω | d < ‖F ω‖ₑ} ∩ A i) := by
          rw [inter_iUnion, measure_iUnion hdisj fun i ↦ hmeas_F.inter (hAm i), tsum_fintype]
        rw [← hsum_eq]
        have hdiff_null : μ ({ω | d < ‖F ω‖ₑ} \ (⋃ i, A i)) = 0 :=
          measure_mono_null (Set.sdiff_subset_sdiff_left (Set.subset_univ _)) hA_null
        rw [← measure_inter_add_sdiff {ω | d < ‖F ω‖ₑ} (MeasurableSet.iUnion hAm),
          hdiff_null, add_zero]
      have hg_split : μ {ω | d < ‖(g_dom k : Ω → ℝ) ω‖ₑ} =
          ∑ i : Fin n, μ ({ω | d < ‖(g_dom k : Ω → ℝ) ω‖ₑ} ∩ A i) := by
        have hdisj : Pairwise (fun i j : Fin n ↦
            Disjoint ({ω | d < ‖(g_dom k : Ω → ℝ) ω‖ₑ} ∩ A i)
              ({ω | d < ‖(g_dom k : Ω → ℝ) ω‖ₑ} ∩ A j)) :=
          fun i j hij ↦ (hA_disj hij).mono inter_subset_right inter_subset_right
        have hmeas_g : MeasurableSet {ω | d < ‖(g_dom k : Ω → ℝ) ω‖ₑ} :=
          measurableSet_lt measurable_const (g_dom k).measurable.eNorm
        have hsum_eq : μ ({ω | d < ‖(g_dom k : Ω → ℝ) ω‖ₑ} ∩ ⋃ i, A i) =
            ∑ i : Fin n, μ ({ω | d < ‖(g_dom k : Ω → ℝ) ω‖ₑ} ∩ A i) := by
          rw [inter_iUnion, measure_iUnion hdisj fun i ↦ hmeas_g.inter (hAm i), tsum_fintype]
        rw [← hsum_eq]
        have hdiff_null : μ ({ω | d < ‖(g_dom k : Ω → ℝ) ω‖ₑ} \ (⋃ i, A i)) = 0 :=
          measure_mono_null (Set.sdiff_subset_sdiff_left (Set.subset_univ _)) hA_null
        rw [← measure_inter_add_sdiff {ω | d < ‖(g_dom k : Ω → ℝ) ω‖ₑ} (MeasurableSet.iUnion hAm),
          hdiff_null, add_zero]
      have hterm_F : ∀ i : Fin n, μ ({ω | d < ‖F ω‖ₑ} ∩ A i) =
          if d < ‖c i‖ₑ then a else 0 := fun i ↦ by
        rw [← Measure.restrict_apply' (hAm i),
          measure_setOf_lt_eq_of_ae_eq
            ((hc_ae i).mono fun _ hω ↦ congrArg (fun r : ℝ ↦ ‖r‖ₑ) hω) d]
        split_ifs with hdc
        · rw [show {ω : Ω | d < ‖c i‖ₑ} = univ by ext; simp [hdc], Measure.restrict_apply_univ,
            hA_mass i]
        · rw [show {ω : Ω | d < ‖c i‖ₑ} = ∅ by ext; simp [hdc], measure_empty]
      have hterm_g : ∀ i : Fin n, μ ({ω | d < ‖(g_dom k : Ω → ℝ) ω‖ₑ} ∩ A i) =
          if d < ‖c (i + k)‖ₑ then a else 0 := fun i ↦ by
        rw [← Measure.restrict_apply' (hAm i)]
        have hmk_ae : ((g_dom k : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ]
            fun ω ↦ ∑ j : Fin n, (A j).indicator (fun _ ↦ |c (j + k)|) ω :=
          AEEqFun.coeFn_mk _ _
        have hg_restrict : (g_dom k : Ω → ℝ) =ᵐ[μ.restrict (A i)] fun _ ↦ |c (i + k)| := by
          filter_upwards [ae_restrict_of_ae hmk_ae, ae_restrict_mem (hAm i)] with ω hmk hωi
          rw [hmk]
          exact (Finset.sum_eq_single i (fun j _ hji ↦ indicator_of_notMem
            (Set.disjoint_left.1 (hA_disj hji.symm) hωi) _)
            (fun h ↦ (h (Finset.mem_univ i)).elim)).trans (indicator_of_mem hωi _)
        have hg_enorm : (fun ω ↦ ‖(g_dom k : Ω → ℝ) ω‖ₑ) =ᵐ[μ.restrict (A i)]
            fun _ ↦ ‖c (i + k)‖ₑ :=
          hg_restrict.mono fun _ hω ↦ by
            dsimp only
            rw [hω, Real.eNorm_eq_ofReal_abs, abs_abs, ← Real.eNorm_eq_ofReal_abs]
        rw [measure_setOf_lt_eq_of_ae_eq hg_enorm d]
        split_ifs with hdc
        · rw [show {ω : Ω | d < ‖c (i + k)‖ₑ} = univ by ext; simp [hdc],
            Measure.restrict_apply_univ, hA_mass i]
        · rw [show {ω : Ω | d < ‖c (i + k)‖ₑ} = ∅ by ext; simp [hdc], measure_empty]
      rw [hg_split, hF_split]
      simp_rw [hterm_g, hterm_F]
      exact Equiv.sum_comp (Equiv.addRight k : Fin n ≃ Fin n)
        (fun i ↦ if d < ‖c i‖ₑ then a else 0)
  let gX : Fin n → X := fun k ↦ ofEquimeasurableENorm (hg_equi k)
  have hgX_norm : ∀ k, ‖gX k‖ = ‖f‖ := fun k ↦ norm_ofEquimeasurableENorm (hg_equi k)
  let S : ℝ := ∑ i : Fin n, |c i|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let avgX : X := ∑ k : Fin n, gX k
  have havg_eq : KoetheFunctionSpace.toAEEqFun (μ := μ) avgX =
      KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.const μ X S) := by
    apply AEEqFun.ext
    rw [map_sum, KoetheFunctionSpace.toAEEqFun_const]
    have hcov_ae : ∀ᵐ ω ∂μ, ω ∈ ⋃ i : Fin n, A i := by
      rw [ae_iff, show {ω : Ω | ¬ ω ∈ ⋃ i, A i} = univ \ ⋃ i, A i by ext; simp]
      exact hA_null
    have hmk_all : ∀ k : Fin n, ((g_dom k : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ ∑ i : Fin n, (A i).indicator (fun _ ↦ |c (i + k)|) ω := fun k ↦
      AEEqFun.coeFn_mk _ _
    have hgX_ae : ∀ k : Fin n,
        (KoetheFunctionSpace.toAEEqFun (μ := μ) (gX k) : Ω → ℝ) =ᵐ[μ] (g_dom k : Ω → ℝ) := by
      intro k
      have h := toAEEqFun_ofEquimeasurableENorm (hg_equi k)
      exact Eventually.of_forall fun ω ↦ by rw [h]
    filter_upwards [AEEqFun.coeFn_fun_finsetSum Finset.univ
        (fun k ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (gX k)),
      ae_all_iff.mpr fun k ↦ hgX_ae k, ae_all_iff.mpr fun k ↦ hmk_all k,
      AEEqFun.coeFn_const Ω S, hcov_ae]
      with ω hsum hgx hmk hc_S hωU
    rw [hsum, hc_S, Function.const_apply]
    simp_rw [hgx, hmk]
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hωU
    have hterm_k : ∀ k : Fin n,
        (∑ i : Fin n, (A i).indicator (fun _ ↦ |c (i + k)|) ω) = |c (i₀ + k)| := fun k ↦
      (Finset.sum_eq_single i₀ (fun j _ hji ↦ indicator_of_notMem
        (Set.disjoint_left.1 (hA_disj hji.symm) hi₀) _)
        (fun h ↦ (h (Finset.mem_univ i₀)).elim)).trans (indicator_of_mem hi₀ _)
    simp_rw [hterm_k]
    exact Equiv.sum_comp (Equiv.addLeft i₀ : Fin n ≃ Fin n) (fun j ↦ |c j|)
  have hS_norm_le : S * ‖KoetheFunctionSpace.constOne μ X‖ ≤ (n : ℝ) * ‖f‖ := by
    have hconst_eq : avgX = KoetheFunctionSpace.const μ X S := KoetheFunctionSpace.ext havg_eq
    calc S * ‖KoetheFunctionSpace.constOne μ X‖
        = |S| * ‖KoetheFunctionSpace.constOne μ X‖ := by rw [abs_of_nonneg hS_nn]
      _ = ‖KoetheFunctionSpace.const μ X S‖ := (KoetheFunctionSpace.norm_const S).symm
      _ = ‖avgX‖ := by rw [← hconst_eq]
      _ ≤ ∑ k : Fin n, ‖gX k‖ := norm_sum_le Finset.univ gX
      _ = (n : ℝ) * ‖f‖ := by simp [hgX_norm, Finset.sum_const, nsmul_eq_mul]
  have hlint_eq : (∫⁻ ω, ‖F ω‖ₑ ∂μ) = ENNReal.ofReal S * a := by
    have hcov_null : μ (univ \ ⋃ i, A i) = 0 := hA_null
    have hsplit : (∫⁻ ω, ‖F ω‖ₑ ∂μ) = ∑ i : Fin n, ∫⁻ ω in A i, ‖F ω‖ₑ ∂μ := by
      have h_eq : (∫⁻ ω, ‖F ω‖ₑ ∂μ) = ∫⁻ ω in ⋃ i, A i, ‖F ω‖ₑ ∂μ := by
        rw [← setLIntegral_univ]
        have hu : (⋃ i : Fin n, A i) ∪ (univ \ ⋃ i, A i) = univ :=
          Set.union_sdiff_cancel (subset_univ _)
        conv_lhs => rw [← hu]
        rw [lintegral_union (MeasurableSet.univ.diff (MeasurableSet.iUnion hAm))
          disjoint_sdiff_self_right, setLIntegral_measure_zero (univ \ ⋃ i, A i) _ hcov_null,
          add_zero]
      rw [h_eq, lintegral_iUnion hAm hA_disj, tsum_fintype]
    have hterm : ∀ i : Fin n, ∫⁻ ω in A i, ‖F ω‖ₑ ∂μ = ENNReal.ofReal |c i| * a := fun i ↦ by
      have hae : (fun ω ↦ ‖F ω‖ₑ) =ᵐ[μ.restrict (A i)] fun _ ↦ ENNReal.ofReal |c i| :=
        (hc_ae i).mono fun ω hω ↦ by dsimp only; rw [hω, Real.eNorm_eq_ofReal_abs]
      rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ, hA_mass i]
    rw [hsplit]
    simp_rw [hterm, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    rfl
  rw [hlint_eq, mul_assoc, mul_comm a, ← mul_assoc]
  have hna_real : (n : ℝ)⁻¹ = a.toReal := by
    have h1 := congrArg ENNReal.toReal hna
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h1
    exact (eq_inv_of_mul_eq_one_right h1).symm
  have ha_eq : a = ENNReal.ofReal (n : ℝ)⁻¹ := by
    rw [hna_real, ENNReal.ofReal_toReal ha_lt.ne]
  rw [ha_eq, ← ENNReal.ofReal_mul hS_nn, ← ENNReal.ofReal_mul (mul_nonneg hS_nn (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  calc S * ‖KoetheFunctionSpace.constOne μ X‖ * (n : ℝ)⁻¹
      = (S * ‖KoetheFunctionSpace.constOne μ X‖) / (n : ℝ) := by ring
    _ ≤ ((n : ℝ) * ‖f‖) / (n : ℝ) := by gcongr
    _ = ‖f‖ := by rw [mul_div_cancel_left₀ _ hn_pos.ne']

private lemma lintegral_enorm_mul_constOne_le_of_atomless [IsAtomless μ] (f : X) :
    (∫⁻ ω, ‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ω‖ₑ ∂μ) *
      ENNReal.ofReal ‖KoetheFunctionSpace.constOne μ X‖ ≤ ENNReal.ofReal ‖f‖ := by
  classical
  let F := KoetheFunctionSpace.toAEEqFun (μ := μ) f
  let dr := μ.decreasingRearrangement (‖F ·‖ₑ)
  obtain ⟨U, hU_meas, hU_mem, hU_map⟩ := IsAtomless.exists_uniform_Ioo μ
  have hm_bound : ∀ m : ℕ, 1 ≤ m →
      (∑ j : Fin m, (m : ℝ≥0∞)⁻¹ * dr (((j.val : ℝ) + 1) / (m : ℝ))) *
        ENNReal.ofReal ‖KoetheFunctionSpace.constOne μ X‖ ≤ ENNReal.ofReal ‖f‖ := fun m hm ↦ by
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hdr_fin : ∀ j : Fin m, dr (((j.val : ℝ) + 1) / (m : ℝ)) < ∞ := fun j ↦
      μ.decreasingRearrangement_lt_top_of_superlevels F.measurable.eNorm.aemeasurable
        (Eventually.of_forall fun ω ↦ by simp [Real.eNorm_eq_ofReal_abs])
        ENNReal.zero_ne_top (measure_ne_top μ _) (by positivity)
    let c : Fin m → ℝ := fun j ↦ (dr (((j.val : ℝ) + 1) / (m : ℝ))).toReal
    have hc_nn : ∀ j, 0 ≤ c j := fun _ ↦ ENNReal.toReal_nonneg
    let B : Fin m → Set Ω := fun j ↦
      U ⁻¹' Ioc ((j.val : ℝ) / (m : ℝ)) (((j.val : ℝ) + 1) / (m : ℝ))
    have hBm : ∀ j, MeasurableSet (B j) := fun j ↦ hU_meas measurableSet_Ioc
    have hB_disj : Pairwise (fun i j : Fin m ↦ Disjoint (B i) (B j)) := fun i j hij ↦ by
      refine Set.disjoint_left.mpr fun ω hi hj ↦ ?_
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · have hle : ((i.val : ℝ) + 1) / (m : ℝ) ≤ (j.val : ℝ) / (m : ℝ) := by
          gcongr; exact_mod_cast hlt
        linarith [hi.2, hj.1]
      · have hle : ((j.val : ℝ) + 1) / (m : ℝ) ≤ (i.val : ℝ) / (m : ℝ) := by
          gcongr; exact_mod_cast hlt
        linarith [hi.1, hj.2]
    have hB_mass : ∀ j : Fin m, μ (B j) = (m : ℝ≥0∞)⁻¹ := fun j ↦ by
      dsimp only [B]
      rw [← Measure.map_apply hU_meas measurableSet_Ioc, hU_map,
        Measure.restrict_apply measurableSet_Ioc]
      have h_lo : Ioo ((j.val : ℝ) / (m : ℝ)) (((j.val : ℝ) + 1) / (m : ℝ)) ⊆
          Ioc ((j.val : ℝ) / (m : ℝ)) (((j.val : ℝ) + 1) / (m : ℝ)) ∩ Ioo 0 1 := fun x hx ↦
        ⟨⟨hx.1, hx.2.le⟩, lt_of_le_of_lt (by positivity) hx.1,
          hx.2.trans_le (div_le_one_of_le₀ (by exact_mod_cast j.isLt) hm_pos.le)⟩
      have hdiff : ((j.val : ℝ) + 1) / (m : ℝ) - (j.val : ℝ) / (m : ℝ) = (m : ℝ)⁻¹ := by
        field_simp; ring
      have hvol_ioc : volume (Ioc ((j.val : ℝ) / (m : ℝ)) (((j.val : ℝ) + 1) / (m : ℝ))) =
          (m : ℝ≥0∞)⁻¹ := by
        rw [Real.volume_Ioc, hdiff, ENNReal.ofReal_inv_of_pos hm_pos, ENNReal.ofReal_natCast]
      have hvol_ioo : volume (Ioo ((j.val : ℝ) / (m : ℝ)) (((j.val : ℝ) + 1) / (m : ℝ))) =
          (m : ℝ≥0∞)⁻¹ := by
        rw [Real.volume_Ioo, hdiff, ENNReal.ofReal_inv_of_pos hm_pos, ENNReal.ofReal_natCast]
      exact le_antisymm ((measure_mono inter_subset_left).trans_eq hvol_ioc)
        (hvol_ioo.symm.trans_le (measure_mono h_lo))
    let step : Ω → ℝ := fun ω ↦ ∑ j : Fin m, (B j).indicator (fun _ ↦ c j) ω
    have hstep_meas : Measurable step :=
      Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hBm j)
    let r_val : Fin m → ℝ := fun j ↦ ((j.val : ℝ) + 1) / (m : ℝ)
    let W : Fin m → Set Ω := fun j ↦ U ⁻¹' Ioc 0 (r_val j)
    have hWm : ∀ j, MeasurableSet (W j) := fun j ↦ hU_meas measurableSet_Ioc
    have hW_mono : Monotone W := fun j₁ j₂ hj ω hω ↦ ⟨hω.1, hω.2.trans (by
      dsimp only [r_val]; gcongr; exact_mod_cast hj)⟩
    have hW_meas_val : ∀ j : Fin m, μ (W j) = ENNReal.ofReal (r_val j) := fun j ↦ by
      dsimp only [W]
      rw [← Measure.map_apply hU_meas measurableSet_Ioc, hU_map,
        Measure.restrict_apply measurableSet_Ioc]
      have hj_le : r_val j ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast j.isLt) hm_pos.le
      have h_lo : Ioo 0 (r_val j) ⊆ Ioc 0 (r_val j) ∩ Ioo 0 1 := fun x hx ↦
        ⟨⟨hx.1, hx.2.le⟩, hx.1, hx.2.trans_le hj_le⟩
      have hvol_ioc : volume (Ioc 0 (r_val j)) = ENNReal.ofReal (r_val j) := by
        rw [Real.volume_Ioc, sub_zero]
      have hvol_ioo : volume (Ioo 0 (r_val j)) = ENNReal.ofReal (r_val j) := by
        rw [Real.volume_Ioo, sub_zero]
      exact le_antisymm ((measure_mono inter_subset_left).trans_eq hvol_ioc)
        (hvol_ioo.symm.trans_le (measure_mono h_lo))
    have hstep_norm_le : ∃ stepX : X,
        KoetheFunctionSpace.toAEEqFun (μ := μ) stepX =
          AEEqFun.mk step hstep_meas.aestronglyMeasurable ∧ ‖stepX‖ ≤ ‖f‖ := by
      have hc_anti : Antitone c := fun j₁ j₂ hj ↦ ENNReal.toReal_mono (hdr_fin j₁).ne
        (μ.antitone_decreasingRearrangement _ (by
          change ((j₁.val : ℝ) + 1) / (m : ℝ) ≤ ((j₂.val : ℝ) + 1) / (m : ℝ)
          gcongr; exact_mod_cast hj))
      let α : Fin m → ℝ := fun j ↦ c j - (if hj : j.val + 1 < m then c ⟨j.val + 1, hj⟩ else 0)
      have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ by
        dsimp only [α]; split_ifs with hj
        · exact sub_nonneg.mpr (hc_anti (Fin.mk_le_mk.mpr (Nat.le_succ _)))
        · simp [hc_nn j]
      have hF_dom_m : Measurable (fun ω ↦ ‖F ω‖ₑ) := F.measurable.eNorm
      have hF_dom_fin : ∀ ω, ‖F ω‖ₑ < ∞ := fun ω ↦ by simp [Real.eNorm_eq_ofReal_abs]
      have hS_step : ∀ j : Fin m, μ.real (W j) = r_val j := fun j ↦ by
        rw [measureReal_def, hW_meas_val j,
          ENNReal.toReal_ofReal (by dsimp only [r_val]; positivity)]
      have hW_split : ∀ ω, (∑ j : Fin m, (B j).indicator (fun _ ↦ c j) ω) =
          ∑ j : Fin m, (W j).indicator (fun _ ↦ α j) ω := fun ω ↦ by
        rcases le_or_gt (U ω) 0 with h0 | h0
        · exfalso; exact h0.not_gt (hU_mem ω).1
        rcases le_or_gt 1 (U ω) with h1 | h1
        · exfalso; exact h1.not_gt (hU_mem ω).2
        have hW_ne : (Finset.univ.filter fun j : Fin m ↦ ω ∈ W j).Nonempty := by
          refine ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hr_last : r_val ⟨m - 1, Nat.sub_lt hm one_pos⟩ = 1 := by
            dsimp only [r_val]
            rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel, div_self hm_pos.ne']
          exact ⟨h0, hr_last ▸ h1.le⟩
        have h_min_eq := (sum_indicator_monotone_chain_eq_min (v := c) hW_mono hW_ne).symm
        let j₀ := (Finset.univ.filter fun j : Fin m ↦ ω ∈ W j).min' hW_ne
        have hj₀_mem : ω ∈ W j₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hW_ne)).2
        have hB_mem : ω ∈ B j₀ := by
          refine ⟨?_, hj₀_mem.2⟩
          by_cases hjz : j₀.val = 0
          · simpa [hjz] using h0
          · let j_prev : Fin m :=
              ⟨j₀.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hjz) one_pos) j₀.isLt⟩
            have hj_prev : j_prev < j₀ :=
              Fin.mk_lt_mk.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hjz) one_pos)
            have hnot : ω ∉ W j_prev := fun hmem ↦
              (Finset.min'_le _ j_prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)).not_gt
                hj_prev
            have hlt_prev : r_val j_prev < U ω := by
              by_contra hle; push Not at hle
              exact hnot ⟨h0, hle⟩
            have hadd : r_val j_prev = (j₀.val : ℝ) / (m : ℝ) := by
              dsimp only [r_val, j_prev]
              have hnat : j₀.val - 1 + 1 = j₀.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hjz)
              rw [show ((j₀.val - 1 : ℕ) : ℝ) + 1 = ((j₀.val - 1 + 1 : ℕ) : ℝ) by
                push_cast; rfl, hnat]
            rwa [hadd] at hlt_prev
        exact ((Finset.sum_eq_single j₀ (fun k _ hkj ↦ indicator_of_notMem
          (Set.disjoint_left.1 (hB_disj hkj.symm) hB_mem) _)
          (fun h ↦ (h (Finset.mem_univ j₀)).elim)).trans (indicator_of_mem hB_mem _)).trans h_min_eq
      obtain ⟨E', hE'm, hE'mono, hE'eq, -, hE'sand⟩ :=
        exists_monotone_measure_eq_and_setLIntegral_eq_sandwich (Or.inl ‹IsAtomless μ›) hF_dom_m
          hF_dom_fin hWm hW_mono
      have hE'pos : ∀ j : Fin m, 0 < μ (E' j) := fun j ↦ by
        rw [hE'eq j, hW_meas_val j, ENNReal.ofReal_pos]; dsimp [r_val]; positivity
      have hE'sub : ∀ j : Fin m, E' j ⊆ {ω | c j ≤ |F ω|} := fun j ω hω ↦ by
        have hj_pos : 0 < μ (W j) := by
          rw [hW_meas_val j, ENNReal.ofReal_pos]; dsimp [r_val]; positivity
        have hle := (hE'sand j).2 hj_pos hω
        rw [hS_step j] at hle
        change dr (r_val j) ≤ ‖F ω‖ₑ at hle
        rw [Real.eNorm_eq_ofReal_abs] at hle
        have h1 : ENNReal.ofReal (c j) ≤ ENNReal.ofReal |F ω| := by
          simpa only [c, r_val, ENNReal.ofReal_toReal (hdr_fin j).ne] using hle
        exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp h1
      let ψ : Ω → ℝ := fun ω ↦ ∑ j : Fin m, (E' j).indicator (fun _ ↦ α j) ω
      have hψ_meas : Measurable ψ :=
        Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hE'm j)
      have hψ_le_F : ∀ ω, |ψ ω| ≤ |F ω| := fun ω ↦ by
        have hψ_nn : 0 ≤ ψ ω :=
          Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ hα_nn j) ω
        rw [abs_of_nonneg hψ_nn]
        by_cases hne : (Finset.univ.filter fun j : Fin m ↦ ω ∈ E' j).Nonempty
        · dsimp only [ψ]
          rw [sum_indicator_monotone_chain_eq_min hE'mono hne]
          exact hE'sub _ (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        · have h0 : ψ ω = 0 := Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem
            (fun hj ↦ hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) _
          rw [h0]; exact abs_nonneg _
      have hψ_abs_dom : |AEEqFun.mk ψ hψ_meas.aestronglyMeasurable| ≤ |F| := by
        rw [← AEEqFun.coeFn_le]
        filter_upwards [AEEqFun.coeFn_abs (AEEqFun.mk ψ hψ_meas.aestronglyMeasurable),
          AEEqFun.coeFn_mk ψ hψ_meas.aestronglyMeasurable, AEEqFun.coeFn_abs F] with ω ha1 hmk ha2
        rw [ha1, hmk, ha2]; exact hψ_le_F ω
      let ψX : X := KoetheFunctionSpace.ofAbsLe hψ_abs_dom
      have hψX_norm : ‖ψX‖ ≤ ‖f‖ := KoetheFunctionSpace.norm_ofAbsLe_le hψ_abs_dom
      have hψ_equi :
          EquimeasurableENorm (AEEqFun.mk (μ := μ) step hstep_meas.aestronglyMeasurable) μ
            (KoetheFunctionSpace.toAEEqFun (μ := μ) ψX) μ := by
        rw [KoetheFunctionSpace.toAEEqFun_ofAbsLe hψ_abs_dom]
        refine equimeasurableENorm_iff.mpr fun d ↦ ?_
        have hstep_ae : (AEEqFun.mk (μ := μ) step hstep_meas.aestronglyMeasurable : Ω → ℝ) =ᵐ[μ]
            fun ω ↦ ∑ j : Fin m, (W j).indicator (fun _ ↦ α j) ω :=
          (AEEqFun.coeFn_mk step _).trans (Eventually.of_forall hW_split)
        have hψ_ae : (AEEqFun.mk (μ := μ) ψ hψ_meas.aestronglyMeasurable : Ω → ℝ) =ᵐ[μ] ψ :=
          AEEqFun.coeFn_mk ψ _
        have h1 : μ {ω | d < ‖(AEEqFun.mk (μ := μ) step
              hstep_meas.aestronglyMeasurable : Ω → ℝ) ω‖ₑ} =
            μ {ω | d < ‖∑ j : Fin m, (W j).indicator (fun _ ↦ α j) ω‖ₑ} :=
          measure_setOf_lt_eq_of_ae_eq
            (hstep_ae.mono fun _ hω ↦ congrArg (fun r : ℝ ↦ ‖r‖ₑ) hω) d
        have h2 : μ {ω | d < ‖(AEEqFun.mk (μ := μ) ψ
              hψ_meas.aestronglyMeasurable : Ω → ℝ) ω‖ₑ} =
            μ {ω | d < ‖∑ j : Fin m, (E' j).indicator (fun _ ↦ α j) ω‖ₑ} :=
          measure_setOf_lt_eq_of_ae_eq
            (hψ_ae.mono fun _ hω ↦ congrArg (fun r : ℝ ↦ ‖r‖ₑ) hω) d
        rw [h1, h2,
          setOf_lt_enorm_sum_indicator_monotone_chain hc_anti hc_nn hW_mono d,
          setOf_lt_enorm_sum_indicator_monotone_chain hc_anti hc_nn hE'mono d]
        split_ifs <;> simp [hE'eq]
      exact ⟨ofEquimeasurableENorm hψ_equi, toAEEqFun_ofEquimeasurableENorm hψ_equi,
        (norm_ofEquimeasurableENorm hψ_equi).trans_le hψX_norm⟩
    obtain ⟨stepX, hstep_eq, hstep_norm⟩ := hstep_norm_le
    let cyclic : Fin m → Ω → ℝ := fun k ω ↦
      ∑ j : Fin m, (B j).indicator (fun _ ↦ c (j + k)) ω
    have hcyclic_meas : ∀ k, Measurable (cyclic k) := fun k ↦
      Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hBm j)
    have hcyclic_equi : ∀ k : Fin m,
        EquimeasurableENorm (AEEqFun.mk (μ := μ) (cyclic k) (hcyclic_meas k).aestronglyMeasurable) μ
          (KoetheFunctionSpace.toAEEqFun (μ := μ) stepX) μ := fun k ↦ by
      rw [hstep_eq]
      refine equimeasurableENorm_iff.mpr fun d ↦ ?_
      let cycA : Ω →ₘ[μ] ℝ :=
        AEEqFun.mk (μ := μ) (cyclic k) (hcyclic_meas k).aestronglyMeasurable
      have hcy_ae : (cycA : Ω → ℝ) =ᵐ[μ] cyclic k := AEEqFun.coeFn_mk _ _
      have hst_ae : (AEEqFun.mk (μ := μ) step hstep_meas.aestronglyMeasurable : Ω → ℝ) =ᵐ[μ]
          step := AEEqFun.coeFn_mk _ _
      have hcov_ae : ∀ᵐ ω ∂μ, ∃ j : Fin m, ω ∈ B j := Eventually.of_forall fun ω ↦ by
        rcases le_or_gt (U ω) 0 with h0 | h0
        · exact (h0.not_gt (hU_mem ω).1).elim
        rcases le_or_gt 1 (U ω) with h1 | h1
        · exact (h1.not_gt (hU_mem ω).2).elim
        have hne :
            (Finset.univ.filter fun j : Fin m ↦ U ω ≤ ((j.val : ℝ) + 1) / (m : ℝ)).Nonempty :=
          ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel, div_self hm_pos.ne']; exact h1.le⟩⟩
        let j₀ := (Finset.univ.filter fun j : Fin m ↦ U ω ≤ ((j.val : ℝ) + 1) / (m : ℝ)).min' hne
        refine ⟨j₀, ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
        by_cases hjz : j₀.val = 0
        · simpa [hjz] using h0
        · let j_prev : Fin m :=
            ⟨j₀.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hjz) one_pos) j₀.isLt⟩
          have hj_prev : j_prev < j₀ :=
            Fin.mk_lt_mk.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hjz) one_pos)
          by_contra hle; push Not at hle
          have hmem : U ω ≤ ((j_prev.val : ℝ) + 1) / (m : ℝ) := by
            have hadd : ((j_prev.val : ℝ) + 1) = (j₀.val : ℝ) := by
              have hnat : j_prev.val + 1 = j₀.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hjz)
              exact_mod_cast hnat
            rw [hadd]; exact hle
          exact (Finset.min'_le _ j_prev
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)).not_gt hj_prev
      have hcy_split : μ {ω | d < ‖(cycA : Ω → ℝ) ω‖ₑ} =
          ∑ j : Fin m, μ ({ω | d < ‖c (j + k)‖ₑ} ∩ B j) := by
        have h_ae_set : {ω | d < ‖(cycA : Ω → ℝ) ω‖ₑ} =ᵐ[μ]
            ⋃ j : Fin m, {ω | d < ‖c (j + k)‖ₑ} ∩ B j := by
          rw [ae_eq_set]
          refine ⟨measure_mono_null (fun ω ⟨h1, h2⟩ ↦ ?_) (ae_iff.mp (hcy_ae.and hcov_ae)),
            measure_mono_null (fun ω ⟨h1, h2⟩ ↦ ?_) (ae_iff.mp hcy_ae)⟩
          · rintro ⟨hω, ⟨j₀, hj₀⟩⟩; apply h2; refine mem_iUnion.mpr ⟨j₀, ?_, hj₀⟩
            have hsum_eq : cyclic k ω = c (j₀ + k) :=
              (Finset.sum_eq_single j₀ (fun j _ hj ↦ indicator_of_notMem
                (Set.disjoint_left.1 (hB_disj hj.symm) hj₀) _)
                (fun h ↦ (h (Finset.mem_univ j₀)).elim)).trans (indicator_of_mem hj₀ _)
            change d < ‖c (j₀ + k)‖ₑ
            change d < ‖(cycA : Ω → ℝ) ω‖ₑ at h1
            rwa [hω, hsum_eq] at h1
          · intro hω; apply h2
            rcases mem_iUnion.mp h1 with ⟨j, hlt, hj⟩
            have hsum_eq : cyclic k ω = c (j + k) :=
              (Finset.sum_eq_single j (fun j' _ hj' ↦ indicator_of_notMem
                (Set.disjoint_left.1 (hB_disj hj'.symm) hj) _)
                (fun h ↦ (h (Finset.mem_univ j)).elim)).trans (indicator_of_mem hj _)
            change d < ‖(cycA : Ω → ℝ) ω‖ₑ
            change d < ‖c (j + k)‖ₑ at hlt
            rwa [hω, hsum_eq]
        rw [measure_congr h_ae_set, measure_iUnion
          (fun i j hij ↦ (hB_disj hij).mono inter_subset_right inter_subset_right)
          (fun j ↦ (measurableSet_lt measurable_const measurable_const).inter (hBm j)),
          tsum_fintype]
      have hst_split : μ {ω | d < ‖(AEEqFun.mk (μ := μ) step
            hstep_meas.aestronglyMeasurable : Ω → ℝ) ω‖ₑ} =
          ∑ j : Fin m, μ ({ω | d < ‖c j‖ₑ} ∩ B j) := by
        let stepA : Ω →ₘ[μ] ℝ :=
          AEEqFun.mk (μ := μ) step hstep_meas.aestronglyMeasurable
        have hst_ae' : (stepA : Ω → ℝ) =ᵐ[μ] step := AEEqFun.coeFn_mk _ _
        have h_ae_set : {ω | d < ‖(stepA : Ω → ℝ) ω‖ₑ} =ᵐ[μ]
            ⋃ j : Fin m, {ω | d < ‖c j‖ₑ} ∩ B j := by
          rw [ae_eq_set]
          refine ⟨measure_mono_null (fun ω ⟨h1, h2⟩ ↦ ?_) (ae_iff.mp (hst_ae'.and hcov_ae)),
            measure_mono_null (fun ω ⟨h1, h2⟩ ↦ ?_) (ae_iff.mp hst_ae')⟩
          · rintro ⟨hω, ⟨j₀, hj₀⟩⟩; apply h2; refine mem_iUnion.mpr ⟨j₀, ?_, hj₀⟩
            have hsum_eq : step ω = c j₀ :=
              (Finset.sum_eq_single j₀ (fun j _ hj ↦ indicator_of_notMem
                (Set.disjoint_left.1 (hB_disj hj.symm) hj₀) _)
                (fun h ↦ (h (Finset.mem_univ j₀)).elim)).trans (indicator_of_mem hj₀ _)
            change d < ‖c j₀‖ₑ
            change d < ‖(stepA : Ω → ℝ) ω‖ₑ at h1
            rwa [hω, hsum_eq] at h1
          · intro hω; apply h2
            rcases mem_iUnion.mp h1 with ⟨j, hlt, hj⟩
            have hsum_eq : step ω = c j :=
              (Finset.sum_eq_single j (fun j' _ hj' ↦ indicator_of_notMem
                (Set.disjoint_left.1 (hB_disj hj'.symm) hj) _)
                (fun h ↦ (h (Finset.mem_univ j)).elim)).trans (indicator_of_mem hj _)
            change d < ‖(stepA : Ω → ℝ) ω‖ₑ
            change d < ‖c j‖ₑ at hlt
            rwa [hω, hsum_eq]
        rw [measure_congr h_ae_set, measure_iUnion
          (fun i j hij ↦ (hB_disj hij).mono inter_subset_right inter_subset_right)
          (fun j ↦ (measurableSet_lt measurable_const measurable_const).inter (hBm j)),
          tsum_fintype]
      rw [hcy_split, hst_split]
      have hterm : ∀ j : Fin m, ∀ r : ℝ,
          μ ({ω | d < ‖r‖ₑ} ∩ B j) = if d < ‖r‖ₑ then (m : ℝ≥0∞)⁻¹ else 0 := fun j r ↦ by
        split_ifs with hr
        · rw [show {ω : Ω | d < ‖r‖ₑ} = univ by ext; simp [hr], univ_inter, hB_mass j]
        · rw [show {ω : Ω | d < ‖r‖ₑ} = ∅ by ext; simp [hr], empty_inter, measure_empty]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight k : Fin m ≃ Fin m)
        (fun j ↦ if d < ‖c j‖ₑ then (m : ℝ≥0∞)⁻¹ else 0)
    let gX : Fin m → X := fun k ↦ ofEquimeasurableENorm (hcyclic_equi k)
    have hgX_norm : ∀ k, ‖gX k‖ ≤ ‖f‖ := fun k ↦
      (norm_ofEquimeasurableENorm (hcyclic_equi k)).trans_le hstep_norm
    let S : ℝ := ∑ j : Fin m, c j
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hc_nn j
    let avgX : X := ∑ k : Fin m, gX k
    have havg_eq : KoetheFunctionSpace.toAEEqFun (μ := μ) avgX =
        KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.const μ X S) := by
      apply AEEqFun.ext
      rw [map_sum, KoetheFunctionSpace.toAEEqFun_const]
      have hcov_ae : ∀ᵐ ω ∂μ, ∃ j : Fin m, ω ∈ B j := Eventually.of_forall fun ω ↦ by
        rcases le_or_gt (U ω) 0 with h0 | h0
        · exact (h0.not_gt (hU_mem ω).1).elim
        rcases le_or_gt 1 (U ω) with h1 | h1
        · exact (h1.not_gt (hU_mem ω).2).elim
        have hne :
            (Finset.univ.filter fun j : Fin m ↦ U ω ≤ ((j.val : ℝ) + 1) / (m : ℝ)).Nonempty :=
          ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel, div_self hm_pos.ne']; exact h1.le⟩⟩
        let j₀ := (Finset.univ.filter fun j : Fin m ↦ U ω ≤ ((j.val : ℝ) + 1) / (m : ℝ)).min' hne
        refine ⟨j₀, ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
        by_cases hjz : j₀.val = 0
        · simpa [hjz] using h0
        · let j_prev : Fin m :=
            ⟨j₀.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hjz) one_pos) j₀.isLt⟩
          have hj_prev : j_prev < j₀ :=
            Fin.mk_lt_mk.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hjz) one_pos)
          by_contra hle; push Not at hle
          have hmem : U ω ≤ ((j_prev.val : ℝ) + 1) / (m : ℝ) := by
            have hadd : ((j_prev.val : ℝ) + 1) = (j₀.val : ℝ) := by
              have hnat : j_prev.val + 1 = j₀.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hjz)
              exact_mod_cast hnat
            rw [hadd]; exact hle
          exact (Finset.min'_le _ j_prev
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)).not_gt hj_prev
      have hmk_all : ∀ k : Fin m,
          ((AEEqFun.mk (μ := μ) (cyclic k)
            (hcyclic_meas k).aestronglyMeasurable : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] cyclic k :=
        fun k ↦ AEEqFun.coeFn_mk _ _
      have hgX_ae : ∀ k : Fin m,
          (KoetheFunctionSpace.toAEEqFun (μ := μ) (gX k) : Ω → ℝ) =ᵐ[μ]
            (AEEqFun.mk (μ := μ) (cyclic k)
              (hcyclic_meas k).aestronglyMeasurable : Ω → ℝ) := by
        intro k
        have h := toAEEqFun_ofEquimeasurableENorm (hcyclic_equi k)
        exact Eventually.of_forall fun ω ↦ by rw [h]
      filter_upwards [AEEqFun.coeFn_fun_finsetSum Finset.univ
          (fun k ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (gX k)),
        ae_all_iff.mpr fun k ↦ hgX_ae k, ae_all_iff.mpr fun k ↦ hmk_all k,
        AEEqFun.coeFn_const Ω S, hcov_ae]
        with ω hsum hgx hmk hc_S ⟨j₀, hj₀⟩
      rw [hsum, hc_S, Function.const_apply]
      simp_rw [hgx, hmk]
      have hterm_k : ∀ k : Fin m, cyclic k ω = c (j₀ + k) := fun k ↦
        (Finset.sum_eq_single j₀ (fun j _ hj ↦ indicator_of_notMem
          (Set.disjoint_left.1 (hB_disj hj.symm) hj₀) _)
          (fun h ↦ (h (Finset.mem_univ j₀)).elim)).trans (indicator_of_mem hj₀ _)
      simp_rw [hterm_k]
      exact Equiv.sum_comp (Equiv.addLeft j₀ : Fin m ≃ Fin m) c
    have hS_norm_le : S * ‖KoetheFunctionSpace.constOne μ X‖ ≤ (m : ℝ) * ‖f‖ := by
      have hconst_eq : avgX = KoetheFunctionSpace.const μ X S := KoetheFunctionSpace.ext havg_eq
      calc S * ‖KoetheFunctionSpace.constOne μ X‖
          = |S| * ‖KoetheFunctionSpace.constOne μ X‖ := by rw [abs_of_nonneg hS_nn]
        _ = ‖KoetheFunctionSpace.const μ X S‖ := (KoetheFunctionSpace.norm_const S).symm
        _ = ‖avgX‖ := by rw [← hconst_eq]
        _ ≤ ∑ k : Fin m, ‖gX k‖ := norm_sum_le Finset.univ gX
        _ ≤ ∑ _k : Fin m, ‖f‖ := Finset.sum_le_sum fun k _ ↦ hgX_norm k
        _ = (m : ℝ) * ‖f‖ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_eq : (∑ j : Fin m, (m : ℝ≥0∞)⁻¹ * dr (((j.val : ℝ) + 1) / (m : ℝ))) =
        ENNReal.ofReal (S / (m : ℝ)) := by
      have hterm : ∀ j : Fin m, (m : ℝ≥0∞)⁻¹ * dr (((j.val : ℝ) + 1) / (m : ℝ)) =
          ENNReal.ofReal (c j / (m : ℝ)) := fun j ↦ by
        rw [← ENNReal.ofReal_toReal (hdr_fin j).ne, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_inv_of_pos hm_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), mul_comm, ← div_eq_mul_inv]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (hc_nn j) hm_pos.le,
        ← Finset.sum_div]
    rw [hsum_eq, ← ENNReal.ofReal_mul (div_nonneg hS_nn hm_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (S / (m : ℝ)) * ‖KoetheFunctionSpace.constOne μ X‖
        = (S * ‖KoetheFunctionSpace.constOne μ X‖) / (m : ℝ) := by ring
      _ ≤ ((m : ℝ) * ‖f‖) / (m : ℝ) := by gcongr
      _ = ‖f‖ := by rw [mul_div_cancel_left₀ _ hm_pos.ne']
  have hdr_lint : (∫⁻ ω, ‖F ω‖ₑ ∂μ) = ∫⁻ t in Ioc (0 : ℝ) 1, dr t := by
    have h1 : (∫⁻ ω, ‖F ω‖ₑ ∂μ) = ∫⁻ t in Ioi (0 : ℝ), dr t :=
      (μ.lintegral_decreasingRearrangement F.measurable.eNorm.aemeasurable).symm
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi (zero_le_one)).symm
    have htail : ∫⁻ t in Ioi (1 : ℝ), dr t = 0 := by
      have h0 : EqOn dr (fun _ ↦ 0) (Ioi (1 : ℝ)) := fun t ht ↦ by
        rw [← nonpos_iff_eq_zero]
        refine μ.decreasingRearrangement_le_iff.mpr ?_
        calc μ {y | 0 < ‖F y‖ₑ} ≤ μ univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
          _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
          _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal ht.le
      rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero]
    rw [h1, hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), htail, add_zero]
  have hriemann_sup : (∫⁻ t in Ioc (0 : ℝ) 1, dr t) ≤
      ⨆ m : ℕ, ∑ j : Fin (m + 1), ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        dr (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) := by
    let phi : ℕ → ℝ → ℝ≥0∞ := fun m t ↦
      ∑ j : Fin (m + 1), (Ioc ((j.val : ℝ) / ((m + 1 : ℕ) : ℝ))
        (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))).indicator
        (fun _ ↦ dr (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))) t
    have hphi_int : ∀ m : ℕ, (∫⁻ t in Ioc (0 : ℝ) 1, phi m t) =
        ∑ j : Fin (m + 1), ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          dr (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) := fun m ↦ by
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hsum_int :
          (∫⁻ t in Ioc (0 : ℝ) 1, ∑ j : Fin (m + 1),
            (Ioc ((j.val : ℝ) / ((m + 1 : ℕ) : ℝ))
              (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))).indicator
              (fun _ ↦ dr (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))) t) =
          ∑ j : Fin (m + 1), ∫⁻ t in Ioc (0 : ℝ) 1,
            (Ioc ((j.val : ℝ) / ((m + 1 : ℕ) : ℝ))
              (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))).indicator
              (fun _ ↦ dr (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))) t :=
        lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator measurableSet_Ioc
      rw [show (∫⁻ t in Ioc (0 : ℝ) 1, phi m t) =
          ∫⁻ t in Ioc (0 : ℝ) 1, ∑ j : Fin (m + 1),
            (Ioc ((j.val : ℝ) / ((m + 1 : ℕ) : ℝ))
              (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))).indicator
              (fun _ ↦ dr (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))) t from rfl, hsum_int]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : Ioc ((j.val : ℝ) / ((m + 1 : ℕ) : ℝ)) (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) ⊆
          Ioc (0 : ℝ) 1 := Ioc_subset_Ioc (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast j.isLt) hm_pos.le)
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr hsub, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Ioc]
      have hdiff : (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) - ((j.val : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          ((m + 1 : ℕ) : ℝ)⁻¹ := by
        field_simp; ring
      rw [hdiff, ENNReal.ofReal_inv_of_pos hm_pos, ENNReal.ofReal_natCast, mul_comm]
    let dyadic : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ phi (2 ^ k - 1) t
    have hdy_eval : ∀ k : ℕ, ∀ t ∈ Ioc (0 : ℝ) 1,
        ∃ j : Fin (2 ^ k),
          t ∈ Ioc ((j.val : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j.val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ)) ∧
          dyadic k t = dr (((j.val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ)) := fun k t ht ↦ by
      have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hm_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr hk_pos
      let T : Finset (Fin (2 ^ k)) :=
        Finset.univ.filter fun j : Fin (2 ^ k) ↦ t ≤ ((j.val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ)
      have hne : T.Nonempty :=
        ⟨⟨2 ^ k - 1, Nat.sub_lt hk_pos one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Nat.cast_sub hk_pos, Nat.cast_one, sub_add_cancel, div_self hm_pos.ne']; exact ht.2⟩⟩
      let j₀ : Fin (2 ^ k) := T.min' hne
      have hj₀_mem : t ∈ Ioc ((j₀.val : ℝ) / ((2 ^ k : ℕ) : ℝ))
          (((j₀.val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ)) := by
        refine ⟨?_, (Finset.mem_filter.mp (Finset.min'_mem T hne)).2⟩
        by_cases hjz : j₀.val = 0
        · simpa [hjz] using ht.1
        · let j_prev : Fin (2 ^ k) :=
            ⟨j₀.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hjz) one_pos) j₀.isLt⟩
          have hj_prev : j_prev < j₀ :=
            Fin.mk_lt_mk.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hjz) one_pos)
          by_contra hle; push Not at hle
          have hmem : t ≤ ((j_prev.val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) := by
            have hadd : ((j_prev.val : ℝ) + 1) = (j₀.val : ℝ) := by
              have hnat : j_prev.val + 1 = j₀.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hjz)
              exact_mod_cast hnat
            rw [hadd]; exact hle
          exact (Finset.min'_le T j_prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)).not_gt
            hj_prev
      have hk_eq : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel hk_pos
      let j₀' : Fin (2 ^ k - 1 + 1) := j₀.cast hk_eq.symm
      have hj₀'_mem : t ∈ Ioc ((j₀'.val : ℝ) / ((2 ^ k - 1 + 1 : ℕ) : ℝ))
          (((j₀'.val : ℝ) + 1) / ((2 ^ k - 1 + 1 : ℕ) : ℝ)) := by
        simpa [j₀', hk_eq] using hj₀_mem
      refine ⟨j₀, hj₀_mem, ?_⟩
      dsimp only [dyadic, phi]
      have hsum_single : (∑ j : Fin (2 ^ k - 1 + 1),
            (Ioc ((j.val : ℝ) / ((2 ^ k - 1 + 1 : ℕ) : ℝ))
              (((j.val : ℝ) + 1) / ((2 ^ k - 1 + 1 : ℕ) : ℝ))).indicator
              (fun _ ↦ dr (((j.val : ℝ) + 1) / ((2 ^ k - 1 + 1 : ℕ) : ℝ))) t) =
          dr (((j₀'.val : ℝ) + 1) / ((2 ^ k - 1 + 1 : ℕ) : ℝ)) := by
        refine (Finset.sum_eq_single j₀' (fun j _ hj ↦ indicator_of_notMem ?_ _)
          (fun h ↦ (h (Finset.mem_univ j₀')).elim)).trans (indicator_of_mem hj₀'_mem _)
        intro hmem
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hlt
        · have hle : ((j.val : ℝ) + 1) / ((2 ^ k - 1 + 1 : ℕ) : ℝ) ≤
              (j₀'.val : ℝ) / ((2 ^ k - 1 + 1 : ℕ) : ℝ) := by gcongr; exact_mod_cast hlt
          linarith [hmem.2, hj₀'_mem.1]
        · have hle : ((j₀'.val : ℝ) + 1) / ((2 ^ k - 1 + 1 : ℕ) : ℝ) ≤
              (j.val : ℝ) / ((2 ^ k - 1 + 1 : ℕ) : ℝ) := by gcongr; exact_mod_cast hlt
          linarith [hj₀'_mem.2, hmem.1]
      simpa [j₀', hk_eq] using hsum_single
    have hdy_mono_ae : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
        ∀ t ∈ Ioc (0 : ℝ) 1, dyadic k₁ t ≤ dyadic k₂ t := fun k₁ k₂ hk t ht ↦ by
      obtain ⟨j₁, hj₁_mem, hj₁_eq⟩ := hdy_eval k₁ t ht
      obtain ⟨j₂, hj₂_mem, hj₂_eq⟩ := hdy_eval k₂ t ht
      rw [hj₁_eq, hj₂_eq]
      refine μ.antitone_decreasingRearrangement _ ?_
      have hpow : 2 ^ k₁ ∣ 2 ^ k₂ := Nat.pow_dvd_pow 2 hk
      obtain ⟨d, hd⟩ := hpow
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by simp [hd0] at hd
      have hk1_pos : (0 : ℝ) < ((2 ^ k₁ : ℕ) : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
      have hk2_pos : (0 : ℝ) < ((2 ^ k₂ : ℕ) : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
      have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have h_eq : ((2 ^ k₂ : ℕ) : ℝ) = ((2 ^ k₁ : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hd
      have hlt_real : (j₂.val : ℝ) / ((2 ^ k₂ : ℕ) : ℝ) <
          ((j₁.val : ℝ) + 1) / ((2 ^ k₁ : ℕ) : ℝ) := hj₂_mem.1.trans_le hj₁_mem.2
      rw [div_lt_div_iff₀ hk2_pos hk1_pos, h_eq] at hlt_real
      have hlt_nat_r : (j₂.val : ℝ) < ((j₁.val : ℝ) + 1) * (d : ℝ) := by nlinarith
      have hlt_nat : j₂.val < (j₁.val + 1) * d := by exact_mod_cast hlt_nat_r
      have hle_mul : j₂.val + 1 ≤ (j₁.val + 1) * d := hlt_nat
      have hle_nat_r : ((j₂.val : ℝ) + 1) ≤ ((j₁.val : ℝ) + 1) * (d : ℝ) := by
        exact_mod_cast hle_mul
      rw [div_le_div_iff₀ hk2_pos hk1_pos, h_eq]
      nlinarith
    have hdy_sup_eq : ∀ t ∈ Ioc (0 : ℝ) 1, ⨆ k : ℕ, dyadic k t = dr t := fun t ht ↦ by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun k ↦ ?_
        obtain ⟨j, hj_mem, hj_eq⟩ := hdy_eval k t ht
        rw [hj_eq]
        exact μ.antitone_decreasingRearrangement _ hj_mem.2
      · have hcont : ContinuousWithinAt dr (Ici t) t :=
          μ.continuousWithinAt_decreasingRearrangement (fun ω ↦ ‖F ω‖ₑ) t
        refine le_of_forall_lt fun c hc ↦ ?_
        have hev : {s : ℝ | c < dr s} ∈ 𝓝[≥] t := hcont.eventually (lt_mem_nhds hc)
        rw [Metric.mem_nhdsWithin_iff] at hev
        obtain ⟨δ, hδ_pos, hδ⟩ := hev
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ_pos one_half_lt_one
        obtain ⟨j, hj_mem, hj_eq⟩ := hdy_eval k t ht
        let r_k : ℝ := ((j.val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ)
        have hr_ge : t ≤ r_k := hj_mem.2
        have hr_lt : r_k - t < δ := by
          have h1 : r_k - (j.val : ℝ) / ((2 ^ k : ℕ) : ℝ) = (1 / 2 : ℝ) ^ k := by
            have hk_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
            dsimp only [r_k]
            rw [← sub_div, add_sub_cancel_left, one_div, div_eq_mul_inv, one_mul, inv_pow,
              Nat.cast_pow, Nat.cast_ofNat]
          linarith [hj_mem.1]
        have hmem_ball : r_k ∈ Metric.ball t δ ∩ Ici t := by
          refine ⟨?_, hr_ge⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_ge)]
          exact hr_lt
        have hc_lt_dy : c < dyadic k t := hj_eq.symm ▸ hδ hmem_ball
        exact hc_lt_dy.trans_le (le_iSup (fun m ↦ dyadic m t) k)
    have hdy_meas : ∀ k : ℕ, Measurable (dyadic k) := fun k ↦
      Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator measurableSet_Ioc
    let g : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ if t ∈ Ioc (0 : ℝ) 1 then dyadic k t else 0
    have hg_meas : ∀ k, Measurable (g k) := fun k ↦
      (hdy_meas k).ite measurableSet_Ioc measurable_const
    have hg_mono : Monotone g := fun k₁ k₂ hk t ↦ by
      by_cases ht : t ∈ Ioc (0 : ℝ) 1
      · simp only [g, ht, ↓reduceIte]; exact hdy_mono_ae k₁ k₂ hk t ht
      · simp only [g, ht, ↓reduceIte, le_rfl]
    have h_int_dr : (∫⁻ t in Ioc (0 : ℝ) 1, dr t) = ∫⁻ t in Ioc (0 : ℝ) 1, ⨆ k, g k t := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [← hdy_sup_eq t ht]; simp only [g, ht, ↓reduceIte]
    rw [h_int_dr, lintegral_iSup hg_meas hg_mono]
    refine iSup_le fun k ↦ ?_
    have hg_eq : EqOn (g k) (dyadic k) (Ioc (0 : ℝ) 1) := fun t ht ↦ by
      simp only [g, ht, ↓reduceIte]
    rw [setLIntegral_congr_fun measurableSet_Ioc hg_eq, hphi_int (2 ^ k - 1)]
    exact le_iSup (fun m ↦ ∑ j : Fin (m + 1), ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
      dr (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))) (2 ^ k - 1)
  calc (∫⁻ ω, ‖F ω‖ₑ ∂μ) * ENNReal.ofReal ‖KoetheFunctionSpace.constOne μ X‖
      ≤ (⨆ m : ℕ, ∑ j : Fin (m + 1), ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          dr (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))) *
          ENNReal.ofReal ‖KoetheFunctionSpace.constOne μ X‖ := by
        gcongr; exact hdr_lint.trans_le hriemann_sup
    _ = ⨆ m : ℕ, (∑ j : Fin (m + 1), ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          dr (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))) *
          ENNReal.ofReal ‖KoetheFunctionSpace.constOne μ X‖ :=
        ENNReal.iSup_mul (f := fun m : ℕ ↦ ∑ j : Fin (m + 1), ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          dr (((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)))
          (ENNReal.ofReal ‖KoetheFunctionSpace.constOne μ X‖)
    _ ≤ ENNReal.ofReal ‖f‖ := iSup_le fun m ↦ hm_bound (m + 1) (Nat.succ_pos m)

/-- **Automatic `L¹(μ)` integrability and explicit norm bound**: over a probability space `(Ω, μ)`
satisfying `IsAtomless μ ∨ IsEqualMassAtomic μ`, every `f : X` in a rearrangement-invariant Banach
function space has `toAEEqFun f` integrable (`Integrable (toAEEqFun f) μ`) and satisfies
`(∫ ω, |toAEEqFun f ω| ∂μ) * ‖constOne μ X‖ ≤ ‖f‖`. -/
theorem integrable_toAEEqFun_and_integral_abs_mul_norm_constOne_le
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) (f : X) :
    Integrable (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ ∧
      (∫ ω, |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ) *
        ‖KoetheFunctionSpace.constOne μ X‖ ≤ ‖f‖ := by
  have hlint : (∫⁻ ω, ‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ω‖ₑ ∂μ) *
      ENNReal.ofReal ‖KoetheFunctionSpace.constOne μ X‖ ≤ ENNReal.ofReal ‖f‖ := by
    rcases hμ with h_at | h_eq
    · exact lintegral_enorm_mul_constOne_le_of_atomless f
    · exact integral_abs_mul_constOne_le_of_equalMassAtomic f
  have h1_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ‖KoetheFunctionSpace.constOne μ X‖ :=
    ENNReal.ofReal_pos.mpr norm_constOne_pos
  have hlint_fin : ∫⁻ ω, ‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ω‖ₑ ∂μ < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul h1_pos.ne'] at hlint
    exact ENNReal.ofReal_lt_top.not_ge hlint
  have hint : Integrable (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ :=
    ⟨(KoetheFunctionSpace.toAEEqFun (μ := μ) f).aestronglyMeasurable, hlint_fin⟩
  refine ⟨hint, ?_⟩
  have h_abs_int : Integrable (fun ω ↦ |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω|) μ := hint.abs
  have h_eq : ENNReal.ofReal (∫ ω, |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ) =
      ∫⁻ ω, ‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ω‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal h_abs_int (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    congr 1; ext ω; exact (Real.eNorm_eq_ofReal_abs _).symm
  rw [← h_eq, ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hlint

/-- Over a probability space `(Ω, μ)` satisfying `IsAtomless μ ∨ IsEqualMassAtomic μ`, every
element `f : X` of a rearrangement-invariant Banach function space has `toAEEqFun f` integrable
(`L¹(μ)`). -/
theorem integrable_toAEEqFun (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) (f : X) :
    Integrable (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ :=
  (integrable_toAEEqFun_and_integral_abs_mul_norm_constOne_le hμ f).1

/-- Over a probability space `(Ω, μ)` satisfying `IsAtomless μ ∨ IsEqualMassAtomic μ`, every
`f : X` in a rearrangement-invariant Banach function space satisfies
`(∫ ω, |toAEEqFun f ω| ∂μ) * ‖constOne μ X‖ ≤ ‖f‖`. -/
theorem integral_abs_toAEEqFun_mul_norm_constOne_le (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ)
    (f : X) :
    (∫ ω, |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ) *
      ‖KoetheFunctionSpace.constOne μ X‖ ≤ ‖f‖ :=
  (integrable_toAEEqFun_and_integral_abs_mul_norm_constOne_le hμ f).2

/-- Over a probability space `(Ω, μ)` satisfying `IsAtomless μ ∨ IsEqualMassAtomic μ`, the
associate space `AssociateSpace μ X` of a rearrangement-invariant Banach function space `X` is
automatically a Banach function space (`1 ∈ AssociateSpace μ X`). -/
theorem isBanachFunctionSpace_associateSpace (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) :
    IsBanachFunctionSpace μ (AssociateSpace μ X) :=
  AssociateSpace.isBanachFunctionSpace_iff_forall_integrable.mpr (integrable_toAEEqFun hμ)

/-- The canonical continuous linear embedding `X →L[ℝ] Lp ℝ 1 μ` on a resonant probability space,
sending `f : X` to its `L¹(μ)` class with operator norm at most `‖constOne μ X‖⁻¹`. -/
def toLpOneCLM (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) : X →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ f)).toLp
          (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [
          MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ (f + g))),
          Lp.coeFn_add
            ((memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ f)).toLp
              (KoetheFunctionSpace.toAEEqFun (μ := μ) f))
            ((memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ g)).toLp
              (KoetheFunctionSpace.toAEEqFun (μ := μ) g)),
          MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ f)),
          MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ g)),
          AEEqFun.coeFn_add (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
            (KoetheFunctionSpace.toAEEqFun (μ := μ) g)] with ω hfg hsum hf hg hadd
        have heq1 : ((memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ (f + g))).toLp
            (KoetheFunctionSpace.toAEEqFun (μ := μ) (f + g)) : Ω → ℝ) ω =
            KoetheFunctionSpace.toAEEqFun (μ := μ) f ω +
              KoetheFunctionSpace.toAEEqFun (μ := μ) g ω := by
          rw [hfg, map_add, hadd, Pi.add_apply]
        have heq2 : (((memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ f)).toLp
              (KoetheFunctionSpace.toAEEqFun (μ := μ) f) +
            (memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ g)).toLp
              (KoetheFunctionSpace.toAEEqFun (μ := μ) g) : Lp ℝ 1 μ) : Ω → ℝ) ω =
            KoetheFunctionSpace.toAEEqFun (μ := μ) f ω +
              KoetheFunctionSpace.toAEEqFun (μ := μ) g ω := by
          rw [hsum, Pi.add_apply, hf, hg]
        exact heq1.trans heq2.symm
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [
          MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ (c • f))),
          Lp.coeFn_smul c
            ((memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ f)).toLp
              (KoetheFunctionSpace.toAEEqFun (μ := μ) f)),
          MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ f)),
          AEEqFun.coeFn_smul c (KoetheFunctionSpace.toAEEqFun (μ := μ) f)] with ω hcf hsm hf hsa
        have heq1 : ((memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ (c • f))).toLp
            (KoetheFunctionSpace.toAEEqFun (μ := μ) (c • f)) : Ω → ℝ) ω =
            c * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω := by
          rw [hcf, map_smul, hsa, Pi.smul_apply, smul_eq_mul]
        have heq2 : ((c • (memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ f)).toLp
              (KoetheFunctionSpace.toAEEqFun (μ := μ) f) : Lp ℝ 1 μ) : Ω → ℝ) ω =
            c * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω := by
          rw [hsm, Pi.smul_apply, hf, smul_eq_mul]
        exact heq1.trans heq2.symm }
    ‖KoetheFunctionSpace.constOne μ X‖⁻¹
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp _ (memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ f)),
        eLpNorm_one_eq_lintegral_eNorm (integrable_toAEEqFun hμ f).aestronglyMeasurable]
      have h_eq : (∫⁻ ω, ‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ω‖ₑ ∂μ) =
          ENNReal.ofReal (∫ ω, |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_toAEEqFun hμ f).abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        congr 1; ext ω; exact Real.eNorm_eq_ofReal_abs _
      rw [h_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
        le_inv_mul_iff₀ norm_constOne_pos, mul_comm]
      exact integral_abs_toAEEqFun_mul_norm_constOne_le hμ f

theorem coeFn_toLpOneCLM (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) (f : X) :
    ((toLpOneCLM hμ f : Lp ℝ 1 μ) : Ω → ℝ) =ᵐ[μ] KoetheFunctionSpace.toAEEqFun (μ := μ) f :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (integrable_toAEEqFun hμ f))

omit [IsProbabilityMeasure μ] [IsRearrangementInvariant μ X] in
theorem norm_ofLpTop_apply_le_of_norm_constOne_eq_one
    (h1 : ‖KoetheFunctionSpace.constOne μ X‖ = 1) (g : Lp ℝ ∞ μ) :
    ‖KoetheFunctionSpace.ofLpTop μ X g‖ ≤ ‖g‖ := by
  have hle := KoetheFunctionSpace.norm_ofLpTop_apply_le (μ := μ) (X := X) g
  simpa [h1] using hle

theorem norm_toLpOneCLM_apply_le_of_norm_constOne_eq_one
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ)
    (h1 : ‖KoetheFunctionSpace.constOne μ X‖ = 1) (f : X) :
    ‖toLpOneCLM hμ f‖ ≤ ‖f‖ := by
  have hle := (toLpOneCLM hμ).le_opNorm f
  have hop : ‖toLpOneCLM hμ‖ ≤ ‖KoetheFunctionSpace.constOne μ X‖⁻¹ :=
    LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (norm_nonneg _)) _
  rw [h1, inv_one] at hop
  exact hle.trans ((mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans_eq (one_mul _))

omit [IsProbabilityMeasure μ] [IsRearrangementInvariant μ X] in
theorem norm_ofLpTop_const_eq_abs
    (h1 : ‖KoetheFunctionSpace.constOne μ X‖ = 1) (c : ℝ) :
    ‖KoetheFunctionSpace.ofLpTop μ X
      ((memLp_top_const (μ := μ) c).toLp (fun _ ↦ c))‖ = |c| := by
  have heq : KoetheFunctionSpace.ofLpTop μ X
      ((memLp_top_const (μ := μ) c).toLp (fun _ ↦ c)) =
      c • KoetheFunctionSpace.constOne μ X := by
    apply KoetheFunctionSpace.ext (μ := μ)
    rw [KoetheFunctionSpace.toAEEqFun_ofLpTop, map_smul, KoetheFunctionSpace.toAEEqFun_constOne]
    apply AEEqFun.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_top_const (μ := μ) c),
      AEEqFun.coeFn_smul c (1 : Ω →ₘ[μ] ℝ), AEEqFun.coeFn_one (α := Ω) (β := ℝ) (μ := μ)]
      with ω h1a h2a h2b
    have h1a' : ((memLp_top_const (μ := μ) c).toLp (fun _ ↦ c) : Ω → ℝ) ω = c := h1a
    have h2b' : ((1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω = 1 := h2b
    have h2a' : ((c • (1 : Ω →ₘ[μ] ℝ) : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω = c :=
      h2a.trans (by rw [Pi.smul_apply, h2b', smul_eq_mul, mul_one])
    exact h1a'.trans h2a'.symm
  rw [heq, norm_smul, Real.norm_eq_abs, h1, mul_one]

theorem norm_toLpOneCLM_const_eq_abs (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ)
    (c : ℝ) :
    ‖toLpOneCLM hμ (c • KoetheFunctionSpace.constOne μ X)‖ = |c| := by
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  have h_one : ‖toLpOneCLM hμ (KoetheFunctionSpace.constOne μ X)‖ = 1 := by
    dsimp only [toLpOneCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp _ (memLp_one_iff_integrable.mpr
        (integrable_toAEEqFun hμ (KoetheFunctionSpace.constOne μ X))),
      eLpNorm_one_eq_lintegral_eNorm
        (integrable_toAEEqFun hμ (KoetheFunctionSpace.constOne μ X)).aestronglyMeasurable]
    have hae : (fun ω ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ)
        (KoetheFunctionSpace.constOne μ X) ω‖ₑ) =ᵐ[μ] fun _ ↦ 1 := by
      filter_upwards [AEEqFun.coeFn_one (α := Ω) (β := ℝ) (μ := μ)] with ω hω
      have hce : KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.constOne μ X) = 1 :=
        KoetheFunctionSpace.toAEEqFun_constOne
      rw [hce, hω, Pi.one_apply, eNorm_one]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, one_mul, ENNReal.toReal_one]
  rw [h_one, mul_one]

end ProbabilityAutomaticIntegrability

/-! ### 2. Co-Monotone Rearrangement Realization on Resonant Probability Spaces -/

section ComonotoneRealization
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Co-monotone equimeasurable profile realization** on a resonant probability space
(`IsAtomless μ ∨ IsEqualMassAtomic μ`): for any measurable finite profiles `u, v : Ω → ℝ≥0∞`,
there exist measurable finite profiles `u', v' : Ω → ℝ≥0∞` equimeasurable with `u` and `v`
respectively such that `(u' * v')^* = u^* * v^*` on `Set.Ioi 0`. -/
theorem exists_comonotone_equimeasurable (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ)
    {u v : Ω → ℝ≥0∞} (hu : Measurable u) (hu_fin : ∀ ω, u ω < ∞)
    (hv : Measurable v) (hv_fin : ∀ ω, v ω < ∞) :
    ∃ u' v' : Ω → ℝ≥0∞, Measurable u' ∧ Measurable v' ∧
      (∀ ω, u' ω < ∞) ∧ (∀ ω, v' ω < ∞) ∧
      Equimeasurable u' μ u μ ∧ Equimeasurable v' μ v μ ∧
      ∀ t ∈ Ioi (0 : ℝ),
        μ.decreasingRearrangement (fun ω ↦ u' ω * v' ω) t =
          μ.decreasingRearrangement u t * μ.decreasingRearrangement v t := by
  classical
  rcases hμ with h_atomless | h_atomic
  · obtain ⟨U, hU_meas, hU_mem, hU_map⟩ := IsAtomless.exists_uniform_Ioo μ
    let u' : Ω → ℝ≥0∞ := fun ω ↦ μ.decreasingRearrangement u (U ω)
    let v' : Ω → ℝ≥0∞ := fun ω ↦ μ.decreasingRearrangement v (U ω)
    have hu'_meas : Measurable u' := (μ.measurable_decreasingRearrangement u).comp hU_meas
    have hv'_meas : Measurable v' := (μ.measurable_decreasingRearrangement v).comp hU_meas
    have hu'_fin : ∀ ω, u' ω < ∞ := fun ω ↦
      μ.decreasingRearrangement_lt_top_of_superlevels hu.aemeasurable (Eventually.of_forall hu_fin)
        ENNReal.zero_ne_top (measure_ne_top μ _) (hU_mem ω).1
    have hv'_fin : ∀ ω, v' ω < ∞ := fun ω ↦
      μ.decreasingRearrangement_lt_top_of_superlevels hv.aemeasurable (Eventually.of_forall hv_fin)
        ENNReal.zero_ne_top (measure_ne_top μ _) (hU_mem ω).1
    have h_push : ∀ (q : ℝ → ℝ≥0∞), Measurable q →
        (∀ t, 1 ≤ t → q t = 0) →
        ∀ c, μ {ω | c < q (U ω)} = volume.restrict (Ioi 0) {t | c < q t} := fun q hqm hq0 c ↦ by
      have h1 : μ {ω | c < q (U ω)} = volume.restrict (Ioo 0 1) {t | c < q t} := by
        rw [← hU_map, Measure.map_apply hU_meas (measurableSet_lt measurable_const hqm)]; rfl
      rw [h1, Measure.restrict_apply (measurableSet_lt measurable_const hqm),
        Measure.restrict_apply (measurableSet_lt measurable_const hqm)]
      have hsub : {t : ℝ | c < q t} ∩ Ioi 0 ⊆ Ioo 0 1 := fun t ⟨ht, ht0⟩ ↦ by
        refine ⟨ht0, ?_⟩
        by_contra h1_le; push Not at h1_le
        have hqt : q t = 0 := hq0 t h1_le
        change c < q t at ht
        rw [hqt] at ht; exact not_lt_zero ht
      rw [show {t : ℝ | c < q t} ∩ Ioo 0 1 = {t : ℝ | c < q t} ∩ Ioi 0 by
        ext t; constructor
        · rintro ⟨ht, ht0, _⟩; exact ⟨ht, ht0⟩
        · intro ht; exact ⟨ht.1, hsub ht⟩]
    have hdr_zero_ge_one : ∀ (w : Ω → ℝ≥0∞) (t : ℝ), 1 ≤ t →
        μ.decreasingRearrangement w t = 0 := fun w t ht ↦ by
      rw [← nonpos_iff_eq_zero]; refine μ.decreasingRearrangement_le_iff.mpr ?_
      calc μ {y | 0 < w y} ≤ μ univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal ht
    have hu'_equi : Equimeasurable u' μ u μ := equimeasurable_iff.mpr fun c ↦ by
      rw [h_push _ (μ.measurable_decreasingRearrangement u) (hdr_zero_ge_one u) c,
        μ.volume_restrict_setOf_lt_decreasingRearrangement u c]
    have hv'_equi : Equimeasurable v' μ v μ := equimeasurable_iff.mpr fun c ↦ by
      rw [h_push _ (μ.measurable_decreasingRearrangement v) (hdr_zero_ge_one v) c,
        μ.volume_restrict_setOf_lt_decreasingRearrangement v c]
    let p : ℝ → ℝ≥0∞ := fun s ↦ μ.decreasingRearrangement u s * μ.decreasingRearrangement v s
    have hp_meas : Measurable p :=
      (μ.measurable_decreasingRearrangement u).mul (μ.measurable_decreasingRearrangement v)
    have hp_zero : ∀ t, 1 ≤ t → p t = 0 := fun t ht ↦ by
      simp [p, hdr_zero_ge_one u t ht]
    have hprod_equi :
        Equimeasurable (fun ω ↦ u' ω * v' ω) μ p (volume.restrict (Ioi 0)) :=
      equimeasurable_iff.mpr fun c ↦ h_push p hp_meas hp_zero c
    refine ⟨u', v', hu'_meas, hv'_meas, hu'_fin, hv'_fin, hu'_equi, hv'_equi, fun t ht ↦ ?_⟩
    rw [congrFun hprod_equi.decreasingRearrangement_eq t]
    have hp_anti : Antitone p := fun s₁ s₂ hs ↦
      mul_le_mul' (μ.antitone_decreasingRearrangement u hs)
        (μ.antitone_decreasingRearrangement v hs)
    have hp_cont : ∀ r > 0, ContinuousWithinAt p (Ici r) r := fun r hr ↦ by
      have hu_lt : μ.decreasingRearrangement u r < ∞ :=
        μ.decreasingRearrangement_lt_top_of_superlevels hu.aemeasurable
          (Eventually.of_forall hu_fin) ENNReal.zero_ne_top (measure_ne_top μ _) hr
      have hv_lt : μ.decreasingRearrangement v r < ∞ :=
        μ.decreasingRearrangement_lt_top_of_superlevels hv.aemeasurable
          (Eventually.of_forall hv_fin) ENNReal.zero_ne_top (measure_ne_top μ _) hr
      exact ENNReal.Tendsto.mul (μ.continuousWithinAt_decreasingRearrangement u r)
        (Or.inr hv_lt.ne) (μ.continuousWithinAt_decreasingRearrangement v r) (Or.inr hu_lt.ne)
    exact Measure.decreasingRearrangement_eq_of_antitoneOn (hp_anti.antitoneOn _) hp_cont ht
  · obtain ⟨n, a, A, hn1, ha_pos, ha_lt, hA_disj, hA_atom, hA_mass, hA_null, -⟩ :=
      IsEqualMassAtomic.exists_fin_isAtom_partition μ (IsProbabilityMeasure.ne_zero μ)
    have hAm : ∀ i, MeasurableSet (A i) := fun i ↦ (hA_atom i).measurableSet
    have hna : (n : ℝ≥0∞) * a = 1 := by
      have hcov : univ = (⋃ i, A i) ∪ (univ \ ⋃ i, A i) :=
        (Set.union_sdiff_cancel (subset_univ _)).symm
      have h1 : μ univ = ∑ i : Fin n, μ (A i) := by
        conv_lhs => rw [hcov]
        rw [measure_union disjoint_sdiff_self_right
            (MeasurableSet.univ.diff (MeasurableSet.iUnion hAm)),
          hA_null, add_zero, measure_iUnion hA_disj hAm, tsum_fintype]
      rw [measure_univ] at h1
      simpa [hA_mass, Finset.sum_const, nsmul_eq_mul] using h1.symm
    have ha_real_pos : 0 < a.toReal := ENNReal.toReal_pos ha_pos.ne' ha_lt.ne
    have ha_eq : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal ha_lt.ne
    have hc_u : ∀ i : Fin n,
        ∃ c : ℝ, (fun ω ↦ (u ω).toReal) =ᵐ[μ.restrict (A i)] fun _ ↦ c := fun i ↦
      hu.ennreal_toReal.aemeasurable.restrict.exists_ae_eq_const_restrict_of_atom
        (measure_ne_top μ (A i)) (hA_atom i)
    have hc_v : ∀ i : Fin n,
        ∃ c : ℝ, (fun ω ↦ (v ω).toReal) =ᵐ[μ.restrict (A i)] fun _ ↦ c := fun i ↦
      hv.ennreal_toReal.aemeasurable.restrict.exists_ae_eq_const_restrict_of_atom
        (measure_ne_top μ (A i)) (hA_atom i)
    choose cu_r hcu_ae using hc_u
    choose cv_r hcv_ae using hc_v
    let cu : Fin n → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (cu_r i)
    let cv : Fin n → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (cv_r i)
    have hu_ae : ∀ i : Fin n, u =ᵐ[μ.restrict (A i)] fun _ ↦ cu i := fun i ↦ by
      filter_upwards [hcu_ae i] with ω hω
      dsimp only [cu]
      rw [← hω, ENNReal.ofReal_toReal (hu_fin ω).ne]
    have hv_ae : ∀ i : Fin n, v =ᵐ[μ.restrict (A i)] fun _ ↦ cv i := fun i ↦ by
      filter_upwards [hcv_ae i] with ω hω
      dsimp only [cv]
      rw [← hω, ENNReal.ofReal_toReal (hv_fin ω).ne]
    have hcu_fin : ∀ i, cu i < ∞ := fun _ ↦ ENNReal.ofReal_lt_top
    have hcv_fin : ∀ i, cv i < ∞ := fun _ ↦ ENNReal.ofReal_lt_top
    let σ_u := Tuple.sort (fun i : Fin n ↦ OrderDual.toDual (cu i))
    let σ_v := Tuple.sort (fun i : Fin n ↦ OrderDual.toDual (cv i))
    let cu_dec : Fin n → ℝ≥0∞ := fun i ↦ cu (σ_u i)
    let cv_dec : Fin n → ℝ≥0∞ := fun i ↦ cv (σ_v i)
    have hcu_anti : Antitone cu_dec := fun i j hij ↦
      Tuple.monotone_sort (fun k : Fin n ↦ OrderDual.toDual (cu k)) hij
    have hcv_anti : Antitone cv_dec := fun i j hij ↦
      Tuple.monotone_sort (fun k : Fin n ↦ OrderDual.toDual (cv k)) hij
    let u' : Ω → ℝ≥0∞ := fun ω ↦ ∑ i : Fin n, (A i).indicator (fun _ ↦ cu_dec i) ω
    let v' : Ω → ℝ≥0∞ := fun ω ↦ ∑ i : Fin n, (A i).indicator (fun _ ↦ cv_dec i) ω
    have hu'_meas : Measurable u' :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hAm i)
    have hv'_meas : Measurable v' :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hAm i)
    have hu'_fin : ∀ ω, u' ω < ∞ := fun ω ↦
      ENNReal.sum_lt_top.mpr fun i _ ↦ by
        by_cases hω : ω ∈ A i
        · rw [indicator_of_mem hω]; exact hcu_fin (σ_u i)
        · rw [indicator_of_notMem hω]; exact ENNReal.zero_lt_top
    have hv'_fin : ∀ ω, v' ω < ∞ := fun ω ↦
      ENNReal.sum_lt_top.mpr fun i _ ↦ by
        by_cases hω : ω ∈ A i
        · rw [indicator_of_mem hω]; exact hcv_fin (σ_v i)
        · rw [indicator_of_notMem hω]; exact ENNReal.zero_lt_top
    have h_equi_atom_sort : ∀ (w w' : Ω → ℝ≥0∞) (cw : Fin n → ℝ≥0∞) (σ : Equiv.Perm (Fin n)),
        Measurable w → (∀ i, w =ᵐ[μ.restrict (A i)] fun _ ↦ cw i) →
        (∀ ω, w' ω = ∑ i : Fin n, (A i).indicator (fun _ ↦ cw (σ i)) ω) →
        Equimeasurable w' μ w μ := fun w w' cw σ hwm hwae hw'eq ↦ by
      refine equimeasurable_iff.mpr fun c ↦ ?_
      have hmeas_w' : Measurable w' := by
        rw [show w' = fun ω ↦ ∑ i : Fin n, (A i).indicator (fun _ ↦ cw (σ i)) ω from
          funext hw'eq]
        exact Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hAm i)
      have hw'_split : μ {ω | c < w' ω} = ∑ i : Fin n, μ ({ω | c < w' ω} ∩ A i) := by
        have hdisj : Pairwise (fun i j : Fin n ↦ Disjoint ({ω | c < w' ω} ∩ A i)
            ({ω | c < w' ω} ∩ A j)) :=
          fun i j hij ↦ (hA_disj hij).mono inter_subset_right inter_subset_right
        have hm' : MeasurableSet {ω | c < w' ω} := measurableSet_lt measurable_const hmeas_w'
        have hdiff_null : μ ({ω | c < w' ω} \ (⋃ i, A i)) = 0 :=
          measure_mono_null (Set.sdiff_subset_sdiff_left (Set.subset_univ _)) hA_null
        have hsplit_set : {ω | c < w' ω} =
            ({ω | c < w' ω} ∩ ⋃ i, A i) ∪ ({ω | c < w' ω} \ ⋃ i, A i) :=
          (Set.inter_union_sdiff _ _).symm
        have hdisj_sdiff : Disjoint ({ω | c < w' ω} ∩ ⋃ i, A i) ({ω | c < w' ω} \ ⋃ i, A i) :=
          Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1
        conv_lhs => rw [hsplit_set]
        rw [measure_union hdisj_sdiff (hm'.diff (MeasurableSet.iUnion hAm)), hdiff_null, add_zero,
          inter_iUnion, measure_iUnion hdisj fun i ↦ hm'.inter (hAm i), tsum_fintype]
      have hw_split : μ {ω | c < w ω} = ∑ i : Fin n, μ ({ω | c < w ω} ∩ A i) := by
        have hdisj : Pairwise (fun i j : Fin n ↦ Disjoint ({ω | c < w ω} ∩ A i)
            ({ω | c < w ω} ∩ A j)) :=
          fun i j hij ↦ (hA_disj hij).mono inter_subset_right inter_subset_right
        have hm' : MeasurableSet {ω | c < w ω} := measurableSet_lt measurable_const hwm
        have hdiff_null : μ ({ω | c < w ω} \ (⋃ i, A i)) = 0 :=
          measure_mono_null (Set.sdiff_subset_sdiff_left (Set.subset_univ _)) hA_null
        have hsplit_set : {ω | c < w ω} =
            ({ω | c < w ω} ∩ ⋃ i, A i) ∪ ({ω | c < w ω} \ ⋃ i, A i) :=
          (Set.inter_union_sdiff _ _).symm
        have hdisj_sdiff : Disjoint ({ω | c < w ω} ∩ ⋃ i, A i) ({ω | c < w ω} \ ⋃ i, A i) :=
          Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1
        conv_lhs => rw [hsplit_set]
        rw [measure_union hdisj_sdiff (hm'.diff (MeasurableSet.iUnion hAm)), hdiff_null, add_zero,
          inter_iUnion, measure_iUnion hdisj fun i ↦ hm'.inter (hAm i), tsum_fintype]
      have hterm_w : ∀ i : Fin n, μ ({ω | c < w ω} ∩ A i) = if c < cw i then a else 0 := fun i ↦ by
        rw [← Measure.restrict_apply' (hAm i), measure_setOf_lt_eq_of_ae_eq (hwae i) c]
        split_ifs with hcc
        · rw [show {ω : Ω | c < cw i} = univ by ext; simp [hcc], Measure.restrict_apply_univ,
            hA_mass i]
        · rw [show {ω : Ω | c < cw i} = ∅ by ext; simp [hcc], measure_empty]
      have hterm_w' : ∀ i : Fin n, μ ({ω | c < w' ω} ∩ A i) =
          if c < cw (σ i) then a else 0 := fun i ↦ by
        rw [← Measure.restrict_apply' (hAm i)]
        have hw'_restrict : w' =ᵐ[μ.restrict (A i)] fun _ ↦ cw (σ i) := by
          filter_upwards [ae_restrict_mem (hAm i)] with ω hωi
          rw [hw'eq ω]
          exact (Finset.sum_eq_single i (fun j _ hj ↦ indicator_of_notMem
            (Set.disjoint_left.1 (hA_disj hj.symm) hωi) _)
            (fun h ↦ (h (Finset.mem_univ i)).elim)).trans (indicator_of_mem hωi _)
        rw [measure_setOf_lt_eq_of_ae_eq hw'_restrict c]
        split_ifs with hcc
        · rw [show {ω : Ω | c < cw (σ i)} = univ by ext; simp [hcc], Measure.restrict_apply_univ,
            hA_mass i]
        · rw [show {ω : Ω | c < cw (σ i)} = ∅ by ext; simp [hcc], measure_empty]
      rw [hw'_split, hw_split]
      simp_rw [hterm_w', hterm_w]
      exact Equiv.sum_comp (σ : Fin n ≃ Fin n) (fun i ↦ if c < cw i then a else 0)
    have hu'_equi : Equimeasurable u' μ u μ :=
      h_equi_atom_sort u u' cu σ_u hu hu_ae fun _ ↦ rfl
    have hv'_equi : Equimeasurable v' μ v μ :=
      h_equi_atom_sort v v' cv σ_v hv hv_ae fun _ ↦ rfl
    refine ⟨u', v', hu'_meas, hv'_meas, hu'_fin, hv'_fin, hu'_equi, hv'_equi, fun t ht ↦ ?_⟩
    have hdr_atom_eval : ∀ (z : Ω → ℝ≥0∞) (cz : Fin n → ℝ≥0∞),
        Measurable z → Antitone cz → (∀ i, z =ᵐ[μ.restrict (A i)] fun _ ↦ cz i) →
        ∀ t ∈ Ioi (0 : ℝ),
          μ.decreasingRearrangement z t =
            if h : ∃ i : Fin n, t < ((i.val : ℝ) + 1) * a.toReal then
              cz ((Finset.univ.filter fun i : Fin n ↦ t < ((i.val : ℝ) + 1) * a.toReal).min'
                (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩))
            else 0 := fun z cz hzm hcz_anti hzae t ht ↦ by
      have hz_split : ∀ c : ℝ≥0∞, μ {ω | c < z ω} =
          ((Finset.univ.filter fun i : Fin n ↦ c < cz i).card : ℝ≥0∞) * a := fun c ↦ by
        have hdisj : Pairwise (fun i j : Fin n ↦ Disjoint ({ω | c < z ω} ∩ A i)
            ({ω | c < z ω} ∩ A j)) :=
          fun i j hij ↦ (hA_disj hij).mono inter_subset_right inter_subset_right
        have hm' : MeasurableSet {ω | c < z ω} := measurableSet_lt measurable_const hzm
        have hdiff_null : μ ({ω | c < z ω} \ (⋃ i, A i)) = 0 :=
          measure_mono_null (Set.sdiff_subset_sdiff_left (Set.subset_univ _)) hA_null
        have hsplit_set : {ω | c < z ω} =
            ({ω | c < z ω} ∩ ⋃ i, A i) ∪ ({ω | c < z ω} \ ⋃ i, A i) :=
          (Set.inter_union_sdiff _ _).symm
        have hdisj_sdiff : Disjoint ({ω | c < z ω} ∩ ⋃ i, A i) ({ω | c < z ω} \ ⋃ i, A i) :=
          Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1
        conv_lhs => rw [hsplit_set]
        rw [measure_union hdisj_sdiff (hm'.diff (MeasurableSet.iUnion hAm)), hdiff_null, add_zero,
          inter_iUnion, measure_iUnion hdisj fun i ↦ hm'.inter (hAm i), tsum_fintype]
        have hterm : ∀ i : Fin n,
            μ ({ω | c < z ω} ∩ A i) = if c < cz i then a else 0 := fun i ↦ by
          rw [← Measure.restrict_apply' (hAm i), measure_setOf_lt_eq_of_ae_eq (hzae i) c]
          split_ifs with hcc
          · rw [show {ω : Ω | c < cz i} = univ by ext; simp [hcc], Measure.restrict_apply_univ,
              hA_mass i]
          · rw [show {ω : Ω | c < cz i} = ∅ by ext; simp [hcc], measure_empty]
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine eq_of_forall_lt_iff fun c ↦ ?_
      rw [μ.lt_decreasingRearrangement_iff, hz_split]
      have ha_real_eq : ENNReal.ofReal t = ENNReal.ofReal (t / a.toReal) * a := by
        rw [ENNReal.ofReal_div_of_pos ha_real_pos, ha_eq,
          ENNReal.div_mul_cancel ha_pos.ne' ha_lt.ne]
      rw [ha_real_eq, ENNReal.mul_lt_mul_iff_left ha_pos.ne' ha_lt.ne]
      split_ifs with h
      · let S := Finset.univ.filter fun i : Fin n ↦ t < ((i.val : ℝ) + 1) * a.toReal
        let i₀ := S.min' (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        have hi₀_mem : t < ((i₀.val : ℝ) + 1) * a.toReal :=
          (Finset.mem_filter.mp (Finset.min'_mem S _)).2
        constructor
        · intro hlt
          have hcard_gt : i₀.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ c < cz i).card := by
            have hnot_lt_real : t / a.toReal <
                ((Finset.univ.filter fun i : Fin n ↦ c < cz i).card : ℝ) := by
              rw [← ENNReal.ofReal_natCast] at hlt
              have hcard_pos : 0 < (Finset.univ.filter fun i : Fin n ↦ c < cz i).card := by
                by_contra h0
                rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, ENNReal.ofReal_zero] at hlt
                exact not_lt_zero hlt
              exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr hcard_pos)).mp hlt
            by_contra hlt_i0; push Not at hlt_i0
            have hle_i0 : (Finset.univ.filter fun i : Fin n ↦ c < cz i).card ≤ i₀.val :=
              Nat.lt_succ_iff.mp hlt_i0
            rcases eq_or_ne i₀.val 0 with h0 | hpos
            · have hcard0 : (Finset.univ.filter fun i : Fin n ↦ c < cz i).card = 0 := by omega
              rw [hcard0, Nat.cast_zero] at hnot_lt_real
              exact hnot_lt_real.not_ge (div_pos ht ha_real_pos).le
            · let j_prev : Fin n := ⟨i₀.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hpos)
                  one_pos) i₀.isLt⟩
              have hj_not : j_prev ∉ S := fun hm ↦
                (Finset.min'_le S j_prev hm).not_gt (Fin.mk_lt_mk.mpr
                  (Nat.sub_lt (Nat.pos_of_ne_zero hpos) one_pos))
              have ht_ge : ((j_prev.val : ℝ) + 1) * a.toReal ≤ t := by
                by_contra hlt_p
                exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j_prev, not_le.mp hlt_p⟩)
              have hdiv_ge : (i₀.val : ℝ) ≤ t / a.toReal := by
                rw [le_div_iff₀ ha_real_pos]
                have hadd : ((j_prev.val : ℝ) + 1) = (i₀.val : ℝ) := by
                  have hnat : j_prev.val + 1 = i₀.val :=
                    Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)
                  exact_mod_cast hnat
                rwa [hadd] at ht_ge
              have hcard_lt : ((Finset.univ.filter fun i : Fin n ↦ c < cz i).card : ℝ) ≤
                  (i₀.val : ℝ) := by exact_mod_cast hle_i0
              exact (hcard_lt.trans hdiv_ge).not_gt hnot_lt_real
          have hsub : ∃ j, i₀ ≤ j ∧ c < cz j := by
            by_contra hno; push Not at hno
            have hsub' : Finset.univ.filter (fun i : Fin n ↦ c < cz i) ⊆
                Finset.univ.filter (fun i : Fin n ↦ i.val < i₀.val) := fun j hj ↦ by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
              by_contra hle; push Not at hle
              exact (hno j hle).not_gt (Finset.mem_filter.mp hj).2
            have hle1 : (Finset.univ.filter fun i : Fin n ↦ c < cz i).card ≤
                (Finset.univ.filter fun i : Fin n ↦ i.val < i₀.val).card :=
              Finset.card_le_card hsub'
            have hcard_lt_i0 :
                (Finset.univ.filter fun i : Fin n ↦ i.val < i₀.val).card = i₀.val := by
              rw [show (Finset.univ.filter fun i : Fin n ↦ i.val < i₀.val) =
                  (Finset.range i₀.val).attachFin (fun k hk ↦
                    Nat.lt_trans (Finset.mem_range.mp hk) i₀.isLt) by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_attachFin, Finset.mem_range]]
              simp [Finset.card_attachFin, Finset.card_range]
            omega
          obtain ⟨j, hj, hcj⟩ := hsub
          exact hcj.trans_le (hcz_anti hj)
        · intro hci₀
          have hsub : Finset.Iic i₀ ⊆ Finset.univ.filter fun i : Fin n ↦ c < cz i := fun j hj ↦
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, hci₀.trans_le (hcz_anti (Finset.mem_Iic.mp hj))⟩
          have hcard_ge : i₀.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ c < cz i).card := by
            have h1 := Finset.card_le_card hsub
            rw [Fin.card_Iic] at h1; exact h1
          have ht_div_lt : t / a.toReal < (i₀.val : ℝ) + 1 := (div_lt_iff₀ ha_real_pos).mpr hi₀_mem
          have ht_div_lt_card : t / a.toReal <
              ((Finset.univ.filter fun i : Fin n ↦ c < cz i).card : ℝ) :=
            ht_div_lt.trans_le (by exact_mod_cast hcard_ge)
          rw [← ENNReal.ofReal_natCast]
          exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le
            (Nat.zero_lt_succ i₀.val) hcard_ge))).mpr ht_div_lt_card
      · have hle_all : ∀ i : Fin n, ((i.val : ℝ) + 1) * a.toReal ≤ t := fun i ↦ by
          by_contra hlt; exact h ⟨i, not_le.mp hlt⟩
        have hn_le : (n : ℝ) ≤ t / a.toReal := by
          rw [le_div_iff₀ ha_real_pos]
          have hlast := hle_all ⟨n - 1, Nat.sub_lt hn1 one_pos⟩
          simpa [Nat.cast_sub hn1] using hlast
        have hcard_le : ((Finset.univ.filter fun i : Fin n ↦ c < cz i).card : ℝ) ≤ t / a.toReal :=
          (Nat.cast_le.mpr (Finset.card_filter_le _ _ |>.trans (by simp))).trans hn_le
        constructor
        · intro hlt
          exfalso
          rw [← ENNReal.ofReal_natCast] at hlt
          have hcard_pos : 0 < ((Finset.univ.filter fun i : Fin n ↦ c < cz i).card : ℝ) := by
            by_contra hle0; push Not at hle0
            have h0 : (Finset.univ.filter fun i : Fin n ↦ c < cz i).card = 0 := by
              exact_mod_cast le_antisymm hle0 (Nat.cast_nonneg _)
            rw [h0, Nat.cast_zero, ENNReal.ofReal_zero] at hlt
            exact not_lt_zero hlt
          exact hcard_le.not_gt ((ENNReal.ofReal_lt_ofReal_iff hcard_pos).mp hlt)
        · intro h0; exact (not_lt_zero h0).elim
    have hprod_anti : Antitone (fun i : Fin n ↦ cu_dec i * cv_dec i) := fun i j hij ↦
      mul_le_mul' (hcu_anti hij) (hcv_anti hij)
    have hu'_ae_atom : ∀ i : Fin n, u' =ᵐ[μ.restrict (A i)] fun _ ↦ cu_dec i := fun i ↦ by
      filter_upwards [ae_restrict_mem (hAm i)] with ω hωi
      exact (Finset.sum_eq_single i (fun j _ hj ↦ indicator_of_notMem
        (Set.disjoint_left.1 (hA_disj hj.symm) hωi) _)
        (fun h ↦ (h (Finset.mem_univ i)).elim)).trans (indicator_of_mem hωi _)
    have hv'_ae_atom : ∀ i : Fin n, v' =ᵐ[μ.restrict (A i)] fun _ ↦ cv_dec i := fun i ↦ by
      filter_upwards [ae_restrict_mem (hAm i)] with ω hωi
      exact (Finset.sum_eq_single i (fun j _ hj ↦ indicator_of_notMem
        (Set.disjoint_left.1 (hA_disj hj.symm) hωi) _)
        (fun h ↦ (h (Finset.mem_univ i)).elim)).trans (indicator_of_mem hωi _)
    have huv'_ae_atom : ∀ i : Fin n, (fun ω ↦ u' ω * v' ω) =ᵐ[μ.restrict (A i)]
        fun _ ↦ cu_dec i * cv_dec i := fun i ↦
      (hu'_ae_atom i).mul (hv'_ae_atom i)
    rw [← congrFun hu'_equi.decreasingRearrangement_eq t,
      ← congrFun hv'_equi.decreasingRearrangement_eq t,
      hdr_atom_eval (fun ω ↦ u' ω * v' ω) (fun i ↦ cu_dec i * cv_dec i)
        (hu'_meas.mul hv'_meas) hprod_anti huv'_ae_atom t ht,
      hdr_atom_eval u' cu_dec hu'_meas hcu_anti hu'_ae_atom t ht,
      hdr_atom_eval v' cv_dec hv'_meas hcv_anti hv'_ae_atom t ht]
    split_ifs <;> simp

/-- **Co-monotone `L⁰(μ)` realization** on a resonant probability space
(`IsAtomless μ ∨ IsEqualMassAtomic μ`): for any `u, v : Ω →ₘ[μ] ℝ`, there exist nonnegative
`u', v' : Ω →ₘ[μ] ℝ` norm-equimeasurable with `u` and `v` respectively whose product has
decreasing rearrangement `(‖u' * v'‖ₑ)^* = (‖u‖ₑ)^* * (‖v‖ₑ)^*` on `Set.Ioi 0`. -/
theorem exists_comonotone_equimeasurableENorm (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ)
    (u v : Ω →ₘ[μ] ℝ) :
    ∃ u' v' : Ω →ₘ[μ] ℝ, 0 ≤ u' ∧ 0 ≤ v' ∧
      EquimeasurableENorm u' μ u μ ∧ EquimeasurableENorm v' μ v μ ∧
      ∀ t ∈ Ioi (0 : ℝ),
        μ.decreasingRearrangement (fun ω ↦ ‖(u' * v' : Ω →ₘ[μ] ℝ) ω‖ₑ) t =
          μ.decreasingRearrangement (fun ω ↦ ‖u ω‖ₑ) t *
            μ.decreasingRearrangement (fun ω ↦ ‖v ω‖ₑ) t := by
  have hu_fin : ∀ ω, ‖u ω‖ₑ < ∞ := fun ω ↦ by simp [Real.eNorm_eq_ofReal_abs]
  have hv_fin : ∀ ω, ‖v ω‖ₑ < ∞ := fun ω ↦ by simp [Real.eNorm_eq_ofReal_abs]
  obtain ⟨u₀, v₀, hu₀m, hv₀m, hu₀fin, hv₀fin, hu₀_equi, hv₀_equi, hprod⟩ :=
    exists_comonotone_equimeasurable hμ u.measurable.eNorm hu_fin v.measurable.eNorm hv_fin
  let u' : Ω →ₘ[μ] ℝ := AEEqFun.mk (fun ω ↦ (u₀ ω).toReal)
    hu₀m.ennreal_toReal.aestronglyMeasurable
  let v' : Ω →ₘ[μ] ℝ := AEEqFun.mk (fun ω ↦ (v₀ ω).toReal)
    hv₀m.ennreal_toReal.aestronglyMeasurable
  have hu'_nn : 0 ≤ u' := by
    rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ),
      AEEqFun.coeFn_mk (fun ω ↦ (u₀ ω).toReal) _] with ω hz hmk
    rw [hz, hmk]; exact ENNReal.toReal_nonneg
  have hv'_nn : 0 ≤ v' := by
    rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ),
      AEEqFun.coeFn_mk (fun ω ↦ (v₀ ω).toReal) _] with ω hz hmk
    rw [hz, hmk]; exact ENNReal.toReal_nonneg
  have hu'_enorm : (fun ω ↦ ‖u' ω‖ₑ) =ᵐ[μ] u₀ := by
    filter_upwards [AEEqFun.coeFn_mk (fun ω ↦ (u₀ ω).toReal) _] with ω hω
    rw [hω, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hu₀fin ω).ne]
  have hv'_enorm : (fun ω ↦ ‖v' ω‖ₑ) =ᵐ[μ] v₀ := by
    filter_upwards [AEEqFun.coeFn_mk (fun ω ↦ (v₀ ω).toReal) _] with ω hω
    rw [hω, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hv₀fin ω).ne]
  have hu'_equi : EquimeasurableENorm u' μ u μ := by
    refine equimeasurableENorm_iff.mpr fun c ↦ ?_
    exact (measure_setOf_lt_eq_of_ae_eq hu'_enorm c).trans (equimeasurable_iff.mp hu₀_equi c)
  have hv'_equi : EquimeasurableENorm v' μ v μ := by
    refine equimeasurableENorm_iff.mpr fun c ↦ ?_
    exact (measure_setOf_lt_eq_of_ae_eq hv'_enorm c).trans (equimeasurable_iff.mp hv₀_equi c)
  refine ⟨u', v', hu'_nn, hv'_nn, hu'_equi, hv'_equi, fun t ht ↦ ?_⟩
  have huv'_enorm : (fun ω ↦ ‖(u' * v' : Ω →ₘ[μ] ℝ) ω‖ₑ) =ᵐ[μ] fun ω ↦ u₀ ω * v₀ ω := by
    filter_upwards [AEEqFun.coeFn_mul u' v', hu'_enorm, hv'_enorm] with ω hmul h1 h2
    rw [hmul, Pi.mul_apply, Real.eNorm_eq_ofReal_abs, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs,
      ← Real.eNorm_eq_ofReal_abs, h1, h2]
  rw [congrFun (Measure.decreasingRearrangement_congr_ae μ huv'_enorm) t, hprod t ht]

end ComonotoneRealization

end MeasureTheory
