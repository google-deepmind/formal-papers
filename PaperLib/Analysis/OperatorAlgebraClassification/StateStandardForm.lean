/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.TracialAFD

import PaperLib.Analysis.OperatorAlgebraClassification.StandardGNS
import PaperLib.Analysis.OperatorAlgebraClassification.StandardHypertrace
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky

/-!
# Faithful Normal States and Cyclic-Separating Standard GNS Form

Constructs a faithful ultraweak-norm-limit state `φ : M →ₚ[ℂ] ℂ` on any concrete von Neumann
algebra `M` acting on a separable nontrivial Hilbert space `H`, and transports `M` to its GNS
von Neumann algebra on `φ.GNS` equipped with a cyclic separating unit vector `Ω`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProductSpace Topology
open Filter Metric TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section FaithfulNormalState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma summable_geom_inner (u : ℕ → H) (hu : ∀ n, ‖u n‖ = 1)
    (T : H →L[ℂ] H) :
    Summable fun n : ℕ ↦ (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * ⟪u n, T (u n)⟫_ℂ := by
  have hw_sum : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) :=
    (summable_geometric_two.mul_right (1 / 2 : ℝ)).congr fun n ↦ by rw [pow_succ, one_div]
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖T‖ * (2 : ℝ)⁻¹ ^ (n + 1))
    (hw_sum.mul_left ‖T‖) fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hin : ‖⟪u n, T (u n)⟫_ℂ‖ ≤ ‖T‖ := by
    calc ‖⟪u n, T (u n)⟫_ℂ‖ ≤ ‖u n‖ * ‖T (u n)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u n‖ * (‖T‖ * ‖u n‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ := by rw [hu n]; ring
  exact (mul_le_mul_of_nonneg_left hin (by positivity)).trans_eq (mul_comm _ _)

omit [CompleteSpace H] in
private lemma exists_dense_unit_seq [SeparableSpace H] [Nontrivial H] :
    ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
      ∀ T : H →L[ℂ] H, (∀ n, T (u n) = 0) → T = 0 := by
  classical
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  have hD_ne : D.Nonempty := by
    obtain ⟨d, hdB, hdD⟩ := Metric.dense_iff.mp hD_dense v₀ 1 one_pos
    exact ⟨d, hdD⟩
  have _ : Countable D := hD_cnt.to_subtype
  have _ : Nonempty D := ⟨⟨hD_ne.some, hD_ne.some_mem⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat D
  let e₀ : H := (‖v₀‖⁻¹ : ℂ) • v₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)
  let u : ℕ → H := fun n ↦ if (f n).val = 0 then e₀ else (‖(f n).val‖⁻¹ : ℂ) • (f n).val
  refine ⟨u, fun n ↦ ?_, fun T hT ↦ ?_⟩
  · dsimp only [u]
    split_ifs with h0
    · exact he₀
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)
  · ext x
    rw [zero_apply]
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    obtain ⟨d, hdB, hdD⟩ := Metric.dense_iff.mp hD_dense x (ε / (‖T‖ + 1)) (by positivity)
    have hTd0 : T d = 0 := by
      by_cases hd0 : d = 0
      · rw [hd0, map_zero]
      · obtain ⟨n, hn⟩ := hf ⟨d, hdD⟩
        have hfn : (f n).val = d := congrArg Subtype.val hn
        have hun : u n = (‖d‖⁻¹ : ℂ) • d := by
          dsimp only [u]; rw [hfn, ite_eq_right (fun h ↦ absurd h hd0)]
        have h1 := hT n
        rw [hun, map_smul] at h1
        have hinv_ne : (‖d‖⁻¹ : ℂ) ≠ 0 :=
          inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd0))
        exact (smul_eq_zero.mp h1).resolve_left hinv_ne
    calc ‖T x‖ = ‖T (x - d)‖ := by rw [map_sub, hTd0, sub_zero]
      _ ≤ ‖T‖ * ‖x - d‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (ε / (‖T‖ + 1)) := by
          gcongr; rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hdB; exact hdB.le
      _ ≤ (‖T‖ + 1) * (ε / (‖T‖ + 1)) := by
          gcongr; linarith [norm_nonneg T]
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Every concrete von Neumann algebra on a separable nontrivial Hilbert space admits a faithful
positive linear functional that is a norm limit of finite sums of diagonal vector functionals. -/
theorem exists_faithful_diag_state [SeparableSpace H] [Nontrivial H] (M : VonNeumannAlgebra H) :
    ∃ φ : M →ₚ[ℂ] ℂ, φ 1 = 1 ∧ φ.IsFaithful ∧
      (∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
        ∀ x : M, ‖φ x - ∑ j : Fin N, ⟪η j, x.val (η j)⟫_ℂ‖ ≤ ε * ‖x‖) ∧
      IsUltraweakNormLimit φ := by
  obtain ⟨u, hu_norm, hu_sep⟩ := exists_dense_unit_seq (H := H)
  let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
  have hw_nn (n : ℕ) : 0 ≤ w n := by dsimp only [w]; positivity
  have hw_eq (n : ℕ) : w n = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) := by
    dsimp only [w]; rw [pow_succ, one_div]
  have hw_tsum : ∑' n : ℕ, w n = 1 := by
    simp_rw [hw_eq, tsum_mul_right, tsum_geometric_two]; norm_num
  let φ : M →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      { toFun := fun x ↦ ∑' n : ℕ, (w n : ℂ) * ⟪u n, x.val (u n)⟫_ℂ
        map_add' := fun x y ↦ by
          have hsx := summable_geom_inner u hu_norm x.val
          have hsy := summable_geom_inner u hu_norm y.val
          simp_rw [AddMemClass.coe_add, add_apply, inner_add_right, mul_add]
          exact hsx.tsum_add hsy
        map_smul' := fun c x ↦ by
          have hsx := summable_geom_inner u hu_norm x.val
          simp_rw [SetLike.val_smul, smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]
          have hmul : ∀ n : ℕ, (w n : ℂ) * (c * ⟪u n, x.val (u n)⟫_ℂ) =
              c * ((w n : ℂ) * ⟪u n, x.val (u n)⟫_ℂ) := fun n ↦ by ring
          simp_rw [hmul]
          exact hsx.tsum_mul_left c }
      fun x hx ↦ by
        have hxpos : x.val.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hx
        have hsx : Summable fun n ↦ (w n : ℂ) * ⟪u n, x.val (u n)⟫_ℂ := by
          simpa [w] using summable_geom_inner u hu_norm x.val
        have hge : ∀ n : ℕ, 0 ≤ (w n : ℂ) * ⟪u n, x.val (u n)⟫_ℂ := fun n ↦
          mul_nonneg (Complex.zero_le_real.mpr (hw_nn n)) (hxpos.inner_nonneg_right (u n))
        have hre : 0 ≤ (∑' n : ℕ, (w n : ℂ) * ⟪u n, x.val (u n)⟫_ℂ).re := by
          rw [Complex.re_tsum hsx]
          exact tsum_nonneg fun n ↦ (Complex.nonneg_iff.mp (hge n)).1
        have him : (∑' n : ℕ, (w n : ℂ) * ⟪u n, x.val (u n)⟫_ℂ).im = 0 := by
          rw [Complex.im_tsum hsx]
          simp only [fun n ↦ (Complex.nonneg_iff.mp (hge n)).2.symm, tsum_zero]
        exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
  have hφ1 : φ 1 = 1 := by
    change ∑' n : ℕ, (w n : ℂ) * ⟪u n, (1 : H →L[ℂ] H) (u n)⟫_ℂ = 1
    have hterm : ∀ n : ℕ, (w n : ℂ) * ⟪u n, (1 : H →L[ℂ] H) (u n)⟫_ℂ = (w n : ℂ) := fun n ↦ by
      rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hu_norm n]; simp
    simp_rw [hterm, ← Complex.ofReal_tsum, hw_tsum, Complex.ofReal_one]
  have hφ_fa : φ.IsFaithful := fun x hx ↦ by
    have hnn : ∀ n : ℕ, 0 ≤ (w n : ℂ) * ⟪u n, (star x * x).val (u n)⟫_ℂ := fun n ↦ by
      have hxpos : (star x * x).val.IsPositive :=
        ContinuousLinearMap.nonneg_iff_isPositive.mp (star_mul_self_nonneg x.val)
      exact mul_nonneg (Complex.zero_le_real.mpr (hw_nn n)) (hxpos.inner_nonneg_right (u n))
    have hs : Summable fun n ↦ (w n : ℂ) * ⟪u n, (star x * x).val (u n)⟫_ℂ := by
      simpa [w] using summable_geom_inner u hu_norm (star x * x).val
    have hre_sum : Summable fun n ↦ ((w n : ℂ) * ⟪u n, (star x * x).val (u n)⟫_ℂ).re :=
      Complex.reCLM.summable hs
    have hre_tsum : ∑' n : ℕ, ((w n : ℂ) * ⟪u n, (star x * x).val (u n)⟫_ℂ).re = 0 := by
      rw [← Complex.re_tsum hs]
      exact congrArg Complex.re hx
    have hzero : ∀ n : ℕ, (w n : ℂ) * ⟪u n, (star x * x).val (u n)⟫_ℂ = 0 := fun n ↦ by
      have hre0 : ((w n : ℂ) * ⟪u n, (star x * x).val (u n)⟫_ℂ).re = 0 := by
        by_contra hne
        have hpos : 0 < ((w n : ℂ) * ⟪u n, (star x * x).val (u n)⟫_ℂ).re :=
          lt_of_le_of_ne (Complex.nonneg_iff.mp (hnn n)).1 (Ne.symm hne)
        have hle : ((w n : ℂ) * ⟪u n, (star x * x).val (u n)⟫_ℂ).re ≤
            ∑' k : ℕ, ((w k : ℂ) * ⟪u k, (star x * x).val (u k)⟫_ℂ).re :=
          hre_sum.le_tsum n fun k _ ↦ (Complex.nonneg_iff.mp (hnn k)).1
        linarith [hle, hre_tsum]
      exact Complex.ext hre0 (Complex.nonneg_iff.mp (hnn n)).2.symm
    refine Subtype.ext (hu_sep x.val fun n ↦ ?_)
    have hw_ne : (w n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp only [w]; positivity)
    have hin : ⟪u n, (star x.val * x.val) (u n)⟫_ℂ = 0 :=
        (mul_eq_zero.mp (hzero n)).resolve_left hw_ne
    have hself : ⟪x.val (u n), x.val (u n)⟫_ℂ = 0 := by
      rwa [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← mul_apply_eq_comp]
    exact inner_self_eq_zero.mp hself
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖φ x - ∑ j : Fin N, ⟪η j, x.val (η j)⟫_ℂ‖ ≤ ε * ‖x‖ := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    let η : Fin N → H := fun j ↦ (Real.sqrt (w j.val) : ℂ) • u j.val
    refine ⟨N, η, fun x ↦ ?_⟩
    have hs : Summable fun n ↦ (w n : ℂ) * ⟪u n, x.val (u n)⟫_ℂ := by
      simpa [w] using summable_geom_inner u hu_norm x.val
    have hsplit := hs.sum_add_tsum_nat_add N
    have hsum_eq : ∑ j : Fin N, ⟪η j, x.val (η j)⟫_ℂ =
        ∑ j ∈ Finset.range N, (w j : ℂ) * ⟪u j, x.val (u j)⟫_ℂ := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (w j : ℂ) * ⟪u j, x.val (u j)⟫_ℂ) N]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [η]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (hw_nn j.val)]
    have hdiff : φ x - ∑ j : Fin N, ⟪η j, x.val (η j)⟫_ℂ =
        ∑' k : ℕ, (w (k + N) : ℂ) * ⟪u (k + N), x.val (u (k + N))⟫_ℂ := by
      change (∑' n : ℕ, (w n : ℂ) * ⟪u n, x.val (u n)⟫_ℂ) - ∑ j : Fin N, ⟪η j, x.val (η j)⟫_ℂ = _
      rw [hsum_eq, sub_eq_iff_eq_add']
      exact hsplit.symm
    rw [hdiff]
    have htail_sum : Summable fun k : ℕ ↦ ‖(w (k + N) : ℂ) * ⟪u (k + N), x.val (u (k + N))⟫_ℂ‖ :=
      hs.norm.comp_injective (add_left_injective N)
    have htail_bd : ∀ k : ℕ, ‖(w (k + N) : ℂ) * ⟪u (k + N), x.val (u (k + N))⟫_ℂ‖ ≤
        w (k + N) * ‖x‖ := fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn _)]
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn _)
      calc ‖⟪u (k + N), x.val (u (k + N))⟫_ℂ‖ ≤ ‖u (k + N)‖ * ‖x.val (u (k + N))‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖u (k + N)‖ * (‖x.val‖ * ‖u (k + N)‖) :=
            mul_le_mul_of_nonneg_left (x.val.le_opNorm _) (norm_nonneg _)
        _ = ‖x‖ := by rw [hu_norm (k + N)]; change 1 * (‖x‖ * 1) = ‖x‖; ring
    have hsum_w : Summable fun k : ℕ ↦ w (k + N) := by
      have hsw : Summable w :=
        (summable_geometric_two.mul_right (1 / 2 : ℝ)).congr fun n ↦ (hw_eq n).symm
      exact hsw.comp_injective (add_left_injective N)
    have htsum_w : ∑' k : ℕ, w (k + N) = (2 : ℝ)⁻¹ ^ N := by
      have h1 : ∀ k : ℕ, w (k + N) = (2 : ℝ)⁻¹ ^ N * w k := fun k ↦ by
        dsimp only [w]; rw [show k + N + 1 = N + (k + 1) by omega, pow_add]
      simp_rw [h1]
      rw [tsum_mul_left, hw_tsum, mul_one]
    calc ‖∑' k : ℕ, (w (k + N) : ℂ) * ⟪u (k + N), x.val (u (k + N))⟫_ℂ‖
        ≤ ∑' k : ℕ, ‖(w (k + N) : ℂ) * ⟪u (k + N), x.val (u (k + N))⟫_ℂ‖ :=
          norm_tsum_le_tsum_norm htail_sum
      _ ≤ ∑' k : ℕ, w (k + N) * ‖x‖ :=
          htail_sum.tsum_le_tsum htail_bd (hsum_w.mul_right ‖x‖)
      _ = (∑' k : ℕ, w (k + N)) * ‖x‖ := tsum_mul_right
      _ = (2 : ℝ)⁻¹ ^ N * ‖x‖ := by rw [htsum_w]
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hN.le (norm_nonneg x)
  exact ⟨φ, hφ1, hφ_fa, happrox, fun ε hε ↦
    let ⟨N, η, hη⟩ := happrox ε hε
    ⟨N, η, η, hη⟩⟩

end FaithfulNormalState

section StateGNSForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma continuous_inner_gns_on_ball {M : VonNeumannAlgebra H} {φ : M →ₚ[ℂ] ℂ}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : M →L[ℂ] K)
    (hL_norm : ∀ a : M, ‖L a‖ = ‖a‖) (hL_apply : ∀ a b : M, L a (ι b) = ι (a * b))
    (hinner : ∀ a b : M, ⟪ι a, ι b⟫_ℂ = φ (star a * b)) (hdense : DenseRange ι)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖φ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    (U : Set (H →WOT[ℂ] H))
    (hU_mem : ∀ T : U, ContinuousLinearMapWOT.toCLM T.val ∈ M ∧
      ‖ContinuousLinearMapWOT.toCLM T.val‖ ≤ 1)
    (g : U → (K →WOT[ℂ] K))
    (hg_def : ∀ T : U, ContinuousLinearMapWOT.toCLM (g T) =
      L ⟨ContinuousLinearMapWOT.toCLM T.val, (hU_mem T).1⟩) :
    Continuous g := by
  rw [ContinuousLinearMapWOT.continuous_iff]
  intro ξ η
  rw [continuous_iff_continuousAt]
  intro T₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have happrox_vec : ∀ (v : K) (r : ℝ), 0 < r → ∃ a : M, ‖ι a - v‖ < r := fun v r hr ↦ by
    obtain ⟨a, hdist⟩ := Metric.denseRange_iff.mp hdense v r hr
    exact ⟨a, by rwa [dist_eq_norm, norm_sub_rev] at hdist⟩
  obtain ⟨a, ha⟩ := happrox_vec η (ε / (12 * (‖ξ‖ + 1))) (div_pos hε (by positivity))
  obtain ⟨b, hb⟩ := happrox_vec ξ (ε / (12 * (‖ι a‖ + 1))) (div_pos hε (by positivity))
  have hδ_pos : 0 < ε / (6 * (‖a‖ * ‖b‖ + 1)) := div_pos hε (by positivity)
  obtain ⟨n, v, hvw⟩ := happrox (ε / (6 * (‖a‖ * ‖b‖ + 1))) hδ_pos
  let f_wot : (H →WOT[ℂ] H) → ℂ := fun T ↦
    ∑ i : Fin n, ⟪a.val (v i), ContinuousLinearMapWOT.toCLM T (b.val (v i))⟫_ℂ
  have hf_cont : Continuous f_wot := by
    have hterm : ∀ i : Fin n,
        Continuous (fun T : H →WOT[ℂ] H ↦
          ⟪a.val (v i), ContinuousLinearMapWOT.toCLM T (b.val (v i))⟫_ℂ) :=
      fun i ↦ ContinuousLinearMapWOT.continuous_inner_apply continuous_id (b.val (v i)) (a.val
          (v i))
    have hsum : ∀ s : Finset (Fin n),
        Continuous (fun T : H →WOT[ℂ] H ↦
          ∑ i ∈ s, ⟪a.val (v i), ContinuousLinearMapWOT.toCLM T (b.val (v i))⟫_ℂ) := fun s ↦ by
      refine Finset.induction_on s (by simpa using continuous_const) fun i s' hi ih ↦ ?_
      convert (hterm i).add ih using 1
      ext T; exact Finset.sum_insert hi
    exact hsum Finset.univ
  have happrox_wot : ∀ T : U, ‖⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ - f_wot T.val‖ <
      ε / 3 := by
    intro T
    let x : M := ⟨ContinuousLinearMapWOT.toCLM T.val, (hU_mem T).1⟩
    have hx_norm : ‖x‖ ≤ 1 := (hU_mem T).2
    have hL_le : ‖L x‖ ≤ 1 := (hL_norm x).le.trans hx_norm
    rw [hg_def T]
    have h1 : ‖⟪η, L x ξ⟫_ℂ - ⟪ι a, L x (ι b)⟫_ℂ‖ < ε / 6 := by
      have hsplit : ⟪η, L x ξ⟫_ℂ - ⟪ι a, L x (ι b)⟫_ℂ =
          ⟪η - ι a, L x ξ⟫_ℂ + ⟪ι a, L x (ξ - ι b)⟫_ℂ := by
        rw [inner_sub_left, map_sub, inner_sub_right]; ring
      rw [hsplit]
      have ht1 : ‖⟪η - ι a, L x ξ⟫_ℂ‖ < ε / 12 := by
        have hb1 : ‖η - ι a‖ < ε / (12 * (‖ξ‖ + 1)) := by rwa [norm_sub_rev]
        calc ‖⟪η - ι a, L x ξ⟫_ℂ‖
            ≤ ‖η - ι a‖ * ‖L x ξ‖ := norm_inner_le_norm _ _
          _ ≤ ‖η - ι a‖ * (1 * ‖ξ‖) := by gcongr; exact (L x).le_of_opNorm_le hL_le ξ
          _ ≤ ‖η - ι a‖ * (‖ξ‖ + 1) := by rw [one_mul]; gcongr; linarith
          _ < (ε / (12 * (‖ξ‖ + 1))) * (‖ξ‖ + 1) :=
              mul_lt_mul_of_pos_right hb1 (by positivity)
          _ = ε / 12 := by field_simp
      have ht2 : ‖⟪ι a, L x (ξ - ι b)⟫_ℂ‖ < ε / 12 := by
        have hb2 : ‖ξ - ι b‖ < ε / (12 * (‖ι a‖ + 1)) := by rwa [norm_sub_rev]
        calc ‖⟪ι a, L x (ξ - ι b)⟫_ℂ‖
            ≤ ‖ι a‖ * ‖L x (ξ - ι b)‖ := norm_inner_le_norm _ _
          _ ≤ ‖ι a‖ * (1 * ‖ξ - ι b‖) := by gcongr; exact (L x).le_of_opNorm_le hL_le _
          _ ≤ (‖ι a‖ + 1) * ‖ξ - ι b‖ := by rw [one_mul]; gcongr; linarith
          _ < (‖ι a‖ + 1) * (ε / (12 * (‖ι a‖ + 1))) :=
              mul_lt_mul_of_pos_left hb2 (by positivity)
          _ = ε / 12 := by field_simp
      exact (norm_add_le _ _).trans_lt (by linarith)
    have h2 : ‖⟪ι a, L x (ι b)⟫_ℂ - f_wot T.val‖ < ε / 6 := by
      have hinner' : ⟪ι a, L x (ι b)⟫_ℂ = φ (star a * x * b) := by
        rw [hL_apply x b, hinner, mul_assoc]
      have hfx : f_wot T.val = ∑ i : Fin n, ⟪v i, (star a * x * b).val (v i)⟫_ℂ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ⟪a.val (v i), x.val (b.val (v i))⟫_ℂ =
          ⟪v i, (star a.val * x.val * b.val) (v i)⟫_ℂ
        rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [hinner', hfx]
      calc ‖φ (star a * x * b) - ∑ i : Fin n, ⟪v i, (star a * x * b).val (v i)⟫_ℂ‖
          ≤ (ε / (6 * (‖a‖ * ‖b‖ + 1))) * ‖star a * x * b‖ := hvw (star a * x * b)
        _ ≤ (ε / (6 * (‖a‖ * ‖b‖ + 1))) * (‖star a * x‖ * ‖b‖) := by
            gcongr; exact norm_mul_le _ _
        _ ≤ (ε / (6 * (‖a‖ * ‖b‖ + 1))) * ((‖star a‖ * ‖x‖) * ‖b‖) := by
            gcongr; exact norm_mul_le _ _
        _ ≤ (ε / (6 * (‖a‖ * ‖b‖ + 1))) * ((‖a‖ * 1) * ‖b‖) := by
            rw [norm_star]; gcongr
        _ < (ε / (6 * (‖a‖ * ‖b‖ + 1))) * (‖a‖ * ‖b‖ + 1) := by
            rw [mul_one]
            exact mul_lt_mul_of_pos_left (by linarith) hδ_pos
        _ = ε / 6 := by field_simp
    have htri := norm_add_le (⟪η, L x ξ⟫_ℂ - ⟪ι a, L x (ι b)⟫_ℂ)
      (⟪ι a, L x (ι b)⟫_ℂ - f_wot T.val)
    rw [sub_add_sub_cancel] at htri
    exact htri.trans_lt (by linarith)
  have hnbhd : {T : U | dist (f_wot T.val) (f_wot T₀.val) < ε / 3} ∈ 𝓝 T₀ := by
    have hc : Continuous (fun T : U ↦ f_wot T.val) := hf_cont.comp continuous_subtypeVal
    exact (Metric.tendsto_nhds.mp hc.continuousAt) (ε / 3) (by linarith)
  have hsub : {T : U | dist (f_wot T.val) (f_wot T₀.val) < ε / 3} ⊆
      {T : U | dist ⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ
        ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ < ε} := fun T hT ↦ by
    have ha1 := happrox_wot T
    have ha0 := happrox_wot T₀
    change dist (f_wot T.val) (f_wot T₀.val) < ε / 3 at hT
    change dist ⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ
      ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ < ε
    rw [dist_eq_norm] at hT ⊢
    have hsplit : ⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ -
          ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ =
        (⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ - f_wot T.val) +
          (f_wot T.val - f_wot T₀.val) +
          (f_wot T₀.val - ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ) := by ring
    rw [hsplit]
    have ha0' : ‖f_wot T₀.val - ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ‖ < ε / 3 := by
      rwa [norm_sub_rev]
    calc ‖(⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ - f_wot T.val) +
            (f_wot T.val - f_wot T₀.val) +
            (f_wot T₀.val - ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ)‖
        ≤ ‖(⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ - f_wot T.val) +
            (f_wot T.val - f_wot T₀.val)‖ +
            ‖f_wot T₀.val - ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ - f_wot T.val‖ +
            ‖f_wot T.val - f_wot T₀.val‖ +
            ‖f_wot T₀.val - ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ‖ := by
          gcongr; exact norm_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  exact Filter.mem_of_superset hnbhd hsub

private lemma range_cc_of_state_rep {M : VonNeumannAlgebra H} {φ : M →ₚ[ℂ] ℂ}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : M →L[ℂ] K)
    (hL_norm : ∀ a : M, ‖L a‖ = ‖a‖) (hL_apply : ∀ a b : M, L a (ι b) = ι (a * b))
    (hinner : ∀ a b : M, ⟪ι a, ι b⟫_ℂ = φ (star a * b)) (hdense : DenseRange ι)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖φ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    ((L.range : StarSubalgebra ℂ (K →L[ℂ] K)) : Set (K →L[ℂ] K)).centralizer.centralizer =
      (L.range : Set (K →L[ℂ] K)) := by
  let S : StarSubalgebra ℂ (K →L[ℂ] K) := L.range
  let U : Set (H →WOT[ℂ] H) :=
    ContinuousLinearMapWOT.ofCLM '' ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)
  have hU_cpt : IsCompact U := M.isCompact_image_ofCLM_inter_closedBall 0 1
  have hU_mem : ∀ T : U, ContinuousLinearMapWOT.toCLM T.val ∈ M ∧
      ‖ContinuousLinearMapWOT.toCLM T.val‖ ≤ 1 := fun ⟨_, ⟨A, ⟨hAM, hAb⟩, rfl⟩⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hAb
    exact ⟨hAM, hAb⟩
  let g : U → (K →WOT[ℂ] K) := fun T ↦
    ContinuousLinearMapWOT.ofCLM (L ⟨ContinuousLinearMapWOT.toCLM T.val, (hU_mem T).1⟩)
  have hg_cont : Continuous g :=
    continuous_inner_gns_on_ball L ι hL_norm hL_apply hinner hdense happrox U hU_mem g fun _ ↦ rfl
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU_cpt
  have hrange_cpt : IsCompact (Set.range g) := isCompact_range hg_cont
  have himg : Set.range g =
      ContinuousLinearMapWOT.ofCLM '' ((S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1) := by
    ext W
    constructor
    · rintro ⟨T, rfl⟩
      let x : M := ⟨ContinuousLinearMapWOT.toCLM T.val, (hU_mem T).1⟩
      refine ⟨L x, ⟨⟨x, rfl⟩, ?_⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, hL_norm x]
      exact (hU_mem T).2
    · rintro ⟨_, ⟨⟨x, rfl⟩, hball⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      change ‖L x‖ ≤ 1 at hball
      rw [hL_norm x] at hball
      have hTU : ContinuousLinearMapWOT.ofCLM x.val ∈ U :=
        ⟨x.val, ⟨x.property, by rwa [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩
      exact ⟨⟨ContinuousLinearMapWOT.ofCLM x.val, hTU⟩, rfl⟩
  have hclosed_ball : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      ((S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1)) :=
    himg ▸ hrange_cpt.isClosed
  have hball_eq :
      ((S : Set (K →L[ℂ] K)).centralizer.centralizer ∩ Metric.closedBall 0 1) =
        ((S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1) := by
    have hcl := S.closure_image_ofCLM_inter_closedBall 1
    rw [hclosed_ball.closure_eq] at hcl
    exact (Set.image_injective.mpr ContinuousLinearMapWOT.ofCLM_injective) hcl.symm
  refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
  intro T hT
  let r : ℝ := ‖T‖ + 1
  have hr : 0 < r := by positivity
  let T₁ : K →L[ℂ] K := ((r⁻¹ : ℝ) : ℂ) • T
  have hT₁_cc : T₁ ∈ (S : Set (K →L[ℂ] K)).centralizer.centralizer := fun W hW ↦ by
    simp only [T₁, smul_mul_assoc, mul_smul_comm, hT W hW]
  have hT₁_ball : T₁ ∈ Metric.closedBall (0 : K →L[ℂ] K) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
    linarith
  have hT₁_mem : T₁ ∈ S := (hball_eq ▸ Set.mem_inter hT₁_cc hT₁_ball).1
  have hT_eq : T = (r : ℂ) • T₁ := by
    dsimp [T₁]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [hT_eq]
  exact SMulMemClass.smul_mem _ hT₁_mem

private lemma gnsRange_cc_of_state {M : VonNeumannAlgebra H} {φ : M →ₚ[ℂ] ℂ}
    (hfaith : φ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖φ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    ((φ.gnsStarAlgHom.range : StarSubalgebra ℂ (φ.GNS →L[ℂ] φ.GNS)) :
        Set (φ.GNS →L[ℂ] φ.GNS)).centralizer.centralizer =
      (φ.gnsStarAlgHom.range : Set (φ.GNS →L[ℂ] φ.GNS)) :=
  range_cc_of_state_rep φ.gnsStarAlgHom φ.toGNS (norm_gnsStarAlgHom hfaith)
    (gnsStarAlgHom_apply_toGNS φ) (inner_toGNS φ) φ.denseRange_toGNS happrox

private noncomputable def gnsRange_vna {M : VonNeumannAlgebra H} {φ : M →ₚ[ℂ] ℂ}
    (hfaith : φ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖φ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    VonNeumannAlgebra φ.GNS :=
  { toStarSubalgebra := φ.gnsStarAlgHom.range
    centralizer_centralizer' := gnsRange_cc_of_state hfaith happrox }

private noncomputable def gnsRange_starAlgEquiv {M : VonNeumannAlgebra H} {φ : M →ₚ[ℂ] ℂ}
    (hfaith : φ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖φ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    M ≃⋆ₐ[ℂ] gnsRange_vna hfaith happrox :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun a ↦ ⟨φ.gnsStarAlgHom a, ⟨a, rfl⟩⟩
       map_one' := Subtype.ext (map_one φ.gnsStarAlgHom)
       map_mul' := fun a b ↦ Subtype.ext (map_mul φ.gnsStarAlgHom a b)
       map_zero' := Subtype.ext (map_zero φ.gnsStarAlgHom)
       map_add' := fun a b ↦ Subtype.ext (map_add φ.gnsStarAlgHom a b)
       commutes' := fun c ↦ Subtype.ext (φ.gnsStarAlgHom.commutes c)
       map_star' := fun a ↦ Subtype.ext (map_star φ.gnsStarAlgHom a) } :
        M →⋆ₐ[ℂ] gnsRange_vna hfaith happrox)
    ⟨fun _ _ h ↦ gnsStarAlgHom_injective hfaith (congrArg Subtype.val h),
     fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

private lemma isCyclicVector_gnsRange {M : VonNeumannAlgebra H} {φ : M →ₚ[ℂ] ℂ}
    (hfaith : φ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖φ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    (gnsRange_vna hfaith happrox).IsCyclicVector φ.gnsVector := by
  rw [isCyclicVector_iff, eq_top_iff]
  intro ξ _
  have hsub : Set.range (fun a : M ↦ φ.gnsStarAlgHom a φ.gnsVector) ⊆
      ((gnsRange_vna hfaith happrox).cyclicSubspace φ.gnsVector : Set φ.GNS) := by
    rintro _ ⟨a, rfl⟩
    exact (gnsRange_vna hfaith happrox).apply_mem_cyclicSubspace ⟨a, rfl⟩ φ.gnsVector
  have hcl : Set.univ ⊆
      ((gnsRange_vna hfaith happrox).cyclicSubspace φ.gnsVector : Set φ.GNS) := by
    rw [← φ.denseRange_gnsStarAlgHom_gnsVector.closure_range]
    exact closure_minimal hsub
      ((gnsRange_vna hfaith happrox).isClosed_cyclicSubspace φ.gnsVector)
  exact hcl (Set.mem_univ ξ)

private lemma isSeparatingVector_gnsRange {M : VonNeumannAlgebra H} {φ : M →ₚ[ℂ] ℂ}
    (hfaith : φ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖φ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    (gnsRange_vna hfaith happrox).IsSeparatingVector φ.gnsVector := by
  rintro _ ⟨a, rfl⟩ ha0
  have hto : φ.toGNS a = 0 := by rwa [← gnsStarAlgHom_apply_gnsVector φ a]
  have hsq : φ (star a * a) = 0 := by
    rw [← norm_toGNS_sq φ a, hto, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero]
  rw [hfaith a hsq, map_zero]

end StateGNSForm

/-- Every concrete von Neumann algebra on a separable nontrivial Hilbert space `H : Type u` is
$*$-isomorphic to a concrete von Neumann algebra `N` on a separable Hilbert space `K : Type u`
equipped with a cyclic and separating unit vector `Ω`. -/
theorem exists_cyclic_separating_rep.{u} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] [Nontrivial H]
    (M : VonNeumannAlgebra H) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : SeparableSpace K) (N : VonNeumannAlgebra K) (_ : M ≃⋆ₐ[ℂ] N) (Ω : K),
      ‖Ω‖ = 1 ∧ N.IsCyclicVector Ω ∧ N.IsSeparatingVector Ω := by
  obtain ⟨φ, hφ1, hfaith, happrox, huw⟩ := exists_faithful_diag_state M
  have hsep_gns : SeparableSpace φ.GNS := separableSpace_gns_of_isUltraweakNormLimit huw
  exact ⟨φ.GNS, inferInstance, inferInstance, inferInstance, hsep_gns,
    gnsRange_vna hfaith happrox, gnsRange_starAlgEquiv hfaith happrox, φ.gnsVector,
    φ.norm_gnsVector hφ1, isCyclicVector_gnsRange hfaith happrox,
    isSeparatingVector_gnsRange hfaith happrox⟩

end VonNeumannAlgebra
