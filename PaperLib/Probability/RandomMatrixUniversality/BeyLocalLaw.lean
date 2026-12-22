module

public import PaperLib.Probability.RandomMatrixUniversality.LocalLawVertical

/-!
# Uniform Entrywise and Averaged Local Semicircle Law Away From Spectral Edges

This file completes Stage 1c of the Bourgade--Erdős--Yau bulk gap universality proof by combining
the deterministic vertical bootstrap and averaged local law upgrade (`LocalLawVertical`) with
large-deviation estimates (`LocalLawEvents`) and high-moment fluctuation averaging
(`FluctuationAveraging`) over a 2D `N⁻⁴`-net covering `edgeAvoidDomain N cD α γ Y₀`.

## Main declarations

* `ProbabilityTheory.uniform_local_law_away_from_edges`: uniform entrywise (diagonal and
  off-diagonal) and averaged local semicircle law over `edgeAvoidDomain N cD α γ Y₀` with
  failure probability `≤ N ^ (-D)`, uniform over all asymptotic Wigner ensembles with given
  parameters `(c₁, c₂, c₃, μ)`.
* `ProbabilityTheory.bulk_uniform_local_law`: bulk specialization on
  `|Re z| ≤ 2 - κ`, `N ^ (-(1 - γ)) ≤ Im z ≤ Y₀`.
* `ProbabilityTheory.exterior_uniform_local_law`: exterior specialization on
  `2 + κ ≤ |Re z| ≤ N ^ α`, `N ^ (-(1 - γ)) ≤ Im z ≤ Y₀`.
* `ProbabilityTheory.macroscopic_uniform_local_law`: macroscopic specialization on
  `|Re z| ≤ N ^ α`, `η₀ ≤ Im z ≤ Y₀`.
* `ProbabilityTheory.uniform_local_law_away_from_edges_gue`: GUE (`β = 2`) specialization.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 3: Pointwise probability bound and uniform 2D net local law -/

section UniformLocalLaw

private lemma exists_nat_rpow_le {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C ^ (1 / δ))
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hle : C ^ (1 / δ) ≤ (N : ℝ) :=
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right _ _).trans hN))).le
  have hpow := Real.rpow_le_rpow (by positivity) hle hδ.le
  rwa [← Real.rpow_mul hC, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow

private lemma continuous_avg_fluctOp_inv_diag {N : ℕ} (μ : BUpIdx N → Measure ℂ)
    [∀ e, IsProbabilityMeasure (μ e)] {z : ℂ} (hz : 0 < z.im)
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e)) :
    Continuous fun x : BUpIdx N → ℂ ↦
      ((N : ℂ)⁻¹) * ∑ i : Fin N,
        fluctOp (Measure.pi μ) i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x := by
  have heq : (fun x : BUpIdx N → ℂ ↦ ((N : ℂ)⁻¹) * ∑ i : Fin N,
        fluctOp (Measure.pi μ) i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x) =
      fun x ↦ ((N : ℂ)⁻¹) * ∑ i : Fin N,
        (-hermMatrixOfUpper x i i +
          ∑ a ∈ Finset.univ.erase i,
            ((‖hermMatrixOfUpper x i a‖ ^ 2 -
              wignerVarianceMatrix (Measure.pi μ) i a : ℝ) : ℂ) *
              bMinRes (hermMatrixOfUpper x) {i} z a a +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) {i} z a b *
              hermMatrixOfUpper x b i) := by
    ext x; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact fluctOp_neg_inv_diag_eq μ hz hmean hLp i x
  rw [heq]
  have hA (a b : Fin N) : Continuous fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x a b :=
    continuous_hermMatrixOfUpper_apply a b
  have hG (U : Finset (Fin N)) (a b : Fin N) :
      Continuous fun x : BUpIdx N → ℂ ↦ bMinRes (hermMatrixOfUpper x) U z a b :=
    continuous_minorRes_hermMatrixOfUpper_apply U hz a b
  fun_prop

private lemma integrable_norm_avg_fluctOp_inv_diag_pow {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    {z : ℂ} (hz : 0 < z.im)
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) ((4 * q : ℕ) : ℝ≥0∞) (μ e)) :
    Integrable (fun x : BUpIdx N → ℂ ↦
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
        fluctOp (Measure.pi μ) i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖ ^ (2 * q))
      (Measure.pi μ) := by
  set ν := Measure.pi μ
  have hLp2 : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e) := fun e ↦
    (hLp e).mono_exponent (by exact_mod_cast (by omega : 2 ≤ 4 * q))
  have hcont := continuous_avg_fluctOp_inv_diag μ hz hmean hLp2
  have hA_mem (a b : Fin N) : MemLp (fun x : BUpIdx N → ℂ ↦ ‖hermMatrixOfUpper x a b‖ ^ 2)
      ((2 * q : ℕ) : ℝ≥0∞) ν := by
    have hmat :
        MemLp (fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x a b) ((4 * q : ℕ) : ℝ≥0∞) ν :=
      memLp_hermMatrixOfUpper μ hLp a b
    have hsq_meas : AEStronglyMeasurable
        (fun x : BUpIdx N → ℂ ↦ ‖hermMatrixOfUpper x a b‖ ^ 2) ν :=
      hmat.norm.aestronglyMeasurable.pow 2
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top
      (by exact_mod_cast (by omega : 2 * q ≠ 0)) (ENNReal.natCast_ne_top _) hsq_meas]
    have h4 : eLpNorm (fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x a b)
        ((4 * q : ℕ) : ℝ≥0∞) ν < ∞ := hmat.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (by exact_mod_cast (by omega : 4 * q ≠ 0)) (ENNReal.natCast_ne_top _)
      hmat.aestronglyMeasurable] at h4
    convert h4 using 1
    refine lintegral_congr fun x ↦ ?_
    have hnn : 0 ≤ ‖hermMatrixOfUpper x a b‖ := norm_nonneg _
    rw [ENNReal.toReal_natCast, ENNReal.toReal_natCast, Real.eNorm_eq_ofReal (sq_nonneg _),
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
    congr 1
    rw [show ‖hermMatrixOfUpper x a b‖ ^ 2 = ‖hermMatrixOfUpper x a b‖ ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hnn]
    push_cast; ring_nf
  have hsum_mem {ι : Type} (s : Finset ι) (f : ι → (BUpIdx N → ℂ) → ℝ)
      (hf : ∀ a ∈ s, MemLp (f a) ((2 * q : ℕ) : ℝ≥0∞) ν) :
      MemLp (fun x ↦ ∑ a ∈ s, f a x) ((2 * q : ℕ) : ℝ≥0∞) ν := by
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact memLp_const (0 : ℝ)
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
  let S := wignerVarianceMatrix ν
  let C : ℝ := 1 + 2 * z.im⁻¹ * (N : ℝ) + z.im⁻¹ * (∑ i : Fin N, ∑ a : Fin N, S i a)
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hS_nn : 0 ≤ ∑ i : Fin N, ∑ a : Fin N, S i a :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ wignerVarianceMatrix_nonneg ν i a
    positivity
  let dom : (BUpIdx N → ℂ) → ℝ := fun x ↦
    C * (1 + ∑ i : Fin N, ∑ a : Fin N, ‖hermMatrixOfUpper x i a‖ ^ 2)
  have hdom_mem : MemLp dom ((2 * q : ℕ) : ℝ≥0∞) ν := by
    dsimp only [dom]
    refine MemLp.const_mul ?_ C
    exact (memLp_const (1 : ℝ)).add
      (hsum_mem Finset.univ _ fun i _ ↦ hsum_mem Finset.univ _ fun a _ ↦ hA_mem i a)
  have hbound (x : BUpIdx N → ℂ) :
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
        fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖ ≤ dom x := by
    set A := hermMatrixOfUpper x
    have hA : A.IsHermitian := isHermitian_hermMatrixOfUpper x
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hQi (i : Fin N) :
        ‖fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖ ≤ dom x := by
      rw [fluctOp_neg_inv_diag_eq μ hz hmean hLp2 i x]
      have h1 : ‖-A i i‖ ≤ 1 + ‖A i i‖ ^ 2 := by
        rw [norm_neg]; nlinarith [sq_nonneg (‖A i i‖ - 1)]
      have h2 : ‖∑ a ∈ Finset.univ.erase i,
            ((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) * bMinRes A {i} z a a‖ ≤
          z.im⁻¹ * ∑ a : Fin N, (‖A i a‖ ^ 2 + S i a) := by
        calc ‖∑ a ∈ Finset.univ.erase i,
                ((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) * bMinRes A {i} z a a‖
            ≤ ∑ a ∈ Finset.univ.erase i,
                ‖((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) * bMinRes A {i} z a a‖ := norm_sum_le _ _
          _ ≤ ∑ a ∈ Finset.univ.erase i, (‖A i a‖ ^ 2 + S i a) * z.im⁻¹ :=
              Finset.sum_le_sum fun a _ ↦ by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have hnn : 0 ≤ S i a := wignerVarianceMatrix_nonneg ν i a
                have hdiff : |‖A i a‖ ^ 2 - S i a| ≤ ‖A i a‖ ^ 2 + S i a :=
                  (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hnn])
                exact mul_le_mul hdiff (norm_minorRes_apply_le hA {i} hz a a)
                  (norm_nonneg _) (by positivity)
          _ ≤ ∑ a : Fin N, (‖A i a‖ ^ 2 + S i a) * z.im⁻¹ :=
              Finset.sum_le_univ_sum_of_nonneg fun a ↦ by
                have := wignerVarianceMatrix_nonneg ν i a; positivity
          _ = z.im⁻¹ * ∑ a : Fin N, (‖A i a‖ ^ 2 + S i a) := by
              rw [← Finset.sum_mul, mul_comm]
      have h3 : ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            A i a * bMinRes A {i} z a b * A b i‖ ≤
          z.im⁻¹ * (N : ℝ) * ∑ a : Fin N, ‖A i a‖ ^ 2 := by
        have hcs : (∑ a : Fin N, ‖A i a‖) ^ 2 ≤ (N : ℝ) * ∑ a : Fin N, ‖A i a‖ ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun _ : Fin N ↦ (1 : ℝ)) (fun a : Fin N ↦ ‖A i a‖)
          simpa using h
        calc ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
                A i a * bMinRes A {i} z a b * A b i‖
            ≤ ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
                ‖A i a * bMinRes A {i} z a b * A b i‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
          _ ≤ ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
                z.im⁻¹ * (‖A i a‖ * ‖A i b‖) :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
                rw [norm_mul, norm_mul]
                have hbi : ‖A b i‖ = ‖A i b‖ := by
                  have hst := (congr_fun (congr_fun hA b) i).symm
                  simp only [Matrix.conjTranspose_apply] at hst
                  rw [hst, norm_star]
                rw [hbi]
                calc ‖A i a‖ * ‖bMinRes A {i} z a b‖ * ‖A i b‖
                    ≤ ‖A i a‖ * z.im⁻¹ * ‖A i b‖ := by
                      gcongr; exact norm_minorRes_apply_le hA {i} hz a b
                  _ = z.im⁻¹ * (‖A i a‖ * ‖A i b‖) := by ring
          _ ≤ ∑ a : Fin N, ∑ b : Fin N, z.im⁻¹ * (‖A i a‖ * ‖A i b‖) :=
              (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦
                by positivity).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
                  Finset.sum_nonneg fun _ _ ↦ by positivity)
          _ = z.im⁻¹ * (∑ a : Fin N, ‖A i a‖) ^ 2 := by
              rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
          _ ≤ z.im⁻¹ * ((N : ℝ) * ∑ a : Fin N, ‖A i a‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hz.le)
          _ = z.im⁻¹ * (N : ℝ) * ∑ a : Fin N, ‖A i a‖ ^ 2 := by ring
      have hAi_le : ∑ a : Fin N, ‖A i a‖ ^ 2 ≤ ∑ j : Fin N, ∑ a : Fin N, ‖A j a‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ∑ a : Fin N, ‖A j a‖ ^ 2)
          (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hAii_le : ‖A i i‖ ^ 2 ≤ ∑ j : Fin N, ∑ a : Fin N, ‖A j a‖ ^ 2 :=
        (Finset.single_le_sum (f := fun a ↦ ‖A i a‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hAi_le
      have hSi_le : ∑ a : Fin N, S i a ≤ ∑ j : Fin N, ∑ a : Fin N, S j a :=
        Finset.single_le_sum (f := fun j ↦ ∑ a : Fin N, S j a)
          (fun j _ ↦ Finset.sum_nonneg fun a _ ↦ wignerVarianceMatrix_nonneg ν j a)
          (Finset.mem_univ i)
      have h2' : z.im⁻¹ * ∑ a : Fin N, (‖A i a‖ ^ 2 + S i a) ≤
          z.im⁻¹ * (∑ j : Fin N, ∑ a : Fin N, ‖A j a‖ ^ 2) +
            z.im⁻¹ * (∑ j : Fin N, ∑ a : Fin N, S j a) := by
        rw [Finset.sum_add_distrib, mul_add]; gcongr
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      have hsum_nn : 0 ≤ ∑ j : Fin N, ∑ a : Fin N, ‖A j a‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hS_nn : 0 ≤ ∑ j : Fin N, ∑ a : Fin N, S j a :=
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦ wignerVarianceMatrix_nonneg ν j a
      have hzim_le : z.im⁻¹ ≤ z.im⁻¹ * (N : ℝ) := le_mul_of_one_le_right (by positivity) hN1
      have h3' : ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            A i a * bMinRes A {i} z a b * A b i‖ ≤
          z.im⁻¹ * (N : ℝ) * ∑ j : Fin N, ∑ a : Fin N, ‖A j a‖ ^ 2 :=
        h3.trans (mul_le_mul_of_nonneg_left hAi_le (by positivity))
      have hsum_terms :
          ‖-A i i‖ +
            ‖∑ a ∈ Finset.univ.erase i,
                ((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) * bMinRes A {i} z a a‖ +
            ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
                A i a * bMinRes A {i} z a b * A b i‖ ≤
          dom x := by
        dsimp only [dom, C]
        have hstep1 : ‖-A i i‖ ≤ 1 + ∑ j : Fin N, ∑ a : Fin N, ‖A j a‖ ^ 2 := by
          linarith only [h1, hAii_le]
        have hstep2 : ‖∑ a ∈ Finset.univ.erase i,
              ((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) * bMinRes A {i} z a a‖ ≤
            z.im⁻¹ * (N : ℝ) * (∑ j : Fin N, ∑ a : Fin N, ‖A j a‖ ^ 2) +
              z.im⁻¹ * (∑ j : Fin N, ∑ a : Fin N, S j a) := by
          have hzmul : z.im⁻¹ * (∑ j : Fin N, ∑ a : Fin N, ‖A j a‖ ^ 2) ≤
              z.im⁻¹ * (N : ℝ) * (∑ j : Fin N, ∑ a : Fin N, ‖A j a‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hzim_le hsum_nn
          linarith only [h2, h2', hzmul]
        have hpos_rem : 0 ≤ 2 * z.im⁻¹ * (N : ℝ) +
            z.im⁻¹ * (∑ j : Fin N, ∑ a : Fin N, S j a) *
              (∑ j : Fin N, ∑ a : Fin N, ‖A j a‖ ^ 2) := by positivity
        nlinarith only [hstep1, hstep2, h3', hpos_rem]
      exact hsum_terms
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N,
            fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, dom x :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hQi i) (by positivity)
      _ = dom x := by simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
  have hmem : MemLp (fun x : BUpIdx N → ℂ ↦ ((N : ℂ)⁻¹) * ∑ i : Fin N,
        fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x)
      ((2 * q : ℕ) : ℝ≥0∞) ν :=
    hdom_mem.mono' hcont.aestronglyMeasurable (ae_of_all ν hbound)
  exact hmem.integrable_norm_pow (by positivity)

private lemma localLaw_pointwise_det {N : ℕ} (hN_ge1 : 1 ≤ N)
    (μ : BUpIdx N → Measure ℂ) [hμ_prob : ∀ e, IsProbabilityMeasure (μ e)]
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp2 : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    {c₁ c₂ c₃ cD2 α γ Y₀ ε₁ yTop : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hcD2 : 0 < cD2)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hε₁_pos : 0 < ε₁)
    (hY₀_le_yTop : Y₀ ≤ yTop)
    (hyTop_ge : max 600 (max (600 / c₁) (200 / cD2)) ≤ yTop)
    (hS_lo : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ wignerVarianceMatrix (Measure.pi μ) i j)
    (hS_hi : ∀ i j : Fin N, wignerVarianceMatrix (Measure.pi μ) i j ≤ c₂ / N)
    (hS_row : ∀ i : Fin N, |∑ j : Fin N, wignerVarianceMatrix (Measure.pi μ) i j - 1| ≤ c₃ / N)
    (hN_large : 2 * (c₃ + 2 * c₁) ≤ c₁ * (N : ℝ)) (hc₃N : c₃ ≤ (N : ℝ))
    (hsmall_top : (N : ℝ) ^ ε₁ / Real.sqrt N ≤ 1 / 128)
    (hNα_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ α) (hNα_le_N : (N : ℝ) ^ α ≤ (N : ℝ))
    (hN3_N : yTop + 2 ≤ (N : ℝ) ^ (γ / 2 - α))
    (hN4_N : 8 * bootstrapK0 c₁ cD2 * (2 * c₂ * (yTop + 2) + c₃) ≤
      (N : ℝ) ^ (min (γ - α) 1))
    (hN5_N : 6 * max (bootstrapCd c₁ c₂ c₃ cD2) (bootstrapCo c₁ c₂ c₃ cD2) *
      max (24 / c₁) (max (4 / cD2) (8 * (yTop + 2))) ≤ (N : ℝ) ^ (γ / 2 - α - 2 * ε₁))
    (hN6_N : 4 * yTop * max (24 / c₁) (max (4 / cD2) (8 * (yTop + 2))) ≤ (N : ℝ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ edgeAvoidDomain N cD2 α γ Y₀) :
    let K : ℕ := N ^ 4
    let S := wignerVarianceMatrix (Measure.pi μ)
    let Cd := bootstrapCd c₁ c₂ c₃ cD2
    let Co := bootstrapCo c₁ c₂ c₃ cD2
    let Ca := bootstrapAvgConst c₁ c₂ c₃ cD2
    let Bfn := max 1 Co * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀
    let Evert : Set (BUpIdx N → ℂ) :=
      ⋂ k : Fin (K + 1), localLawLDEvent (verticalGridPt z₀ yTop K k.val) ε₁ S
    let Efl : Set (BUpIdx N → ℂ) :=
      {x | ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
          fluctOp (Measure.pi μ) i (fun y ↦ -((hermMatrixOfUpper y - z₀ • 1)⁻¹ i i)⁻¹) x‖ ≤
        (N : ℝ) ^ ε₁ * Bfn ^ 2}
    (∀ x ∈ Evert,
      (∀ i : Fin N,
        ‖(hermMatrixOfUpper x - z₀ • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z₀‖ ≤
          Cd * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀) ∧
      (∀ i j : Fin N, i ≠ j →
        ‖(hermMatrixOfUpper x - z₀ • 1)⁻¹ i j‖ ≤
          Co * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀ / (‖z₀‖ + 1) ^ 2) ∧
      x ∈ fluctGoodEvent z₀ Bfn) ∧
    (∀ x ∈ Evert ∩ Efl,
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (hermMatrixOfUpper x - z₀ • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z₀‖ ≤
        Ca * (N : ℝ) ^ (5 * ε₁) * localLawAveragedScale N z₀) := by
  intro K S Cd Co Ca Bfn Evert Efl
  have hc₂_nn : 0 ≤ c₂ := hc₁.le.trans hc₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hK_ge1 : 1 ≤ K := one_le_pow₀ hN_ge1
  have hK0_pos : 0 < bootstrapK0 c₁ cD2 := bootstrapK0_pos hc₁ hcD2
  have hCd_pos : 0 < Cd := bootstrapCd_pos hc₁ hc₂_nn hc₃ hcD2
  have hmax_nn : 0 ≤ max Cd Co := le_trans hCd_pos.le (le_max_left _ _)
  have hCo_le_Bc : Co ≤ max 1 Co := le_max_right _ _
  set M_small : ℝ := max (24 / c₁) (max (4 / cD2) (8 * (yTop + 2)))
  have hMsmall_pos : 0 < M_small := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  rcases (edgeAvoidDomain_def N cD2 α γ Y₀ z₀).mp hz₀ with
    ⟨hz₀_m2, hz₀_p2, hz₀_re, hz₀_im1, hz₀_im2⟩
  have hz₀_pos : 0 < z₀.im := edgeAvoidDomain_im_pos hN_ge1 hz₀
  have hz₀_le_top : z₀.im ≤ yTop := hz₀_im2.trans hY₀_le_yTop
  have hyTop_pos : 0 < yTop := lt_of_lt_of_le hz₀_pos hz₀_le_top
  have hNy_ge : (N : ℝ) ^ γ ≤ (N : ℝ) * z₀.im := rpow_le_mul_im_of_mem_edgeAvoidDomain hN_ge1 hz₀
  have hMR_le : |z₀.re| + yTop + 1 ≤ (yTop + 2) * (N : ℝ) ^ α := by
    have h1 : yTop + 1 ≤ (yTop + 1) * (N : ℝ) ^ α := le_mul_of_one_le_right (by positivity) hNα_ge1
    linarith only [hz₀_re, h1]
  have hz_le_sqrt : |z₀.re| + yTop + 1 ≤ Real.sqrt ((N : ℝ) * z₀.im) := by
    have h1 : (yTop + 2) * (N : ℝ) ^ α ≤ (N : ℝ) ^ (γ / 2) := by
      calc (yTop + 2) * (N : ℝ) ^ α
          ≤ (N : ℝ) ^ (γ / 2 - α) * (N : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right hN3_N (by positivity)
        _ = (N : ℝ) ^ (γ / 2) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
    have h2 : (N : ℝ) ^ (γ / 2) ≤ Real.sqrt ((N : ℝ) * z₀.im) := by
      rw [Real.sqrt_eq_rpow]
      calc (N : ℝ) ^ (γ / 2) = ((N : ℝ) ^ γ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
        _ ≤ ((N : ℝ) * z₀.im) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hNy_ge (by norm_num)
    exact hMR_le.trans (h1.trans h2)
  have habsorb : bootstrapK0 c₁ cD2 *
      (2 * c₂ * ((|z₀.re| + yTop + 1) / ((N : ℝ) * z₀.im)) + c₃ / N) ≤ 1 / 4 := by
    have hfrac1 : (|z₀.re| + yTop + 1) / ((N : ℝ) * z₀.im) ≤
        (yTop + 2) * (N : ℝ) ^ (-(min (γ - α) 1)) := by
      calc (|z₀.re| + yTop + 1) / ((N : ℝ) * z₀.im)
          ≤ ((yTop + 2) * (N : ℝ) ^ α) / (N : ℝ) ^ γ :=
            div_le_div₀ (by positivity) hMR_le (Real.rpow_pos_of_pos hN_pos _) hNy_ge
        _ = (yTop + 2) * (N : ℝ) ^ (-(γ - α)) := by
            rw [mul_div_assoc, ← Real.rpow_sub hN_pos]; congr 2; ring
        _ ≤ (yTop + 2) * (N : ℝ) ^ (-(min (γ - α) 1)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1_real
              (neg_le_neg (min_le_left _ _))) (by positivity)
    have hfrac2 : c₃ / (N : ℝ) ≤ c₃ * (N : ℝ) ^ (-(min (γ - α) 1)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1_real
        (neg_le_neg (min_le_right _ _))) hc₃
    have hinv : (8 * bootstrapK0 c₁ cD2 * (2 * c₂ * (yTop + 2) + c₃)) *
        (N : ℝ) ^ (-(min (γ - α) 1)) ≤ 1 := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN_pos _)]
      exact hN4_N
    have hsum : bootstrapK0 c₁ cD2 *
        (2 * c₂ * ((|z₀.re| + yTop + 1) / ((N : ℝ) * z₀.im)) + c₃ / N) ≤
        bootstrapK0 c₁ cD2 * (2 * c₂ * (yTop + 2) + c₃) * (N : ℝ) ^ (-(min (γ - α) 1)) := by
      have h1 : 2 * c₂ * ((|z₀.re| + yTop + 1) / ((N : ℝ) * z₀.im)) + c₃ / N ≤
          (2 * c₂ * (yTop + 2) + c₃) * (N : ℝ) ^ (-(min (γ - α) 1)) := by
        have := mul_le_mul_of_nonneg_left hfrac1 (by positivity : 0 ≤ 2 * c₂)
        linarith only [this, hfrac2]
      have := mul_le_mul_of_nonneg_left h1 hK0_pos.le
      linarith only [this]
    linarith only [hsum, hinv]
  have hmin_ge : (M_small * (N : ℝ) ^ α)⁻¹ ≤
      min (c₁ / 24) (min (cD2 / 4) ((8 * (|z₀.re| + yTop + 1))⁻¹)) := by
    refine le_min ?_ (le_min ?_ ?_)
    · rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 24 ≤ M_small * c₁ := (div_le_iff₀ hc₁).mp (le_max_left _ _)
      calc 1 * 24 ≤ M_small * c₁ := by linarith only [h1]
        _ ≤ M_small * c₁ * (N : ℝ) ^ α := le_mul_of_one_le_right (by positivity) hNα_ge1
        _ = c₁ * (M_small * (N : ℝ) ^ α) := by ring
    · rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 4 ≤ M_small * cD2 :=
        (div_le_iff₀ hcD2).mp ((le_max_left _ _).trans (le_max_right _ _))
      calc 1 * 4 ≤ M_small * cD2 := by linarith only [h1]
        _ ≤ M_small * cD2 * (N : ℝ) ^ α := le_mul_of_one_le_right (by positivity) hNα_ge1
        _ = cD2 * (M_small * (N : ℝ) ^ α) := by ring
    · refine inv_anti₀ (by positivity) ?_
      have h1 : 8 * (yTop + 2) ≤ M_small := (le_max_right _ _).trans (le_max_right _ _)
      calc 8 * (|z₀.re| + yTop + 1) ≤ 8 * ((yTop + 2) * (N : ℝ) ^ α) := by linarith only [hMR_le]
        _ = (8 * (yTop + 2)) * (N : ℝ) ^ α := by ring
        _ ≤ M_small * (N : ℝ) ^ α := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hpsi_small (k : Fin (K + 1)) :
      max Cd Co * (N : ℝ) ^ (2 * ε₁) * localLawPsi N (verticalGridPt z₀ yTop K k.val) ≤
        (1 / 2) * min (c₁ / 24) (min (cD2 / 4) ((8 * (|z₀.re| + yTop + 1))⁻¹)) := by
    have hk : k.val ≤ K := Nat.le_of_lt_succ k.isLt
    have hb := verticalGridPt_im_bounds hz₀_le_top hK_ge1 hk
    have hw_im : 0 < (verticalGridPt z₀ yTop K k.val).im := lt_of_lt_of_le hz₀_pos hb.1
    have hpsi_le : localLawPsi N (verticalGridPt z₀ yTop K k.val) ≤
        3 * (N : ℝ) ^ (-(γ / 2)) :=
      localLawPsi_le_three_rpow hN_ge1 hγ_pos hγ_le hw_im
        (hNy_ge.trans (mul_le_mul_of_nonneg_left hb.1 hN_pos.le))
    have hle_inv : max Cd Co * (N : ℝ) ^ (2 * ε₁) * (3 * (N : ℝ) ^ (-(γ / 2))) ≤
        (1 / 2) * (M_small * (N : ℝ) ^ α)⁻¹ := by
      rw [show (1 / 2) * (M_small * (N : ℝ) ^ α)⁻¹ = 1 / (2 * M_small * (N : ℝ) ^ α) by ring,
        le_div_iff₀ (by positivity)]
      have hmul : (N : ℝ) ^ (2 * ε₁) * (N : ℝ) ^ (-(γ / 2)) * (N : ℝ) ^ α =
          ((N : ℝ) ^ (γ / 2 - α - 2 * ε₁))⁻¹ := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_neg hN_pos.le]
        congr 1; ring
      have hrew : max Cd Co * (N : ℝ) ^ (2 * ε₁) * (3 * (N : ℝ) ^ (-(γ / 2))) *
          (2 * M_small * (N : ℝ) ^ α) =
          (6 * max Cd Co * M_small) *
            ((N : ℝ) ^ (2 * ε₁) * (N : ℝ) ^ (-(γ / 2)) * (N : ℝ) ^ α) := by ring
      rw [hrew, hmul, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN_pos _)]
      exact hN5_N
    exact (mul_le_mul_of_nonneg_left hpsi_le (by positivity)).trans
      (hle_inv.trans (mul_le_mul_of_nonneg_left hmin_ge (by norm_num)))
  have hstep_small : 2 * ((yTop - z₀.im) / (K : ℝ)) / z₀.im ^ 2 ≤
      (1 / 2) * min (c₁ / 24) (min (cD2 / 4) ((8 * (|z₀.re| + yTop + 1))⁻¹)) := by
    have hz₀_inv : (N : ℝ)⁻¹ ≤ z₀.im := by
      rw [← Real.rpow_neg_one (N : ℝ)]
      exact (Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith only [hγ_pos])).trans hz₀_im1
    have hsq : ((N : ℝ) ^ 2)⁻¹ ≤ z₀.im ^ 2 := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hz₀_inv 2
    have hK_eq : (K : ℝ) = (N : ℝ) ^ 4 := by dsimp only [K]; push_cast; rfl
    have hle_inv : 2 * ((yTop - z₀.im) / (K : ℝ)) / z₀.im ^ 2 ≤
        (1 / 2) * (M_small * (N : ℝ) ^ α)⁻¹ := by
      have h1 : 2 * ((yTop - z₀.im) / (K : ℝ)) / z₀.im ^ 2 ≤
          2 * (yTop / (N : ℝ) ^ 4) / ((N : ℝ) ^ 2)⁻¹ := by
        rw [hK_eq]
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith only [hz₀_pos]) (by positivity)) (by norm_num))
          (by positivity) hsq
      have h2 : 2 * (yTop / (N : ℝ) ^ 4) / ((N : ℝ) ^ 2)⁻¹ = 2 * yTop / (N : ℝ) ^ 2 := by
        field_simp [hN_pos.ne']
      have h3 : 2 * yTop / (N : ℝ) ^ 2 ≤ (1 / 2) * (M_small * (N : ℝ) ^ α)⁻¹ := by
        rw [show (1 / 2) * (M_small * (N : ℝ) ^ α)⁻¹ = 1 / (2 * M_small * (N : ℝ) ^ α) by ring,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc 2 * yTop * (2 * M_small * (N : ℝ) ^ α)
            = (4 * yTop * M_small) * (N : ℝ) ^ α := by ring
          _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul hN6_N hNα_le_N (by positivity) hN_pos.le
          _ = (N : ℝ) ^ 2 := (sq _).symm
      exact h1.trans (h2.le.trans h3)
    exact hle_inv.trans (mul_le_mul_of_nonneg_left hmin_ge (by norm_num))
  have hvert_out (x : BUpIdx N → ℂ) (hx : x ∈ Evert) :=
    deterministic_vertical_bootstrap hN_ge1 hK_ge1 μ hmean hLp2 hc₁ hc₂ hc₃ hcD2 hε₁_pos.le
      hS_lo hS_hi hS_row hN_large hc₃N hz₀_pos hz₀_le_top hyTop_ge hz₀_m2 hz₀_p2 hsmall_top
      hz_le_sqrt habsorb hpsi_small hstep_small (fun k ↦ Set.mem_iInter.mp hx k)
  have hU_small : max Cd Co * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀ ≤
      min (c₁ / 24) (min (cD2 / 4) ((8 * (‖z₀‖ + 1))⁻¹)) := by
    have hK_psi := hpsi_small ⟨K, Nat.lt_succ_self K⟩
    rw [verticalGridPt_self z₀ yTop hK_ge1] at hK_psi
    have hz0_norm : ‖z₀‖ + 1 ≤ |z₀.re| + yTop + 1 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z₀
      rw [abs_of_pos hz₀_pos] at h1; linarith only [h1, hz₀_le_top]
    have hmin1 : (1 / 2) * min (c₁ / 24) (min (cD2 / 4) ((8 * (|z₀.re| + yTop + 1))⁻¹)) ≤
        min (c₁ / 24) (min (cD2 / 4) ((8 * (|z₀.re| + yTop + 1))⁻¹)) := by
      have hnn : 0 ≤ min (c₁ / 24) (min (cD2 / 4) ((8 * (|z₀.re| + yTop + 1))⁻¹)) :=
        le_min (by positivity) (le_min (by positivity) (by positivity))
      linarith only [hnn]
    have hmin2 : min (c₁ / 24) (min (cD2 / 4) ((8 * (|z₀.re| + yTop + 1))⁻¹)) ≤
        min (c₁ / 24) (min (cD2 / 4) ((8 * (‖z₀‖ + 1))⁻¹)) :=
      min_le_min le_rfl (min_le_min le_rfl
        (inv_anti₀ (by positivity) (by linarith only [hz0_norm])))
    exact hK_psi.trans (hmin1.trans hmin2)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hv := hvert_out x hx
    refine ⟨hv.1, hv.2, (fluctGoodEvent_def z₀ Bfn x).mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
    · have h1 := (hv.1 i).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cd Co)
          (by positivity)) (localLawPsi_nonneg hz₀_pos.le))
      exact h1.trans (hU_small.trans ((min_le_right _ _).trans (min_le_right _ _)))
    · refine (hv.2 i j hij).trans ?_
      dsimp only [Bfn]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCo_le_Bc (by positivity))
        (localLawPsi_nonneg hz₀_pos.le)) (sq_nonneg _)
  · have hv := hvert_out x hx.1
    have hld_z0 : x ∈ localLawLDEvent z₀ ε₁ S := by
      have := Set.mem_iInter.mp hx.1 ⟨K, Nat.lt_succ_self K⟩
      rwa [verticalGridPt_self z₀ yTop hK_ge1] at this
    exact deterministic_averaged_upgrade hN_ge1 μ hmean hLp2 hc₁ hc₂ hc₃ hcD2 hε₁_pos.le
      hS_lo hS_hi hS_row hN_large hc₃N hz₀_pos
      (norm_semicircleStabilityDenom_ge_of_dist_two hz₀_pos hcD2.le hz₀_m2 hz₀_p2)
      hld_z0 hU_small hv.1 hv.2 hx.2

private lemma localLaw_pointwise_prob {N q_ld q_fa : ℕ}
    (hN_ge1 : 1 ≤ N) (hqld : 1 ≤ q_ld) (hqfa : 1 ≤ q_fa)
    (μ : BUpIdx N → Measure ℂ) [hμ_prob : ∀ e, IsProbabilityMeasure (μ e)]
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp2 : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    {c₂ cD2 α γ Y₀ ε₁ D yTop Bconst M_ld M_fa : ℝ}
    (hc₂_nn : 0 ≤ c₂) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hY₀ : 1 ≤ Y₀) (hε₁_pos : 0 < ε₁) (hε₁_half : ε₁ ≤ 1 / 2) (hD : 0 < D)
    (hY₀_le_yTop : Y₀ ≤ yTop) (hBconst_ge1 : 1 ≤ Bconst)
    (hMld_ge1 : 1 ≤ M_ld) (hMfa_ge1 : 1 ≤ M_fa)
    (hNα_le_N : (N : ℝ) ^ α ≤ (N : ℝ))
    (hqfa_exp : D + 11 ≤ 2 * (q_fa : ℝ) * ε₁)
    (hqld_exp : 60 * (q_fa : ℝ) ^ 2 + 4 * (q_fa : ℝ) + D + 14 ≤ (q_ld : ℝ) * ε₁)
    (hS_hi : ∀ i j : Fin N, wignerVarianceMatrix (Measure.pi μ) i j ≤ c₂ / N)
    (hMom_ld : ∀ e : BUpIdx N,
      MemLp (fun w : ℂ ↦ w) ((4 * q_ld : ℕ) : ℝ≥0∞) (μ e) ∧
      ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (4 * q_ld) ∂(μ e) ≤ M_ld)
    (hMom_fa : ∀ e : BUpIdx N,
      MemLp (fun w : ℂ ↦ w) ((2 * (16 * q_fa ^ 2 + 4 * q_fa) : ℕ) : ℝ≥0∞) (μ e) ∧
      ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (2 * (16 * q_fa ^ 2 + 4 * q_fa)) ∂(μ e) ≤ M_fa)
    (hN7_N : 24 * ((2 * q_fa + 1 : ℕ) : ℝ) * Bconst ≤ (N : ℝ) ^ (γ / 2 - 2 * ε₁))
    {z₀ : ℂ} (hz₀ : z₀ ∈ edgeAvoidDomain N cD2 α γ Y₀)
    (hfg_imp : ∀ x ∈ (⋂ k : Fin (N ^ 4 + 1),
        localLawLDEvent (verticalGridPt z₀ yTop (N ^ 4) k.val) ε₁
          (wignerVarianceMatrix (Measure.pi μ))),
      x ∈ fluctGoodEvent z₀ (Bconst * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀)) :
    let ν := Measure.pi μ
    let S := wignerVarianceMatrix ν
    let Bfn := Bconst * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀
    let Evert : Set (BUpIdx N → ℂ) :=
      ⋂ k : Fin (N ^ 4 + 1), localLawLDEvent (verticalGridPt z₀ yTop (N ^ 4) k.val) ε₁ S
    let Efl : Set (BUpIdx N → ℂ) :=
      {x | ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
          fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z₀ • 1)⁻¹ i i)⁻¹) x‖ ≤
        (N : ℝ) ^ ε₁ * Bfn ^ 2}
    let C_ld : ℝ := (4 * q_ld : ℝ) * ((2 : ℝ) ^ (2 * q_ld) * (M_ld + c₂ ^ (2 * q_ld))) *
      ((4 * q_ld : ℝ) ^ (4 * q_ld))
    let C_fa : ℝ := (100 * q_fa : ℝ) ^ (12 * q_fa ^ 2) * M_fa *
      (1 + (3 * (Y₀ + 3)) ^ (30 * q_fa ^ 2) * Real.sqrt (10 * C_ld))
    MeasurableSet (Evert ∩ Efl) ∧
    ν.real (Evert ∩ Efl)ᶜ ≤ (10 * C_ld + C_fa) * (N : ℝ) ^ (-(D + 11)) := by
  intro ν S Bfn Evert Efl C_ld C_fa
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hK_ge1 : 1 ≤ N ^ 4 := one_le_pow₀ hN_ge1
  rcases (edgeAvoidDomain_def N cD2 α γ Y₀ z₀).mp hz₀ with ⟨_, _, hz₀_re, hz₀_im1, hz₀_im2⟩
  have hz₀_pos : 0 < z₀.im := edgeAvoidDomain_im_pos hN_ge1 hz₀
  have hz₀_le_top : z₀.im ≤ yTop := hz₀_im2.trans hY₀_le_yTop
  have hNy_ge : (N : ℝ) ^ γ ≤ (N : ℝ) * z₀.im := rpow_le_mul_im_of_mem_edgeAvoidDomain hN_ge1 hz₀
  have hmeas_vert : MeasurableSet Evert :=
    MeasurableSet.iInter fun k ↦ measurableSet_localLawLDEvent
      (lt_of_lt_of_le hz₀_pos (verticalGridPt_im_bounds hz₀_le_top hK_ge1
        (Nat.le_of_lt_succ k.isLt)).1) ε₁ _
  have hmeas_fl : MeasurableSet Efl :=
    (isClosed_le (continuous_avg_fluctOp_inv_diag μ hz₀_pos hmean hLp2).norm
      continuous_const).measurableSet
  refine ⟨hmeas_vert.inter hmeas_fl, ?_⟩
  have hvert_compl : ν.real Evertᶜ ≤
      10 * C_ld * (N : ℝ) ^ (6 - 2 * (q_ld : ℝ) * ε₁) := by
    have hsub : Evertᶜ = ⋃ k : Fin (N ^ 4 + 1),
        (localLawLDEvent (verticalGridPt z₀ yTop (N ^ 4) k.val) ε₁ S)ᶜ := Set.compl_iInter _
    rw [hsub]
    calc ν.real (⋃ k : Fin (N ^ 4 + 1),
            (localLawLDEvent (verticalGridPt z₀ yTop (N ^ 4) k.val) ε₁ S)ᶜ)
        ≤ ∑ k : Fin (N ^ 4 + 1),
            ν.real (localLawLDEvent (verticalGridPt z₀ yTop (N ^ 4) k.val) ε₁ S)ᶜ :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _k : Fin (N ^ 4 + 1),
            (5 * (N : ℝ) ^ 2 * C_ld * (N : ℝ) ^ (-(2 * (q_ld : ℝ) * ε₁))) :=
          Finset.sum_le_sum fun k _ ↦
            measureReal_localLawLDEvent_compl_le hN_ge1 hqld μ
              (lt_of_lt_of_le hz₀_pos (verticalGridPt_im_bounds hz₀_le_top hK_ge1
                (Nat.le_of_lt_succ k.isLt)).1)
              hmean (fun e ↦ (hMom_ld e).1) hMld_ge1 hc₂_nn (fun e ↦ (hMom_ld e).2)
              hS_hi hε₁_pos hε₁_half
      _ = ((N ^ 4 + 1 : ℕ) : ℝ) *
            (5 * (N : ℝ) ^ 2 * C_ld * (N : ℝ) ^ (-(2 * (q_ld : ℝ) * ε₁))) := by simp
      _ ≤ (2 * (N : ℝ) ^ 4) *
            (5 * (N : ℝ) ^ 2 * C_ld * (N : ℝ) ^ (-(2 * (q_ld : ℝ) * ε₁))) := by
          have hK1 : ((N ^ 4 + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 4 := by
            push_cast
            have : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1_real
            linarith only [this]
          exact mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ = 10 * C_ld * ((N : ℝ) ^ (6 : ℝ) * (N : ℝ) ^ (-(2 * (q_ld : ℝ) * ε₁))) := by
          rw [show (N : ℝ) ^ (6 : ℝ) = (N : ℝ) ^ (6 : ℕ) from Real.rpow_natCast _ 6]; ring
      _ = 10 * C_ld * (N : ℝ) ^ (6 - 2 * (q_ld : ℝ) * ε₁) := by
          rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
  have hvert_le : ν.real Evertᶜ ≤ 10 * C_ld * (N : ℝ) ^ (-(D + 11)) := by
    have hqfa_nn : (0 : ℝ) ≤ 60 * (q_fa : ℝ) ^ 2 + 4 * (q_fa : ℝ) := by positivity
    have hexp : 6 - 2 * (q_ld : ℝ) * ε₁ ≤ -(D + 11) := by
      have h1 : D + 14 ≤ (q_ld : ℝ) * ε₁ := by linarith only [hqld_exp, hqfa_nn]
      linarith only [h1, hD]
    exact hvert_compl.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1_real hexp) (by positivity))
  have hB_lo : (Real.sqrt N)⁻¹ ≤ Bfn := by
    dsimp only [Bfn]
    have h1 : (1 : ℝ) ≤ Bconst * (N : ℝ) ^ (2 * ε₁) :=
      one_le_mul_of_one_le_of_one_le hBconst_ge1 (Real.one_le_rpow hN1_real (by positivity))
    exact (inv_sqrt_le_localLawPsi hz₀_pos.le).trans
      (le_mul_of_one_le_left (localLawPsi_nonneg hz₀_pos.le) h1)
  have hB_pos : 0 < Bfn := lt_of_lt_of_le (inv_pos.mpr hsq_pos) hB_lo
  have hB_hi : 8 * ((2 * q_fa + 1 : ℕ) : ℝ) * Bfn ≤ 1 := by
    have hpsi_le : localLawPsi N z₀ ≤ 3 * (N : ℝ) ^ (-(γ / 2)) :=
      localLawPsi_le_three_rpow hN_ge1 hγ_pos hγ_le hz₀_pos hNy_ge
    calc 8 * ((2 * q_fa + 1 : ℕ) : ℝ) * Bfn
        ≤ 8 * ((2 * q_fa + 1 : ℕ) : ℝ) *
            (Bconst * (N : ℝ) ^ (2 * ε₁) * (3 * (N : ℝ) ^ (-(γ / 2)))) := by
          dsimp only [Bfn]; gcongr
      _ = (24 * ((2 * q_fa + 1 : ℕ) : ℝ) * Bconst) * ((N : ℝ) ^ (γ / 2 - 2 * ε₁))⁻¹ := by
          rw [← Real.rpow_neg hN_pos.le]
          have hmul : (N : ℝ) ^ (2 * ε₁) * (N : ℝ) ^ (-(γ / 2)) =
              (N : ℝ) ^ (-(γ / 2 - 2 * ε₁)) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
          calc 8 * ((2 * q_fa + 1 : ℕ) : ℝ) *
                  (Bconst * (N : ℝ) ^ (2 * ε₁) * (3 * (N : ℝ) ^ (-(γ / 2))))
              = (24 * ((2 * q_fa + 1 : ℕ) : ℝ) * Bconst) *
                  ((N : ℝ) ^ (2 * ε₁) * (N : ℝ) ^ (-(γ / 2))) := by ring
            _ = _ := by rw [hmul]
      _ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN_pos _)]; exact hN7_N
  have hfa := integral_norm_avg_fluctOp_inv_diag_pow_le hN_ge1 hqfa μ hz₀_pos hB_lo hB_hi
    hMfa_ge1 hmean (fun e ↦ (hMom_fa e).1) (fun e ↦ (hMom_fa e).2)
  have hfl_int : Integrable (fun x : BUpIdx N → ℂ ↦
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
        fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z₀ • 1)⁻¹ i i)⁻¹) x‖ ^ (2 * q_fa)) ν :=
    integrable_norm_avg_fluctOp_inv_diag_pow hN_ge1 hqfa μ hz₀_pos hmean
      (fun e ↦ (hMom_fa e).1.mono_exponent (by
        exact_mod_cast (by
          have : 4 * q_fa ≤ 2 * (16 * q_fa ^ 2 + 4 * q_fa) := by omega
          exact this)))
  set thresh : ℝ := ((N : ℝ) ^ ε₁ * Bfn ^ 2) ^ (2 * q_fa)
  have hthresh_pos : 0 < thresh := by positivity
  have hmk : thresh * ν.real {x | thresh ≤
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
        fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z₀ • 1)⁻¹ i i)⁻¹) x‖ ^ (2 * q_fa)} ≤
      ∫ x, ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
        fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z₀ • 1)⁻¹ i i)⁻¹) x‖ ^ (2 * q_fa) ∂ν := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν fun x ↦ by positivity) hfl_int thresh
    simpa only [measureReal_def] using h
  have hsub_fl : Eflᶜ ⊆ {x | thresh ≤
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
        fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z₀ • 1)⁻¹ i i)⁻¹) x‖ ^ (2 * q_fa)} := by
    intro x hx
    simp only [Set.mem_compl_iff, Efl, Set.mem_ofPred_eq, not_le] at hx
    exact pow_le_pow_left₀ (by positivity) hx.le (2 * q_fa)
  have hfl_compl : ν.real Eflᶜ ≤ C_fa * (N : ℝ) ^ (-(D + 11)) := by
    have hdiv : ν.real Eflᶜ ≤
        ((100 * q_fa : ℝ) ^ (12 * q_fa ^ 2) * M_fa *
          (Bfn ^ (4 * q_fa) +
            (3 * (N : ℝ) * (1 + ‖z₀‖ + z₀.im⁻¹)) ^ (30 * q_fa ^ 2) *
              Real.sqrt (ν (fluctGoodEvent z₀ Bfn)ᶜ).toReal)) / thresh :=
      (measureReal_mono hsub_fl).trans ((le_div_iff₀' hthresh_pos).mpr (hmk.trans hfa))
    have hthresh_eq : thresh = (N : ℝ) ^ (2 * (q_fa : ℝ) * ε₁) * Bfn ^ (4 * q_fa) := by
      dsimp only [thresh]
      rw [mul_pow, ← pow_mul, show 2 * (2 * q_fa) = 4 * q_fa by ring,
        ← Real.rpow_natCast ((N : ℝ) ^ ε₁), ← Real.rpow_mul hN_pos.le]
      congr 2; push_cast; ring
    have hfg_sub : (fluctGoodEvent z₀ Bfn)ᶜ ⊆ Evertᶜ := Set.compl_subset_compl.mpr hfg_imp
    have hfg_m : (ν (fluctGoodEvent z₀ Bfn)ᶜ).toReal ≤ ν.real Evertᶜ := by
      simpa only [measureReal_def] using measureReal_mono (μ := ν) hfg_sub
    have hfg_le : (ν (fluctGoodEvent z₀ Bfn)ᶜ).toReal ≤
        10 * C_ld * (N : ℝ) ^ (6 - 2 * (q_ld : ℝ) * ε₁) := hfg_m.trans hvert_compl
    have hrt_fg : Real.sqrt (ν (fluctGoodEvent z₀ Bfn)ᶜ).toReal ≤
        Real.sqrt (10 * C_ld) * (N : ℝ) ^ (3 - (q_ld : ℝ) * ε₁) := by
      calc Real.sqrt (ν (fluctGoodEvent z₀ Bfn)ᶜ).toReal
          ≤ Real.sqrt (10 * C_ld * (N : ℝ) ^ (6 - 2 * (q_ld : ℝ) * ε₁)) :=
            Real.sqrt_le_sqrt hfg_le
        _ = Real.sqrt (10 * C_ld) * Real.sqrt ((N : ℝ) ^ (6 - 2 * (q_ld : ℝ) * ε₁)) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (10 * C_ld) * (N : ℝ) ^ (3 - (q_ld : ℝ) * ε₁) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hZ_le : 1 + ‖z₀‖ + z₀.im⁻¹ ≤ (Y₀ + 3) * (N : ℝ) := by
      have h1 : ‖z₀‖ ≤ |z₀.re| + |z₀.im| := Complex.norm_le_abs_re_add_abs_im z₀
      rw [abs_of_pos hz₀_pos] at h1
      have hz_inv : z₀.im⁻¹ ≤ (N : ℝ) := by
        have hlo : (N : ℝ)⁻¹ ≤ z₀.im := by
          rw [← Real.rpow_neg_one (N : ℝ)]
          exact (Real.rpow_le_rpow_of_exponent_le hN1_real
            (by linarith only [hγ_pos])).trans hz₀_im1
        simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hN_pos) hlo
      have hY : Y₀ ≤ Y₀ * (N : ℝ) := le_mul_of_one_le_right (by linarith only [hY₀]) hN1_real
      linarith only [h1, hz₀_re, hNα_le_N, hz₀_im2, hz_inv, hY, hN1_real]
    have h3NZ : (3 * (N : ℝ) * (1 + ‖z₀‖ + z₀.im⁻¹)) ^ (30 * q_fa ^ 2) ≤
        (3 * (Y₀ + 3)) ^ (30 * q_fa ^ 2) * (N : ℝ) ^ (60 * (q_fa : ℝ) ^ 2) := by
      have h1 : 3 * (N : ℝ) * (1 + ‖z₀‖ + z₀.im⁻¹) ≤ 3 * (Y₀ + 3) * (N : ℝ) ^ 2 := by
        calc 3 * (N : ℝ) * (1 + ‖z₀‖ + z₀.im⁻¹)
            ≤ 3 * (N : ℝ) * ((Y₀ + 3) * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hZ_le (by positivity)
          _ = 3 * (Y₀ + 3) * (N : ℝ) ^ 2 := by ring
      calc (3 * (N : ℝ) * (1 + ‖z₀‖ + z₀.im⁻¹)) ^ (30 * q_fa ^ 2)
          ≤ (3 * (Y₀ + 3) * (N : ℝ) ^ 2) ^ (30 * q_fa ^ 2) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = (3 * (Y₀ + 3)) ^ (30 * q_fa ^ 2) * ((N : ℝ) ^ 2) ^ (30 * q_fa ^ 2) := mul_pow _ _ _
        _ = (3 * (Y₀ + 3)) ^ (30 * q_fa ^ 2) * (N : ℝ) ^ (60 * (q_fa : ℝ) ^ 2) := by
            congr 1; rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
    have hB_inv : (Bfn ^ (4 * q_fa))⁻¹ ≤ (N : ℝ) ^ (4 * (q_fa : ℝ)) := by
      have hNleN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
        simpa only [sq] using le_mul_of_one_le_right hN_pos.le hN1_real
      have h1 : (N : ℝ)⁻¹ ≤ Bfn :=
        (inv_anti₀ hsq_pos (by
          have h := Real.sqrt_le_sqrt hNleN2
          rwa [Real.sqrt_sq hN_pos.le] at h)).trans hB_lo
      have h2 : ((N : ℝ) ^ (4 * q_fa))⁻¹ ≤ Bfn ^ (4 * q_fa) := by
        rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) h1 _
      calc (Bfn ^ (4 * q_fa))⁻¹
          ≤ (((N : ℝ) ^ (4 * q_fa))⁻¹)⁻¹ := inv_anti₀ (by positivity) h2
        _ = (N : ℝ) ^ (4 * q_fa) := inv_inv _
        _ = (N : ℝ) ^ (4 * (q_fa : ℝ)) := by rw [← Real.rpow_natCast]; push_cast; rfl
    have hterm1 : Bfn ^ (4 * q_fa) / thresh ≤ (N : ℝ) ^ (-(D + 11)) := by
      rw [hthresh_eq, div_eq_mul_inv, mul_inv,
        show Bfn ^ (4 * q_fa) * (((N : ℝ) ^ (2 * (q_fa : ℝ) * ε₁))⁻¹ *
          (Bfn ^ (4 * q_fa))⁻¹) = ((N : ℝ) ^ (2 * (q_fa : ℝ) * ε₁))⁻¹ by
            field_simp [(pow_pos hB_pos _).ne'],
        ← Real.rpow_neg hN_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith only [hqfa_exp])
    have hterm2 : (3 * (N : ℝ) * (1 + ‖z₀‖ + z₀.im⁻¹)) ^ (30 * q_fa ^ 2) *
          Real.sqrt (ν (fluctGoodEvent z₀ Bfn)ᶜ).toReal / thresh ≤
        (3 * (Y₀ + 3)) ^ (30 * q_fa ^ 2) * Real.sqrt (10 * C_ld) * (N : ℝ) ^ (-(D + 11)) := by
      rw [hthresh_eq, div_eq_mul_inv, mul_inv]
      have hN2q_le1 : ((N : ℝ) ^ (2 * (q_fa : ℝ) * ε₁))⁻¹ ≤ 1 :=
        (inv_le_one₀ (Real.rpow_pos_of_pos hN_pos _)).mpr
          (Real.one_le_rpow hN1_real (by positivity))
      calc (3 * (N : ℝ) * (1 + ‖z₀‖ + z₀.im⁻¹)) ^ (30 * q_fa ^ 2) *
            Real.sqrt (ν (fluctGoodEvent z₀ Bfn)ᶜ).toReal *
            (((N : ℝ) ^ (2 * (q_fa : ℝ) * ε₁))⁻¹ * (Bfn ^ (4 * q_fa))⁻¹)
          ≤ ((3 * (Y₀ + 3)) ^ (30 * q_fa ^ 2) * (N : ℝ) ^ (60 * (q_fa : ℝ) ^ 2)) *
              (Real.sqrt (10 * C_ld) * (N : ℝ) ^ (3 - (q_ld : ℝ) * ε₁)) *
              (1 * (N : ℝ) ^ (4 * (q_fa : ℝ))) :=
            mul_le_mul (mul_le_mul h3NZ hrt_fg (Real.sqrt_nonneg _) (by positivity))
              (mul_le_mul hN2q_le1 hB_inv (by positivity) zero_le_one)
              (by positivity) (by positivity)
        _ = (3 * (Y₀ + 3)) ^ (30 * q_fa ^ 2) * Real.sqrt (10 * C_ld) *
              ((N : ℝ) ^ (60 * (q_fa : ℝ) ^ 2) * (N : ℝ) ^ (3 - (q_ld : ℝ) * ε₁) *
                (N : ℝ) ^ (4 * (q_fa : ℝ))) := by ring
        _ = (3 * (Y₀ + 3)) ^ (30 * q_fa ^ 2) * Real.sqrt (10 * C_ld) *
              (N : ℝ) ^ (60 * (q_fa : ℝ) ^ 2 + 4 * (q_fa : ℝ) + 3 - (q_ld : ℝ) * ε₁) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; ring
        _ ≤ (3 * (Y₀ + 3)) ^ (30 * q_fa ^ 2) * Real.sqrt (10 * C_ld) *
              (N : ℝ) ^ (-(D + 11)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith only [hqld_exp]))
              (by positivity)
    calc ν.real Eflᶜ
        ≤ (100 * q_fa : ℝ) ^ (12 * q_fa ^ 2) * M_fa *
            (Bfn ^ (4 * q_fa) / thresh +
              (3 * (N : ℝ) * (1 + ‖z₀‖ + z₀.im⁻¹)) ^ (30 * q_fa ^ 2) *
                Real.sqrt (ν (fluctGoodEvent z₀ Bfn)ᶜ).toReal / thresh) := by
          simpa only [mul_div_assoc, add_div] using hdiv
      _ ≤ (100 * q_fa : ℝ) ^ (12 * q_fa ^ 2) * M_fa *
            ((N : ℝ) ^ (-(D + 11)) +
              (3 * (Y₀ + 3)) ^ (30 * q_fa ^ 2) * Real.sqrt (10 * C_ld) *
                (N : ℝ) ^ (-(D + 11))) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      _ = C_fa * (N : ℝ) ^ (-(D + 11)) := by dsimp only [C_fa]; ring
  calc ν.real (Evert ∩ Efl)ᶜ
      = ν.real (Evertᶜ ∪ Eflᶜ) := by rw [Set.compl_inter]
    _ ≤ ν.real Evertᶜ + ν.real Eflᶜ := measureReal_union_le _ _
    _ ≤ 10 * C_ld * (N : ℝ) ^ (-(D + 11)) + C_fa * (N : ℝ) ^ (-(D + 11)) :=
        add_le_add hvert_le hfl_compl
    _ = (10 * C_ld + C_fa) * (N : ℝ) ^ (-(D + 11)) := by ring

/-- **Uniform entrywise and averaged local semicircle law away from the spectral edges `± 2`.**

For any fixed Wigner parameters `(c₁, c₂, c₃, μ_mom)`, edge distance `cD > 0`, exponents
`0 ≤ α < γ / 2` (`0 < γ ≤ 1`), upper height `Y₀ ≥ 1`, tolerance `ε > 0`, and decay exponent
`D > 0`, there exists `N₀` (depending ONLY on those parameters, uniformly over all probability
spaces and ensembles) such that for every `N ≥ N₀` and every asymptotic Wigner matrix `H` on
`(Ω, P)` with uniform moment profile `μ_mom`, the entrywise (diagonal and off-diagonal) and
averaged local semicircle bounds hold simultaneously for ALL `z ∈ edgeAvoidDomain N cD α γ Y₀`
outside an event of probability at most `N ^ (-D)`. -/
theorem uniform_local_law_away_from_edges.{u}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (μ_mom : ℕ → ℝ)
    {cD α γ Y₀ ε D : ℝ} (hcD : 0 < cD) (hα_nn : 0 ≤ α) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hα_lt : α < γ / 2) (hY₀ : 1 ≤ Y₀) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ),
        IsAsymptoticWignerMatrix H P c₁ c₂ c₃ →
        (∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ_mom p) →
        P.real {ω : Ω | ¬ ∀ z ∈ edgeAvoidDomain N cD α γ Y₀,
          (∀ i : Fin N,
            ‖(H ω - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
              (N : ℝ) ^ ε * localLawPsi N z) ∧
          (∀ i j : Fin N, i ≠ j →
            ‖(H ω - z • 1)⁻¹ i j‖ ≤
              (N : ℝ) ^ ε * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
          ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) z‖ ≤
            (N : ℝ) ^ ε * localLawAveragedScale N z} ≤ (N : ℝ) ^ (-D) := by
  have hc₂_nn : 0 ≤ c₂ := hc₁.le.trans hc₂
  set cD2 : ℝ := cD / 2
  have hcD2 : 0 < cD2 := half_pos hcD
  set yTop : ℝ := bootstrapYTop c₁ cD2 Y₀
  have hY₀_le_yTop : Y₀ ≤ yTop := by
    dsimp only [yTop]; rw [bootstrapYTop_def]; exact le_max_left _ _
  have hyTop_ge : max 600 (max (600 / c₁) (200 / cD2)) ≤ yTop := by
    dsimp only [yTop]; rw [bootstrapYTop_def]; exact le_max_right _ _
  have hyTop_pos : 0 < yTop := lt_of_lt_of_le (by linarith) hY₀_le_yTop
  set Cd : ℝ := bootstrapCd c₁ c₂ c₃ cD2
  set Co : ℝ := bootstrapCo c₁ c₂ c₃ cD2
  set Ca : ℝ := bootstrapAvgConst c₁ c₂ c₃ cD2
  set K0 : ℝ := bootstrapK0 c₁ cD2
  have hCd_pos : 0 < Cd := bootstrapCd_pos hc₁ hc₂_nn hc₃ hcD2
  have hCo_pos : 0 < Co := bootstrapCo_pos c₁ c₂ c₃ cD2
  have hCa_pos : 0 < Ca := bootstrapAvgConst_pos hc₁ hc₂_nn hc₃ hcD2
  have hK0_pos : 0 < K0 := bootstrapK0_pos hc₁ hcD2
  set Bconst : ℝ := max 1 Co
  have hBconst_ge1 : 1 ≤ Bconst := le_max_left _ _
  have hCo_le_Bc : Co ≤ Bconst := le_max_right _ _
  -- Choose `ε₁`, `q_fa`, `q_ld` depending ONLY on `(α, γ, ε, D)`.
  set ε₁ : ℝ := min (1 / 2) (min (ε / 6) ((γ / 2 - α) / 4))
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hε₁_half : ε₁ ≤ 1 / 2 := min_le_left _ _
  have h6ε₁_le : 6 * ε₁ ≤ ε := by
    have : ε₁ ≤ ε / 6 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hgap_pos : 0 < γ / 2 - α - 2 * ε₁ := by
    have : ε₁ ≤ (γ / 2 - α) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hgap2_pos : 0 < γ / 2 - 2 * ε₁ := by linarith
  have hgap_ag : 0 < γ - α := by linarith
  set q_fa : ℕ := max 1 (Nat.ceil ((D + 11) / (2 * ε₁)))
  have hqfa : 1 ≤ q_fa := le_max_left _ _
  have hqfa_exp : D + 11 ≤ 2 * (q_fa : ℝ) * ε₁ := by
    have h1 : (D + 11) / (2 * ε₁) ≤ (q_fa : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2 := (div_le_iff₀ (by positivity : 0 < 2 * ε₁)).mp h1
    linarith
  set q_ld : ℕ := max 1 (Nat.ceil ((60 * (q_fa : ℝ) ^ 2 + 4 * (q_fa : ℝ) + D + 14) / ε₁))
  have hqld : 1 ≤ q_ld := le_max_left _ _
  have hqld_exp : 60 * (q_fa : ℝ) ^ 2 + 4 * (q_fa : ℝ) + D + 14 ≤ (q_ld : ℝ) * ε₁ := by
    have h1 : (60 * (q_fa : ℝ) ^ 2 + 4 * (q_fa : ℝ) + D + 14) / ε₁ ≤ (q_ld : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    exact (div_le_iff₀ hε₁_pos).mp h1
  -- Moment constants independent of `(N, Ω, P, H)`.
  set p_fa : ℕ := 2 * (16 * q_fa ^ 2 + 4 * q_fa)
  have hpfa_ge1 : 1 ≤ p_fa := by dsimp only [p_fa]; nlinarith
  set M_fa : ℝ := max 1 (μ_mom p_fa)
  have hMfa_ge1 : 1 ≤ M_fa := le_max_left _ _
  set p_ld : ℕ := 4 * q_ld
  have hpld_ge1 : 1 ≤ p_ld := by omega
  set M_ld : ℝ := max 1 (μ_mom p_ld)
  have hMld_ge1 : 1 ≤ M_ld := le_max_left _ _
  -- Explicit failure-probability prefactors.
  set C_ld : ℝ := (4 * q_ld : ℝ) * ((2 : ℝ) ^ (2 * q_ld) * (M_ld + c₂ ^ (2 * q_ld))) *
    ((4 * q_ld : ℝ) ^ (4 * q_ld))
  have hCld_nn : 0 ≤ C_ld := by positivity
  set C_fa : ℝ := (100 * q_fa : ℝ) ^ (12 * q_fa ^ 2) * M_fa *
    (1 + (3 * (Y₀ + 3)) ^ (30 * q_fa ^ 2) * Real.sqrt (10 * C_ld))
  have hCfa_nn : 0 ≤ C_fa := by positivity
  set C_tot : ℝ := 10 * (Y₀ + 2) * (10 * C_ld + C_fa)
  have hCtot_nn : 0 ≤ C_tot := by positivity
  -- Collect all asymptotic thresholds `N₁ .. N₁₄` depending ONLY on parameters.
  obtain ⟨N1, hN1⟩ := exists_nat_rpow_le (C := max (2 * (c₃ + 2 * c₁) / c₁) (max c₃ (4 / cD)))
    (δ := 1) (by positivity) zero_lt_one
  obtain ⟨N2, hN2⟩ := exists_nat_rpow_le (C := 128) (δ := 1 / 2 - ε₁) (by norm_num)
    (by have : ε₁ ≤ (γ / 2 - α) / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith)
  obtain ⟨N3, hN3⟩ := exists_nat_rpow_le (C := yTop + 2) (δ := γ / 2 - α) (by positivity)
    (by linarith)
  obtain ⟨N4, hN4⟩ := exists_nat_rpow_le (C := 8 * K0 * (2 * c₂ * (yTop + 2) + c₃))
    (δ := min (γ - α) 1) (by positivity) (lt_min hgap_ag zero_lt_one)
  set M_small : ℝ := max (24 / c₁) (max (4 / cD2) (8 * (yTop + 2)))
  have hMsmall_pos : 0 < M_small := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨N5, hN5⟩ := exists_nat_rpow_le (C := 6 * max Cd Co * M_small)
    (δ := γ / 2 - α - 2 * ε₁) (by positivity) hgap_pos
  obtain ⟨N6, hN6⟩ := exists_nat_rpow_le (C := 4 * yTop * M_small) (δ := 1) (by positivity)
    zero_lt_one
  obtain ⟨N7, hN7⟩ := exists_nat_rpow_le (C := 24 * ((2 * q_fa + 1 : ℕ) : ℝ) * Bconst)
    (δ := γ / 2 - 2 * ε₁) (by positivity) hgap2_pos
  obtain ⟨N8, hN8⟩ := exists_nat_rpow_le (C := 2 * (Y₀ + 2) ^ 2) (δ := 1 / 2) (by positivity)
    (by norm_num)
  obtain ⟨N9, hN9⟩ := exists_nat_rpow_le (C := 4 + 3 * Cd + 12 * Co + 4 * Ca) (δ := ε - 5 * ε₁)
    (by positivity) (by linarith)
  obtain ⟨N10, hN10⟩ := exists_nat_rpow_le (C := C_tot) (δ := 2) hCtot_nn (by norm_num)
  refine ⟨max 2 (max N1 (max N2 (max N3 (max N4 (max N5
      (max N6 (max N7 (max N8 (max N9 N10))))))))),
    le_trans (by omega) (le_max_left _ _), fun N hN {Ω} _ P _ H hW hMom ↦ ?_⟩
  have hN2_ge : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hge1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hge2 : N2 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hge3 : N3 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hN
  have hge4 : N4 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
  have hge5 : N5 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hN
  have hge6 : N6 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))))))).trans hN
  have hge7 : N7 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))))).trans hN
  have hge8 : N8 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))))).trans hN
  have hge9 : N9 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _)))))))))).trans hN
  have hge10 : N10 ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _)))))))))).trans hN
  -- Push forward to the product measure `ν = Measure.pi (upperMarginals H P)`.
  set μ := upperMarginals H P
  set ν := Measure.pi μ
  set S := wignerVarianceMatrix ν
  have hmp : MeasurePreserving (upperMap H) P ν := measurePreserving_upperMap hW
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
    ⟨_, _, _, hHerm, hmeas, _, _, _, hrow, hlo, hhi⟩
  have hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0 := integral_upperMarginals_eq_zero hW
  have hS_lo : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ S i j := fun i j hij ↦ by
    dsimp only [S, ν, μ]; rw [wignerVarianceMatrix_pi_upperMarginals hW]; exact hlo i j hij
  have hS_hi : ∀ i j : Fin N, S i j ≤ c₂ / N := fun i j ↦ by
    dsimp only [S, ν, μ]; rw [wignerVarianceMatrix_pi_upperMarginals hW]; exact hhi i j
  have hS_row : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N := fun i ↦ by
    have heq : ∑ j : Fin N, S i j = ∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [S, ν, μ]; exact wignerVarianceMatrix_pi_upperMarginals hW i j
    rw [heq]; exact hrow i
  have hMom_fa (e : BUpIdx N) :=
    upperMarginals_memLp_and_moment hN_ge1 hmeas (p := p_fa) (M := M_fa)
      (fun i j ↦ ⟨(hMom p_fa hpfa_ge1 i j).1,
        (hMom p_fa hpfa_ge1 i j).2.trans (le_max_right _ _)⟩) e
  have hMom_ld (e : BUpIdx N) :=
    upperMarginals_memLp_and_moment hN_ge1 hmeas (p := p_ld) (M := M_ld)
      (fun i j ↦ ⟨(hMom p_ld hpld_ge1 i j).1,
        (hMom p_ld hpld_ge1 i j).2.trans (le_max_right _ _)⟩) e
  have hLp2 (e : BUpIdx N) : MemLp (fun w : ℂ ↦ w) 2 (μ e) :=
    (upperMarginals_memLp_and_moment hN_ge1 hmeas (p := 2) (M := μ_mom 2)
      (fun i j ↦ hMom 2 (by norm_num) i j) e).1
  -- Unpack numeric consequences of `N ≥ N1..N10`.
  have h1_val : max (2 * (c₃ + 2 * c₁) / c₁) (max c₃ (4 / cD)) ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using hN1 N hge1
  have hN_large : 2 * (c₃ + 2 * c₁) ≤ c₁ * (N : ℝ) := by
    have h := (le_max_left _ _).trans h1_val
    rw [div_le_iff₀ hc₁] at h
    linarith only [h]
  have hc₃N : c₃ ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans h1_val
  have h4cD : 4 / cD ≤ (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans h1_val
  have hsmall_top : (N : ℝ) ^ ε₁ / Real.sqrt N ≤ 1 / 128 := by
    have h := hN2 N hge2
    rw [div_le_div_iff₀ hsq_pos (by norm_num), one_mul, Real.sqrt_eq_rpow]
    have hmul : (N : ℝ) ^ ε₁ * (N : ℝ) ^ (1 / 2 - ε₁) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    calc (N : ℝ) ^ ε₁ * 128 ≤ (N : ℝ) ^ ε₁ * (N : ℝ) ^ (1 / 2 - ε₁) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) := hmul
  have hNα_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow hN1_real hα_nn
  have hNα_le_sq : (N : ℝ) ^ α ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith)
  have hNα_le_N : (N : ℝ) ^ α ≤ (N : ℝ) :=
    hNα_le_sq.trans (by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)).trans (Real.rpow_one _).le)
  -- Build the 2D `N⁻⁴`-net on `[-N^α, N^α] × [N^(-(1 - γ)), Y₀]` filtered to `cD / 2 ≤ ‖z₀ ± 2‖`.
  let Lx : ℕ := Nat.ceil (2 * (N : ℝ) ^ α * (N : ℝ) ^ 4) + 1
  let Ly : ℕ := Nat.ceil (Y₀ * (N : ℝ) ^ 4) + 1
  have hLx_pos : (0 : ℝ) < Lx := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hLy_pos : (0 : ℝ) < Ly := Nat.cast_pos.mpr (Nat.succ_pos _)
  let xNet : Fin (Lx + 1) → ℝ := fun a ↦
    -(N : ℝ) ^ α + ((a.val : ℝ) / (Lx : ℝ)) * (2 * (N : ℝ) ^ α)
  let yMin : ℝ := (N : ℝ) ^ (-(1 - γ))
  have hyMin_pos : 0 < yMin := Real.rpow_pos_of_pos hN_pos _
  have hyMin_le_Y₀ : yMin ≤ Y₀ :=
    (Real.rpow_le_one_of_one_le_of_nonpos hN1_real (by linarith)).trans hY₀
  let yNet : Fin (Ly + 1) → ℝ := fun b ↦
    yMin + ((b.val : ℝ) / (Ly : ℝ)) * (Y₀ - yMin)
  let netPt : Fin (Lx + 1) × Fin (Ly + 1) → ℂ := fun p ↦ ⟨xNet p.1, yNet p.2⟩
  let net : Finset (Fin (Lx + 1) × Fin (Ly + 1)) :=
    Finset.univ.filter fun p ↦ cD2 ≤ ‖netPt p - 2‖ ∧ cD2 ≤ ‖netPt p + 2‖
  have hnet_mem (p : Fin (Lx + 1) × Fin (Ly + 1)) (hp : p ∈ net) :
      netPt p ∈ edgeAvoidDomain N cD2 α γ Y₀ := by
    have hf := (Finset.mem_filter.mp hp).2
    have ha_nn : 0 ≤ (p.1.val : ℝ) / (Lx : ℝ) := by positivity
    have ha_le : (p.1.val : ℝ) / (Lx : ℝ) ≤ 1 :=
      (div_le_one hLx_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ p.1.isLt))
    have hb_nn : 0 ≤ (p.2.val : ℝ) / (Ly : ℝ) := by positivity
    have hb_le : (p.2.val : ℝ) / (Ly : ℝ) ≤ 1 :=
      (div_le_one hLy_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ p.2.isLt))
    have hre : |xNet p.1| ≤ (N : ℝ) ^ α := by
      rw [abs_le]; dsimp only [xNet]
      have h1 : 0 ≤ ((p.1.val : ℝ) / (Lx : ℝ)) * (2 * (N : ℝ) ^ α) :=
        mul_nonneg ha_nn (by positivity)
      have h2 : ((p.1.val : ℝ) / (Lx : ℝ)) * (2 * (N : ℝ) ^ α) ≤ 2 * (N : ℝ) ^ α :=
        mul_le_of_le_one_left (by positivity) ha_le
      constructor <;> linarith only [h1, h2]
    have him1 : yMin ≤ yNet p.2 := by
      dsimp only [yNet]
      have h1 : 0 ≤ ((p.2.val : ℝ) / (Ly : ℝ)) * (Y₀ - yMin) :=
        mul_nonneg hb_nn (sub_nonneg.mpr hyMin_le_Y₀)
      linarith only [h1]
    have him2 : yNet p.2 ≤ Y₀ := by
      dsimp only [yNet]
      have h2 : ((p.2.val : ℝ) / (Ly : ℝ)) * (Y₀ - yMin) ≤ Y₀ - yMin :=
        mul_le_of_le_one_left (sub_nonneg.mpr hyMin_le_Y₀) hb_le
      linarith only [h2]
    exact (edgeAvoidDomain_def N cD2 α γ Y₀ (netPt p)).mpr ⟨hf.1, hf.2, hre, him1, him2⟩
  -- For each net point `z₀ ∈ edgeAvoidDomain N cD2 α γ Y₀`, define the good event.
  let K : ℕ := N ^ 4
  let Evert (z₀ : ℂ) : Set (BUpIdx N → ℂ) :=
    ⋂ k : Fin (K + 1), localLawLDEvent (verticalGridPt z₀ yTop K k.val) ε₁
      (S : Matrix (Fin N) (Fin N) ℝ)
  let Bfn (z₀ : ℂ) : ℝ := Bconst * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀
  let Efl (z₀ : ℂ) : Set (BUpIdx N → ℂ) :=
    {x | ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
        fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z₀ • 1)⁻¹ i i)⁻¹) x‖ ≤
      (N : ℝ) ^ ε₁ * (Bfn z₀) ^ 2}
  let Egood (z₀ : ℂ) : Set (BUpIdx N → ℂ) := Evert z₀ ∩ Efl z₀
  -- Deterministic + probabilistic analysis at any `z₀ ∈ edgeAvoidDomain N cD2 α γ Y₀`.
  have hN6_N : 4 * yTop * M_small ≤ (N : ℝ) := by simpa only [Real.rpow_one] using hN6 N hge6
  have hpt_det (z₀ : ℂ) (hz₀ : z₀ ∈ edgeAvoidDomain N cD2 α γ Y₀) :
      (∀ x ∈ Evert z₀,
        (∀ i : Fin N,
          ‖(hermMatrixOfUpper x - z₀ • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z₀‖ ≤
            Cd * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀) ∧
        (∀ i j : Fin N, i ≠ j →
          ‖(hermMatrixOfUpper x - z₀ • 1)⁻¹ i j‖ ≤
            Co * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀ / (‖z₀‖ + 1) ^ 2) ∧
        x ∈ fluctGoodEvent z₀ (Bfn z₀)) ∧
      (∀ x ∈ Egood z₀,
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (hermMatrixOfUpper x - z₀ • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) z₀‖ ≤
          Ca * (N : ℝ) ^ (5 * ε₁) * localLawAveragedScale N z₀) :=
    localLaw_pointwise_det (hμ_prob := fun e ↦ isProbabilityMeasure_upperMarginals hmeas e)
      hN_ge1 μ hmean hLp2 hc₁ hc₂ hc₃ hcD2 hγ_pos hγ_le hε₁_pos
      hY₀_le_yTop hyTop_ge hS_lo hS_hi hS_row hN_large hc₃N hsmall_top hNα_ge1 hNα_le_N
      (hN3 N hge3) (hN4 N hge4) (hN5 N hge5) hN6_N hz₀
  have hpt_prob (z₀ : ℂ) (hz₀ : z₀ ∈ edgeAvoidDomain N cD2 α γ Y₀) :
      MeasurableSet (Egood z₀) ∧
      ν.real (Egood z₀)ᶜ ≤ (10 * C_ld + C_fa) * (N : ℝ) ^ (-(D + 11)) :=
    localLaw_pointwise_prob (hμ_prob := fun e ↦ isProbabilityMeasure_upperMarginals hmeas e)
      hN_ge1 hqld hqfa μ hmean hLp2 hc₂_nn hγ_pos hγ_le hY₀
      hε₁_pos hε₁_half hD hY₀_le_yTop hBconst_ge1 hMld_ge1 hMfa_ge1 hNα_le_N hqfa_exp hqld_exp
      hS_hi hMom_ld hMom_fa (hN7 N hge7) hz₀ (fun x hx ↦ ((hpt_det z₀ hz₀).1 x hx).2.2)
  -- Union bound over the finite filtered 2D net `net`.
  let Gnet : Set (BUpIdx N → ℂ) := ⋂ p ∈ net, Egood (netPt p)
  have hGnet_meas : MeasurableSet Gnet :=
    MeasurableSet.biInter (Finset.countable_toSet net) fun p hp ↦
      (hpt_prob (netPt p) (hnet_mem p hp)).1
  have hnet_card : (net.card : ℝ) ≤ 10 * (Y₀ + 2) * (N : ℝ) ^ 9 := by
    have h1 : net.card ≤ (Lx + 1) * (Ly + 1) := by
      calc net.card ≤ (Finset.univ : Finset (Fin (Lx + 1) × Fin (Ly + 1))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = (Lx + 1) * (Ly + 1) := by simp
    have hLx_le : ((Lx + 1 : ℕ) : ℝ) ≤ 5 * (N : ℝ) ^ 5 := by
      dsimp only [Lx]; push_cast
      have hceil : (Nat.ceil (2 * (N : ℝ) ^ α * (N : ℝ) ^ 4) : ℝ) <
          2 * (N : ℝ) ^ α * (N : ℝ) ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hprod : 2 * (N : ℝ) ^ α * (N : ℝ) ^ 4 ≤ 2 * (N : ℝ) ^ 5 := by
        calc 2 * (N : ℝ) ^ α * (N : ℝ) ^ 4
            ≤ 2 * (N : ℝ) * (N : ℝ) ^ 4 := by gcongr
          _ = 2 * (N : ℝ) ^ 5 := by ring
      have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ 5 := one_le_pow₀ hN1_real
      linarith only [hceil, hprod, h1_le]
    have hLy_le : ((Ly + 1 : ℕ) : ℝ) ≤ 2 * (Y₀ + 2) * (N : ℝ) ^ 4 := by
      dsimp only [Ly]; push_cast
      have hceil : (Nat.ceil (Y₀ * (N : ℝ) ^ 4) : ℝ) < Y₀ * (N : ℝ) ^ 4 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1_real
      have hY_nn : 0 ≤ Y₀ * (N : ℝ) ^ 4 := by positivity
      linarith only [hceil, h1_le, hY_nn]
    calc (net.card : ℝ)
        ≤ ((Lx + 1 : ℕ) : ℝ) * ((Ly + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ (5 * (N : ℝ) ^ 5) * (2 * (Y₀ + 2) * (N : ℝ) ^ 4) :=
          mul_le_mul hLx_le hLy_le (by positivity) (by positivity)
      _ = 10 * (Y₀ + 2) * (N : ℝ) ^ 9 := by ring
  have hGnet_prob : ν.real Gnetᶜ ≤ (N : ℝ) ^ (-D) := by
    have hcompl : Gnetᶜ = ⋃ p ∈ net, (Egood (netPt p))ᶜ := by
      simp [Gnet, Set.compl_iInter]
    rw [hcompl]
    calc ν.real (⋃ p ∈ net, (Egood (netPt p))ᶜ)
        ≤ ∑ p ∈ net, ν.real (Egood (netPt p))ᶜ := measureReal_biUnion_finset_le net _
      _ ≤ ∑ _p ∈ net, ((10 * C_ld + C_fa) * (N : ℝ) ^ (-(D + 11))) :=
          Finset.sum_le_sum fun p hp ↦ (hpt_prob (netPt p) (hnet_mem p hp)).2
      _ = (net.card : ℝ) * ((10 * C_ld + C_fa) * (N : ℝ) ^ (-(D + 11))) := by simp
      _ ≤ (10 * (Y₀ + 2) * (N : ℝ) ^ 9) * ((10 * C_ld + C_fa) * (N : ℝ) ^ (-(D + 11))) :=
          mul_le_mul_of_nonneg_right hnet_card (by positivity)
      _ = C_tot * ((N : ℝ) ^ (9 : ℝ) * (N : ℝ) ^ (-(D + 11))) := by
          rw [show (N : ℝ) ^ (9 : ℝ) = (N : ℝ) ^ (9 : ℕ) from Real.rpow_natCast _ 9]
          dsimp only [C_tot]; ring
      _ = (C_tot * ((N : ℝ) ^ (2 : ℝ))⁻¹) * (N : ℝ) ^ (-D) := by
          rw [mul_assoc C_tot, ← Real.rpow_neg hN_pos.le,
            ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 2; ring
      _ ≤ 1 * (N : ℝ) ^ (-D) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN_pos _)]
          exact hN10 N hge10
      _ = (N : ℝ) ^ (-D) := one_mul _
  -- Deterministic covering of `edgeAvoidDomain N cD α γ Y₀` by `net` + Lipschitz transfer.
  have hsubset : {ω : Ω | ¬ ∀ z ∈ edgeAvoidDomain N cD α γ Y₀,
      (∀ i : Fin N,
        ‖(H ω - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
          (N : ℝ) ^ ε * localLawPsi N z) ∧
      (∀ i j : Fin N, i ≠ j →
        ‖(H ω - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ ε * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ ε * localLawAveragedScale N z} ⊆ (upperMap H) ⁻¹' Gnetᶜ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not] at hnot
    apply hω
    intro z hz
    rcases (edgeAvoidDomain_def N cD α γ Y₀ z).mp hz with
      ⟨hz_m2, hz_p2, hz_re, hz_im1, hz_im2⟩
    -- Locate the closest net point `z₀ = netPt (a, b)` to `z`.
    have hΔx_pos : 0 < (2 * (N : ℝ) ^ α) / (Lx : ℝ) := by positivity
    have hΔx_le : (2 * (N : ℝ) ^ α) / (Lx : ℝ) ≤ (N : ℝ) ^ (-4 : ℝ) := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast,
        inv_eq_one_div, div_le_div_iff₀ hLx_pos (by positivity), one_mul]
      have hceil : 2 * (N : ℝ) ^ α * (N : ℝ) ^ 4 ≤ (Lx : ℝ) := by
        dsimp only [Lx]; push_cast
        linarith only [Nat.le_ceil (2 * (N : ℝ) ^ α * (N : ℝ) ^ 4)]
      linarith only [hceil]
    let a_nat : ℕ := min Lx (Nat.floor ((z.re + (N : ℝ) ^ α) / ((2 * (N : ℝ) ^ α) / (Lx : ℝ))))
    let a : Fin (Lx + 1) := ⟨a_nat, Nat.lt_succ_of_le (min_le_left _ _)⟩
    have hre_diff : |z.re - xNet a| ≤ (N : ℝ) ^ (-4 : ℝ) := by
      have hnonneg : 0 ≤ (z.re + (N : ℝ) ^ α) / ((2 * (N : ℝ) ^ α) / (Lx : ℝ)) :=
        div_nonneg (by linarith only [(abs_le.mp hz_re).1]) hΔx_pos.le
      have hupper : (z.re + (N : ℝ) ^ α) / ((2 * (N : ℝ) ^ α) / (Lx : ℝ)) ≤ (Lx : ℝ) := by
        rw [div_le_iff₀ hΔx_pos]
        have : (Lx : ℝ) * ((2 * (N : ℝ) ^ α) / (Lx : ℝ)) = 2 * (N : ℝ) ^ α :=
          mul_div_cancel₀ _ hLx_pos.ne'
        linarith only [this, (abs_le.mp hz_re).2]
      have ha_eq : a_nat = Nat.floor ((z.re + (N : ℝ) ^ α) / ((2 * (N : ℝ) ^ α) / (Lx : ℝ))) :=
        min_eq_right (Nat.floor_le_of_le hupper)
      have hfl1 : (a_nat : ℝ) ≤ (z.re + (N : ℝ) ^ α) / ((2 * (N : ℝ) ^ α) / (Lx : ℝ)) := by
        rw [ha_eq]; exact Nat.floor_le hnonneg
      have hfl2 : (z.re + (N : ℝ) ^ α) / ((2 * (N : ℝ) ^ α) / (Lx : ℝ)) < (a_nat : ℝ) + 1 := by
        rw [ha_eq]; exact Nat.lt_floor_add_one _
      have h1 : (a_nat : ℝ) * ((2 * (N : ℝ) ^ α) / (Lx : ℝ)) ≤ z.re + (N : ℝ) ^ α :=
        (le_div_iff₀ hΔx_pos).mp hfl1
      have h2 : z.re + (N : ℝ) ^ α < ((a_nat : ℝ) + 1) * ((2 * (N : ℝ) ^ α) / (Lx : ℝ)) :=
        (div_lt_iff₀ hΔx_pos).mp hfl2
      have hx_eq : xNet a = -(N : ℝ) ^ α + (a_nat : ℝ) * ((2 * (N : ℝ) ^ α) / (Lx : ℝ)) := by
        dsimp only [xNet, a]; ring
      rw [hx_eq, abs_le]
      have h2' : z.re + (N : ℝ) ^ α < (a_nat : ℝ) * ((2 * (N : ℝ) ^ α) / (Lx : ℝ)) +
          (2 * (N : ℝ) ^ α) / (Lx : ℝ) := by linarith only [h2]
      have hΔx_nn : 0 ≤ (N : ℝ) ^ (-4 : ℝ) := by positivity
      constructor <;> linarith only [h1, h2', hΔx_le, hΔx_nn]
    -- Locate vertical net coordinate `b : Fin (Ly + 1)`.
    obtain ⟨b, hb_le, hb_diff⟩ : ∃ b : Fin (Ly + 1),
        yNet b ≤ z.im ∧ z.im - yNet b ≤ (N : ℝ) ^ (-4 : ℝ) := by
      by_cases hflat : Y₀ - yMin = 0
      · refine ⟨⟨0, Nat.succ_pos Ly⟩, ?_, ?_⟩
        · dsimp only [yNet]; rw [hflat]; linarith only [hz_im1]
        · dsimp only [yNet]; rw [hflat]
          have : z.im = yMin := by linarith only [hz_im1, hz_im2, hflat]
          rw [this]; simp only [mul_zero, add_zero, sub_self]; positivity
      · have hdiff_pos : 0 < Y₀ - yMin :=
          lt_of_le_of_ne (sub_nonneg.mpr hyMin_le_Y₀) (Ne.symm hflat)
        have hΔy_pos : 0 < (Y₀ - yMin) / (Ly : ℝ) := by positivity
        have hΔy_le : (Y₀ - yMin) / (Ly : ℝ) ≤ (N : ℝ) ^ (-4 : ℝ) := by
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
            Real.rpow_natCast, inv_eq_one_div, div_le_div_iff₀ hLy_pos (by positivity), one_mul]
          have hceil : Y₀ * (N : ℝ) ^ 4 ≤ (Ly : ℝ) := by
            dsimp only [Ly]; push_cast; linarith only [Nat.le_ceil (Y₀ * (N : ℝ) ^ 4)]
          have hy_le : Y₀ - yMin ≤ Y₀ := by linarith only [hyMin_pos]
          calc (Y₀ - yMin) * (N : ℝ) ^ 4 ≤ Y₀ * (N : ℝ) ^ 4 :=
                mul_le_mul_of_nonneg_right hy_le (by positivity)
            _ ≤ (Ly : ℝ) := hceil
        let b_nat : ℕ := min Ly (Nat.floor ((z.im - yMin) / ((Y₀ - yMin) / (Ly : ℝ))))
        refine ⟨⟨b_nat, Nat.lt_succ_of_le (min_le_left _ _)⟩, ?_, ?_⟩
        · have hnonneg : 0 ≤ (z.im - yMin) / ((Y₀ - yMin) / (Ly : ℝ)) :=
            div_nonneg (by linarith only [hz_im1]) hΔy_pos.le
          have hupper : (z.im - yMin) / ((Y₀ - yMin) / (Ly : ℝ)) ≤ (Ly : ℝ) := by
            rw [div_le_iff₀ hΔy_pos]
            have : (Ly : ℝ) * ((Y₀ - yMin) / (Ly : ℝ)) = Y₀ - yMin :=
              mul_div_cancel₀ _ hLy_pos.ne'
            linarith only [this, hz_im2]
          have hb_eq : b_nat = Nat.floor ((z.im - yMin) / ((Y₀ - yMin) / (Ly : ℝ))) :=
            min_eq_right (Nat.floor_le_of_le hupper)
          have hfl1 : (b_nat : ℝ) * ((Y₀ - yMin) / (Ly : ℝ)) ≤ z.im - yMin :=
            (le_div_iff₀ hΔy_pos).mp (by rw [hb_eq]; exact Nat.floor_le hnonneg)
          dsimp only [yNet]
          have hrew : ((b_nat : ℝ) / (Ly : ℝ)) * (Y₀ - yMin) =
              (b_nat : ℝ) * ((Y₀ - yMin) / (Ly : ℝ)) := by ring
          linarith only [hfl1, hrew]
        · have hupper : (z.im - yMin) / ((Y₀ - yMin) / (Ly : ℝ)) ≤ (Ly : ℝ) := by
            rw [div_le_iff₀ hΔy_pos]
            have : (Ly : ℝ) * ((Y₀ - yMin) / (Ly : ℝ)) = Y₀ - yMin :=
              mul_div_cancel₀ _ hLy_pos.ne'
            linarith only [this, hz_im2]
          have hb_eq : b_nat = Nat.floor ((z.im - yMin) / ((Y₀ - yMin) / (Ly : ℝ))) :=
            min_eq_right (Nat.floor_le_of_le hupper)
          have hfl2 : z.im - yMin < ((b_nat : ℝ) + 1) * ((Y₀ - yMin) / (Ly : ℝ)) :=
            (div_lt_iff₀ hΔy_pos).mp (by rw [hb_eq]; exact Nat.lt_floor_add_one _)
          dsimp only [yNet]
          have hrew : ((b_nat : ℝ) / (Ly : ℝ)) * (Y₀ - yMin) =
              (b_nat : ℝ) * ((Y₀ - yMin) / (Ly : ℝ)) := by ring
          have hfl2' : z.im - yMin < (b_nat : ℝ) * ((Y₀ - yMin) / (Ly : ℝ)) +
              (Y₀ - yMin) / (Ly : ℝ) := by linarith only [hfl2]
          linarith only [hfl2', hrew, hΔy_le]
    let p : Fin (Lx + 1) × Fin (Ly + 1) := (a, b)
    set z₀ := netPt p
    have hdist_z : ‖z - z₀‖ ≤ cD2 := by
      have h1 : ‖z - z₀‖ ≤ 2 * (N : ℝ) ^ (-4 : ℝ) := by
        have htri := Complex.norm_le_abs_re_add_abs_im (z - z₀)
        have him : |(z - z₀).im| ≤ (N : ℝ) ^ (-4 : ℝ) := by
          simp only [sub_im]; rw [abs_of_nonneg (by linarith only [hb_le])]; exact hb_diff
        simp only [sub_re] at htri; linarith only [htri, hre_diff, him]
      have h2 : 2 * (N : ℝ) ^ (-4 : ℝ) ≤ cD2 := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast,
          ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have hN4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
          calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1_real (by norm_num)
        have h4 : 4 ≤ cD * (N : ℝ) := by
          have := (div_le_iff₀ hcD).mp h4cD; linarith only [this]
        dsimp only [cD2]
        calc (2 : ℝ) = (1 / 2) * 4 := by ring
          _ ≤ (1 / 2) * (cD * (N : ℝ)) := by linarith only [h4]
          _ = (cD / 2) * (N : ℝ) := by ring
          _ ≤ (cD / 2) * (N : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hN4 (by positivity)
      exact h1.trans h2
    have hp_mem : p ∈ net := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, ?_⟩
      · have heq : (z - 2) - (z - z₀) = z₀ - 2 := by ring
        have hrev : ‖z - 2‖ - ‖z - z₀‖ ≤ ‖z₀ - 2‖ := by
          have := norm_sub_norm_le (z - 2) (z - z₀); rwa [heq] at this
        dsimp only [cD2] at hdist_z ⊢; linarith only [hrev, hz_m2, hdist_z]
      · have heq : (z + 2) - (z - z₀) = z₀ + 2 := by ring
        have hrev : ‖z + 2‖ - ‖z - z₀‖ ≤ ‖z₀ + 2‖ := by
          have := norm_sub_norm_le (z + 2) (z - z₀); rwa [heq] at this
        dsimp only [cD2] at hdist_z ⊢; linarith only [hrev, hz_p2, hdist_z]
    have hx_good : upperMap H ω ∈ Egood z₀ := Set.mem_iInter₂.mp hnot p hp_mem
    have hdet := hpt_det z₀ (hnet_mem p hp_mem)
    have hH_eq : hermMatrixOfUpper (upperMap H ω) = H ω := hermMatrixOfUpper_upperMap hHerm ω
    have hdiag0 := hdet.1 (upperMap H ω) hx_good.1
    have havg0 := hdet.2 (upperMap H ω) hx_good
    rw [hH_eq] at hdiag0 havg0
    have hN_lip : 2 * (Y₀ + 2) ^ 2 ≤ Real.sqrt N := by
      rw [Real.sqrt_eq_rpow]; exact hN8 N hge8
    have hC_small : (4 + 3 * Cd + 12 * Co + 4 * Ca) * (N : ℝ) ^ (5 * ε₁) ≤ (N : ℝ) ^ ε := by
      have h9 := hN9 N hge9
      calc (4 + 3 * Cd + 12 * Co + 4 * Ca) * (N : ℝ) ^ (5 * ε₁)
          ≤ (N : ℝ) ^ (ε - 5 * ε₁) * (N : ℝ) ^ (5 * ε₁) :=
            mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = (N : ℝ) ^ ε := by rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hz₀_im1 : (N : ℝ) ^ (-(1 - γ)) ≤ z₀.im :=
      ((edgeAvoidDomain_def N cD2 α γ Y₀ z₀).mp (hnet_mem p hp_mem)).2.2.2.1
    exact localLaw_lipschitz_transfer hN_ge1 hγ_pos.le hY₀ hCd_pos hCo_pos hCa_pos (hHerm ω)
      hz₀_im1 hb_le hb_diff hre_diff (hz_re.trans hNα_le_sq)
      hz_im2 hN_lip hC_small hε₁_pos.le hdiag0.1 hdiag0.2.1 havg0
  -- Pull back the probability bound along `hmp : MeasurePreserving (upperMap H) P ν`.
  calc P.real {ω : Ω | ¬ ∀ z ∈ edgeAvoidDomain N cD α γ Y₀,
        (∀ i : Fin N,
          ‖(H ω - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
            (N : ℝ) ^ ε * localLawPsi N z) ∧
        (∀ i j : Fin N, i ≠ j →
          ‖(H ω - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ ε * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) z‖ ≤
          (N : ℝ) ^ ε * localLawAveragedScale N z}
      ≤ P.real ((upperMap H) ⁻¹' Gnetᶜ) := measureReal_mono hsubset
    _ = ν.real Gnetᶜ := by
        rw [measureReal_def, measureReal_def,
          hmp.measure_preimage hGnet_meas.compl.nullMeasurableSet]
    _ ≤ (N : ℝ) ^ (-D) := hGnet_prob

end UniformLocalLaw

/-! ### Section 4: Bulk, exterior, macroscopic, and GUE specializations -/

section Specializations

/-- **Bulk uniform local semicircle law** on `|Re z| ≤ 2 - κ`, `N^{-(1 - γ)} ≤ Im z ≤ Y₀`. -/
theorem bulk_uniform_local_law.{u}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (μ_mom : ℕ → ℝ)
    {κ γ Y₀ ε D : ℝ} (hκ_pos : 0 < κ) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hY₀ : 1 ≤ Y₀) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ),
        IsAsymptoticWignerMatrix H P c₁ c₂ c₃ →
        (∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ_mom p) →
        P.real {ω : Ω | ¬ ∀ z : ℂ, |z.re| ≤ 2 - κ → (N : ℝ) ^ (-(1 - γ)) ≤ z.im → z.im ≤ Y₀ →
          (∀ i : Fin N,
            ‖(H ω - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
              (N : ℝ) ^ ε * localLawPsi N z) ∧
          (∀ i j : Fin N, i ≠ j →
            ‖(H ω - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ ε * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
          ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) z‖ ≤
            (N : ℝ) ^ ε * localLawAveragedScale N z} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N1, hN1_ge1, hN1⟩ := uniform_local_law_away_from_edges.{u} hc₁ hc₂ hc₃ μ_mom
    (cD := κ) (α := γ / 4) (γ := γ) (Y₀ := Y₀) (ε := ε) (D := D)
    hκ_pos (by linarith) hγ_pos hγ_le (by linarith) hY₀ hε hD
  obtain ⟨N2, hN2⟩ := exists_nat_rpow_le (C := 2) (δ := γ / 4) (by norm_num) (by linarith)
  refine ⟨max N1 N2, hN1_ge1.trans (le_max_left _ _), fun N hN {Ω} _ P _ H hW hMom ↦ ?_⟩
  refine le_trans (measureReal_mono ?_) (hN1 N ((le_max_left _ _).trans hN) P H hW hMom)
  intro ω hω hgood
  apply hω
  intro z hre him1 him2
  apply hgood z
  have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ (γ / 4) := hN2 N ((le_max_right _ _).trans hN)
  have hre_bnd := abs_le.mp hre
  have hm2 : κ ≤ ‖z - 2‖ := by
    have h1 : κ ≤ |z.re - 2| := by rw [abs_of_nonpos (by linarith)]; linarith
    exact h1.trans (by simpa using Complex.abs_re_le_norm (z - 2))
  have hp2 : κ ≤ ‖z + 2‖ := by
    have h1 : κ ≤ |z.re + 2| := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans (by simpa using Complex.abs_re_le_norm (z + 2))
  exact (edgeAvoidDomain_def N κ (γ / 4) γ Y₀ z).mpr ⟨hm2, hp2, by linarith, him1, him2⟩

/-- **Exterior uniform local semicircle law** on `2 + κ ≤ |Re z| ≤ N^α`,
`N^{-(1 - γ)} ≤ Im z ≤ Y₀` (used to eliminate outlier eigenvalues). -/
theorem exterior_uniform_local_law.{u}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (μ_mom : ℕ → ℝ)
    {κ α γ Y₀ ε D : ℝ} (hκ_pos : 0 < κ) (hα_nn : 0 ≤ α) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hα_lt : α < γ / 2) (hY₀ : 1 ≤ Y₀) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ),
        IsAsymptoticWignerMatrix H P c₁ c₂ c₃ →
        (∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ_mom p) →
        P.real {ω : Ω | ¬ ∀ z : ℂ, 2 + κ ≤ |z.re| → |z.re| ≤ (N : ℝ) ^ α →
          (N : ℝ) ^ (-(1 - γ)) ≤ z.im → z.im ≤ Y₀ →
          (∀ i : Fin N,
            ‖(H ω - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
              (N : ℝ) ^ ε * localLawPsi N z) ∧
          (∀ i j : Fin N, i ≠ j →
            ‖(H ω - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ ε * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
          ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) z‖ ≤
            (N : ℝ) ^ ε * localLawAveragedScale N z} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀_ge1, hN₀⟩ := uniform_local_law_away_from_edges.{u} hc₁ hc₂ hc₃ μ_mom
    (cD := κ) (α := α) (γ := γ) (Y₀ := Y₀) (ε := ε) (D := D)
    hκ_pos hα_nn hγ_pos hγ_le hα_lt hY₀ hε hD
  refine ⟨N₀, hN₀_ge1, fun N hN {Ω} _ P _ H hW hMom ↦ ?_⟩
  refine le_trans (measureReal_mono ?_) (hN₀ N hN P H hW hMom)
  intro ω hω hgood
  apply hω
  intro z hre1 hre2 him1 him2
  apply hgood z
  have hm2 : κ ≤ ‖z - 2‖ := by
    have h1 : κ ≤ |z.re - 2| := by
      rcases le_or_gt 0 z.re with h | h
      · rw [abs_of_nonneg h] at hre1; rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg h] at hre1; rw [abs_of_nonpos (by linarith)]; linarith
    exact h1.trans (by simpa using Complex.abs_re_le_norm (z - 2))
  have hp2 : κ ≤ ‖z + 2‖ := by
    have h1 : κ ≤ |z.re + 2| := by
      rcases le_or_gt 0 z.re with h | h
      · rw [abs_of_nonneg h] at hre1; rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg h] at hre1; rw [abs_of_nonpos (by linarith)]; linarith
    exact h1.trans (by simpa using Complex.abs_re_le_norm (z + 2))
  exact (edgeAvoidDomain_def N κ α γ Y₀ z).mpr ⟨hm2, hp2, hre2, him1, him2⟩

/-- **Macroscopic uniform local semicircle law** on `|Re z| ≤ N^α`, `η₀ ≤ Im z ≤ Y₀` (`α < 1/2`). -/
theorem macroscopic_uniform_local_law.{u}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (μ_mom : ℕ → ℝ)
    {η₀ α Y₀ ε D : ℝ} (hη₀ : 0 < η₀) (hα_nn : 0 ≤ α) (hα_lt : α < 1 / 2)
    (hY₀ : 1 ≤ Y₀) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ),
        IsAsymptoticWignerMatrix H P c₁ c₂ c₃ →
        (∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ_mom p) →
        P.real {ω : Ω | ¬ ∀ z : ℂ, |z.re| ≤ (N : ℝ) ^ α → η₀ ≤ z.im → z.im ≤ Y₀ →
          (∀ i : Fin N,
            ‖(H ω - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
              (N : ℝ) ^ ε * localLawPsi N z) ∧
          (∀ i j : Fin N, i ≠ j →
            ‖(H ω - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ ε * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
          ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) z‖ ≤
            (N : ℝ) ^ ε * localLawAveragedScale N z} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N1, hN1_ge1, hN1⟩ := uniform_local_law_away_from_edges.{u} hc₁ hc₂ hc₃ μ_mom
    (cD := η₀) (α := α) (γ := 1 / 2 + α) (Y₀ := Y₀) (ε := ε) (D := D)
    hη₀ hα_nn (by linarith) (by linarith) (by linarith) hY₀ hε hD
  obtain ⟨N2, hN2⟩ := exists_nat_rpow_le (C := η₀⁻¹) (δ := 1 / 2 - α) (by positivity) (by linarith)
  refine ⟨max N1 N2, hN1_ge1.trans (le_max_left _ _), fun N hN {Ω} _ P _ H hW hMom ↦ ?_⟩
  refine le_trans (measureReal_mono ?_) (hN1 N ((le_max_left _ _).trans hN) P H hW hMom)
  intro ω hω hgood
  apply hω
  intro z hre him1 him2
  apply hgood z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hN1_ge1.trans ((le_max_left _ _).trans hN))
  have hm2 : η₀ ≤ ‖z - 2‖ :=
    him1.trans ((le_abs_self z.im).trans (by simpa using Complex.abs_im_le_norm (z - 2)))
  have hp2 : η₀ ≤ ‖z + 2‖ :=
    him1.trans ((le_abs_self z.im).trans (by simpa using Complex.abs_im_le_norm (z + 2)))
  have h1 : (N : ℝ) ^ (-(1 - (1 / 2 + α))) ≤ z.im := by
    have h2 : η₀⁻¹ ≤ (N : ℝ) ^ (1 / 2 - α) := hN2 N ((le_max_right _ _).trans hN)
    have h3 : (N : ℝ) ^ (-(1 - (1 / 2 + α))) ≤ η₀ := by
      rw [show -(1 - (1 / 2 + α)) = -(1 / 2 - α) by ring, Real.rpow_neg hN_pos.le]
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hη₀) h2
    exact h3.trans him1
  exact (edgeAvoidDomain_def N η₀ α (1 / 2 + α) Y₀ z).mpr ⟨hm2, hp2, hre, h1, him2⟩

/-- **GUE (`β = 2`) uniform local semicircle law** away from the spectral edges `± 2`. -/
theorem uniform_local_law_away_from_edges_gue
    {cD α γ Y₀ ε D : ℝ} (hcD : 0 < cD) (hα_nn : 0 ≤ α) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hα_lt : α < γ / 2) (hY₀ : 1 ≤ Y₀) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      (gaussianMatrixMeasure N).real {g | ¬ ∀ z ∈ edgeAvoidDomain N cD α γ Y₀,
        (∀ i : Fin N,
          ‖(gaussianEnsemble 2 N g - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
            (N : ℝ) ^ ε * localLawPsi N z) ∧
        (∀ i j : Fin N, i ≠ j →
          ‖(gaussianEnsemble 2 N g - z • 1)⁻¹ i j‖ ≤
            (N : ℝ) ^ ε * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (gaussianEnsemble 2 N g - z • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) z‖ ≤
          (N : ℝ) ^ ε * localLawAveragedScale N z} ≤ (N : ℝ) ^ (-D) := by
  have hM := (hasUniformMoments_def _ _ _).mp hasUniformMoments_gaussianEnsemble_two
  obtain ⟨N₀, hN₀_ge1, hN₀⟩ := uniform_local_law_away_from_edges.{0}
    (c₁ := 1) (c₂ := 1) (c₃ := 0) zero_lt_one le_rfl le_rfl
    (fun p ↦ 4 * Real.exp (1 / 2) * Real.Gamma ((p : ℝ) + 1))
    hcD hα_nn hγ_pos hγ_le hα_lt hY₀ hε hD
  refine ⟨N₀, hN₀_ge1, fun N hN ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := hN₀_ge1.trans hN
  exact hN₀ N hN (gaussianMatrixMeasure N) (gaussianEnsemble 2 N)
    (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN_ge1).isAsymptoticWignerMatrix
    (fun p hp i j ↦ (hM p hp).2 N hN_ge1 i j)

end Specializations

end ProbabilityTheory
