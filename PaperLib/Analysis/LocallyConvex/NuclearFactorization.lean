/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor

import PaperLib.Analysis.LocallyConvex.BanachDisk
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.MeanInequalities

/-!
# Nuclear Projective Tensor Products: Jarchow Bounded-Set Factorization

This module establishes the monotone Hilbert seminorm basis theorem for nuclear Fréchet spaces and
Jarchow's bounded-set factorization theorem in completed projective tensor products
`LocallyConvex.CompletedProjectiveTensor 𝕜 E F` with a nuclear Fréchet factor `E` over
`[RCLike 𝕜]`.

## Main declarations

- `IsNuclearSpace.exists_monotone_hilbert_nuclear_seminorms`: every nuclear Fréchet space over
  `[RCLike 𝕜]` admits a monotone generating sequence of continuous Hilbert seminorms whose
  consecutive local linking maps are nuclear.
- `IsNuclearSpace.exists_isVonNBounded_subset_closedAbsConvexHull_tmul`: Jarchow's bounded-set
  factorization theorem in `LocallyConvex.CompletedProjectiveTensor 𝕜 E F`.
- `completedProjectiveTensor_seminorm_monotone`: monotonicity of diagonal extended cross-seminorms
  for monotone generating seminorm families on `E` and `F`.
-/

@[expose] public section

open Bornology Filter Set Topology UniformSpace
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Pointwise TensorProduct Uniformity

/-! ### Step 1: Monotone Hilbert seminorm basis and Hilbert–Schmidt / trace helpers -/

section HilbertNuclearHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem half_pow_succ_sq_le (k : ℕ) :
    ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc ((1 / 2 : ℝ) ^ (k + 1)) ^ 2
      = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := sq _
    _ ≤ 1 * (1 / 2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [one_mul, pow_succ']

/-- Every nuclear Fréchet space over `[RCLike 𝕜]` admits a monotone generating sequence of
continuous Hilbert seminorms `h` whose consecutive local linking contractions
`Seminorm.localLinkingOfLe` are nuclear. -/
theorem IsNuclearSpace.exists_monotone_hilbert_nuclear_seminorms
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E] :
    ∃ (h : ℕ → Seminorm 𝕜 E) (h_mono : Monotone h),
      WithSeminorms h ∧ (∀ k, (h k).IsHilbert) ∧
        ∀ k, Seminorm.localLinkingOfLe (h_mono (Nat.le_succ k)) ∈
          TauCeti.nuclearOperators 𝕜 (h (k + 1)).LocalCompletion (h k).LocalCompletion := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  have h0_ex := IsNuclearSpace.exists_isHilbert_between (hp.continuous_seminorm 0)
  have hstep : ∀ (k : ℕ) (hk : Seminorm 𝕜 E), Continuous hk →
      ∃ (hk' : Seminorm 𝕜 E) (_ : Continuous hk') (_ : hk'.IsHilbert) (hle : hk ≤ hk'),
        p (k + 1) ≤ hk' ∧
          Seminorm.localLinkingOfLe hle ∈
            TauCeti.nuclearOperators 𝕜 hk'.LocalCompletion hk.LocalCompletion := by
    intro k hk hkc
    obtain ⟨qk, hqk_cont, hle_q, hnuc⟩ :=
      (‹IsNuclearSpace 𝕜 E›).exists_le_mem_nuclearOperators hk hkc
    let qsup : Seminorm 𝕜 E := qk ⊔ p (k + 1)
    have hsup_cont : Continuous qsup := hqk_cont.max (hp.continuous_seminorm (k + 1))
    obtain ⟨hk', hkc', hkh', hs_le⟩ := IsNuclearSpace.exists_isHilbert_between hsup_cont
    have hq_le : qk ≤ hk' := (le_sup_left (a := qk) (b := p (k + 1))).trans hs_le
    refine ⟨hk', hkc', hkh', hle_q.trans hq_le,
      (le_sup_right (a := qk) (b := p (k + 1))).trans hs_le, ?_⟩
    rw [← Seminorm.localLinkingOfLe_comp hle_q hq_le]
    exact TauCeti.comp_right_mem_nuclearOperators hnuc _
  let build : ℕ → {q : Seminorm 𝕜 E // Continuous q ∧ q.IsHilbert} :=
    Nat.rec ⟨h0_ex.choose, h0_ex.choose_spec.1, h0_ex.choose_spec.2.1⟩ fun k prev ↦
      let nxt := hstep k prev.val prev.property.1
      ⟨nxt.choose, nxt.choose_spec.1, nxt.choose_spec.2.1⟩
  have hsucc : ∀ k, ∃ hle : (build k).val ≤ (build (k + 1)).val, p (k + 1) ≤ (build (k + 1)).val ∧
      Seminorm.localLinkingOfLe hle ∈
        TauCeti.nuclearOperators 𝕜 (build (k + 1)).val.LocalCompletion
          (build k).val.LocalCompletion := fun k ↦ by
    have hs := (hstep k (build k).val (build k).property.1).choose_spec.2.2
    exact ⟨hs.choose, hs.choose_spec.1, hs.choose_spec.2⟩
  let h : ℕ → Seminorm 𝕜 E := fun k ↦ (build k).val
  have h_mono : Monotone h := monotone_nat_of_le_succ fun k ↦ (hsucc k).choose
  have h_ge_p : ∀ k, p k ≤ h k := fun k ↦ by
    cases k with
    | zero => exact h0_ex.choose_spec.2.2
    | succ k => exact (hsucc k).choose_spec.1
  have h_ws : WithSeminorms h := by
    refine hp.congr (fun k ↦ ?_) (fun k ↦ ⟨{k}, 1, by simpa using h_ge_p k⟩)
    obtain ⟨s, C, -, hle⟩ := Seminorm.bound_of_continuous hp (h k) (build k).property.1
    exact ⟨s, C, hle⟩
  exact ⟨h, h_mono, h_ws, fun k ↦ (build k).property.2, fun k ↦ (hsucc k).choose_spec.2⟩

/-- Every nuclear operator between Hilbert spaces has finite Hilbert–Schmidt energy. -/
private theorem hilbertSchmidtEnergy_ne_top_of_mem_nuclearOperators
    {H₁ H₂ ι : Type*} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {T : H₁ →L[𝕜] H₂} (hT : T ∈ TauCeti.nuclearOperators 𝕜 H₁ H₂)
    (b : HilbertBasis ι 𝕜 H₁) : T.hilbertSchmidtEnergy b ≠ ∞ := by
  obtain ⟨f, y, hfy, hsum⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp hT
  let u : ℕ → ι → ℝ≥0∞ := fun n i ↦ ‖f n (b i)‖ₑ * ‖y n‖ₑ
  have hsm : ∀ i : ι, Summable fun n : ℕ ↦ ‖f n (b i)‖ * ‖y n‖ := fun i ↦
    hfy.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      calc ‖f n (b i)‖ * ‖y n‖ ≤ (‖f n‖ * ‖b i‖) * ‖y n‖ := by gcongr; exact (f n).le_opNorm _
        _ = ‖f n‖ * ‖y n‖ := by rw [b.orthonormal.1 i, mul_one]
  have hcol : ∀ n : ℕ, (∑' i : ι, ‖f n (b i)‖ₑ ^ 2) = ‖f n‖ₑ ^ 2 := fun n ↦ by
    have hr := b.tsum_eNorm_inner_sq ((InnerProductSpace.toDual 𝕜 H₁).symm (f n))
    simp only [LinearIsometryEquiv.eNorm_map] at hr
    refine (tsum_congr fun i ↦ ?_).trans hr
    rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm, InnerProductSpace.toDual_symm_apply]
  have hhs_le : T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) ≤ ∑' n : ℕ, ‖f n‖ₑ * ‖y n‖ₑ := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hstep1 : (∑' i : ι, ‖T (b i)‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
        (∑' i : ι, (∑' n : ℕ, u n i) ^ 2) ^ (1 / 2 : ℝ) := by
      gcongr with i
      have hnorm : ‖T (b i)‖ ≤ ∑' n : ℕ, ‖f n (b i)‖ * ‖y n‖ := by
        have hle := norm_tsum_le_tsum_norm (f := fun n ↦ f n (b i) • y n)
          (by simpa only [norm_smul] using hsm i)
        simpa only [(hsum (b i)).tsum_eq, norm_smul] using hle
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsm i)]
      exact le_of_eq (tsum_congr fun n ↦ by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm])
    refine hstep1.trans ?_
    have hMink : (∑' i : ι, (∑' n : ℕ, u n i) ^ 2) ^ (1 / 2 : ℝ) ≤
        ∑' n : ℕ, (∑' i : ι, u n i ^ 2) ^ (1 / 2 : ℝ) := by
      have hfin : ∀ s : Finset ℕ, (∑' i : ι, (∑ n ∈ s, u n i) ^ 2) ^ (1 / 2 : ℝ) ≤
          ∑ n ∈ s, (∑' i : ι, u n i ^ 2) ^ (1 / 2 : ℝ) := by
        intro s; classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          have hadd := ENNReal.Lp_add_le_tsum (u a) (fun i ↦ ∑ n ∈ s, u n i) one_le_two
          simp only [ENNReal.rpow_two] at hadd
          exact hadd.trans (add_le_add_right ih _)
      rw [← ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_two,
        tsum_eq_iSup_sum]
      refine iSup_le fun t ↦ ?_
      have hm1 : ∀ i, Monotone fun N : ℕ ↦ ∑ n ∈ Finset.range N, u n i :=
        fun _ _ _ hmn ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
      have hm2 : ∀ i, Monotone fun N : ℕ ↦ (∑ n ∈ Finset.range N, u n i) ^ 2 :=
        fun i _ _ hmn ↦ pow_le_pow_left₀ zero_le (hm1 i hmn) 2
      have hterm : ∀ i ∈ t, (∑' n : ℕ, u n i) ^ 2 =
          ⨆ N : ℕ, (∑ n ∈ Finset.range N, u n i) ^ 2 := fun i _ ↦ by
        rw [ENNReal.tsum_eq_iSup_nat]
        have h1 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp
          (tendsto_atTop_iSup (hm1 i))
        simp only [ENNReal.rpow_two] at h1
        exact tendsto_nhds_unique h1 (tendsto_atTop_iSup (hm2 i))
      have hsum_iSup : ∑ i ∈ t, ⨆ N : ℕ, (∑ n ∈ Finset.range N, u n i) ^ 2 =
          ⨆ N : ℕ, ∑ i ∈ t, (∑ n ∈ Finset.range N, u n i) ^ 2 := by
        clear hterm
        have hlim : Tendsto (fun N : ℕ ↦ ∑ i ∈ t, (∑ n ∈ Finset.range N, u n i) ^ 2)
            atTop (𝓝 (∑ i ∈ t, ⨆ N : ℕ, (∑ n ∈ Finset.range N, u n i) ^ 2)) := by
          classical
          induction t using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            simp only [Finset.sum_insert ha]; exact (tendsto_atTop_iSup (hm2 a)).add ih
        exact tendsto_nhds_unique hlim
          (tendsto_atTop_iSup fun _ _ hmn ↦ Finset.sum_le_sum fun i _ ↦ hm2 i hmn)
      rw [Finset.sum_congr rfl hterm, hsum_iSup]
      refine iSup_le fun N ↦ (sum_le_tsum t).trans ?_
      have h3 := pow_le_pow_left₀ zero_le
        ((hfin (Finset.range N)).trans (sum_le_tsum (Finset.range N))) 2
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
        one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at h3
      exact h3
    refine hMink.trans (le_of_eq (tsum_congr fun n ↦ ?_))
    simp_rw [u, mul_pow, ENNReal.tsum_mul_right, hcol n]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  have hfin_rhs : ∑' n : ℕ, ‖f n‖ₑ * ‖y n‖ₑ ≠ ∞ := by
    have hof : ENNReal.ofReal (∑' n : ℕ, ‖f n‖ * ‖y n‖) = ∑' n : ℕ, ‖f n‖ₑ * ‖y n‖ₑ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hfy]
      exact tsum_congr fun n ↦ by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    rw [← hof]; exact ENNReal.ofReal_ne_top
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hhs_le
  exact hfin_rhs (top_unique hhs_le)

/-- Every composition `T₂ ∘L T₁` of two Hilbert–Schmidt operators between Hilbert spaces is
nuclear (`TauCeti.nuclearOperators`). -/
private theorem comp_mem_nuclearOperators_of_hilbertSchmidtEnergy_ne_top
    {H₁ H₂ H₃ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃] [CompleteSpace H₃]
    {T₁ : H₁ →L[𝕜] H₂} {T₂ : H₂ →L[𝕜] H₃} (b : HilbertBasis ι 𝕜 H₂)
    (h₁ : (ContinuousLinearMap.adjoint T₁).hilbertSchmidtEnergy b ≠ ∞)
    (h₂ : T₂.hilbertSchmidtEnergy b ≠ ∞) :
    T₂ ∘L T₁ ∈ TauCeti.nuclearOperators 𝕜 H₁ H₃ := by
  have hs1 := (ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable _ b).mp h₁
  have hs2 := (ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable _ b).mp h₂
  have hprod : Summable fun i : ι ↦ ‖T₁.adjoint (b i)‖ * ‖T₂ (b i)‖ :=
    (hs1.add hs2).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
      nlinarith [sq_nonneg (‖T₁.adjoint (b i)‖ - ‖T₂ (b i)‖)]
  let g : ι → StrongDual 𝕜 H₁ := fun i ↦ InnerProductSpace.toDual 𝕜 H₁ (T₁.adjoint (b i))
  have hg_norm : ∀ i, ‖g i‖ = ‖T₁.adjoint (b i)‖ := fun i ↦
    (InnerProductSpace.toDual 𝕜 H₁).norm_map _
  have hhas : ∀ x : H₁, HasSum (fun i : ι ↦ g i x • T₂ (b i)) ((T₂ ∘L T₁) x) := fun x ↦
    (T₂.hasSum (b.hasSum_repr (T₁ x))).congr_fun fun i ↦ by
      simp only [g, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
        HilbertBasis.repr_apply_apply, map_smul]
  rw [← TauCeti.nuclearGauge_lt_top_iff]
  refine (TauCeti.nuclearGauge_le_tsum_of_hasSum (f := g) (y := fun i ↦ T₂ (b i)) hhas).trans_lt ?_
  have hof : ENNReal.ofReal (∑' i : ι, ‖g i‖ * ‖T₂ (b i)‖) = ∑' i : ι, ‖g i‖ₑ * ‖T₂ (b i)‖ₑ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (by simpa only [hg_norm] using hprod)]
    exact tsum_congr fun i ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [← hof]; exact ENNReal.ofReal_lt_top

/-- **Hilbert trace invariance for nuclear series**: if `K : H →L[𝕜] H` has a nuclear series
representation `K x = ∑' n, f n x • v n` with `∑' n, ‖f n‖ * ‖v n‖ < ∞`, then for any
`HilbertBasis ι 𝕜 H`, `∑' γ, ⟪b γ, K (b γ)⟫ = ∑' n, f n (v n)`. -/
private theorem tsum_inner_hilbertBasis_eq_tsum_apply
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (b : HilbertBasis ι 𝕜 H) {K : H →L[𝕜] H}
    {f : ℕ → StrongDual 𝕜 H} {v : ℕ → H}
    (hfv : Summable fun n ↦ ‖f n‖ * ‖v n‖)
    (hK : ∀ x : H, HasSum (fun n ↦ f n x • v n) (K x)) :
    ∑' γ : ι, ⟪b γ, K (b γ)⟫_𝕜 = ∑' n : ℕ, f n (v n) := by
  let term : ℕ × ι → 𝕜 := fun p ↦ f p.1 (b p.2) * ⟪b p.2, v p.1⟫_𝕜
  have h1 : ∀ n, Summable fun γ : ι ↦ ‖f n (b γ)‖ ^ 2 :=
    fun n ↦ b.orthonormal.summable_norm_apply_sq (f n)
  have h2 : ∀ n, Summable fun γ : ι ↦ ‖⟪b γ, v n⟫_𝕜‖ ^ 2 :=
    fun n ↦ b.summable_norm_inner_sq (v n)
  have hrow_norm : ∀ n : ℕ, Summable fun γ : ι ↦ ‖term (n, γ)‖ := fun n ↦
    ((h1 n).add (h2 n)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun γ ↦ by
      have hsq : 0 ≤ (‖f n (b γ)‖ - ‖⟪b γ, v n⟫_𝕜‖) ^ 2 := sq_nonneg _
      have hmul : ‖term (n, γ)‖ = ‖f n (b γ)‖ * ‖⟪b γ, v n⟫_𝕜‖ := norm_mul _ _
      rw [hmul]; linarith [sq_nonneg ‖f n (b γ)‖, sq_nonneg ‖⟪b γ, v n⟫_𝕜‖]
  have hrow_sum_le : ∀ n : ℕ, ∑' γ : ι, ‖term (n, γ)‖ ≤ ‖f n‖ * ‖v n‖ := fun n ↦ by
    have hsum1 : ∑' γ : ι, ‖f n (b γ)‖ ^ 2 = ‖f n‖ ^ 2 := by
      have hr := b.tsum_norm_inner_sq ((InnerProductSpace.toDual 𝕜 H).symm (f n))
      rw [LinearIsometryEquiv.norm_map] at hr
      refine (tsum_congr fun γ ↦ ?_).trans hr
      rw [norm_inner_symm, InnerProductSpace.toDual_symm_apply]
    refine (hrow_norm n).tsum_le_of_sum_le fun s ↦ ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun γ ↦ ‖f n (b γ)‖) (fun γ ↦ ‖⟪b γ, v n⟫_𝕜‖)
    have hle1 : ∑ γ ∈ s, ‖f n (b γ)‖ ^ 2 ≤ ‖f n‖ ^ 2 :=
      ((h1 n).sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans_eq hsum1
    have hle2 : ∑ γ ∈ s, ‖⟪b γ, v n⟫_𝕜‖ ^ 2 ≤ ‖v n‖ ^ 2 :=
      ((h2 n).sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans_eq (b.tsum_norm_inner_sq (v n))
    have hsq : (∑ γ ∈ s, ‖term (n, γ)‖) ^ 2 ≤ (‖f n‖ * ‖v n‖) ^ 2 := by
      have hterm_norm : ∑ γ ∈ s, ‖term (n, γ)‖ = ∑ γ ∈ s, ‖f n (b γ)‖ * ‖⟪b γ, v n⟫_𝕜‖ :=
        Finset.sum_congr rfl fun γ _ ↦ norm_mul _ _
      rw [hterm_norm, mul_pow]
      exact hcs.trans (mul_le_mul hle1 hle2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sq_nonneg _))
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hprod_norm : Summable fun p : ℕ × ι ↦ ‖term p‖ :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ι ↦ ‖term p‖) fun _ ↦ norm_nonneg _).mpr
      ⟨hrow_norm, hfv.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow_sum_le⟩
  have hprod : Summable term := hprod_norm.of_norm
  have hlhs : ∀ γ : ι, ⟪b γ, K (b γ)⟫_𝕜 = ∑' n : ℕ, term (n, γ) := fun γ ↦
    (((innerSL 𝕜 (b γ)).hasSum (hK (b γ))).congr_fun fun n ↦ by
      simp only [term, innerSL_apply_apply, inner_smul_right]).tsum_eq.symm
  have hrhs : ∀ n : ℕ, ∑' γ : ι, term (n, γ) = f n (v n) := fun n ↦
    (((f n).hasSum (b.hasSum_repr (v n))).congr_fun fun γ ↦ by
      simp only [term, map_smul, HilbertBasis.repr_apply_apply, smul_eq_mul, mul_comm]).tsum_eq
  calc ∑' γ : ι, ⟪b γ, K (b γ)⟫_𝕜
      = ∑' γ : ι, ∑' n : ℕ, term (n, γ) := tsum_congr hlhs
    _ = ∑' n : ℕ, ∑' γ : ι, term (n, γ) := hprod.tsum_comm'
        (fun n ↦ (hrow_norm n).of_norm)
        (fun γ ↦ hprod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1)
    _ = ∑' n : ℕ, f n (v n) := tsum_congr hrhs

end HilbertNuclearHelpers

/-! ### Step 2: Duality contraction operators on `CompletedProjectiveTensor` -/

section DualityOperators

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]

private def contractLeftBil (φ : StrongDual 𝕜 E) : E →ₗ[𝕜] F →ₗ[𝕜] F where
  toFun x := φ x • LinearMap.id
  map_add' _ _ := by ext y; simp [add_smul]
  map_smul' _ _ := by ext y; simp [mul_smul]

private def contractRightBil (ψ : StrongDual 𝕜 F) : E →ₗ[𝕜] F →ₗ[𝕜] E where
  toFun x := ψ.toLinearMap.smulRight x
  map_add' _ _ := by ext y; simp [smul_add]
  map_smul' c x := by ext y; exact smul_comm (ψ y) c x

/-- Continuous contraction `z ↦ (φ ⊗ id)(z) : CompletedProjectiveTensor 𝕜 E F →L[𝕜] F` sending
`x ⊗ y ↦ φ x • y`. -/
private noncomputable def tensorContractLeft [IsFrechetSpace 𝕜 F] (φ : StrongDual 𝕜 E) :
    LocallyConvex.CompletedProjectiveTensor 𝕜 E F →L[𝕜] F := by
  have := (‹IsFrechetSpace 𝕜 F›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 F›).t2Space
  have := (‹IsFrechetSpace 𝕜 F›).completeSpace
  have := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  let f₀ : LocallyConvex.ProjectiveTensor 𝕜 E F →ₗ[𝕜] F :=
    (TensorProduct.lift (contractLeftBil φ)).comp
      (LocallyConvex.ProjectiveTensor.equiv 𝕜 E F).toLinearMap
  have hcont₀ : Continuous f₀ := by
    refine WithSeminorms.continuous_of_isBounded
      (LocallyConvex.ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F))
      (PolynormableSpace.withSeminorms 𝕜 F) f₀ fun r ↦ ?_
    let pφ : Seminorm 𝕜 E := (normSeminorm 𝕜 𝕜).comp φ.toLinearMap
    refine ⟨{(⟨pφ, continuous_norm.comp φ.continuous⟩, r)}, 1, ?_⟩
    rw [Finset.sup_singleton, one_smul]
    refine Seminorm.le_def.mpr fun u ↦ ?_
    rw [Seminorm.comp_apply, LocallyConvex.ProjectiveTensor.seminormFamily_apply]
    change r.val (TensorProduct.lift (contractLeftBil φ) u.toTensorProduct) ≤ _
    simpa only [one_mul] using Seminorm.apply_lift_le_mul_projectiveTensor pφ r.val r.val
      (contractLeftBil φ) (C := 1)
      (fun x y ↦ by simp [contractLeftBil, pφ, map_smul_eq_mul]) u.toTensorProduct
  exact (ContinuousLinearMap.mk f₀ hcont₀).fromCompletion

private theorem tensorContractLeft_tmul [IsFrechetSpace 𝕜 F] (φ : StrongDual 𝕜 E) (x : E) (y : F) :
    tensorContractLeft φ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) = φ x • y := by
  have := (‹IsFrechetSpace 𝕜 F›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 F›).t2Space
  have := (‹IsFrechetSpace 𝕜 F›).completeSpace
  have := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  simp [tensorContractLeft, contractLeftBil, LocallyConvex.CompletedProjectiveTensor.tmul_apply,
    ContinuousLinearMap.fromCompletion_apply_coe]

/-- Continuous contraction `z ↦ (id ⊗ ψ)(z) : CompletedProjectiveTensor 𝕜 E F →L[𝕜] E` sending
`x ⊗ y ↦ ψ y • x`. -/
private noncomputable def tensorContractRight [IsFrechetSpace 𝕜 E] (ψ : StrongDual 𝕜 F) :
    LocallyConvex.CompletedProjectiveTensor 𝕜 E F →L[𝕜] E := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (‹IsFrechetSpace 𝕜 E›).completeSpace
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
  let f₀ : LocallyConvex.ProjectiveTensor 𝕜 E F →ₗ[𝕜] E :=
    (TensorProduct.lift (contractRightBil ψ)).comp
      (LocallyConvex.ProjectiveTensor.equiv 𝕜 E F).toLinearMap
  have hcont₀ : Continuous f₀ := by
    refine WithSeminorms.continuous_of_isBounded
      (LocallyConvex.ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F))
      (PolynormableSpace.withSeminorms 𝕜 E) f₀ fun p ↦ ?_
    let qψ : Seminorm 𝕜 F := (normSeminorm 𝕜 𝕜).comp ψ.toLinearMap
    refine ⟨{(p, ⟨qψ, continuous_norm.comp ψ.continuous⟩)}, 1, ?_⟩
    rw [Finset.sup_singleton, one_smul]
    refine Seminorm.le_def.mpr fun u ↦ ?_
    rw [Seminorm.comp_apply, LocallyConvex.ProjectiveTensor.seminormFamily_apply]
    change p.val (TensorProduct.lift (contractRightBil ψ) u.toTensorProduct) ≤ _
    simpa only [one_mul] using Seminorm.apply_lift_le_mul_projectiveTensor p.val qψ p.val
      (contractRightBil ψ) (C := 1)
      (fun x y ↦ by simp [contractRightBil, qψ, map_smul_eq_mul, mul_comm]) u.toTensorProduct
  exact (ContinuousLinearMap.mk f₀ hcont₀).fromCompletion

private theorem tensorContractRight_tmul [IsFrechetSpace 𝕜 E] (ψ : StrongDual 𝕜 F)
    (x : E) (y : F) :
    tensorContractRight ψ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) = ψ y • x := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (‹IsFrechetSpace 𝕜 E›).completeSpace
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
  simp [tensorContractRight, contractRightBil, LocallyConvex.CompletedProjectiveTensor.tmul_apply,
    ContinuousLinearMap.fromCompletion_apply_coe]

private theorem apply_tensorContractLeft_eq [IsFrechetSpace 𝕜 E] [IsFrechetSpace 𝕜 F]
    (φ : StrongDual 𝕜 E) (ψ : StrongDual 𝕜 F)
    (z : LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :
    ψ (tensorContractLeft φ z) = φ (tensorContractRight ψ z) := by
  have h : ψ.comp (tensorContractLeft φ) = φ.comp (tensorContractRight ψ) := by
    refine LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ ?_
    change ψ (tensorContractLeft φ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)) =
      φ (tensorContractRight ψ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y))
    rw [tensorContractLeft_tmul, tensorContractRight_tmul, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, mul_comm]
  exact DFunLike.congr_fun h z

private theorem seminorm_tensorContractLeft_le [IsFrechetSpace 𝕜 F]
    {p : Seminorm 𝕜 E} {r : Seminorm 𝕜 F}
    (hp : Continuous p) (hr : Continuous r) {φ : StrongDual 𝕜 E} {C : ℝ}
    (hφ : ∀ x, ‖φ x‖ ≤ C * p x) (z : LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :
    r (tensorContractLeft φ z) ≤ C * LocallyConvex.CompletedProjectiveTensor.seminorm hp hr z := by
  induction z using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le (hr.comp (tensorContractLeft φ).continuous)
      (continuous_const.mul (LocallyConvex.CompletedProjectiveTensor.continuous_seminorm hp hr))
  | ih u =>
    rw [LocallyConvex.CompletedProjectiveTensor.seminorm_coe]
    obtain ⟨t⟩ := u
    have heq : tensorContractLeft (F := F) φ
        ((⟨t⟩ : LocallyConvex.ProjectiveTensor 𝕜 E F) :
          LocallyConvex.CompletedProjectiveTensor 𝕜 E F) =
        TensorProduct.lift (contractLeftBil φ) t := by
      have := (‹IsFrechetSpace 𝕜 F›).isUniformAddGroup
      have := (‹IsFrechetSpace 𝕜 F›).t2Space
      have := (‹IsFrechetSpace 𝕜 F›).completeSpace
      have := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
      have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
      simp [tensorContractLeft, ContinuousLinearMap.fromCompletion_apply_coe]
    rw [heq]
    refine Seminorm.apply_lift_le_mul_projectiveTensor p r r (contractLeftBil φ) (fun x y ↦ ?_) t
    change r (φ x • y) ≤ C * p x * r y
    rw [map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hφ x) (apply_nonneg r y)

private theorem seminorm_tensorContractRight_le [IsFrechetSpace 𝕜 E]
    {p : Seminorm 𝕜 E} {r : Seminorm 𝕜 F}
    (hp : Continuous p) (hr : Continuous r) {ψ : StrongDual 𝕜 F} {C : ℝ}
    (hψ : ∀ y, ‖ψ y‖ ≤ C * r y) (z : LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :
    p (tensorContractRight ψ z) ≤
      C * LocallyConvex.CompletedProjectiveTensor.seminorm hp hr z := by
  induction z using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le (hp.comp (tensorContractRight ψ).continuous)
      (continuous_const.mul (LocallyConvex.CompletedProjectiveTensor.continuous_seminorm hp hr))
  | ih u =>
    rw [LocallyConvex.CompletedProjectiveTensor.seminorm_coe]
    obtain ⟨t⟩ := u
    have heq : tensorContractRight (E := E) ψ
        ((⟨t⟩ : LocallyConvex.ProjectiveTensor 𝕜 E F) :
          LocallyConvex.CompletedProjectiveTensor 𝕜 E F) =
        TensorProduct.lift (contractRightBil ψ) t := by
      have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
      have := (‹IsFrechetSpace 𝕜 E›).t2Space
      have := (‹IsFrechetSpace 𝕜 E›).completeSpace
      have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
      have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
      simp [tensorContractRight, ContinuousLinearMap.fromCompletion_apply_coe]
    rw [heq]
    refine Seminorm.apply_lift_le_mul_projectiveTensor p r p (contractRightBil ψ) (fun x y ↦ ?_) t
    change p (ψ y • x) ≤ C * p x * r y
    rw [map_smul_eq_mul]
    calc ‖ψ y‖ * p x ≤ (C * r y) * p x := mul_le_mul_of_nonneg_right (hψ y) (apply_nonneg p x)
      _ = C * p x * r y := by ring

private theorem tensorContractRight_add [IsFrechetSpace 𝕜 E] (ψ₁ ψ₂ : StrongDual 𝕜 F)
    (z : LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :
    tensorContractRight (E := E) (ψ₁ + ψ₂) z =
      tensorContractRight ψ₁ z + tensorContractRight ψ₂ z := by
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have h : tensorContractRight (E := E) (ψ₁ + ψ₂) =
      tensorContractRight (E := E) ψ₁ + tensorContractRight (E := E) ψ₂ := by
    refine LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ ?_
    change tensorContractRight (ψ₁ + ψ₂) (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      tensorContractRight ψ₁ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) +
        tensorContractRight ψ₂ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)
    rw [tensorContractRight_tmul, tensorContractRight_tmul, tensorContractRight_tmul,
      add_apply, add_smul]
  exact DFunLike.congr_fun h z

private theorem tensorContractRight_smul [IsFrechetSpace 𝕜 E] (c : 𝕜) (ψ : StrongDual 𝕜 F)
    (z : LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :
    tensorContractRight (E := E) (c • ψ) z = c • tensorContractRight ψ z := by
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have h : tensorContractRight (E := E) (c • ψ) = c • tensorContractRight (E := E) ψ := by
    refine LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ ?_
    change tensorContractRight (c • ψ) (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      c • tensorContractRight ψ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)
    rw [tensorContractRight_tmul, tensorContractRight_tmul, smul_apply, smul_eq_mul, mul_smul]
  exact DFunLike.congr_fun h z

/-- Hahn–Banach norm attainment for a continuous seminorm `p` on a Fréchet space `E`. -/
private theorem exists_strongDual_norm_le_seminorm_apply_eq [IsFrechetSpace 𝕜 E]
    {p : Seminorm 𝕜 E} (hp : Continuous p) (x : E) :
    ∃ φ : StrongDual 𝕜 E, (∀ u, ‖φ u‖ ≤ p u) ∧ φ x = (p x : 𝕜) := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' 𝕜 (p.toLocalCompletion x)
  let φ : StrongDual 𝕜 E :=
    ⟨g.toLinearMap.comp p.toLocalCompletion, g.continuous.comp (p.continuous_toLocalCompletion hp)⟩
  refine ⟨φ, fun u ↦ ?_, by simpa [φ, Seminorm.norm_toLocalCompletion] using hgx⟩
  calc ‖φ u‖ = ‖g (p.toLocalCompletion u)‖ := rfl
    _ ≤ ‖g‖ * ‖p.toLocalCompletion u‖ := g.le_opNorm _
    _ ≤ 1 * p u := by rw [Seminorm.norm_toLocalCompletion]; gcongr
    _ = p u := one_mul _

end DualityOperators

/-! ### Step 3: Weighted Hilbert spaces `E_ω` embedded as closed subspaces of `ℓ²(ℕ, H_k)` -/

section WeightedHilbertSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Submodule of `lp (fun k ↦ (h k).LocalCompletion) 2` of weighted diagonal images
`k ↦ (ω k : 𝕜) • (h k).toLocalCompletion x`. -/
private noncomputable def weightedHilbertSubmodule (h : ℕ → Seminorm 𝕜 E) (ω : ℕ → ℝ) :
    Submodule 𝕜 (lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) where
  carrier := {u | ∃ x : E, ∀ k : ℕ, u k = (ω k : 𝕜) • (h k).toLocalCompletion x}
  add_mem' := by
    rintro u v ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, fun k ↦ by
      simp only [FunLike.coe_add, Pi.add_apply, hx k, hy k, map_add, smul_add]⟩
  zero_mem' := ⟨0, fun k ↦ by simp⟩
  smul_mem' := by
    rintro c u ⟨x, hx⟩
    exact ⟨c • x, fun k ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, hx k, map_smul]; rw [smul_comm]⟩

/-- Construct an element of `weightedHilbertSubmodule h ω` from `x : E` whenever
`∑' k, (ω k * h k x)^2` converges. -/
private noncomputable def mkWeightedHilbert (h : ℕ → Seminorm 𝕜 E)
    {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    (x : E) (hx : Summable fun k : ℕ ↦ (ω k * h k x) ^ 2) :
    weightedHilbertSubmodule h ω :=
  ⟨⟨fun k ↦ (ω k : 𝕜) • (h k).toLocalCompletion x, by
    rw [memℓp_gen_iff (by norm_num)]
    exact hx.congr fun k ↦ by simp [norm_smul, abs_of_pos (hω k)]⟩, ⟨x, fun _ ↦ rfl⟩⟩

private theorem norm_sq_mkWeightedHilbert (h : ℕ → Seminorm 𝕜 E)
    {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    (x : E) (hx : Summable fun k : ℕ ↦ (ω k * h k x) ^ 2) :
    ‖mkWeightedHilbert h hω x hx‖ ^ 2 = ∑' k : ℕ, (ω k * h k x) ^ 2 := by
  change ‖(mkWeightedHilbert h hω x hx : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)‖ ^ 2 = _
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (mkWeightedHilbert h hω x hx : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  rw [hlp]; exact tsum_congr fun k ↦ by simp [mkWeightedHilbert, norm_smul, abs_of_pos (hω k)]

section WeightedHilbertFrechet

variable [UniformSpace E] [IsFrechetSpace 𝕜 E]

private theorem isClosed_weightedHilbertSubmodule
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k) :
    IsClosed (weightedHilbertSubmodule h ω : Set (lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)) := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (‹IsFrechetSpace 𝕜 E›).completeSpace
  rw [← isSeqClosed_iff_isClosed]
  intro u u₀ hu hlim
  choose x hx using hu
  have hx_cauchy : CauchySeq x := by
    have hbasis : (𝓤 E).HasBasis (fun sr : Finset ℕ × ℝ ↦ 0 < sr.2)
        (fun sr ↦ {ab : E × E | ab.2 - ab.1 ∈ (sr.1.sup h).ball 0 sr.2}) := by
      rw [uniformity_eq_comap_nhds_zero E]; exact h_ws.hasBasis_zero_ball.comap _
    rw [hbasis.cauchySeq_iff]
    rintro ⟨s, ε⟩ hε
    have hc := Metric.cauchySeq_iff.mp hlim.cauchySeq
    have hstep : ∀ k ∈ s, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, h k (x n - x m) < ε := fun k _ ↦ by
      obtain ⟨N, hN⟩ := hc (ω k * ε) (mul_pos (hω k) hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hcoord := (lp.norm_apply_le_norm (by norm_num) (u n - u m) k).trans_lt
        (by simpa [dist_eq_norm] using hN n hn m hm)
      have hsub : (u n - u m) k = (ω k : 𝕜) • (h k).toLocalCompletion (x n - x m) := by
        simp only [FunLike.coe_sub, Pi.sub_apply, hx n k, hx m k, map_sub, smul_sub]
      rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos (hω k),
        Seminorm.norm_toLocalCompletion] at hcoord
      exact lt_of_mul_lt_mul_left hcoord (hω k).le
    choose N hN using hstep
    refine ⟨s.attach.sup (fun k ↦ N k.val k.property), fun m hm n hn ↦ ?_⟩
    change x n - x m ∈ (s.sup h).ball 0 ε
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hε fun k hk ↦ ?_
    have hNk : N k hk ≤ s.attach.sup (fun j ↦ N j.val j.property) :=
      Finset.le_sup (f := fun j : {j // j ∈ s} ↦ N j.val j.property) (Finset.mem_attach s ⟨k, hk⟩)
    exact hN k hk m (hNk.trans hm) n (hNk.trans hn)
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  refine ⟨x₀, fun k ↦ ?_⟩
  have h1 : Tendsto (fun n ↦ u n k) atTop (𝓝 (u₀ k)) :=
    ((lp.evalCLM 𝕜 (fun k : ℕ ↦ (h k).LocalCompletion) (p := 2) k).continuous.tendsto u₀).comp hlim
  have h2 : Tendsto (fun n ↦ (ω k : 𝕜) • (h k).toLocalCompletion (x n)) atTop
      (𝓝 ((ω k : 𝕜) • (h k).toLocalCompletion x₀)) :=
    (((continuous_const_smul (ω k : 𝕜)).comp
      ((h k).continuous_toLocalCompletion (h_ws.continuous_seminorm k))).tendsto x₀).comp hx₀
  rw [show (fun n ↦ u n k) = fun n ↦ (ω k : 𝕜) • (h k).toLocalCompletion (x n)
    from funext fun n ↦ hx n k] at h1
  exact tendsto_nhds_unique h1 h2

private theorem weightedHilbertSubmodule_val_unique
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    {u : weightedHilbertSubmodule h ω} {x₁ x₂ : E}
    (h₁ : ∀ k, (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k =
      (ω k : 𝕜) • (h k).toLocalCompletion x₁)
    (h₂ : ∀ k, (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k =
      (ω k : 𝕜) • (h k).toLocalCompletion x₂) : x₁ = x₂ := by
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have hzero : ∀ k, h k (x₁ - x₂) = 0 := fun k ↦ by
    have hω_ne : (ω k : 𝕜) ≠ 0 := by exact_mod_cast (hω k).ne'
    have hlc := smul_right_injective _ hω_ne ((h₁ k).symm.trans (h₂ k))
    rw [← Seminorm.norm_toLocalCompletion, map_sub, hlc, sub_self, norm_zero]
  apply eq_of_sub_eq_zero; by_contra hne
  obtain ⟨⟨s, r⟩, hr, hsub⟩ := h_ws.hasBasis_zero_ball.mem_iff.mp
    (isClosed_singleton.isOpen_compl.mem_nhds (by simp [Ne.symm hne] : (0 : E) ∈ ({x₁ - x₂}ᶜ)))
  refine hsub ?_ rfl
  rw [Seminorm.mem_ball_zero]
  exact Seminorm.finset_sup_apply_lt hr fun k _ ↦ by simpa [hzero k] using hr

/-- Canonical `𝕜`-linear map extracting the underlying element of `E` from
`weightedHilbertSubmodule h ω`. -/
private noncomputable def weightedHilbertToE
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k) :
    weightedHilbertSubmodule h ω →ₗ[𝕜] E where
  toFun u := u.property.choose
  map_add' u v :=
    weightedHilbertSubmodule_val_unique h_ws hω (u := u + v) (u + v).property.choose_spec fun k ↦ by
      simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply, u.property.choose_spec k,
        v.property.choose_spec k, map_add, smul_add]
  map_smul' c u :=
    weightedHilbertSubmodule_val_unique h_ws hω (u := c • u) (c • u).property.choose_spec fun k ↦ by
      simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, u.property.choose_spec k,
        map_smul, RingHom.id_apply]
      rw [smul_comm]

private theorem weightedHilbertToE_spec
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    (u : weightedHilbertSubmodule h ω) (k : ℕ) :
    (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k =
      (ω k : 𝕜) • (h k).toLocalCompletion (weightedHilbertToE h_ws hω u) :=
  u.property.choose_spec k

private theorem seminorm_weightedHilbertToE_le
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    (u : weightedHilbertSubmodule h ω) (k : ℕ) :
    h k (weightedHilbertToE h_ws hω u) ≤ (ω k)⁻¹ * ‖u‖ := by
  have h1 : ‖(u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k‖ ≤ ‖u‖ :=
    lp.norm_apply_le_norm (by norm_num) (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k
  rw [weightedHilbertToE_spec h_ws hω u k, norm_smul, RCLike.norm_ofReal,
    abs_of_pos (hω k), Seminorm.norm_toLocalCompletion] at h1
  exact (le_inv_mul_iff₀ (hω k)).mpr h1

private theorem isVonNBounded_weightedHilbertToE_closedBall
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k) :
    IsVonNBounded 𝕜
      (weightedHilbertToE h_ws hω '' Metric.closedBall (0 : weightedHilbertSubmodule h ω) 1) := by
  rw [h_ws.isVonNBounded_iff_seminorm_bddAbove]
  intro k; refine ⟨(ω k)⁻¹, ?_⟩
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  exact (seminorm_weightedHilbertToE_le h_ws hω u k).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr (hω k).le))

private theorem weightedHilbertToE_mkWeightedHilbert
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    (x : E) (hx : Summable fun k : ℕ ↦ (ω k * h k x) ^ 2) :
    weightedHilbertToE h_ws hω (mkWeightedHilbert h hω x hx) = x :=
  weightedHilbertSubmodule_val_unique h_ws hω (weightedHilbertToE_spec h_ws hω _) (fun _ ↦ rfl)

/-- Contractive inclusion `E_{ω₁} →L[𝕜] E_{ω₂}` whenever `0 < ω₂ k ≤ ω₁ k`. -/
private noncomputable def weightedHilbertIncl
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h)
    {ω₁ ω₂ : ℕ → ℝ} (hω₁ : ∀ k, 0 < ω₁ k) (hω₂ : ∀ k, 0 < ω₂ k) (hle : ∀ k, ω₂ k ≤ ω₁ k) :
    weightedHilbertSubmodule h ω₁ →L[𝕜] weightedHilbertSubmodule h ω₂ := by
  have hcoord : ∀ (u : weightedHilbertSubmodule h ω₁) (k : ℕ),
      (ω₂ k * h k (weightedHilbertToE h_ws hω₁ u)) ^ 2 ≤
        ‖(u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k‖ ^ 2 := fun u k ↦ by
    rw [weightedHilbertToE_spec h_ws hω₁ u k, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (hω₁ k), Seminorm.norm_toLocalCompletion]
    exact pow_le_pow_left₀ (mul_nonneg (hω₂ k).le (apply_nonneg _ _))
      (mul_le_mul_of_nonneg_right (hle k) (apply_nonneg _ _)) 2
  have hu_sum : ∀ u : weightedHilbertSubmodule h ω₁,
      Summable fun k : ℕ ↦ ‖(u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k‖ ^ 2 := fun u ↦ by
    have h2 := lp.memℓp (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)
    rw [memℓp_gen_iff (by norm_num)] at h2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h2
  have hmem : ∀ u : weightedHilbertSubmodule h ω₁,
      Summable fun k : ℕ ↦ (ω₂ k * h k (weightedHilbertToE h_ws hω₁ u)) ^ 2 := fun u ↦
    (hu_sum u).of_nonneg_of_le (fun _ ↦ by positivity) (hcoord u)
  let f : weightedHilbertSubmodule h ω₁ →ₗ[𝕜] weightedHilbertSubmodule h ω₂ :=
    { toFun := fun u ↦ mkWeightedHilbert h hω₂ (weightedHilbertToE h_ws hω₁ u) (hmem u)
      map_add' := fun u v ↦ by
        apply Subtype.ext; apply lp.ext; funext k
        change (ω₂ k : 𝕜) • (h k).toLocalCompletion (weightedHilbertToE h_ws hω₁ (u + v)) =
          (ω₂ k : 𝕜) • (h k).toLocalCompletion (weightedHilbertToE h_ws hω₁ u) +
            (ω₂ k : 𝕜) • (h k).toLocalCompletion (weightedHilbertToE h_ws hω₁ v)
        rw [map_add, map_add, smul_add]
      map_smul' := fun c u ↦ by
        apply Subtype.ext; apply lp.ext; funext k
        change (ω₂ k : 𝕜) • (h k).toLocalCompletion (weightedHilbertToE h_ws hω₁ (c • u)) =
          c • ((ω₂ k : 𝕜) • (h k).toLocalCompletion (weightedHilbertToE h_ws hω₁ u))
        rw [map_smul, map_smul, smul_comm] }
  refine f.mkContinuous 1 fun u ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖mkWeightedHilbert h hω₂ (weightedHilbertToE h_ws hω₁ u) (hmem u)‖ ^ 2 ≤ ‖u‖ ^ 2
  rw [norm_sq_mkWeightedHilbert]
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  rw [show ‖u‖ ^ 2 = ∑' k : ℕ, ‖(u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k‖ ^ 2 from hlp]
  exact (hmem u).tsum_le_tsum (hcoord u) (hu_sum u)

private theorem weightedHilbertToE_incl
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h)
    {ω₁ ω₂ : ℕ → ℝ} (hω₁ : ∀ k, 0 < ω₁ k) (hω₂ : ∀ k, 0 < ω₂ k) (hle : ∀ k, ω₂ k ≤ ω₁ k)
    (u : weightedHilbertSubmodule h ω₁) :
    weightedHilbertToE h_ws hω₂ (weightedHilbertIncl h_ws hω₁ hω₂ hle u) =
      weightedHilbertToE h_ws hω₁ u :=
  weightedHilbertSubmodule_val_unique h_ws hω₂ (weightedHilbertToE_spec h_ws hω₂ _) fun _ ↦ rfl

private theorem norm_sq_weightedHilbertIncl
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h)
    {ω₁ ω₂ : ℕ → ℝ} (hω₁ : ∀ k, 0 < ω₁ k) (hω₂ : ∀ k, 0 < ω₂ k) (hle : ∀ k, ω₂ k ≤ ω₁ k)
    (u : weightedHilbertSubmodule h ω₁) :
    ‖weightedHilbertIncl h_ws hω₁ hω₂ hle u‖ ^ 2 =
      ∑' k : ℕ, (ω₂ k * h k (weightedHilbertToE h_ws hω₁ u)) ^ 2 := by
  change ‖(weightedHilbertIncl h_ws hω₁ hω₂ hle u :
    lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)‖ ^ 2 = _
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (weightedHilbertIncl h_ws hω₁ hω₂ hle u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  rw [hlp]; refine tsum_congr fun k ↦ ?_
  have hspec := weightedHilbertToE_spec h_ws hω₂ (weightedHilbertIncl h_ws hω₁ hω₂ hle u) k
  rw [weightedHilbertToE_incl] at hspec
  rw [hspec, norm_smul, RCLike.norm_ofReal, abs_of_pos (hω₂ k), Seminorm.norm_toLocalCompletion]

/-- **Hilbert–Schmidt weight-shrinking lemma**: given nuclear consecutive linking maps
`J_{h_k, h_{k+1}}` and any positive weight sequence `ω`, there exists `0 < ω' ≤ ω` such that the
inclusion `E_ω →L[𝕜] E_{ω'}` has finite Hilbert–Schmidt energy. -/
private theorem exists_shrunk_weight_hilbertSchmidt
    {h : ℕ → Seminorm 𝕜 E} {h_mono : Monotone h}
    (h_ws : WithSeminorms h) (hh : ∀ k, (h k).IsHilbert)
    (h_nuc : ∀ k, Seminorm.localLinkingOfLe (h_mono (Nat.le_succ k)) ∈
      TauCeti.nuclearOperators 𝕜 (h (k + 1)).LocalCompletion (h k).LocalCompletion)
    {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k) :
    ∃ (ω' : ℕ → ℝ) (hω' : ∀ k, 0 < ω' k) (hle : ∀ k, ω' k ≤ ω k),
      let _ : ∀ k, InnerProductSpace 𝕜 (h k).LocalCompletion :=
        fun k ↦ Seminorm.LocalCompletion.innerProductSpace (hh k)
      ∀ {ι : Type*} (b : HilbertBasis ι 𝕜 (weightedHilbertSubmodule h ω)),
        (weightedHilbertIncl h_ws hω hω' hle).hilbertSchmidtEnergy b ≠ ∞ := by
  let _ : ∀ k, InnerProductSpace 𝕜 (h k).LocalCompletion :=
    fun k ↦ Seminorm.LocalCompletion.innerProductSpace (hh k)
  have : CompleteSpace (weightedHilbertSubmodule h ω) :=
    (isClosed_weightedHilbertSubmodule h_ws hω).completeSpace_coe
  obtain ⟨w, b₀, -⟩ := exists_hilbertBasis 𝕜 (weightedHilbertSubmodule h ω)
  let L : ∀ k, weightedHilbertSubmodule h ω →L[𝕜] (h k).LocalCompletion := fun k ↦
    ((h k).toLocalCompletion.comp (weightedHilbertToE h_ws hω)).mkContinuous (ω k)⁻¹ fun u ↦ by
      simpa [Seminorm.norm_toLocalCompletion] using seminorm_weightedHilbertToE_le h_ws hω u k
  have hL_hs : ∀ k : ℕ, (L k).hilbertSchmidtEnergy b₀ ≠ ∞ := fun k ↦ by
    have hfac : L k = (Seminorm.localLinkingOfLe (h_mono (Nat.le_succ k))).comp (L (k + 1)) := by
      ext u; simp [L]
    rw [hfac]
    exact hilbertSchmidtEnergy_ne_top_of_mem_nuclearOperators
      (TauCeti.comp_right_mem_nuclearOperators (h_nuc k) (L (k + 1))) b₀
  have hS_sum : ∀ k : ℕ, Summable fun γ : w ↦ h k (weightedHilbertToE h_ws hω (b₀ γ)) ^ 2 :=
    fun k ↦ ((ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable (L k) b₀).mp
      (hL_hs k)).congr fun γ ↦ by simp [L, Seminorm.norm_toLocalCompletion]
  let S : ℕ → ℝ := fun k ↦ ∑' γ : w, h k (weightedHilbertToE h_ws hω (b₀ γ)) ^ 2
  have hS_nonneg : ∀ k, 0 ≤ S k := fun k ↦ tsum_nonneg fun _ ↦ by positivity
  let ω' : ℕ → ℝ := fun k ↦ min (ω k) ((1 / 2 : ℝ) ^ (k + 1) / Real.sqrt (S k + 1))
  have hω' : ∀ k, 0 < ω' k := fun k ↦
    lt_min (hω k) (div_pos (by positivity) (Real.sqrt_pos.mpr (by linarith [hS_nonneg k])))
  have hle : ∀ k, ω' k ≤ ω k := fun k ↦ min_le_left _ _
  have : CompleteSpace (weightedHilbertSubmodule h ω') :=
    (isClosed_weightedHilbertSubmodule h_ws hω').completeSpace_coe
  refine ⟨ω', hω', hle, fun {ι} b ↦ ?_⟩
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_indep _ b b₀,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  simp_rw [norm_sq_weightedHilbertIncl]
  have hrow_sum : ∀ k : ℕ, Summable fun γ : w ↦
      (ω' k * h k (weightedHilbertToE h_ws hω (b₀ γ))) ^ 2 := fun k ↦
    ((hS_sum k).mul_left (ω' k ^ 2)).congr fun γ ↦ by ring
  have houter : Summable fun k : ℕ ↦
      ∑' γ : w, (ω' k * h k (weightedHilbertToE h_ws hω (b₀ γ))) ^ 2 := by
    refine (summable_geometric_two.mul_left (1 / 2 : ℝ)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun k ↦ ?_
    have hts : ∑' γ : w, (ω' k * h k (weightedHilbertToE h_ws hω (b₀ γ))) ^ 2 = ω' k ^ 2 * S k := by
      simp_rw [mul_pow, tsum_mul_left]; rfl
    rw [hts]
    have hsq : ω' k ^ 2 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 / (S k + 1) := by
      have h1 := pow_le_pow_left₀ (hω' k).le (min_le_right _ _) 2
      rwa [div_pow, Real.sq_sqrt (by linarith [hS_nonneg k])] at h1
    have hS_div : S k / (S k + 1) ≤ 1 := by rw [div_le_one (by linarith [hS_nonneg k])]; linarith
    calc ω' k ^ 2 * S k ≤ (((1 / 2 : ℝ) ^ (k + 1)) ^ 2 / (S k + 1)) * S k :=
          mul_le_mul_of_nonneg_right hsq (hS_nonneg k)
      _ = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 * (S k / (S k + 1)) := by ring
      _ ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hS_div (by positivity)
      _ = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := mul_one _
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := half_pow_succ_sq_le k
  have hprod : Summable fun p : ℕ × w ↦
      (ω' p.1 * h p.1 (weightedHilbertToE h_ws hω (b₀ p.2))) ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨hrow_sum, houter⟩
  exact ((summable_prod_of_nonneg fun p : w × ℕ ↦ sq_nonneg _).mp
    (hprod.comp_injective (Equiv.prodComm w ℕ).injective)).2

end WeightedHilbertFrechet

end WeightedHilbertSpace

/-! ### Step 4: Jarchow bounded-set factorization -/

section JarchowBoundedFactorization

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F]

omit [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E] [IsFrechetSpace 𝕜 F] in
/-- Monotonicity of diagonal completed projective seminorms `seminorm (h k) (r k)`. -/
theorem completedProjectiveTensor_seminorm_monotone {h : ℕ → Seminorm 𝕜 E} {r : ℕ → Seminorm 𝕜 F}
    (h_ws : WithSeminorms h) (r_ws : WithSeminorms r)
    (h_mono : Monotone h) (r_mono : Monotone r) :
    Monotone fun k ↦ LocallyConvex.CompletedProjectiveTensor.seminorm
      (h_ws.continuous_seminorm k) (r_ws.continuous_seminorm k) := by
  intro k l hkl u
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le (LocallyConvex.CompletedProjectiveTensor.continuous_seminorm _ _)
      (LocallyConvex.CompletedProjectiveTensor.continuous_seminorm _ _)
  | ih a =>
    simp only [LocallyConvex.CompletedProjectiveTensor.seminorm_coe]
    exact Seminorm.projectiveTensor_mono (h_mono hkl) (r_mono hkl) a.toTensorProduct

omit [IsNuclearSpace 𝕜 E] in
/-- Curried slice `x ↦ (y ↦ B' (tmul x y))` of a continuous functional `B'` on
`CompletedProjectiveTensor 𝕜 E F`. -/
private noncomputable def dualBilinearSlice
    (B' : StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F)) :
    E →ₗ[𝕜] StrongDual 𝕜 F := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 F›).isUniformAddGroup
  exact
    { toFun := fun x ↦
        ⟨B'.toLinearMap.comp (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x),
          B'.continuous.comp ((UniformSpace.Completion.continuous_coe _).comp
            (LocallyConvex.ProjectiveTensor.continuous_tmul_right x))⟩
      map_add' := fun _ _ ↦ by ext y; simp [map_add]
      map_smul' := fun _ _ ↦ by ext y; simp [map_smul] }

omit [IsNuclearSpace 𝕜 E] in
/-- **Step 4a**: Every continuous linear functional `B'` on `CompletedProjectiveTensor 𝕜 E F`
bounded by `KB * seminorm (h k₀) (r k₀)` admits a nuclear-induced series representation
`B' u = ∑' n, φn n (tensorContractRight (ψn n) u)`. -/
private theorem exists_series_of_bound_completedProjectiveTensor
    {h : ℕ → Seminorm 𝕜 E} {h_mono : Monotone h} (h_ws : WithSeminorms h)
    {r : ℕ → Seminorm 𝕜 F} (r_mono : Monotone r) (r_ws : WithSeminorms r)
    (h_nuc : ∀ k, Seminorm.localLinkingOfLe (h_mono (Nat.le_succ k)) ∈
      TauCeti.nuclearOperators 𝕜 (h (k + 1)).LocalCompletion (h k).LocalCompletion)
    {B' : StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F)}
    {k₀ : ℕ} {KB : ℝ} (hKB : 0 ≤ KB)
    (hB'_le : ∀ u, ‖B' u‖ ≤ KB * LocallyConvex.CompletedProjectiveTensor.seminorm
      (h_ws.continuous_seminorm k₀) (r_ws.continuous_seminorm k₀) u) :
    ∃ (φn : ℕ → StrongDual 𝕜 E) (ψn : ℕ → StrongDual 𝕜 F) (c₁ c₂ : ℕ → ℝ),
      (∀ n, 0 ≤ c₁ n) ∧ (∀ n, 0 ≤ c₂ n) ∧ Summable (fun n ↦ c₁ n * c₂ n) ∧
      (∀ n x, ‖φn n x‖ ≤ c₁ n * h (k₀ + 1) x) ∧
      (∀ n y, ‖ψn n y‖ ≤ (KB * c₂ n) * r k₀ y) ∧
      (∀ u, HasSum (fun n ↦ φn n (tensorContractRight (ψn n) u)) (B' u)) := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (‹IsFrechetSpace 𝕜 F›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 F›).t2Space
  let s : ℕ → Seminorm 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) := fun k ↦
    LocallyConvex.CompletedProjectiveTensor.seminorm
      (h_ws.continuous_seminorm k) (r_ws.continuous_seminorm k)
  have s_ws : WithSeminorms s := h_ws.completedProjectiveTensor_monotone r_ws h_mono r_mono
  let T_B := dualBilinearSlice B'
  have hTB_bound : ∀ (x : E) (y : F), ‖T_B x y‖ ≤ KB * h k₀ x * r k₀ y := fun x y ↦ by
    calc ‖T_B x y‖ = ‖B' (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)‖ := rfl
      _ ≤ KB * s k₀ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) := hB'_le _
      _ = KB * (h k₀ x * r k₀ y) := by rw [LocallyConvex.CompletedProjectiveTensor.seminorm_tmul]
      _ = KB * h k₀ x * r k₀ y := by ring
  let B_loc_lin : E →ₗ[𝕜] StrongDual 𝕜 (r k₀).LocalCompletion :=
    { toFun := fun x ↦ (r k₀).localCompletionLift (T_B x).toLinearMap (KB * h k₀ x) (hTB_bound x)
      map_add' := fun _ _ ↦ ((r k₀).localCompletionLift_unique _ _ _ fun y ↦ by
        simp only [add_apply, Seminorm.localCompletionLift_apply_toLocalCompletion, map_add]
        rfl).symm
      map_smul' := fun _ _ ↦ ((r k₀).localCompletionLift_unique _ _ _ fun y ↦ by
        simp only [smul_apply, Seminorm.localCompletionLift_apply_toLocalCompletion,
          RingHom.id_apply, map_smul]; rfl).symm }
  let B_hat : (h k₀).LocalCompletion →L[𝕜] StrongDual 𝕜 (r k₀).LocalCompletion :=
    (h k₀).localCompletionLift B_loc_lin KB fun x ↦
      (r k₀).norm_localCompletionLift_le (T_B x).toLinearMap (KB * h k₀ x)
        (mul_nonneg hKB (apply_nonneg _ _)) (hTB_bound x)
  have hB_hat_apply : ∀ (x : E) (y : F),
      B_hat ((h k₀).toLocalCompletion x) ((r k₀).toLocalCompletion y) =
        B' (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) := fun x y ↦ by
    change ((h k₀).localCompletionLift B_loc_lin KB _ ((h k₀).toLocalCompletion x))
      ((r k₀).toLocalCompletion y) = _
    rw [Seminorm.localCompletionLift_apply_toLocalCompletion]
    exact (r k₀).localCompletionLift_apply_toLocalCompletion
      (T_B x).toLinearMap (KB * h k₀ x) (hTB_bound x) y
  obtain ⟨fn, yn, hfn_sum, hfn_repr⟩ :=
    TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp (h_nuc k₀)
  let φn : ℕ → StrongDual 𝕜 E := fun n ↦
    ⟨(fn n).toLinearMap.comp (h (k₀ + 1)).toLocalCompletion,
      (fn n).continuous.comp ((h (k₀ + 1)).continuous_toLocalCompletion
        (h_ws.continuous_seminorm (k₀ + 1)))⟩
  let ψn : ℕ → StrongDual 𝕜 F := fun n ↦
    ⟨(B_hat (yn n)).toLinearMap.comp (r k₀).toLocalCompletion,
      (B_hat (yn n)).continuous.comp ((r k₀).continuous_toLocalCompletion
        (r_ws.continuous_seminorm k₀))⟩
  have hφn_bound : ∀ n x, ‖φn n x‖ ≤ ‖fn n‖ * h (k₀ + 1) x := fun n x ↦ by
    change ‖fn n ((h (k₀ + 1)).toLocalCompletion x)‖ ≤ _
    exact ((fn n).le_opNorm ((h (k₀ + 1)).toLocalCompletion x)).trans_eq
      (by rw [Seminorm.norm_toLocalCompletion])
  have hψn_bound : ∀ n y, ‖ψn n y‖ ≤ (KB * ‖yn n‖) * r k₀ y := fun n y ↦ by
    calc ‖ψn n y‖ = ‖B_hat (yn n) ((r k₀).toLocalCompletion y)‖ := rfl
      _ ≤ ‖B_hat (yn n)‖ * ‖(r k₀).toLocalCompletion y‖ := (B_hat (yn n)).le_opNorm _
      _ ≤ (KB * ‖yn n‖) * r k₀ y := by
        rw [Seminorm.norm_toLocalCompletion]
        exact mul_le_mul_of_nonneg_right
          ((h k₀).norm_localCompletionLift_apply_le B_loc_lin KB _ (yn n)) (apply_nonneg (r k₀) y)
  refine ⟨φn, ψn, fun n ↦ ‖fn n‖, fun n ↦ ‖yn n‖, fun _ ↦ norm_nonneg _, fun _ ↦ norm_nonneg _,
    hfn_sum, hφn_bound, hψn_bound, ?_⟩
  have hterm_le : ∀ (u : LocallyConvex.CompletedProjectiveTensor 𝕜 E F) (n : ℕ),
      ‖φn n (tensorContractRight (ψn n) u)‖ ≤
        (KB * s (k₀ + 1) u) * (‖fn n‖ * ‖yn n‖) := fun u n ↦ by
    have h2 := seminorm_tensorContractRight_le (h_ws.continuous_seminorm (k₀ + 1))
      (r_ws.continuous_seminorm (k₀ + 1)) (C := KB * ‖yn n‖)
      (fun y ↦ (hψn_bound n y).trans (mul_le_mul_of_nonneg_left
        (r_mono (Nat.le_succ k₀) y) (by positivity))) u
    calc ‖φn n (tensorContractRight (ψn n) u)‖
        ≤ ‖fn n‖ * h (k₀ + 1) (tensorContractRight (ψn n) u) := hφn_bound n _
      _ ≤ ‖fn n‖ * (KB * ‖yn n‖ * s (k₀ + 1) u) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = (KB * s (k₀ + 1) u) * (‖fn n‖ * ‖yn n‖) := by ring
  have hsum_u : ∀ u, Summable (fun n ↦ φn n (tensorContractRight (ψn n) u)) := fun u ↦
    Summable.of_norm_bounded (hfn_sum.mul_left (KB * s (k₀ + 1) u)) (hterm_le u)
  let Slin : LocallyConvex.CompletedProjectiveTensor 𝕜 E F →ₗ[𝕜] 𝕜 :=
    { toFun := fun u ↦ ∑' n, φn n (tensorContractRight (ψn n) u)
      map_add' := fun u₁ u₂ ↦ by simp_rw [map_add]; exact (hsum_u u₁).tsum_add (hsum_u u₂)
      map_smul' := fun c u ↦ by
        simp_rw [map_smul, smul_eq_mul, RingHom.id_apply]; exact tsum_mul_left }
  have hSlin_cont : Continuous Slin := by
    refine WithSeminorms.continuous_of_isBounded s_ws (norm_withSeminorms 𝕜 𝕜) Slin fun _ ↦ ?_
    let C₀ : ℝ≥0 := ⟨KB * ∑' n, ‖fn n‖ * ‖yn n‖,
      mul_nonneg hKB (tsum_nonneg fun _ ↦ by positivity)⟩
    refine ⟨{k₀ + 1}, C₀, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, Seminorm.comp_apply, coe_normSeminorm, smul_apply,
      NNReal.smul_def, smul_eq_mul]
    calc ‖Slin u‖ ≤ ∑' n, ‖φn n (tensorContractRight (ψn n) u)‖ :=
          norm_tsum_le_tsum_norm (hsum_u u).norm
      _ ≤ ∑' n, (KB * s (k₀ + 1) u) * (‖fn n‖ * ‖yn n‖) :=
          Summable.tsum_le_tsum (hterm_le u) (hsum_u u).norm
            (hfn_sum.mul_left (KB * s (k₀ + 1) u))
      _ = (C₀ : ℝ) * s (k₀ + 1) u := by
          rw [tsum_mul_left]; change KB * s (k₀ + 1) u * _ = (KB * _) * s (k₀ + 1) u; ring
  have hSclm_eq : (⟨Slin, hSlin_cont⟩ :
      StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F)) = B' := by
    refine LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ ?_
    change ∑' n, φn n (tensorContractRight (ψn n)
      (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)) =
      B' (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)
    have hhas := (B_hat.flip ((r k₀).toLocalCompletion y)).hasSum
      (hfn_repr ((h (k₀ + 1)).toLocalCompletion x))
    have hterm_eq : ∀ n, φn n (tensorContractRight (ψn n)
        (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)) =
        (B_hat.flip ((r k₀).toLocalCompletion y))
          (fn n ((h (k₀ + 1)).toLocalCompletion x) • yn n) := fun n ↦ by
      rw [tensorContractRight_tmul, map_smul, smul_eq_mul, map_smul, smul_eq_mul, mul_comm]; rfl
    simp_rw [hterm_eq]; rw [hhas.tsum_eq]
    change B_hat (Seminorm.localLinkingOfLe (h_mono (Nat.le_succ k₀))
      ((h (k₀ + 1)).toLocalCompletion x)) ((r k₀).toLocalCompletion y) = _
    rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion, hB_hat_apply]
  intro u; rw [← DFunLike.congr_fun hSclm_eq u]; exact (hsum_u u).hasSum

omit [IsNuclearSpace 𝕜 E] in
/-- **Step 4b**: Trace comparison bound `‖B' z‖ ≤ ∑' j, ‖g j‖ * ‖w j‖` when `B'` is bounded by
`1` on `D × Ω₂` and `i_{β, α} : E_β →L[𝕜] E_α` has nuclear series `(g, w)`. -/
private theorem norm_apply_le_of_trace_comparison
    {h : ℕ → Seminorm 𝕜 E} {h_mono : Monotone h} (h_ws : WithSeminorms h)
    (h_hilb : ∀ k, (h k).IsHilbert)
    (h_nuc : ∀ k, Seminorm.localLinkingOfLe (h_mono (Nat.le_succ k)) ∈
      TauCeti.nuclearOperators 𝕜 (h (k + 1)).LocalCompletion (h k).LocalCompletion)
    {r : ℕ → Seminorm 𝕜 F} (r_mono : Monotone r) (r_ws : WithSeminorms r)
    {M β α : ℕ → ℝ} (hM_nonneg : ∀ k, 0 ≤ M k)
    (hβ_def : ∀ k, β k = (1 / 2 : ℝ) ^ (k + 1) / (M k + 1))
    (hβ_pos : ∀ k, 0 < β k) (hα_pos : ∀ k, 0 < α k) (hαβ_le : ∀ k, α k ≤ β k)
    {Ω₂ : Set F} {z : LocallyConvex.CompletedProjectiveTensor 𝕜 E F}
    (hz_M : ∀ k, LocallyConvex.CompletedProjectiveTensor.seminorm
      (h_ws.continuous_seminorm k) (r_ws.continuous_seminorm k) z ≤ M k)
    (hpolar : ∀ ψ ∈ StrongDual.polar 𝕜 Ω₂, ∀ k : ℕ, h k (tensorContractRight ψ z) ≤ M k + 1)
    {g : ℕ → StrongDual 𝕜 (weightedHilbertSubmodule h β)}
    {w : ℕ → weightedHilbertSubmodule h α}
    (hgw_sum : Summable (fun j ↦ ‖g j‖ * ‖w j‖))
    (hgw_repr : ∀ u, HasSum (fun j ↦ g j u • w j)
      (weightedHilbertIncl h_ws hβ_pos hα_pos hαβ_le u))
    {B' : StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F)}
    (hB'_le : ∀ x ∈ weightedHilbertToE h_ws hα_pos '' Metric.closedBall 0 1, ∀ y ∈ Ω₂,
      ‖B' (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)‖ ≤ 1) :
    ‖B' z‖ ≤ ∑' j : ℕ, ‖g j‖ * ‖w j‖ := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (‹IsFrechetSpace 𝕜 E›).completeSpace
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have := (‹IsFrechetSpace 𝕜 F›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 F›).t2Space
  have : CompleteSpace (weightedHilbertSubmodule h α) :=
    (isClosed_weightedHilbertSubmodule h_ws hα_pos).completeSpace_coe
  let s : ℕ → Seminorm 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) := fun k ↦
    LocallyConvex.CompletedProjectiveTensor.seminorm
      (h_ws.continuous_seminorm k) (r_ws.continuous_seminorm k)
  have s_ws : WithSeminorms s := h_ws.completedProjectiveTensor_monotone r_ws h_mono r_mono
  have s_mono : Monotone s := completedProjectiveTensor_seminorm_monotone h_ws r_ws h_mono r_mono
  obtain ⟨t, C_B, -, hCB⟩ := Seminorm.bound_of_continuous s_ws
    ((normSeminorm 𝕜 𝕜).comp B'.toLinearMap) (continuous_norm.comp B'.continuous)
  let k₀ : ℕ := t.sup id
  have hB'_le_s : ∀ u, ‖B' u‖ ≤ (C_B : ℝ) * s k₀ u := fun u ↦
    (hCB u).trans (mul_le_mul_of_nonneg_left
      ((Finset.sup_le fun j hj ↦ s_mono (Finset.le_sup (f := id) hj)) u) C_B.coe_nonneg)
  obtain ⟨φn, ψn, c₁, c₂, hc₁, hc₂, hc_sum, hφn_bound, hψn_bound, hB'_series⟩ :=
    exists_series_of_bound_completedProjectiveTensor h_ws r_mono r_ws h_nuc C_B.coe_nonneg hB'_le_s
  let T_B := dualBilinearSlice B'
  have hgeom_sq : Summable (fun q : ℕ ↦ ((1 / 2 : ℝ) ^ (q + 1)) ^ 2) :=
    (summable_geometric_two.mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ by positivity)
      half_pow_succ_sq_le
  have hgeom_sq_le_one : ∑' q : ℕ, ((1 / 2 : ℝ) ^ (q + 1)) ^ 2 ≤ 1 := by
    calc ∑' q : ℕ, ((1 / 2 : ℝ) ^ (q + 1)) ^ 2
        ≤ ∑' q : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ q :=
          Summable.tsum_le_tsum half_pow_succ_sq_le hgeom_sq
            (summable_geometric_two.mul_left (1 / 2 : ℝ))
      _ = 1 := by rw [tsum_mul_left, tsum_geometric_two]; norm_num
  have hαM_sum : Summable (fun q : ℕ ↦ (α q * M (max q k₀)) ^ 2) := by
    have hC : ∀ q : ℕ, α q * M (max q k₀) ≤ max 1 (M k₀ + 1) * (1 / 2 : ℝ) ^ (q + 1) := fun q ↦ by
      by_cases hqk : k₀ ≤ q
      · rw [max_eq_left hqk]
        have h2 : M q / (M q + 1) ≤ 1 := by rw [div_le_one (by linarith [hM_nonneg q])]; linarith
        calc α q * M q ≤ β q * M q := mul_le_mul_of_nonneg_right (hαβ_le q) (hM_nonneg q)
          _ = (M q / (M q + 1)) * (1 / 2 : ℝ) ^ (q + 1) := by rw [hβ_def q]; ring
          _ ≤ 1 * (1 / 2 : ℝ) ^ (q + 1) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ ≤ max 1 (M k₀ + 1) * (1 / 2 : ℝ) ^ (q + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · rw [max_eq_right (not_le.mp hqk).le]
        have h2 : M k₀ / (M q + 1) ≤ M k₀ + 1 := by
          linarith [div_le_self (hM_nonneg k₀) (by linarith [hM_nonneg q] : (1 : ℝ) ≤ M q + 1)]
        calc α q * M k₀ ≤ β q * M k₀ := mul_le_mul_of_nonneg_right (hαβ_le q) (hM_nonneg k₀)
          _ = (M k₀ / (M q + 1)) * (1 / 2 : ℝ) ^ (q + 1) := by rw [hβ_def q]; ring
          _ ≤ (M k₀ + 1) * (1 / 2 : ℝ) ^ (q + 1) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ ≤ max 1 (M k₀ + 1) * (1 / 2 : ℝ) ^ (q + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    refine (hgeom_sq.mul_left (max 1 (M k₀ + 1) ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity)
      fun q ↦ by
        simpa only [mul_pow] using
          pow_le_pow_left₀ (mul_nonneg (hα_pos q).le (hM_nonneg _)) (hC q) 2
  let Cz : ℝ := Real.sqrt (∑' q : ℕ, (α q * M (max q k₀)) ^ 2)
  have hlift_α_term : ∀ (ψ : StrongDual 𝕜 F) (C : ℝ), 0 ≤ C → (∀ y, ‖ψ y‖ ≤ C * r k₀ y) →
      ∀ q : ℕ, (α q * h q (tensorContractRight ψ z)) ^ 2 ≤ C ^ 2 * (α q * M (max q k₀)) ^ 2 :=
    fun ψ C hC hψ q ↦ by
      have hle2 := seminorm_tensorContractRight_le (h_ws.continuous_seminorm (max q k₀))
        (r_ws.continuous_seminorm (max q k₀))
        (fun y ↦ (hψ y).trans (mul_le_mul_of_nonneg_left (r_mono (le_max_right q k₀) y) hC)) z
      have hle3 : α q * h q (tensorContractRight ψ z) ≤ C * (α q * M (max q k₀)) := by
        have h3 := (h_mono (le_max_left q k₀) _).trans
          (hle2.trans (mul_le_mul_of_nonneg_left (hz_M _) hC))
        calc α q * h q (tensorContractRight ψ z)
            ≤ α q * (C * M (max q k₀)) := mul_le_mul_of_nonneg_left h3 (hα_pos q).le
          _ = C * (α q * M (max q k₀)) := by ring
      simpa only [mul_pow] using
        pow_le_pow_left₀ (mul_nonneg (hα_pos q).le (apply_nonneg (h q) _)) hle3 2
  have hlift_α_sum : ∀ (ψ : StrongDual 𝕜 F) (C : ℝ), 0 ≤ C → (∀ y, ‖ψ y‖ ≤ C * r k₀ y) →
      Summable (fun q : ℕ ↦ (α q * h q (tensorContractRight ψ z)) ^ 2) := fun ψ C hC hψ ↦
    (hαM_sum.mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) (hlift_α_term ψ C hC hψ)
  have hlift_α_norm : ∀ (ψ : StrongDual 𝕜 F) (C : ℝ) (hC : 0 ≤ C) (hψ : ∀ y, ‖ψ y‖ ≤ C * r k₀ y),
      ‖mkWeightedHilbert h hα_pos (tensorContractRight ψ z) (hlift_α_sum ψ C hC hψ)‖ ≤ C * Cz :=
    fun ψ C hC hψ ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg hC (Real.sqrt_nonneg _))
      rw [norm_sq_mkWeightedHilbert, mul_pow,
        Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity), ← tsum_mul_left]
      exact Summable.tsum_le_tsum (hlift_α_term ψ C hC hψ) (hlift_α_sum ψ C hC hψ)
        (hαM_sum.mul_left (C ^ 2))
  have hAz_term : ∀ (u : weightedHilbertSubmodule h α) (q : ℕ),
      (β q * h q (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z)) ^ 2 ≤
        ‖u‖ ^ 2 * ((1 / 2 : ℝ) ^ (q + 1)) ^ 2 := fun u q ↦ by
    have hscale : β q * h q (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z) ≤
        ‖u‖ * (1 / 2 : ℝ) ^ (q + 1) := by
      by_cases hu : u = 0
      · subst hu
        have hcr0 : tensorContractRight (E := E) (0 : StrongDual 𝕜 F) z = 0 := by
          simpa using tensorContractRight_smul (E := E) (0 : 𝕜) (0 : StrongDual 𝕜 F) z
        simp [hcr0]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        let v : weightedHilbertSubmodule h α := ((‖u‖⁻¹ : ℝ) : 𝕜) • u
        have hv_norm : ‖v‖ ≤ 1 := by
          change ‖((‖u‖⁻¹ : ℝ) : 𝕜) • u‖ ≤ 1
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hu_pos),
            inv_mul_cancel₀ hu_pos.ne']
        have hv_pol : T_B (weightedHilbertToE h_ws hα_pos v) ∈ StrongDual.polar 𝕜 Ω₂ :=
          (StrongDual.mem_polar_iff (𝕜 := 𝕜) Ω₂).mpr fun y hy ↦
            hB'_le _ ⟨v, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩ y hy
        have hpb := hpolar _ hv_pol q
        have hcrv : tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos v)) z =
            ((‖u‖⁻¹ : ℝ) : 𝕜) •
              tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z := by
          simp only [v, map_smul, tensorContractRight_smul]
        rw [hcrv, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hu_pos)] at hpb
        have hhq : h q (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z) ≤
            ‖u‖ * (M q + 1) := by
          calc h q (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z)
              = ‖u‖ * (‖u‖⁻¹ *
                  h q (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z)) := by
                field_simp [hu_pos.ne']
            _ ≤ ‖u‖ * (M q + 1) := mul_le_mul_of_nonneg_left hpb hu_pos.le
        calc β q * h q (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z)
            ≤ β q * (‖u‖ * (M q + 1)) := mul_le_mul_of_nonneg_left hhq (hβ_pos q).le
          _ = ‖u‖ * (1 / 2 : ℝ) ^ (q + 1) := by
            have hpos : (M q + 1 : ℝ) ≠ 0 := by linarith [hM_nonneg q]
            rw [hβ_def q]; field_simp [hpos]
    simpa only [mul_pow] using
      pow_le_pow_left₀ (mul_nonneg (hβ_pos q).le (apply_nonneg (h q) _)) hscale 2
  have hAz_sum : ∀ u : weightedHilbertSubmodule h α, Summable (fun q : ℕ ↦
      (β q * h q (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z)) ^ 2) := fun u ↦
    (hgeom_sq.mul_left (‖u‖ ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) (hAz_term u)
  let Az_lin : weightedHilbertSubmodule h α →ₗ[𝕜] weightedHilbertSubmodule h β :=
    { toFun := fun u ↦ mkWeightedHilbert h hβ_pos
        (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z) (hAz_sum u)
      map_add' := fun u₁ u₂ ↦ by
        apply Subtype.ext; apply lp.ext; funext q
        change (β q : 𝕜) • (h q).toLocalCompletion
            (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos (u₁ + u₂))) z) =
          (β q : 𝕜) • (h q).toLocalCompletion
            (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u₁)) z) +
          (β q : 𝕜) • (h q).toLocalCompletion
            (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u₂)) z)
        rw [map_add, map_add, tensorContractRight_add, map_add, smul_add]
      map_smul' := fun c u ↦ by
        apply Subtype.ext; apply lp.ext; funext q
        change (β q : 𝕜) • (h q).toLocalCompletion
            (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos (c • u))) z) =
          c • ((β q : 𝕜) • (h q).toLocalCompletion
            (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z))
        rw [map_smul, map_smul, tensorContractRight_smul, map_smul, smul_comm] }
  let Az : weightedHilbertSubmodule h α →L[𝕜] weightedHilbertSubmodule h β :=
    Az_lin.mkContinuous 1 fun u ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u)
      change ‖mkWeightedHilbert h hβ_pos _ (hAz_sum u)‖ ^ 2 ≤ ‖u‖ ^ 2
      rw [norm_sq_mkWeightedHilbert]
      calc ∑' q : ℕ, (β q *
              h q (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z)) ^ 2
          ≤ ∑' q : ℕ, ‖u‖ ^ 2 * ((1 / 2 : ℝ) ^ (q + 1)) ^ 2 :=
            Summable.tsum_le_tsum (hAz_term u) (hAz_sum u) (hgeom_sq.mul_left (‖u‖ ^ 2))
        _ = ‖u‖ ^ 2 * ∑' q : ℕ, ((1 / 2 : ℝ) ^ (q + 1)) ^ 2 := tsum_mul_left
        _ ≤ ‖u‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hgeom_sq_le_one (sq_nonneg _)
        _ = ‖u‖ ^ 2 := mul_one _
  have hAz_norm : ‖Az‖ ≤ 1 := Az_lin.mkContinuous_norm_le zero_le_one _
  let Kz := (weightedHilbertIncl h_ws hβ_pos hα_pos hαβ_le).comp Az
  have hKz_comp_le : ∀ j, ‖(g j).comp Az‖ ≤ ‖g j‖ := fun j ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hAz_norm (norm_nonneg _)).trans_eq (mul_one _))
  have hKz_sum1 : Summable (fun j ↦ ‖(g j).comp Az‖ * ‖w j‖) :=
    hgw_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
      mul_le_mul_of_nonneg_right (hKz_comp_le j) (norm_nonneg _)
  let phiTilde : ℕ → StrongDual 𝕜 (weightedHilbertSubmodule h α) := fun n ↦
    ((φn n).toLinearMap.comp (weightedHilbertToE h_ws hα_pos)).mkContinuous
      (c₁ n * (α (k₀ + 1))⁻¹) fun u ↦ by
        calc ‖φn n (weightedHilbertToE h_ws hα_pos u)‖
            ≤ c₁ n * h (k₀ + 1) (weightedHilbertToE h_ws hα_pos u) := hφn_bound n _
          _ ≤ c₁ n * ((α (k₀ + 1))⁻¹ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (seminorm_weightedHilbertToE_le h_ws hα_pos u (k₀ + 1))
              (hc₁ n)
          _ = c₁ n * (α (k₀ + 1))⁻¹ * ‖u‖ := by ring
  let vn : ℕ → weightedHilbertSubmodule h α := fun n ↦
    mkWeightedHilbert h hα_pos (tensorContractRight (ψn n) z)
      (hlift_α_sum (ψn n) ((C_B : ℝ) * c₂ n) (mul_nonneg C_B.coe_nonneg (hc₂ n)) (hψn_bound n))
  have hKz_sum2 : Summable (fun n ↦ ‖phiTilde n‖ * ‖vn n‖) := by
    refine (hc_sum.mul_left ((α (k₀ + 1))⁻¹ * ((C_B : ℝ) * Cz))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    have hφ_n : ‖phiTilde n‖ ≤ c₁ n * (α (k₀ + 1))⁻¹ :=
      LinearMap.mkContinuous_norm_le _
        (mul_nonneg (hc₁ n) (inv_nonneg.mpr (hα_pos _).le)) _
    have hv_n : ‖vn n‖ ≤ (C_B : ℝ) * c₂ n * Cz :=
      hlift_α_norm (ψn n) ((C_B : ℝ) * c₂ n) (mul_nonneg C_B.coe_nonneg (hc₂ n)) (hψn_bound n)
    calc ‖phiTilde n‖ * ‖vn n‖ ≤ (c₁ n * (α (k₀ + 1))⁻¹) * ((C_B : ℝ) * c₂ n * Cz) :=
          mul_le_mul hφ_n hv_n (norm_nonneg _)
            (mul_nonneg (hc₁ n) (inv_nonneg.mpr (hα_pos _).le))
      _ = (α (k₀ + 1))⁻¹ * ((C_B : ℝ) * Cz) * (c₁ n * c₂ n) := by ring
  have hKz_repr2 : ∀ u, HasSum (fun n ↦ phiTilde n u • vn n) (Kz u) := fun u ↦ by
    have hsum_term : Summable (fun n ↦ phiTilde n u • vn n) :=
      Summable.of_norm_bounded (hKz_sum2.mul_right ‖u‖) fun n ↦ by
        rw [norm_smul]
        calc ‖phiTilde n u‖ * ‖vn n‖ ≤ (‖phiTilde n‖ * ‖u‖) * ‖vn n‖ :=
              mul_le_mul_of_nonneg_right ((phiTilde n).le_opNorm u) (norm_nonneg _)
          _ = ‖phiTilde n‖ * ‖vn n‖ * ‖u‖ := by ring
    suffices hEq : ∑' n, phiTilde n u • vn n = Kz u by rw [← hEq]; exact hsum_term.hasSum
    apply Subtype.ext; apply lp.ext; funext q
    let eval_q : weightedHilbertSubmodule h α →L[𝕜] (h q).LocalCompletion :=
      (lp.evalCLM 𝕜 (fun k : ℕ ↦ (h k).LocalCompletion) (p := 2) q).comp
        (weightedHilbertSubmodule h α).subtypeL
    have heval_sum := eval_q.hasSum hsum_term.hasSum
    refine eq_of_sub_eq_zero ?_
    by_contra hne0
    obtain ⟨χ, -, hχ_eq⟩ := exists_dual_vector'' 𝕜
      (eval_q (∑' n, phiTilde n u • vn n) - eval_q (Kz u))
    have hχ_lhs := χ.hasSum heval_sum
    let φq : StrongDual 𝕜 E :=
      ⟨χ.toLinearMap.comp ((α q : 𝕜) • (h q).toLocalCompletion),
        χ.continuous.comp ((continuous_const_smul (α q : 𝕜)).comp
          ((h q).continuous_toLocalCompletion (h_ws.continuous_seminorm q)))⟩
    have hterm_χ : ∀ n, χ (eval_q (phiTilde n u • vn n)) =
        φn n (tensorContractRight (ψn n)
          (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F
            (weightedHilbertToE h_ws hα_pos u) (tensorContractLeft φq z))) := fun n ↦ by
      rw [map_smul, map_smul, smul_eq_mul, tensorContractRight_tmul, map_smul, smul_eq_mul,
        mul_comm]
      congr 1; exact (apply_tensorContractLeft_eq φq (ψn n) z).symm
    have hχ_rhs : χ (eval_q (Kz u)) =
        B' (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F
          (weightedHilbertToE h_ws hα_pos u) (tensorContractLeft φq z)) := by
      have hKz_val : eval_q (Kz u) = (α q : 𝕜) • (h q).toLocalCompletion
          (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z) := by
        have hspec := weightedHilbertToE_spec h_ws hα_pos (Kz u) q
        have hAz_val : weightedHilbertToE h_ws hβ_pos (Az u) =
            tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z :=
          weightedHilbertToE_mkWeightedHilbert h_ws hβ_pos _ (hAz_sum u)
        rw [show weightedHilbertToE h_ws hα_pos (Kz u) = weightedHilbertToE h_ws hβ_pos (Az u)
            from weightedHilbertToE_incl h_ws hβ_pos hα_pos hαβ_le (Az u), hAz_val] at hspec
        exact hspec
      rw [hKz_val]
      change φq (tensorContractRight (T_B (weightedHilbertToE h_ws hα_pos u)) z) = _
      rw [← apply_tensorContractLeft_eq φq (T_B (weightedHilbertToE h_ws hα_pos u)) z]; rfl
    have hhas_B := hB'_series (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F
      (weightedHilbertToE h_ws hα_pos u) (tensorContractLeft φq z))
    simp_rw [← hterm_χ] at hhas_B
    have heq_χ : χ (eval_q (∑' n, phiTilde n u • vn n)) = χ (eval_q (Kz u)) := by
      rw [hχ_rhs]; exact hχ_lhs.unique hhas_B
    rw [map_sub, heq_χ, sub_self] at hχ_eq
    exact hne0 (norm_eq_zero.mp (by exact_mod_cast hχ_eq.symm))
  let _ : ∀ k, InnerProductSpace 𝕜 (h k).LocalCompletion :=
    fun k ↦ Seminorm.LocalCompletion.innerProductSpace (h_hilb k)
  obtain ⟨wα, bα, -⟩ := exists_hilbertBasis 𝕜 (weightedHilbertSubmodule h α)
  have htr1 := tsum_inner_hilbertBasis_eq_tsum_apply (K := Kz) bα hKz_sum1
    (fun u ↦ (hgw_repr (Az u)).congr_fun fun _ ↦ rfl)
  have htr2 := tsum_inner_hilbertBasis_eq_tsum_apply (K := Kz) bα hKz_sum2 hKz_repr2
  have htr2_eq : ∑' n, phiTilde n (vn n) = B' z := by
    have hcongr : ∀ n, phiTilde n (vn n) = φn n (tensorContractRight (ψn n) z) := fun n ↦ by
      change φn n (weightedHilbertToE h_ws hα_pos (vn n)) = _
      rw [weightedHilbertToE_mkWeightedHilbert]
    simp_rw [hcongr]; exact (hB'_series z).tsum_eq
  rw [← htr2_eq, ← htr2, htr1]
  have hsum_apply : Summable (fun j ↦ ((g j).comp Az) (w j)) :=
    Summable.of_norm_bounded hKz_sum1 fun j ↦ ((g j).comp Az).le_opNorm (w j)
  calc ‖∑' j, ((g j).comp Az) (w j)‖
      ≤ ∑' j, ‖((g j).comp Az) (w j)‖ := norm_tsum_le_tsum_norm hsum_apply.norm
    _ ≤ ∑' j, ‖(g j).comp Az‖ * ‖w j‖ :=
      Summable.tsum_le_tsum (fun j ↦ ((g j).comp Az).le_opNorm (w j)) hsum_apply.norm hKz_sum1
    _ ≤ ∑' j, ‖g j‖ * ‖w j‖ := Summable.tsum_le_tsum (fun j ↦
        mul_le_mul_of_nonneg_right (hKz_comp_le j) (norm_nonneg _)) hKz_sum1 hgw_sum

/-- **Jarchow's bounded-set factorization theorem**: if `E` is a nuclear Fréchet space and `F` is
a Fréchet space over `[RCLike 𝕜]`, then every von Neumann bounded subset `Ω` of
`LocallyConvex.CompletedProjectiveTensor 𝕜 E F` is contained in the closed absolutely convex hull
of `Ω₁ ⊗ Ω₂` for von Neumann bounded subsets `Ω₁ ⊆ E` and `Ω₂ ⊆ F`. -/
theorem IsNuclearSpace.exists_isVonNBounded_subset_closedAbsConvexHull_tmul
    {Ω : Set (LocallyConvex.CompletedProjectiveTensor 𝕜 E F)} (hΩ : IsVonNBounded 𝕜 Ω) :
    ∃ (Ω₁ : Set E) (Ω₂ : Set F),
      IsVonNBounded 𝕜 Ω₁ ∧ IsVonNBounded 𝕜 Ω₂ ∧
        Ω ⊆ closedAbsConvexHull 𝕜 (Set.image2
          (fun x y ↦ LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) Ω₁ Ω₂) := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (‹IsFrechetSpace 𝕜 E›).completeSpace
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have := (‹IsFrechetSpace 𝕜 F›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 F›).t2Space
  have := (‹IsFrechetSpace 𝕜 F›).completeSpace
  have := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  obtain ⟨h, h_mono, h_ws, h_hilb, h_nuc⟩ :=
    IsNuclearSpace.exists_monotone_hilbert_nuclear_seminorms (𝕜 := 𝕜) (E := E)
  obtain ⟨r, r_mono, r_ws⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := F)
  let s : ℕ → Seminorm 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) := fun k ↦
    LocallyConvex.CompletedProjectiveTensor.seminorm
      (h_ws.continuous_seminorm k) (r_ws.continuous_seminorm k)
  have s_ws : WithSeminorms s := h_ws.completedProjectiveTensor_monotone r_ws h_mono r_mono
  have hΩ_bdd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Ω, s k z ≤ C := fun k ↦ by
    obtain ⟨C, hC_pos, hC⟩ := (s_ws.isVonNBounded_iff_seminorm_bounded.mp hΩ) k
    exact ⟨C, hC_pos.le, fun z hz ↦ (hC z hz).le⟩
  choose M₀ hM₀_nonneg hM₀ using hΩ_bdd
  let M : ℕ → ℝ := Nat.rec (M₀ 0) (fun k prev ↦ max prev (M₀ (k + 1)))
  have hM_ge : ∀ k, M₀ k ≤ M k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ _ => exact le_max_right _ _
  have hM_nonneg : ∀ k, 0 ≤ M k := fun k ↦ (hM₀_nonneg k).trans (hM_ge k)
  have hM_bound : ∀ k, ∀ z ∈ Ω, s k z ≤ M k := fun k z hz ↦ (hM₀ k z hz).trans (hM_ge k)
  let γ : ℕ → ℝ := fun k ↦ (M k + 1)⁻¹
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ inv_pos.mpr (by linarith [hM_nonneg k])
  let U₀ : Set F :=
    insert 0 (⋃ k : ℕ, {w : F | ∃ z ∈ Ω, ∃ φ : StrongDual 𝕜 E,
      (∀ x, ‖φ x‖ ≤ h k x) ∧ w = (γ k : 𝕜) • tensorContractLeft φ z})
  have hU₀_bdd : IsVonNBounded 𝕜 U₀ := by
    rw [r_ws.isVonNBounded_iff_seminorm_bounded]; intro m
    let B₀ : ℝ := max 1 (∑ k ∈ Finset.range m, γ k * M m)
    refine ⟨B₀ + 1, by linarith [le_max_left 1 (∑ k ∈ Finset.range m, γ k * M m)],
      fun w hw ↦ lt_of_le_of_lt ?_ (lt_add_one B₀)⟩
    rcases hw with rfl | hw
    · simp only [map_zero]; exact zero_le_one.trans (le_max_left _ _)
    · rcases mem_iUnion.mp hw with ⟨k, z, hz, φ, hφ, rfl⟩
      have hrm_le : r m ((γ k : 𝕜) • tensorContractLeft φ z) ≤ γ k * M (max k m) := by
        rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (hγ_pos k)]
        have hle2 : r (max k m) (tensorContractLeft φ z) ≤ s (max k m) z := by
          simpa only [one_mul, s] using seminorm_tensorContractLeft_le
            (h_ws.continuous_seminorm (max k m)) (r_ws.continuous_seminorm (max k m))
            (C := 1) (fun x ↦ by
              simpa only [one_mul] using (hφ x).trans (h_mono (le_max_left k m) x)) z
        exact mul_le_mul_of_nonneg_left
          ((r_mono (le_max_right k m) _).trans (hle2.trans (hM_bound _ z hz))) (hγ_pos k).le
      by_cases hkm : m ≤ k
      · rw [max_eq_left hkm] at hrm_le
        refine hrm_le.trans ((?_ : γ k * M k ≤ 1).trans (le_max_left _ _))
        rw [show γ k * M k = M k / (M k + 1) by simp [γ, div_eq_inv_mul],
          div_le_one (by linarith [hM_nonneg k])]; linarith
      · have hlt : k < m := not_le.mp hkm
        rw [max_eq_right hlt.le] at hrm_le
        exact hrm_le.trans ((Finset.single_le_sum (fun j _ ↦
          mul_nonneg (hγ_pos j).le (hM_nonneg m)) (Finset.mem_range.mpr hlt)).trans
          (le_max_right _ _))
  let _ : Module ℝ F := Module.compHom F (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 F := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : LocallyConvexSpace ℝ F := r_ws.toLocallyConvexSpace
  let Ω₂ : Set F := closedAbsConvexHull 𝕜 U₀
  have hΩ₂_bdd : IsVonNBounded 𝕜 Ω₂ := hU₀_bdd.closedAbsConvexHull
  have h0_Ω₂ : (0 : F) ∈ Ω₂ := subset_closedAbsConvexHull (mem_insert 0 _)
  have hpolar_bound : ∀ z ∈ Ω, ∀ ψ ∈ StrongDual.polar 𝕜 Ω₂, ∀ k : ℕ,
      h k (tensorContractRight ψ z) ≤ M k + 1 := fun z hz ψ hψ k ↦ by
    obtain ⟨φ, hφ_le, hφ_eq⟩ := exists_strongDual_norm_le_seminorm_apply_eq
      (h_ws.continuous_seminorm k) (tensorContractRight ψ z)
    have hw_mem : (γ k : 𝕜) • tensorContractLeft φ z ∈ Ω₂ :=
      subset_closedAbsConvexHull (mem_insert_of_mem 0
        (mem_iUnion.mpr ⟨k, z, hz, φ, hφ_le, rfl⟩))
    have h1 := (StrongDual.mem_polar_iff (𝕜 := 𝕜) Ω₂).mp hψ _ hw_mem
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (hγ_pos k),
      apply_tensorContractLeft_eq, hφ_eq, RCLike.norm_ofReal,
      abs_of_nonneg (apply_nonneg (h k) _)] at h1
    have hpos : 0 < M k + 1 := by linarith [hM_nonneg k]
    calc h k (tensorContractRight ψ z)
        = (M k + 1) * (γ k * h k (tensorContractRight ψ z)) := by
          simp only [γ]; field_simp [hpos.ne']
      _ ≤ (M k + 1) * 1 := mul_le_mul_of_nonneg_left h1 hpos.le
      _ = M k + 1 := mul_one _
  let β : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1) / (M k + 1)
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ div_pos (by positivity) (by linarith [hM_nonneg k])
  obtain ⟨δ, hδ_pos, hδ_le, hHS₁⟩ := exists_shrunk_weight_hilbertSchmidt h_ws h_hilb h_nuc hβ_pos
  obtain ⟨α, hα_pos, hα_le, hHS₂⟩ := exists_shrunk_weight_hilbertSchmidt h_ws h_hilb h_nuc hδ_pos
  have hαβ_le : ∀ k, α k ≤ β k := fun k ↦ (hα_le k).trans (hδ_le k)
  let _ : ∀ k, InnerProductSpace 𝕜 (h k).LocalCompletion :=
    fun k ↦ Seminorm.LocalCompletion.innerProductSpace (h_hilb k)
  have : CompleteSpace (weightedHilbertSubmodule h β) :=
    (isClosed_weightedHilbertSubmodule h_ws hβ_pos).completeSpace_coe
  have : CompleteSpace (weightedHilbertSubmodule h δ) :=
    (isClosed_weightedHilbertSubmodule h_ws hδ_pos).completeSpace_coe
  have : CompleteSpace (weightedHilbertSubmodule h α) :=
    (isClosed_weightedHilbertSubmodule h_ws hα_pos).completeSpace_coe
  let i₁ := weightedHilbertIncl h_ws hβ_pos hδ_pos hδ_le
  let i₂ := weightedHilbertIncl h_ws hδ_pos hα_pos hα_le
  have hi_eq : i₂.comp i₁ = weightedHilbertIncl h_ws hβ_pos hα_pos hαβ_le := by
    ext u k
    change (weightedHilbertIncl h_ws hδ_pos hα_pos hα_le (i₁ u) :
      lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k = _
    rw [weightedHilbertToE_spec h_ws hα_pos, weightedHilbertToE_incl, weightedHilbertToE_incl]
    rfl
  have hi_nuc : weightedHilbertIncl h_ws hβ_pos hα_pos hαβ_le ∈
      TauCeti.nuclearOperators 𝕜 (weightedHilbertSubmodule h β)
        (weightedHilbertSubmodule h α) := by
    rw [← hi_eq]
    obtain ⟨wδ, bδ, -⟩ := exists_hilbertBasis 𝕜 (weightedHilbertSubmodule h δ)
    obtain ⟨wβ, bβ, -⟩ := exists_hilbertBasis 𝕜 (weightedHilbertSubmodule h β)
    have h1 : i₁.adjoint.hilbertSchmidtEnergy bδ ≠ ∞ := by
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_adjoint i₁ bβ bδ]; exact hHS₁ bβ
    exact comp_mem_nuclearOperators_of_hilbertSchmidtEnergy_ne_top bδ h1 (hHS₂ bδ)
  obtain ⟨g, w, hgw_sum, hgw_repr⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp hi_nuc
  let Λ : ℝ := (∑' j : ℕ, ‖g j‖ * ‖w j‖) + 1
  have hgw_nonneg : 0 ≤ ∑' j : ℕ, ‖g j‖ * ‖w j‖ :=
    tsum_nonneg fun j : ℕ ↦ mul_nonneg (norm_nonneg (g j)) (norm_nonneg (w j))
  have hΛ_pos : 0 < Λ := by linarith
  let D : Set E := weightedHilbertToE h_ws hα_pos '' Metric.closedBall 0 1
  let Ω₁ : Set E := (Λ : 𝕜) • D
  have hΩ₁_bdd : IsVonNBounded 𝕜 Ω₁ := by
    have heq : Ω₁ = ((Λ : 𝕜) • ContinuousLinearMap.id 𝕜 E) '' D := by ext x; simp [Ω₁]
    rw [heq]; exact (isVonNBounded_weightedHilbertToE_closedBall h_ws hα_pos).image _
  have h0_Ω₁ : (0 : E) ∈ Ω₁ :=
    ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, map_zero _⟩, smul_zero _⟩
  refine ⟨Ω₁, Ω₂, hΩ₁_bdd, hΩ₂_bdd, fun z hz ↦ ?_⟩
  have hne : (Set.image2
      (fun x y ↦ LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) Ω₁ Ω₂).Nonempty :=
    ⟨0, 0, h0_Ω₁, 0, h0_Ω₂, by simp⟩
  have : ContinuousSMul 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
    (PolynormableSpace.withSeminorms 𝕜 _).continuousSMul
  rw [StrongDual.mem_closedAbsConvexHull_iff hne]
  intro B hB
  let B' : StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) := (Λ : 𝕜) • B
  have hB'_le : ∀ x ∈ D, ∀ y ∈ Ω₂,
      ‖B' (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)‖ ≤ 1 := fun x hx y hy ↦ by
    have hmem : LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F ((Λ : 𝕜) • x) y ∈
        Set.image2 (fun x y ↦ LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) Ω₁ Ω₂ :=
      ⟨(Λ : 𝕜) • x, Set.smul_mem_smul_set hx, y, hy, rfl⟩
    have h1 := (StrongDual.mem_polar_iff (𝕜 := 𝕜) _).mp hB _ hmem
    have heq : B' (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) =
        B (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F ((Λ : 𝕜) • x) y) := by
      simp only [B', smul_apply, map_smul, LinearMap.smul_apply]
    rw [heq]; exact h1
  have hB'_z : ‖B' z‖ ≤ Λ :=
    (norm_apply_le_of_trace_comparison h_ws h_hilb h_nuc r_mono r_ws hM_nonneg (fun _ ↦ rfl)
      hβ_pos hα_pos hαβ_le (fun k ↦ hM_bound k z hz) (hpolar_bound z hz) hgw_sum hgw_repr
      hB'_le).trans (by simp only [Λ]; linarith)
  have hnorm_B' : ‖B' z‖ = Λ * ‖B z‖ := by
    change ‖(Λ : 𝕜) • B z‖ = Λ * ‖B z‖
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hΛ_pos]
  rw [hnorm_B'] at hB'_z
  exact (le_div_iff₀' hΛ_pos).mpr hB'_z |>.trans_eq (div_self hΛ_pos.ne')

end JarchowBoundedFactorization
