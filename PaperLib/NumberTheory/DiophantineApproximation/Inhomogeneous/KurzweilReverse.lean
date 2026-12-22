/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.Defs

import PaperLib.NumberTheory.DiophantineApproximation.Metric.InhomogeneousDuffinSchaeffer
import Mathlib.MeasureTheory.Covering.LiminfLimsup

/-!
# Kurzweil's Sparse Divergent Rate and Reverse Inclusion

This module proves Kurzweil's reverse theorem (Kurzweil 1955, Lemma 12) under standard Lean axioms:
every matrix $A \in [0, 1)^{m \times n} \setminus \mathbf{Bad}^{\bm{0}}(m, n)$ admits a
monotone divergent approximation rate $\psi_0 \in \mathcal{D}_{m,n}$ whose covering fiber
$W_{m,n,A}(\psi_0)$ has $m$-dimensional Lebesgue measure zero. Consequently,
$\bigcap_{\psi \in \mathcal{D}_{m,n}} V_{m,n}(\psi) \subseteq \mathbf{Bad}^{\bm{0}}(m, n)$.

## Main results

- `PaperLib.DiophantineApproximation.exists_isDivergentApproxRate_volume_inhomWellApproxVec_eq_zero`
  : existence of a sparse monotone divergent rate $\psi_0 \in \mathcal{D}_{m,n}$ with
  $\mu_m(W_{m,n,A}(\psi_0)) = 0$ for every non-badly-approximable matrix $A$.
- `PaperLib.DiophantineApproximation.iInter_kurzweilSet_subset_badlyApproxMat_zero`: reverse
  Kurzweil inclusion $\bigcap_{\psi \in \mathcal{D}_{m,n}} V_{m,n}(\psi) \subseteq
  \mathbf{Bad}^{\bm{0}}(m, n)$.

## References

* J. W. S. Cassels, *Some metrical theorems in Diophantine approximation. I*, Proc. Cambridge
  Philos. Soc. **46** (1950), 209–218, doi:10.1017/s0305004100025676.
* G. Harman, *Metric Number Theory*, London Mathematical Society Monographs, Oxford University
  Press, 1998, doi:10.1093/oso/9780198500834.001.0001.
* J. Kurzweil, *On the metric theory of inhomogeneous diophantine approximations*, Studia Math.
  **15** (1955), no. 1, 84–112, doi:10.4064/sm-15-1-84-112.
* W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics, Springer, 1980,
  doi:10.1007/bfb0087376.
* Bing Li, Bo Wang, *Ramírez's problems and fibers on well approximable set of systems of affine
  forms*, arXiv:2504.02583 (2025) (source licensed under CC BY 4.0).

## Tags

Diophantine approximation, inhomogeneous approximation, Kurzweil theorem, badly approximable
-/

public section

open DiophantineApproximation Filter MeasureTheory Measure Metric Set TauCeti
open scoped ENNReal

namespace PaperLib.DiophantineApproximation

/-! ### Kurzweil's Sparse Divergent Rate and Reverse Kurzweil Inclusion -/

private lemma volume_unitCubeVec_sub_lt_le {m : ℕ} (hm : 1 ≤ m) (y₀ : Fin m → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    volume {γ ∈ unitCubeVec m | distIntVec (y₀ - γ) < ρ} ≤ ENNReal.ofReal ((2 * ρ) ^ m) := by
  let R : Fin m → Set ℝ := fun i ↦ {x ∈ Set.Ico (0 : ℝ) 1 | Real.distInt (y₀ i - x) < ρ}
  have heq : {γ ∈ unitCubeVec m | distIntVec (y₀ - γ) < ρ} = Set.univ.pi R := by
    ext γ
    simp only [mem_ofPred_eq, mem_unitCubeVec, distIntVec_lt_iff hm, Pi.sub_apply, Set.mem_univ_pi,
      R]
    exact forall_and.symm
  rw [heq, volume_pi, Measure.pi_pi]
  calc ∏ i : Fin m, volume (R i)
      ≤ ∏ _i : Fin m, ENNReal.ofReal (2 * ρ) := by
        gcongr with i
        have hR : R i = inhomResonantSet (y₀ i) (fun _ ↦ ρ) 1 ∩ Set.Ico 0 1 := by
          ext x
          simp only [R, mem_ofPred_eq, mem_inter_iff, mem_inhomResonantSet, le_rfl, true_and,
            Nat.cast_one, one_mul, and_comm]
          rw [Real.distInt_sub_comm]
        rw [hR]
        exact volume_inhomResonantSet_inter_Ico_le (y₀ i) (fun _ ↦ ρ) le_rfl
    _ = ENNReal.ofReal ((2 * ρ) ^ m) := by
        have h2 : 0 ≤ 2 * ρ := by positivity
        rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow h2]

private lemma exists_ap_decomp_intVecSupBall {n : ℕ} (M' L : ℕ) {q' : Fin n → ℤ}
    (hL : 2 * M' ≤ L * intVecSupNorm q') (hq' : 1 ≤ intVecSupNorm q')
    {v : Fin n → ℤ} (hv : intVecSupNorm v ≤ M') :
    ∃ r : Fin n → ℤ, intVecSupNorm r ≤ M' ∧ M' < intVecSupNorm (r - q') ∧
      ∃ s : ℕ, s ≤ L ∧ v = r + (s : ℤ) • q' := by
  classical
  let P : ℕ → Prop := fun s ↦ M' < intVecSupNorm (v - (s : ℤ) • q')
  have hPL1 : P (L + 1) := by
    by_contra hle
    have h1 : intVecSupNorm (((L + 1 : ℕ) : ℤ) • q') ≤
        intVecSupNorm v + intVecSupNorm (v - ((L + 1 : ℕ) : ℤ) • q') := by
      have heq : (((L + 1 : ℕ) : ℤ) • q') = v - (v - ((L + 1 : ℕ) : ℤ) • q') := by abel
      conv_lhs => rw [heq]
      exact intVecSupNorm_sub_le _ _
    rw [intVecSupNorm_zsmul, Int.natAbs_natCast] at h1
    have hnot := not_lt.mp hle
    dsimp [P] at hnot
    nlinarith
  have hex : ∃ s, P s := ⟨L + 1, hPL1⟩
  let s₁ := Nat.find hex
  have hs₁_le : s₁ ≤ L + 1 := Nat.find_min' hex hPL1
  have hs₁_ne : s₁ ≠ 0 := fun h0 ↦ by
    have hP0 : P 0 := h0 ▸ Nat.find_spec hex
    simp [P, hv.not_gt] at hP0
  let s := s₁ - 1
  have hnotPs : intVecSupNorm (v - (s : ℤ) • q') ≤ M' :=
    not_lt.mp (Nat.find_min hex (by omega : s < s₁))
  have hPs1 : P (s + 1) := (show s + 1 = s₁ by omega) ▸ Nat.find_spec hex
  refine ⟨v - (s : ℤ) • q', hnotPs, ?_, s, by omega, by abel⟩
  have hsub : v - (s : ℤ) • q' - q' = v - ((s + 1 : ℕ) : ℤ) • q' := by
    push_cast
    rw [add_zsmul, one_zsmul]
    abel
  rwa [hsub]

private lemma card_int_boundary_slice_le (M' : ℕ) (a : ℤ) :
    ((Finset.Icc (-(M' : ℤ)) (M' : ℤ)).filter (fun z ↦ M' < (z - a).natAbs)).card ≤ a.natAbs := by
  rcases le_or_gt 0 a with ha | ha
  · have hsub : (Finset.Icc (-(M' : ℤ)) (M' : ℤ)).filter (fun z ↦ M' < (z - a).natAbs) ⊆
        Finset.Ico (-(M' : ℤ)) (-(M' : ℤ) + a) := fun z hz ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hz
      rw [Finset.mem_Ico]
      have habs : (M' : ℤ) < |z - a| := by rw [← Int.natCast_natAbs]; exact_mod_cast hz.2
      rcases lt_or_ge (z - a) 0 with hneg | hnn
      · rw [abs_of_neg hneg] at habs; omega
      · rw [abs_of_nonneg hnn] at habs; omega
    calc ((Finset.Icc (-(M' : ℤ)) (M' : ℤ)).filter _).card
        ≤ (Finset.Ico (-(M' : ℤ)) (-(M' : ℤ) + a)).card := Finset.card_le_card hsub
      _ = a.natAbs := by rw [Int.card_Ico]; omega
  · have hsub : (Finset.Icc (-(M' : ℤ)) (M' : ℤ)).filter (fun z ↦ M' < (z - a).natAbs) ⊆
        Finset.Ioc ((M' : ℤ) + a) (M' : ℤ) := fun z hz ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hz
      rw [Finset.mem_Ioc]
      have habs : (M' : ℤ) < |z - a| := by rw [← Int.natCast_natAbs]; exact_mod_cast hz.2
      rcases lt_or_ge (z - a) 0 with hneg | hnn
      · rw [abs_of_neg hneg] at habs; omega
      · rw [abs_of_nonneg hnn] at habs; omega
    calc ((Finset.Icc (-(M' : ℤ)) (M' : ℤ)).filter _).card
        ≤ (Finset.Ioc ((M' : ℤ) + a) (M' : ℤ)).card := Finset.card_le_card hsub
      _ = a.natAbs := by rw [Int.card_Ioc]; omega

private lemma card_ap_base_finset_le {n : ℕ} (hn : 1 ≤ n) {M' : ℕ} (hM' : 1 ≤ M')
    (q' : Fin n → ℤ) :
    (((intVecSupBallFinset n M').filter (fun r ↦ M' < intVecSupNorm (r - q'))).card : ℝ) ≤
      (n : ℝ) * (intVecSupNorm q' : ℝ) * (3 * (M' : ℝ)) ^ (n - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let R := (intVecSupBallFinset (d + 1) M').filter (fun r ↦ M' < intVecSupNorm (r - q'))
  let Rj : Fin (d + 1) → Finset (Fin (d + 1) → ℤ) := fun j ↦
    (intVecSupBallFinset (d + 1) M').filter (fun r ↦ M' < (r j - q' j).natAbs)
  have hcov : R ⊆ Finset.univ.biUnion Rj := fun r hr ↦ by
    rw [Finset.mem_filter] at hr
    have hgt : ¬ intVecSupNorm (r - q') ≤ M' := not_le.mpr hr.2
    rw [intVecSupNorm_le_iff, not_forall] at hgt
    obtain ⟨j, hj⟩ := hgt
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hr.1, not_le.mp hj⟩⟩
  have hRj : ∀ j : Fin (d + 1), (Rj j).card ≤ intVecSupNorm q' * (3 * M') ^ d := fun j ↦ by
    let Ij := (Finset.Icc (-(M' : ℤ)) (M' : ℤ)).filter (fun z ↦ M' < (z - q' j).natAbs)
    let e := (Fin.insertNthEquiv (fun _ : Fin (d + 1) ↦ ℤ) j).symm
    have himg : Finset.map e.toEmbedding (Rj j) ⊆ Ij ×ˢ intVecSupBallFinset d M' := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨r, hr, rfl⟩
      rw [Finset.mem_filter, mem_intVecSupBallFinset, intVecSupNorm_le_iff] at hr
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, hr.2⟩, ?_⟩
      · rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le]; exact hr.1 j
      · rw [mem_intVecSupBallFinset, intVecSupNorm_le_iff]; exact fun k ↦ hr.1 (j.succAbove k)
    calc (Rj j).card = (Finset.map e.toEmbedding (Rj j)).card := (Finset.card_map _).symm
      _ ≤ (Ij ×ˢ intVecSupBallFinset d M').card := Finset.card_le_card himg
      _ = Ij.card * (2 * M' + 1) ^ d := by rw [Finset.card_product, card_intVecSupBallFinset]
      _ ≤ intVecSupNorm q' * (3 * M') ^ d :=
          Nat.mul_le_mul ((card_int_boundary_slice_le M' (q' j)).trans
            (natAbs_le_intVecSupNorm q' j)) (Nat.pow_le_pow_left (by omega) d)
  have hnat : R.card ≤ (d + 1) * (intVecSupNorm q' * (3 * M') ^ d) := by
    calc R.card ≤ (Finset.univ.biUnion Rj).card := Finset.card_le_card hcov
      _ ≤ ∑ j : Fin (d + 1), (Rj j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (d + 1), intVecSupNorm q' * (3 * M') ^ d := Finset.sum_le_sum fun j _ ↦ hRj j
      _ = (d + 1) * (intVecSupNorm q' * (3 * M') ^ d) := by simp
  calc (R.card : ℝ)
      ≤ (((d + 1) * (intVecSupNorm q' * (3 * M') ^ d) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = ((d + 1 : ℕ) : ℝ) * (intVecSupNorm q' : ℝ) * (3 * (M' : ℝ)) ^ (d + 1 - 1) := by
        simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma not_summable_of_block_sum_ge {M : ℕ → ℕ} (hM : StrictMono M) {f : ℕ → ℝ}
    (hf : ∀ q, 0 ≤ f q) {c : ℝ} (hc : 0 < c)
    (hblock : ∀ k : ℕ, c ≤ ∑ t ∈ Finset.Ioc (M k) (M (k + 1)), f t) :
    ¬ Summable f := by
  intro hsum
  have hsum_ge : ∀ K : ℕ, (K : ℝ) * c ≤ ∑ t ∈ Finset.Iic (M K), f t := fun K ↦ by
    induction K with
    | zero => simpa using Finset.sum_nonneg fun i _ ↦ hf i
    | succ K ih =>
      have hdisj : Disjoint (Finset.Iic (M K)) (Finset.Ioc (M K) (M (K + 1))) :=
        Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
          rw [Finset.mem_Iic] at ht1
          rw [Finset.mem_Ioc] at ht2
          omega
      have hunion : Finset.Iic (M K) ∪ Finset.Ioc (M K) (M (K + 1)) =
          Finset.Iic (M (K + 1)) := by
        ext t
        simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioc]
        have hltM : M K < M (K + 1) := hM (lt_add_one K)
        omega
      rw [← hunion, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_one, add_one_mul]
      exact add_le_add ih (hblock K)
  obtain ⟨K, hK⟩ := exists_nat_gt ((∑' t : ℕ, f t) / c)
  have hle_tsum := (hsum_ge K).trans (hsum.sum_le_tsum (Finset.Iic (M K)) fun i _ ↦ hf i)
  have hmul : (∑' t : ℕ, f t) < (K : ℝ) * c := (div_lt_iff₀ hc).mp hK
  exact hmul.not_ge hle_tsum

private lemma volume_ap_cover_step_le {m n k N M : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hN : 1 ≤ N) (hM_eq : M = 2 ^ (k + 2) * N) {d_err : ℝ} (hd_nn : 0 ≤ d_err)
    (hd_err : (N : ℝ) ^ n * d_err ^ m ≤ ((2 : ℝ) ^ ((k + 2) * (n + m + 1) + m))⁻¹)
    {R_card : ℝ} (hcard : R_card ≤ (n : ℝ) * (N : ℝ) * (3 * (M : ℝ)) ^ (n - 1)) :
    R_card * (2 * ((((M ^ n : ℕ) : ℝ)⁻¹) ^ (1 / (m : ℝ)) +
      ((2 ^ (k + 3) : ℕ) : ℝ) * d_err)) ^ m ≤
      (n : ℝ) * (3 : ℝ) ^ (n - 1) * (4 : ℝ) ^ m * (1 + (2 : ℝ) ^ m) * ((2 : ℝ)⁻¹) ^ k := by
  have hM_pos : 1 ≤ M := by
    have := Nat.one_le_two_pow (n := k + 2)
    rw [hM_eq]
    nlinarith
  let δ : ℝ := (((M ^ n : ℕ) : ℝ)⁻¹) ^ (1 / (m : ℝ))
  let ρ : ℝ := δ + ((2 ^ (k + 3) : ℕ) : ℝ) * d_err
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos
    (inv_pos.mpr (by exact_mod_cast Nat.pow_pos hM_pos)) _
  have hb_nn : 0 ≤ ((2 ^ (k + 3) : ℕ) : ℝ) * d_err := by positivity
  have hδ_pow : δ ^ m = ((M : ℝ) ^ n)⁻¹ := by
    dsimp [δ]
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    push_cast
    rfl
  have h2ρ : (2 * ρ) ^ m ≤ (4 : ℝ) ^ m * (((M : ℝ) ^ n)⁻¹ +
      (2 : ℝ) ^ ((k + 3) * m) * d_err ^ m) := by
    have hadd : (δ + ((2 ^ (k + 3) : ℕ) : ℝ) * d_err) ^ m ≤
        (2 : ℝ) ^ m * (δ ^ m + (((2 ^ (k + 3) : ℕ) : ℝ) * d_err) ^ m) := by
      refine (add_pow_le hδ_pos.le hb_nn m).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact pow_le_pow_right₀ one_le_two (Nat.sub_le m 1)
    calc (2 * ρ) ^ m = (2 : ℝ) ^ m * (ρ ^ m) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (δ ^ m + (((2 ^ (k + 3) : ℕ) : ℝ) * d_err) ^ m)) :=
          mul_le_mul_of_nonneg_left hadd (by positivity)
      _ = (4 : ℝ) ^ m * (((M : ℝ) ^ n)⁻¹ + (2 : ℝ) ^ ((k + 3) * m) * d_err ^ m) := by
          rw [hδ_pow, mul_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← mul_assoc, ← mul_pow]
          norm_num
  have hM_def : (M : ℝ) = (2 : ℝ) ^ (k + 2) * (N : ℝ) := by rw [hM_eq]; push_cast; rfl
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : (N : ℝ) * (M : ℝ) ^ (n - 1) * ((M : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ)⁻¹) ^ k := by
    have h1 : (N : ℝ) * (M : ℝ) ^ (n - 1) * ((M : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (k + 2))⁻¹ := by
      have hpow_n : (M : ℝ) ^ n = (M : ℝ) * (M : ℝ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]
        rw [pow_succ']
      rw [hpow_n, hM_def]
      field_simp [hN_ne, pow_ne_zero (n - 1) hM_ne]
    rw [h1, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ k + 2))
  have ht2 : (N : ℝ) * (M : ℝ) ^ (n - 1) * ((2 : ℝ) ^ ((k + 3) * m) * d_err ^ m) ≤
      (2 : ℝ) ^ m * ((2 : ℝ)⁻¹) ^ k := by
    have hNM : (N : ℝ) * (M : ℝ) ^ (n - 1) = (2 : ℝ) ^ ((k + 2) * (n - 1)) * (N : ℝ) ^ n := by
      rw [hM_def, mul_pow, ← pow_mul]
      have hpow_n : (N : ℝ) ^ n = (N : ℝ) * (N : ℝ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]
        rw [pow_succ']
      rw [hpow_n]
      ring
    calc (N : ℝ) * (M : ℝ) ^ (n - 1) * ((2 : ℝ) ^ ((k + 3) * m) * d_err ^ m)
        = (2 : ℝ) ^ ((k + 2) * (n - 1) + (k + 3) * m) * ((N : ℝ) ^ n * d_err ^ m) := by
          rw [hNM, pow_add]; ring
      _ ≤ (2 : ℝ) ^ ((k + 2) * (n - 1) + (k + 3) * m) *
            ((2 : ℝ) ^ ((k + 2) * (n + m + 1) + m))⁻¹ :=
          mul_le_mul_of_nonneg_left hd_err (by positivity)
      _ ≤ (2 : ℝ) ^ m * ((2 : ℝ)⁻¹) ^ k := by
          rw [inv_pow]
          have hexp : (k + 2) * (n - 1) + (k + 3) * m + k ≤
              (k + 2) * (n + m + 1) + m + m := by
            have : (k + 2) * (n - 1) + (k + 2) = (k + 2) * n := by
              rw [← mul_add_one, Nat.sub_add_cancel hn]
            nlinarith
          have hpow_le : (2 : ℝ) ^ ((k + 2) * (n - 1) + (k + 3) * m + k) ≤
              (2 : ℝ) ^ ((k + 2) * (n + m + 1) + m + m) :=
            pow_le_pow_right₀ (by norm_num) hexp
          rw [pow_add, pow_add _ _ m] at hpow_le
          field_simp at hpow_le ⊢
          linarith
  calc R_card * (2 * ρ) ^ m
      ≤ ((n : ℝ) * (N : ℝ) * (3 * (M : ℝ)) ^ (n - 1)) *
          ((4 : ℝ) ^ m * (((M : ℝ) ^ n)⁻¹ + (2 : ℝ) ^ ((k + 3) * m) * d_err ^ m)) :=
        mul_le_mul hcard h2ρ (by positivity) (by positivity)
    _ = (n : ℝ) * (3 : ℝ) ^ (n - 1) * (4 : ℝ) ^ m *
          ((N : ℝ) * (M : ℝ) ^ (n - 1) * ((M : ℝ) ^ n)⁻¹ +
            (N : ℝ) * (M : ℝ) ^ (n - 1) * ((2 : ℝ) ^ ((k + 3) * m) * d_err ^ m)) := by
        rw [mul_pow]; ring
    _ ≤ (n : ℝ) * (3 : ℝ) ^ (n - 1) * (4 : ℝ) ^ m *
          (((2 : ℝ)⁻¹) ^ k + (2 : ℝ) ^ m * ((2 : ℝ)⁻¹) ^ k) :=
        mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)
    _ = (n : ℝ) * (3 : ℝ) ^ (n - 1) * (4 : ℝ) ^ m * (1 + (2 : ℝ) ^ m) * ((2 : ℝ)⁻¹) ^ k := by
        ring

/-- **Kurzweil's sparse divergent rate construction** (under standard Lean axioms): for every
$m, n \ge 1$ and every $A \in [0, 1)^{m \times n} \setminus \mathbf{Bad}^{\bm{0}}(m, n)$, there
exists $\psi_0 \in \mathcal{D}_{m,n}$ such that $\mu_m(W_{m,n,A}(\psi_0)) = 0$. -/
theorem exists_isDivergentApproxRate_volume_inhomWellApproxVec_eq_zero {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA_cube : A ∈ unitCubeMat m n) (hA_not : A ∉ badlyApproxMat m n 0) :
    ∃ ψ₀ : ℕ → ℝ, IsDivergentApproxRate m n ψ₀ ∧ volume (inhomWellApproxVec m n A ψ₀) = 0 := by
  classical
  -- Step 1: Inductively choose sparse well-approximating integer vectors `qSeq k`
  have hex : ∀ ε > (0 : ℝ), ∀ Q₀ : ℕ, ∃ q : Fin n → ℤ, Q₀ ≤ intVecSupNorm q ∧
      (intVecSupNorm q : ℝ) ^ n * distIntVec (affineResidual A 0 q) ^ m < ε :=
    (notMem_badlyApproxAffine_iff hn hA_cube (zero_mem_unitCubeVec m)).mp hA_not
  let step : ℕ → (Fin n → ℤ) → (Fin n → ℤ) := fun k prev ↦
    (hex (((2 : ℝ) ^ ((k + 2) * (n + m + 1) + m))⁻¹) (by positivity)
      (2 * (2 ^ (k + 1) * intVecSupNorm prev) + 1)).choose
  let qSeq : ℕ → (Fin n → ℤ) := fun k ↦
    Nat.rec ((hex (((2 : ℝ) ^ (1 * (n + m + 1) + m))⁻¹) (by positivity) 1).choose) step k
  let N : ℕ → ℕ := fun k ↦ intVecSupNorm (qSeq k)
  let M : ℕ → ℕ := fun k ↦ 2 ^ (k + 1) * N k
  have hN0 : 1 ≤ N 0 :=
    ((hex (((2 : ℝ) ^ (1 * (n + m + 1) + m))⁻¹) (by positivity) 1).choose_spec).1
  have hstep_norm : ∀ k : ℕ, 2 * M k < N (k + 1) := fun k ↦ by
    have hspec := (hex (((2 : ℝ) ^ ((k + 2) * (n + m + 1) + m))⁻¹) (by positivity)
      (2 * M k + 1)).choose_spec.1
    change 2 * M k + 1 ≤ N (k + 1) at hspec
    omega
  have hN_pos : ∀ k : ℕ, 1 ≤ N k := fun k ↦ by
    cases k with
    | zero => exact hN0
    | succ j => have := hstep_norm j; omega
  have hM_pos : ∀ k : ℕ, 1 ≤ M k := fun k ↦ by
    have := hN_pos k
    have := Nat.one_le_two_pow (n := k + 1)
    dsimp [M]
    nlinarith
  have hM_lt : ∀ k : ℕ, 2 * M k < M (k + 1) := fun k ↦ by
    have h1 := hstep_norm k
    have h2 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
    dsimp [M] at h1 ⊢
    nlinarith
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun k ↦ by
    have := hM_lt k
    have := hM_pos k
    omega
  have hq_err : ∀ k : ℕ, (N k : ℝ) ^ n * distIntVec (affineResidual A 0 (qSeq k)) ^ m <
      ((2 : ℝ) ^ ((k + 1) * (n + m + 1) + m))⁻¹ := fun k ↦ by
    cases k with
    | zero => exact ((hex (((2 : ℝ) ^ (1 * (n + m + 1) + m))⁻¹) (by positivity) 1).choose_spec).2
    | succ j =>
      exact ((hex (((2 : ℝ) ^ ((j + 2) * (n + m + 1) + m))⁻¹) (by positivity)
        (2 * M j + 1)).choose_spec).2
  -- Step 2: Define the step-function rate `ψ₀` and verify nonnegativity and antitonicity
  let idx : ℕ → ℕ := fun t ↦ Nat.find (⟨t, hM_strict.id_le t⟩ : ∃ k, t ≤ M k)
  have hidx_spec : ∀ t : ℕ, t ≤ M (idx t) := fun t ↦
    Nat.find_spec (⟨t, hM_strict.id_le t⟩ : ∃ k, t ≤ M k)
  have hidx_min : ∀ {t k : ℕ}, t ≤ M k → idx t ≤ k := fun {t _} h ↦
    Nat.find_min' (⟨t, hM_strict.id_le t⟩ : ∃ j, t ≤ M j) h
  have hidx_mono : Monotone idx := fun _ _ h ↦ hidx_min (h.trans (hidx_spec _))
  have hidx_eq : ∀ {t k : ℕ}, M k < t → t ≤ M (k + 1) → idx t = k + 1 := fun hgt hle ↦
    le_antisymm (hidx_min hle) (not_lt.mp fun hlt ↦
      hgt.not_ge ((hidx_spec _).trans (hM_strict.monotone (Nat.lt_succ_iff.mp hlt))))
  let ψ₀ : ℕ → ℝ := fun t ↦ (((M (idx t) ^ n : ℕ) : ℝ)⁻¹) ^ (1 / (m : ℝ))
  have hψ_nn : ∀ t : ℕ, 0 ≤ ψ₀ t := fun t ↦ by dsimp [ψ₀]; positivity
  have hψ_pow : ∀ t : ℕ, ψ₀ t ^ m = (((M (idx t) ^ n : ℕ) : ℝ))⁻¹ := fun t ↦ by
    dsimp [ψ₀]
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have hψ_anti : ∀ ⦃q₁ q₂ : ℕ⦄, 1 ≤ q₁ → q₁ ≤ q₂ → ψ₀ q₂ ≤ ψ₀ q₁ := fun q₁ q₂ _ hle ↦ by
    dsimp [ψ₀]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have hM1 : 0 < ((M (idx q₁) ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (hM_pos (idx q₁))
    have hM12 : ((M (idx q₁) ^ n : ℕ) : ℝ) ≤ ((M (idx q₂) ^ n : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left (hM_strict.monotone (hidx_mono hle)) n
    exact inv_anti₀ hM1 hM12
  -- Step 3: Prove divergence of `∑ q^(n-1) ψ₀(q)^m` via dyadic blocks
  have hψ_div : ¬ Summable (fun q : ℕ ↦ if 1 ≤ q then (q : ℝ) ^ (n - 1) * (ψ₀ q) ^ m else 0) := by
    let f : ℕ → ℝ := fun q ↦ if 1 ≤ q then (q : ℝ) ^ (n - 1) * (ψ₀ q) ^ m else 0
    have hf_nn : ∀ q : ℕ, 0 ≤ f q := fun q ↦ by dsimp [f]; split_ifs <;> positivity
    refine not_summable_of_block_sum_ge hM_strict hf_nn (by positivity : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹)
      fun k ↦ ?_
    let H : ℕ := 2 ^ (k + 1) * N (k + 1)
    have hMH : M (k + 1) = 2 * H := by dsimp [M, H]; rw [pow_succ']; ring
    have hH_pos : 1 ≤ H := by
      have := hN_pos (k + 1)
      have := Nat.one_le_two_pow (n := k + 1)
      dsimp [H]
      nlinarith
    have hMk_lt_H : M k < H := by have := hM_lt k; omega
    have hsubIoc : Finset.Ioc H (2 * H) ⊆ Finset.Ioc (M k) (M (k + 1)) := fun t ht ↦ by
      rw [Finset.mem_Ioc] at ht ⊢
      omega
    have hterm : ∀ t ∈ Finset.Ioc H (2 * H),
        (H : ℝ) ^ (n - 1) * (((2 * H : ℝ) ^ n))⁻¹ ≤ f t := fun t ht ↦ by
      rw [Finset.mem_Ioc] at ht
      have ht1 : 1 ≤ t := by omega
      have hidx_t : idx t = k + 1 := hidx_eq (hMk_lt_H.trans ht.1) (hMH ▸ ht.2)
      simp only [f, ht1, ↓reduceIte, hψ_pow, hidx_t, hMH]
      push_cast
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht.1.le) (n - 1)) (by positivity)
    have hHR : (0 : ℝ) < H := by exact_mod_cast hH_pos
    have hn_eq : (H : ℝ) * (H : ℝ) ^ (n - 1) = (H : ℝ) ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_succ']
    calc ((2 : ℝ) ^ n)⁻¹
        = (H : ℝ) * ((H : ℝ) ^ (n - 1) * (((2 * H : ℝ) ^ n))⁻¹) := by
            rw [← mul_assoc, hn_eq, mul_pow]; field_simp [hHR.ne']
      _ = ((Finset.Ioc H (2 * H)).card : ℝ) *
            ((H : ℝ) ^ (n - 1) * (((2 * H : ℝ) ^ n))⁻¹) := by
            rw [Nat.card_Ioc, show 2 * H - H = H by omega]
      _ = ∑ _t ∈ Finset.Ioc H (2 * H), (H : ℝ) ^ (n - 1) * (((2 * H : ℝ) ^ n))⁻¹ := by simp
      _ ≤ ∑ t ∈ Finset.Ioc H (2 * H), f t := Finset.sum_le_sum hterm
      _ ≤ ∑ t ∈ Finset.Ioc (M k) (M (k + 1)), f t :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubIoc fun i _ _ ↦ hf_nn i
  refine ⟨ψ₀, ⟨fun q _ ↦ hψ_nn q, hψ_anti, hψ_div⟩, ?_⟩
  -- Step 4: Cover `W_{m,n,A}(ψ₀)` by arithmetic-progression boundary neighborhoods `U k`
  let R : ℕ → Finset (Fin n → ℤ) := fun k ↦
    (intVecSupBallFinset n (M (k + 1))).filter
      (fun r ↦ M (k + 1) < intVecSupNorm (r - qSeq (k + 1)))
  let δ : ℕ → ℝ := fun k ↦ (((M (k + 1) ^ n : ℕ) : ℝ)⁻¹) ^ (1 / (m : ℝ))
  let ρ : ℕ → ℝ := fun k ↦
    δ k + ((2 ^ (k + 3) : ℕ) : ℝ) * distIntVec (affineResidual A 0 (qSeq (k + 1)))
  let U : ℕ → Set (Fin m → ℝ) := fun k ↦
    ⋃ r ∈ R k, {γ ∈ unitCubeVec m | distIntVec (affineResidual A 0 r - γ) < ρ k}
  have hsub : inhomWellApproxVec m n A ψ₀ ⊆ Filter.limsup U Filter.atTop := fun γ hγ ↦ by
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    intro K
    obtain ⟨v, hv_gt, hv_dist⟩ := infinite_intVec_iff_forall_exists_gt.mp hγ.2.2 (M K)
    have hidx_pos : K + 1 ≤ idx (intVecSupNorm v) := by
      by_contra hlt
      exact hv_gt.not_ge
        ((hidx_spec _).trans (hM_strict.monotone (Nat.lt_succ_iff.mp (not_le.mp hlt))))
    let k := idx (intVecSupNorm v) - 1
    have hk_eq : idx (intVecSupNorm v) = k + 1 := by omega
    have hv_le : intVecSupNorm v ≤ M (k + 1) := hk_eq ▸ hidx_spec (intVecSupNorm v)
    have hL : 2 * M (k + 1) ≤ 2 ^ (k + 3) * N (k + 1) := by
      dsimp [M]
      rw [show k + 3 = 1 + (k + 2) by omega, pow_add, pow_one]
      ring_nf
      rfl
    obtain ⟨r, hr_le, hr_gt, s, hs_le, hv_eq⟩ :=
      exists_ap_decomp_intVecSupBall (M (k + 1)) (2 ^ (k + 3)) hL (hN_pos (k + 1)) hv_le
    refine ⟨k, by omega, Set.mem_biUnion
      (Finset.mem_filter.mpr ⟨mem_intVecSupBallFinset.mpr hr_le, hr_gt⟩) ⟨hγ.2.1, ?_⟩⟩
    have hres : affineResidual A 0 r - γ =
        affineResidual A γ v - (s : ℤ) • affineResidual A 0 (qSeq (k + 1)) := by
      rw [hv_eq, affineResidual_add_right, affineResidual_zero_zsmul]
      ext i
      simp [affineResidual_def]
    have hψ_eq : ψ₀ (intVecSupNorm v) = δ k := by dsimp [ψ₀, δ]; rw [hk_eq]
    calc distIntVec (affineResidual A 0 r - γ)
        ≤ distIntVec (affineResidual A γ v) +
            distIntVec ((s : ℤ) • affineResidual A 0 (qSeq (k + 1))) := by
          rw [hres]; exact distIntVec_sub_le _ _
      _ < δ k + ((2 ^ (k + 3) : ℕ) : ℝ) * distIntVec (affineResidual A 0 (qSeq (k + 1))) := by
          refine add_lt_add_of_lt_of_le (hψ_eq ▸ hv_dist) ((distIntVec_zsmul_le (s : ℤ) _).trans ?_)
          rw [Int.natAbs_natCast]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs_le) (distIntVec_nonneg _)
  -- Step 5: Bound `μ_m(U k)` geometrically and conclude via Borel–Cantelli
  let C : ℝ := (n : ℝ) * (3 : ℝ) ^ (n - 1) * (4 : ℝ) ^ m * (1 + (2 : ℝ) ^ m)
  have hvol : ∀ k : ℕ, volume (U k) ≤ ENNReal.ofReal (C * ((2 : ℝ)⁻¹) ^ k) := fun k ↦ by
    have hδ_pos : 0 < δ k := Real.rpow_pos_of_pos
      (inv_pos.mpr (by exact_mod_cast Nat.pow_pos (hM_pos (k + 1)))) _
    have hb_nn : 0 ≤ ((2 ^ (k + 3) : ℕ) : ℝ) * distIntVec (affineResidual A 0 (qSeq (k + 1))) :=
      mul_nonneg (by positivity) (distIntVec_nonneg _)
    have hρ_pos : 0 < ρ k := by dsimp [ρ]; linarith
    have hcard := card_ap_base_finset_le hn (hM_pos (k + 1)) (qSeq (k + 1))
    have hM_eq : M (k + 1) = 2 ^ (k + 2) * N (k + 1) := rfl
    have hreal : ((R k).card : ℝ) * (2 * ρ k) ^ m ≤ C * ((2 : ℝ)⁻¹) ^ k :=
      volume_ap_cover_step_le hm hn (hN_pos (k + 1)) hM_eq (distIntVec_nonneg _)
        (hq_err (k + 1)).le hcard
    calc volume (U k)
        ≤ ∑ r ∈ R k, volume {γ ∈ unitCubeVec m | distIntVec (affineResidual A 0 r - γ) < ρ k} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ R k, ENNReal.ofReal ((2 * ρ k) ^ m) :=
          Finset.sum_le_sum fun _ _ ↦ volume_unitCubeVec_sub_lt_le hm _ hρ_pos
      _ = ((R k).card : ℝ≥0∞) * ENNReal.ofReal ((2 * ρ k) ^ m) := by simp
      _ ≤ ENNReal.ofReal (C * ((2 : ℝ)⁻¹) ^ k) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hreal
  have hgeom : Summable (fun k : ℕ ↦ C * ((2 : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left C
  have htsum : ∑' k : ℕ, volume (U k) ≠ ⊤ :=
    ne_top_of_le_ne_top hgeom.tsum_ofReal_ne_top (tsum_le_tsum hvol)
  exact measure_mono_null hsub (measure_limsup_atTop_eq_zero htsum)

private lemma isDivergentApproxRate_const_one {m n : ℕ} :
    IsDivergentApproxRate m n (fun _ ↦ 1) := by
  refine ⟨fun _ _ ↦ zero_le_one, fun _ _ _ _ ↦ le_rfl, fun hsum ↦ ?_⟩
  rw [summable_approxRate_iff_succ] at hsum
  have hge1 : ∀ q : ℕ, (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (1 : ℝ) ^ m := fun q ↦ by
    rw [one_pow, mul_one]
    exact one_le_pow₀ (by exact_mod_cast Nat.succ_pos q)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero) (1 / 2) (by positivity)
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (zero_le_one.trans (hge1 N))] at hlt
  linarith [hge1 N]

/-- **Reverse inclusion in Kurzweil's theorem** (under standard Lean axioms): for all
$m, n \ge 1$,
$\bigcap_{\psi \in \mathcal{D}_{m,n}} V_{m,n}(\psi) \subseteq \mathbf{Bad}^{\bm{0}}(m, n)$. -/
theorem iInter_kurzweilSet_subset_badlyApproxMat_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (⋂ (ψ : ℕ → ℝ) (_ : IsDivergentApproxRate m n ψ), kurzweilSet m n ψ) ⊆
      badlyApproxMat m n 0 := by
  intro A hA
  have hA1 : A ∈ kurzweilSet m n (fun _ ↦ 1) := by
    simp only [mem_iInter] at hA
    exact hA (fun _ ↦ 1) isDivergentApproxRate_const_one
  by_contra hnot
  obtain ⟨ψ₀, hψ₀, hvol0⟩ :=
    exists_isDivergentApproxRate_volume_inhomWellApproxVec_eq_zero hm hn hA1.1 hnot
  simp only [mem_iInter] at hA
  have hvol1 := (hA ψ₀ hψ₀).2
  rw [hvol0] at hvol1
  exact zero_ne_one hvol1

end PaperLib.DiophantineApproximation
