module

public import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoSalie
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Combinatorics.Enumerative.Partition.GenFun

/-!
# Bruinier–Ono Orbit Unfolding and Partition Generating Function

This module establishes two core ingredients for the Bruinier–Ono algebraic formula for $p(n)$:

1. **Orbit unfolding** (`bruinierOnoPClass_finsum_eq_tsum_salie`): unfolds the finite sum over
   $\mathcal{Q}_n = \Gamma_0(6)\backslash \mathrm{BruinierOnoForm}(n)$ of `bruinierOnoP` (via
   `bruinierOnoP_eq_poincareInf_signed_sum`) into the absolutely convergent Salié–Maass series
   $\sum_{k \ge 1} B(k, n)\,\Phi(\pi\sqrt{24n - 1}/(6k))$.
2. **Partition generating function and global primitive**: proves Euler's identity
   $\sum_{m=0}^{\infty} p(m)\,q^m = (\mathrm{eulerFunction}\;q)^{-1}$ for $\|q\| < 1$
   (`hasSum_partition_mul_pow`) and constructs the explicit global holomorphic primitive
   `partPrimitive n` of `partIntegrand n τ = exp(-π i (24n - 1) τ / 12) / η(τ)` on $\mathbb{H}$
   with exact period `partPrimitive n (τ + 1) - partPrimitive n τ = p(n)`.
-/

open Complex Filter Finset Real Set Topology UpperHalfPlane
open PaperLib.NumberTheory.ClassFieldHecke
open scoped BigOperators MatrixGroups UpperHalfPlane PowerSeries.WithPiTopology

namespace TauCeti

/-! ### 1. Orbit Unfolding of `bruinierOnoPClass` into the Salié–Maass Series -/

private def IsLevel6Form (n : ℕ) (Q : BinaryQuadraticForm ℤ) : Prop :=
  0 < Q.a ∧ Q.discrim = 1 - 24 * (n : ℤ) ∧ (6 : ℤ) ∣ Q.a

private lemma mem_Gamma0_six_iff (γ : SL(2, ℤ)) :
    γ ∈ CongruenceSubgroup.Gamma0 6 ↔ (6 : ℤ) ∣ γ 1 0 := by
  simpa using (CongruenceSubgroup.Gamma0_mem (N := 6) (A := γ)).trans
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 6)

private lemma IsLevel6Form.mem_posDef {n : ℕ} (hn : 1 ≤ n) [NeZero (24 * n - 1)]
    {Q : BinaryQuadraticForm ℤ} (hQ : IsLevel6Form n Q) :
    Q ∈ BinaryQuadraticForm.posDef (24 * n - 1) := by
  rw [BinaryQuadraticForm.mem_posDef]
  exact ⟨by rw [hQ.2.1]; omega, hQ.1⟩

private noncomputable def IsLevel6Form.root {n : ℕ} (hn : 1 ≤ n) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsLevel6Form n Q) : ℍ :=
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  BinaryQuadraticForm.root (D := 24 * n - 1) ⟨Q, hQ.mem_posDef hn⟩

private lemma IsLevel6Form.of_gamma0 {n : ℕ} (hn : 1 ≤ n) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsLevel6Form n Q) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    IsLevel6Form n (γ • Q) := by
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  have hpos := SubMulAction.smul_mem (BinaryQuadraticForm.posDef (24 * n - 1)) γ (hQ.mem_posDef hn)
  rcases (mem_Gamma0_six_iff γ).mp hγ with ⟨r, hr⟩
  rcases hQ with ⟨_, hdisc, ⟨k, hk⟩⟩
  refine ⟨(BinaryQuadraticForm.mem_posDef.mp hpos).2,
    (BinaryQuadraticForm.discrim_smul γ Q).trans hdisc, ?_⟩
  rw [BinaryQuadraticForm.smul_a, hk, hr]
  exact ⟨k * γ 1 1 ^ 2 - Q.b * r * γ 1 1 + 6 * Q.c * r ^ 2, by ring⟩

private lemma IsLevel6Form.root_smul_gamma0 {n : ℕ} (hn : 1 ≤ n) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsLevel6Form n Q) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    (hQ.of_gamma0 hn hγ).root hn = γ • hQ.root hn := by
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  simp only [IsLevel6Form.root, ← BinaryQuadraticForm.root_smul]
  exact congrArg BinaryQuadraticForm.root (Subtype.ext rfl)

private lemma IsLevel6Form.smul_b_emod_12 {n : ℕ} {Q : BinaryQuadraticForm ℤ}
    (hQ : IsLevel6Form n Q) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    (γ • Q).b % 12 = Q.b % 12 := by
  rcases (mem_Gamma0_six_iff γ).mp hγ with ⟨r, hr⟩
  rcases hQ with ⟨_, _, ⟨k, hk⟩⟩
  have hdiff : (γ • Q).b - Q.b =
      12 * (Q.b * γ 0 1 * r - k * γ 0 1 * γ 1 1 - Q.c * γ 0 0 * r) := by
    rw [BinaryQuadraticForm.smul_b]
    linear_combination Q.b * γ.fin_two_mul_sub_mul_eq_one +
      (2 * Q.b * γ 0 1 - 2 * Q.c * γ 0 0) * hr - 2 * γ 0 1 * γ 1 1 * hk
  omega

private noncomputable def alMat : Fin 4 → GL (Fin 2) ℝ
  | 0 => 1
  | 1 => bruinierOnoW6
  | 2 => bruinierOnoW2
  | 3 => bruinierOnoW3

private def alSign : Fin 4 → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => -1

private def alResidue : Fin 4 → ℤ
  | 0 => 1
  | 1 => 11
  | 2 => 7
  | 3 => 5

private def alForm : Fin 4 → BinaryQuadraticForm ℤ → BinaryQuadraticForm ℤ
  | 0, Q => Q
  | 1, Q => ⟨6 * Q.c, -Q.b, Q.a / 6⟩
  | 2, Q => ⟨2 * Q.a + 6 * Q.b + 18 * Q.c, -2 * Q.a - 5 * Q.b - 12 * Q.c,
      Q.a / 2 + Q.b + 2 * Q.c⟩
  | 3, Q => ⟨3 * Q.a + 6 * Q.b + 12 * Q.c, -4 * Q.a - 7 * Q.b - 12 * Q.c,
      4 * (Q.a / 3) + 2 * Q.b + 3 * Q.c⟩

private def alConj (j : Fin 4) (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) : SL(2, ℤ) :=
  let a := γ 0 0; let b := γ 0 1; let r := γ 1 0 / 6; let d := γ 1 1
  have hr : γ 1 0 = 6 * r := by rcases (mem_Gamma0_six_iff γ).mp hγ with ⟨t, ht⟩; omega
  have hdet : a * d - b * (6 * r) = 1 := by
    have := γ.fin_two_mul_sub_mul_eq_one; rw [hr] at this; linarith
  match j with
  | 0 => γ
  | 1 => ⟨!![d, -r; -6 * b, a], by rw [Matrix.det_fin_two_of]; linarith⟩
  | 2 => ⟨!![-2 * a + 6 * r - 6 * b + 3 * d, a - 3 * r + 2 * b - d;
      6 * (-a + 2 * r - 3 * b + d), 3 * a - 6 * r + 6 * b - 2 * d], by
      rw [Matrix.det_fin_two_of]; linear_combination hdet⟩
  | 3 => ⟨!![-3 * a + 12 * r - 6 * b + 4 * d, 2 * a - 8 * r + 3 * b - 2 * d;
      6 * (-a + 3 * r - 2 * b + d), 4 * a - 12 * r + 6 * b - 3 * d], by
      rw [Matrix.det_fin_two_of]; linear_combination hdet⟩

private lemma alConj_mem_gamma0 (j : Fin 4) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    alConj j γ hγ ∈ CongruenceSubgroup.Gamma0 6 := by
  rw [mem_Gamma0_six_iff]
  fin_cases j
  · exact (mem_Gamma0_six_iff γ).mp hγ
  · exact ⟨-(γ 0 1), by simp [alConj]⟩
  · exact ⟨-(γ 0 0) + 2 * (γ 1 0 / 6) - 3 * γ 0 1 + γ 1 1, by simp [alConj]⟩
  · exact ⟨-(γ 0 0) + 3 * (γ 1 0 / 6) - 2 * γ 0 1 + γ 1 1, by simp [alConj]⟩

private lemma alForm_isLevel6 {n : ℕ} (hn : 1 ≤ n) (j : Fin 4) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsLevel6Form n Q) : IsLevel6Form n (alForm j Q) := by
  obtain ⟨ha, hdisc, ⟨k, hk⟩⟩ := hQ
  rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc
  have hc_pos : 0 < Q.c := by nlinarith [sq_nonneg Q.b]
  have h6 : Q.a / 6 = k := by omega
  have h2 : Q.a / 2 = 3 * k := by omega
  have h3 : Q.a / 3 = 2 * k := by omega
  rw [hk] at hdisc
  fin_cases j
  · exact ⟨ha, by
      rw [BinaryQuadraticForm.discrim_def, discrim]; dsimp [alForm]; rw [hk]; exact hdisc, ⟨k, hk⟩⟩
  · refine ⟨by dsimp [alForm]; omega, ?_, ⟨Q.c, rfl⟩⟩
    rw [BinaryQuadraticForm.discrim_def, discrim]; dsimp only [alForm]; rw [h6]
    linear_combination hdisc
  · refine ⟨?_, ?_, ⟨2 * k + Q.b + 3 * Q.c, by dsimp only [alForm]; omega⟩⟩
    · dsimp only [alForm]
      have hsq : 0 < 4 * Q.a * (Q.a + 3 * Q.b + 9 * Q.c) := by
        rw [hk]; nlinarith [sq_nonneg (2 * (6 * k) + 3 * Q.b)]
      nlinarith
    · rw [BinaryQuadraticForm.discrim_def, discrim]; dsimp only [alForm]; rw [h2, hk]
      linear_combination hdisc
  · refine ⟨?_, ?_, ⟨3 * k + Q.b + 2 * Q.c, by dsimp only [alForm]; omega⟩⟩
    · dsimp only [alForm]
      have hsq : 0 < 4 * Q.a * (Q.a + 2 * Q.b + 4 * Q.c) := by
        rw [hk]; nlinarith [sq_nonneg (2 * (6 * k) + 2 * Q.b)]
      nlinarith
    · rw [BinaryQuadraticForm.discrim_def, discrim]; dsimp only [alForm]; rw [h3, hk]
      linear_combination hdisc

private lemma alForm_b_emod_12 (j : Fin 4) {n : ℕ} {Q : BinaryQuadraticForm ℤ}
    (hQ : IsLevel6Form n Q) :
    ((alForm j Q).b % 12 = alResidue j ↔ Q.b % 12 = 1) ∧
    (Q.b % 12 = alResidue j → (alForm j Q).b % 12 = 1) := by
  rcases hQ with ⟨_, _, ⟨k, hk⟩⟩
  fin_cases j <;> dsimp only [alForm, alResidue] <;> omega

private lemma six_mul_sub_ne_zero (τ : ℍ) (c : ℝ) : (6 : ℂ) * (τ : ℂ) - (c : ℂ) ≠ 0 := fun h0 ↦ by
  have h := congrArg Complex.im h0
  simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
    Complex.ofReal_im, sub_zero, Complex.zero_im, UpperHalfPlane.coe_im] at h
  linarith [τ.im_pos]

private lemma alMat_smul_root {n : ℕ} (hn : 1 ≤ n) (j : Fin 4) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsLevel6Form n Q) :
    alMat j • hQ.root hn = (alForm_isLevel6 hn j hQ).root hn := by
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  have ⟨ha, hdisc, ⟨k, hk⟩⟩ := hQ
  have h6 : Q.a / 6 = k := by omega
  have h2 : Q.a / 2 = 3 * k := by omega
  have h3 : Q.a / 3 = 2 * k := by omega
  set τ : ℍ := hQ.root hn
  have hroot : (Q.a : ℂ) * (τ : ℂ) ^ 2 + (Q.b : ℂ) * (τ : ℂ) + (Q.c : ℂ) = 0 :=
    (BinaryQuadraticForm.eq_root_iff ⟨Q, hQ.mem_posDef hn⟩ τ).mp rfl
  have haC : (Q.a : ℂ) = 6 * (k : ℂ) := by exact_mod_cast hk
  change alMat j • τ =
    BinaryQuadraticForm.root ⟨alForm j Q, (alForm_isLevel6 hn j hQ).mem_posDef hn⟩
  rw [BinaryQuadraticForm.eq_root_iff]
  fin_cases j
  · simpa [alMat, alForm] using hroot
  · have hden : (6 : ℂ) * (τ : ℂ) ≠ 0 := by simpa using six_mul_sub_ne_zero τ 0
    have hτ0 : (τ : ℂ) ≠ 0 := fun h0 ↦ hden (by simp [h0])
    simp only [alMat, alForm, coe_bruinierOnoW6_smul, h6]
    push_cast; field_simp [hden, hτ0]; rw [haC] at hroot; linear_combination hroot
  · have hden : (6 : ℂ) * (τ : ℂ) - 2 ≠ 0 := by simpa using six_mul_sub_ne_zero τ 2
    simp only [alMat, alForm, coe_bruinierOnoW2_smul, h2]
    push_cast; field_simp [hden]; rw [haC] at hroot ⊢; linear_combination 2 * hroot
  · have hden : (6 : ℂ) * (τ : ℂ) - 3 ≠ 0 := by simpa using six_mul_sub_ne_zero τ 3
    simp only [alMat, alForm, coe_bruinierOnoW3_smul, h3]
    push_cast; field_simp [hden]; rw [haC] at hroot ⊢; linear_combination 3 * hroot

private lemma alMat_smul_smul (j : Fin 4) (τ : ℍ) : alMat j • (alMat j • τ) = τ := by
  ext
  fin_cases j
  · simp [alMat]
  · have h1 : (6 : ℂ) * (τ : ℂ) ≠ 0 := by simpa using six_mul_sub_ne_zero τ 0
    have h2 : (6 : ℂ) * (-1 / ((6 : ℂ) * (τ : ℂ))) ≠ 0 := by
      simpa [coe_bruinierOnoW6_smul] using six_mul_sub_ne_zero (bruinierOnoW6 • τ) 0
    simp only [alMat, coe_bruinierOnoW6_smul]; field_simp [h1, h2]
  · have h1 : (6 : ℂ) * (τ : ℂ) - 2 ≠ 0 := by simpa using six_mul_sub_ne_zero τ 2
    simp only [alMat, coe_bruinierOnoW2_smul]
    have ha : 2 * ((2 * (τ : ℂ) - 1) / (6 * (τ : ℂ) - 2)) - 1 =
        (-2 * (τ : ℂ)) / (6 * (τ : ℂ) - 2) := by
      rw [eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring
    have hb : 6 * ((2 * (τ : ℂ) - 1) / (6 * (τ : ℂ) - 2)) - 2 =
        (-2 : ℂ) / (6 * (τ : ℂ) - 2) := by
      rw [eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring
    rw [ha, hb, div_div_div_cancel_right₀ h1]; ring
  · have h1 : (6 : ℂ) * (τ : ℂ) - 3 ≠ 0 := by simpa using six_mul_sub_ne_zero τ 3
    simp only [alMat, coe_bruinierOnoW3_smul]
    have ha : 3 * ((3 * (τ : ℂ) - 2) / (6 * (τ : ℂ) - 3)) - 2 =
        (-3 * (τ : ℂ)) / (6 * (τ : ℂ) - 3) := by
      rw [eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring
    have hb : 6 * ((3 * (τ : ℂ) - 2) / (6 * (τ : ℂ) - 3)) - 3 =
        (-3 : ℂ) / (6 * (τ : ℂ) - 3) := by
      rw [eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring
    rw [ha, hb, div_div_div_cancel_right₀ h1]; ring

private lemma alMat_smul_gamma0 (j : Fin 4) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) (τ : ℍ) :
    alMat j • (γ • τ) = (alConj j γ hγ) • (alMat j • τ) := by
  have hr : γ 1 0 = 6 * (γ 1 0 / 6) := by
    rcases (mem_Gamma0_six_iff γ).mp hγ with ⟨t, ht⟩; omega
  have hrR : ((γ 1 0 : ℤ) : ℝ) = 6 * ((γ 1 0 / 6 : ℤ) : ℝ) := by exact_mod_cast hr
  have hmat : alMat j * Matrix.SpecialLinearGroup.mapGL ℝ γ =
      Matrix.SpecialLinearGroup.mapGL ℝ (alConj j γ hγ) * alMat j := by
    have hcoe : ∀ (g : SL(2, ℤ)) (a b : Fin 2),
        ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) a b = (g a b : ℝ) := fun _ _ _ ↦ rfl
    rcases j with ⟨j, hj⟩
    interval_cases j
    · simp [alMat, alConj]
    · apply Units.ext; ext i k
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hcoe]
      fin_cases i <;> fin_cases k <;>
        simp only [alMat, alConj, val_bruinierOnoW6, Fin.mk_one, Fin.isValue, Fin.zero_eta,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_mul,
          Int.cast_ofNat] <;> (try rw [hrR]) <;> ring
    · apply Units.ext; ext i k
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hcoe]
      fin_cases i <;> fin_cases k <;>
        simp only [alMat, alConj, val_bruinierOnoW2, Fin.mk_one, Fin.isValue,
          Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
          Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat] <;> (try rw [hrR]) <;> ring
    · apply Units.ext; ext i k
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hcoe]
      fin_cases i <;> fin_cases k <;>
        simp only [alMat, alConj, val_bruinierOnoW3, Fin.mk_one, Fin.isValue,
          Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
          Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat] <;> (try rw [hrR]) <;> ring
  change alMat j • ((Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ) =
    (Matrix.SpecialLinearGroup.mapGL ℝ (alConj j γ hγ)) • (alMat j • τ)
  rw [← mul_smul, hmat, mul_smul]

private lemma alForm_invol {n : ℕ} (hn : 1 ≤ n) (j : Fin 4) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsLevel6Form n Q) : alForm j (alForm j Q) = Q := by
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  have h1 := alForm_isLevel6 hn j hQ
  have h2 := alForm_isLevel6 hn j h1
  have hroot : h2.root hn = hQ.root hn := by
    rw [← alMat_smul_root hn j h1, ← alMat_smul_root hn j hQ, alMat_smul_smul]
  exact congrArg Subtype.val (BinaryQuadraticForm.root_injective hroot)

private lemma alForm_smul_gamma0 {n : ℕ} (hn : 1 ≤ n) (j : Fin 4) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsLevel6Form n Q) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    alForm j (γ • Q) = (alConj j γ hγ) • alForm j Q := by
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  have h1 := hQ.of_gamma0 hn hγ
  have h2 := alForm_isLevel6 hn j h1
  have h3 := (alForm_isLevel6 hn j hQ).of_gamma0 hn (alConj_mem_gamma0 j γ hγ)
  have hroot : h2.root hn = h3.root hn := by
    rw [← alMat_smul_root hn j h1, hQ.root_smul_gamma0 hn hγ, alMat_smul_gamma0 j hγ,
      alMat_smul_root hn j hQ, (alForm_isLevel6 hn j hQ).root_smul_gamma0 hn
        (alConj_mem_gamma0 j γ hγ)]
  exact congrArg Subtype.val (BinaryQuadraticForm.root_injective hroot)

private lemma not_mul_sq_eq_D_mul_sq {D a r m : ℤ} (hm : m = 1 ∨ m = 3)
    (hD4 : D % 4 = 3) (hD3 : D % 3 = 2) (hr : r ≠ 0) (heq : m * a ^ 2 = D * r ^ 2) : False := by
  set g : ℕ := Int.gcd a r
  have hg_pos : 0 < (g : ℤ) := Int.natCast_pos.mpr (Int.gcd_pos_iff.mpr (Or.inr hr))
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left a r
  obtain ⟨v, hv⟩ := Int.gcd_dvd_right a r
  have huv_cop : IsCoprime u v := by
    have h1 : Int.gcd u v = 1 := by
      have hgm := Int.gcd_mul_left (g : ℤ) u v
      rw [← hu, ← hv, Int.natAbs_natCast] at hgm
      have hgm' : g * 1 = g * Int.gcd u v := by rw [mul_one]; exact hgm
      exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) hgm').symm
    exact Int.isCoprime_iff_gcd_eq_one.mpr h1
  have huv_eq : m * u ^ 2 = D * v ^ 2 := by
    have hsq : (g : ℤ) ^ 2 * (m * u ^ 2) = (g : ℤ) ^ 2 * (D * v ^ 2) := by
      calc (g : ℤ) ^ 2 * (m * u ^ 2) = m * ((g : ℤ) * u) ^ 2 := by ring
        _ = m * a ^ 2 := by rw [← hu]
        _ = D * r ^ 2 := heq
        _ = D * ((g : ℤ) * v) ^ 2 := by rw [hv]
        _ = (g : ℤ) ^ 2 * (D * v ^ 2) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hg_pos)) hsq
  have hv_dvdm : v ^ 2 ∣ m :=
    (huv_cop.symm.pow_left (m := 2) |>.pow_right (n := 2)).dvd_of_dvd_mul_right
      ⟨D, by rw [huv_eq, mul_comm]⟩
  have hv_pos : 0 < v ^ 2 := by
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [mul_zero] at hv; exact absurd hv hr
    · exact sq_pos_of_ne_zero hv0
  rcases hm with rfl | rfl
  · have hv2 : v ^ 2 = 1 := by
      rcases hv_dvdm with ⟨q, hq⟩
      have hq_pos : 0 < q := by nlinarith
      nlinarith
    have hDsq : D = u ^ 2 := by rw [hv2] at huv_eq; linarith
    have hu4 : (u % 4) ^ 2 % 4 = u ^ 2 % 4 := by rw [sq, sq, ← Int.mul_emod]
    have h0 := Int.emod_nonneg u (by decide : (4 : ℤ) ≠ 0)
    have h4 := Int.emod_lt_of_pos u (by decide : (0 : ℤ) < 4)
    rw [← hDsq, hD4] at hu4
    interval_cases (u % 4) <;> omega
  · have hv2 : v ^ 2 = 1 := by
      rcases hv_dvdm with ⟨q, hq⟩
      have hq_pos : 0 < q := by nlinarith
      have hle : v ^ 2 ≤ 3 := by nlinarith
      have hv_hi : v ≤ 1 := by nlinarith
      have hv_lo : -1 ≤ v := by nlinarith
      have hv_ne : v ≠ 0 := by intro h0; rw [h0] at hv_pos; norm_num at hv_pos
      have hv_cases : v = 1 ∨ v = -1 := by omega
      rcases hv_cases with rfl | rfl <;> norm_num
    have hD3' : D = 3 * u ^ 2 := by rw [hv2] at huv_eq; linarith
    omega

private lemma stabilizer_level6_eq_pm_one {n : ℕ} (hn : 1 ≤ n) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsLevel6Form n Q) {γ : SL(2, ℤ)} (hfix : γ • Q = Q) : γ = 1 ∨ γ = -1 := by
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  set D : ℕ := 24 * n - 1
  have hD_disc : Q.b ^ 2 - 4 * Q.a * Q.c = -(D : ℤ) := by
    have := hQ.2.1; rw [BinaryQuadraticForm.discrim_def, discrim] at this; omega
  have hroot_fix : γ • hQ.root hn = hQ.root hn := by
    have h1 := BinaryQuadraticForm.root_smul (D := D) γ ⟨Q, hQ.mem_posDef hn⟩
    have h2 : γ • (⟨Q, hQ.mem_posDef hn⟩ : BinaryQuadraticForm.posDef D) =
        ⟨Q, hQ.mem_posDef hn⟩ := Subtype.ext hfix
    rw [h2] at h1; exact h1.symm
  have hden := UpperHalfPlane.denom_ne_zero γ (hQ.root hn)
  have hquad : (γ 1 0 : ℂ) * (hQ.root hn : ℂ) ^ 2 + ((γ 1 1 : ℂ) - (γ 0 0 : ℂ)) * (hQ.root hn : ℂ) -
      (γ 0 1 : ℂ) = 0 := by
    have h1 := congrArg UpperHalfPlane.coe hroot_fix
    rw [UpperHalfPlane.coe_specialLinearGroup_apply] at h1
    have h2 : (γ 0 0 : ℂ) * (hQ.root hn : ℂ) + (γ 0 1 : ℂ) =
        (hQ.root hn : ℂ) * ((γ 1 0 : ℂ) * (hQ.root hn : ℂ) + (γ 1 1 : ℂ)) :=
      (div_eq_iff hden).mp h1
    linear_combination -h2
  have hτ_sq : (hQ.root hn : ℂ) ^ 2 =
      -(((Q.b : ℂ) * (hQ.root hn : ℂ) + (Q.c : ℂ)) / (Q.a : ℂ)) := by
    have hr0 := (BinaryQuadraticForm.eq_root_iff ⟨Q, hQ.mem_posDef hn⟩ (hQ.root hn)).mp rfl
    have haC : (Q.a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hQ.1)
    field_simp [haC]; linear_combination hr0
  have hlin : (((Q.a : ℂ) * ((γ 1 1 : ℂ) - (γ 0 0 : ℂ)) - (γ 1 0 : ℂ) * (Q.b : ℂ)) *
      (hQ.root hn : ℂ) - ((γ 1 0 : ℂ) * (Q.c : ℂ) + (Q.a : ℂ) * (γ 0 1 : ℂ))) = 0 := by
    have haC : (Q.a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hQ.1)
    rw [hτ_sq] at hquad; field_simp [haC] at hquad; linear_combination hquad
  have h_im : (Q.a : ℝ) * ((γ 1 1 : ℝ) - (γ 0 0 : ℝ)) - (γ 1 0 : ℝ) * (Q.b : ℝ) = 0 := by
    have h1 := congrArg Complex.im hlin
    simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.sub_re, Complex.mul_re,
      Complex.intCast_im, Complex.intCast_re, zero_mul, mul_zero, add_zero, sub_zero,
      Complex.zero_im, UpperHalfPlane.coe_im] at h1
    exact (mul_eq_zero.mp h1).resolve_right (ne_of_gt (hQ.root hn).im_pos)
  have h_re : (γ 1 0 : ℝ) * (Q.c : ℝ) + (Q.a : ℝ) * (γ 0 1 : ℝ) = 0 := by
    have h1 := congrArg Complex.re hlin
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.sub_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, mul_zero, sub_zero, Complex.zero_re] at h1
    rw [h_im, zero_mul] at h1
    linarith
  have h1Z : Q.a * (γ 1 1 - γ 0 0) = Q.b * γ 1 0 := by
    have : (Q.a : ℝ) * ((γ 1 1 : ℝ) - (γ 0 0 : ℝ)) = (Q.b : ℝ) * (γ 1 0 : ℝ) := by linarith
    exact_mod_cast this
  have h2Z : Q.a * (-γ 0 1) = Q.c * γ 1 0 := by
    have : (Q.a : ℝ) * (-(γ 0 1 : ℝ)) = (Q.c : ℝ) * (γ 1 0 : ℝ) := by linarith
    exact_mod_cast this
  set t : ℤ := γ 0 0 + γ 1 1
  have htrace : Q.a ^ 2 * (4 - t ^ 2) = (D : ℤ) * (γ 1 0) ^ 2 := by
    have hdet := γ.fin_two_mul_sub_mul_eq_one
    have hstep : Q.a ^ 2 * (t ^ 2 - 4) =
        (Q.a * (γ 1 1 - γ 0 0)) ^ 2 + 4 * (Q.a * γ 0 1) * (Q.a * γ 1 0) := by
      dsimp only [t]; linear_combination 4 * Q.a ^ 2 * hdet
    have hqZ : Q.a * γ 0 1 = -(Q.c * γ 1 0) := by linarith
    rw [h1Z, hqZ] at hstep
    linear_combination -hstep - (γ 1 0) ^ 2 * hD_disc
  have hr0 : γ 1 0 = 0 := by
    by_contra hrne
    have hD_pos : 0 < (D : ℤ) := by dsimp [D]; omega
    have hD4 : (D : ℤ) % 4 = 3 := by dsimp [D]; omega
    have hD3 : (D : ℤ) % 3 = 2 := by dsimp [D]; omega
    have ht_le : t ^ 2 ≤ 4 := by nlinarith [sq_pos_of_ne_zero hrne, sq_pos_of_pos hQ.1]
    have ht_hi : t ≤ 2 := by nlinarith
    have ht_lo : -2 ≤ t := by nlinarith
    have ht_cases : t = 0 ∨ t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2 := by omega
    rcases ht_cases with ht0 | ht1 | htm1 | ht2 | htm2
    · exact not_mul_sq_eq_D_mul_sq (a := 2 * Q.a) (Or.inl rfl) hD4 hD3 hrne
        (by rw [ht0] at htrace; linear_combination htrace)
    · exact not_mul_sq_eq_D_mul_sq (a := Q.a) (Or.inr rfl) hD4 hD3 hrne
        (by rw [ht1] at htrace; linear_combination htrace)
    · exact not_mul_sq_eq_D_mul_sq (a := Q.a) (Or.inr rfl) hD4 hD3 hrne
        (by rw [htm1] at htrace; linear_combination htrace)
    · rw [ht2] at htrace; nlinarith [sq_pos_of_ne_zero hrne]
    · rw [htm2] at htrace; nlinarith [sq_pos_of_ne_zero hrne]
  rw [hr0, mul_zero] at h1Z h2Z
  have hsp : γ 1 1 = γ 0 0 := sub_eq_zero.mp ((mul_eq_zero.mp h1Z).resolve_left (ne_of_gt hQ.1))
  have hq0 : γ 0 1 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h2Z).resolve_left (ne_of_gt hQ.1))
  have hdet := γ.fin_two_mul_sub_mul_eq_one
  rw [hr0, hsp, mul_zero, sub_zero] at hdet
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨hp1, _⟩ | ⟨hp1, _⟩
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [hp1, hsp, hq0, hr0]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [hp1, hsp, hq0, hr0]

private def SaliePair (n : ℕ) : Type :=
  {p : ℕ+ × ℕ // p.2 < 12 * p.1.val ∧
    (24 * (p.1.val : ℤ)) ∣ ((p.2 : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) ∧
    chi12 (p.2 : ℤ) ≠ 0}

private lemma poincareSeed_level6_root {n : ℕ} (hn : 1 ≤ n) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsLevel6Form n Q) (k : ℕ+) (hk : Q.a = 6 * (k.val : ℤ)) :
    poincareSeed (hQ.root hn) =
      (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (k.val : ℝ))) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Q.b : ℂ) / ((12 * k.val : ℕ) : ℂ)) := by
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  have hre : (hQ.root hn).re = -(Q.b : ℝ) / (2 * (Q.a : ℝ)) :=
    BinaryQuadraticForm.re_root ⟨Q, hQ.mem_posDef hn⟩
  have him : (hQ.root hn).im = Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (2 * (Q.a : ℝ)) :=
    BinaryQuadraticForm.im_root ⟨Q, hQ.mem_posDef hn⟩
  have haR : (Q.a : ℝ) = 6 * (k.val : ℝ) := by exact_mod_cast hk
  have hkR : (k.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.property.ne'
  rw [poincareSeed_def, hre, him, haR]
  congr 1
  · congr 1; field_simp [hkR]
  · congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr k.property.ne']; ring

section PoincareRep
open PaperLib.MaassPoincare
private lemma summable_poincareInf_pos (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (τ : ℍ) :
    Summable fun p : {p : Gamma0Coset 6 // 0 < p.c} ↦
      poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p.val) * g) • τ) := by
  let M : {p : Gamma0Coset 6 // 0 < p.c} → SL(2, ℝ) :=
    fun p ↦ (gamma0CosetRep p.val).map (Int.castRingHom ℝ)
  have hM : ∀ p, Matrix.SpecialLinearGroup.mapGL ℝ (M p) =
      Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p.val) := fun p ↦ by ext i j; simp [M]
  obtain ⟨K₀, _, _, _, _, _, hbd⟩ := maassPoincareSeries_uniform_bounds M zero_lt_one
    (fun p ↦ by simpa [M] using sl2_int_bot_row_normSq_ge_one (gamma0CosetRep p.val))
    g hg (B := |τ.re|) (y₀ := τ.im) (y₁ := τ.im) τ.im_pos le_rfl
  exact Summable.of_norm_bounded ((summable_gamma0Coset_inv_sq_add_sq_sq 6).mul_left K₀)
    fun p ↦ by simpa [hM, M, gamma0CosetRep_bot_left, gamma0CosetRep_bot_right] using
      (hbd p τ le_rfl le_rfl le_rfl).1

private lemma summable_poincareInf (τ : ℍ) :
    Summable (fun p : Gamma0Coset 6 ↦ poincareSeed (gamma0CosetRep p • τ)) := by
  refine (summable_subtype_and_compl (s := {p : Gamma0Coset 6 | 0 < p.c})).mp ⟨?_, ?_⟩
  · refine (summable_poincareInf_pos 1 (by simp) τ).congr fun p ↦ ?_
    change poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p.val) * 1) • τ) = _
    rw [mul_one]; rfl
  · have : Subsingleton ({p : Gamma0Coset 6 | 0 < p.c}ᶜ : Set (Gamma0Coset 6)) := ⟨fun a b ↦ by
      have h0 : ∀ x : ({p : Gamma0Coset 6 | 0 < p.c}ᶜ : Set (Gamma0Coset 6)),
          x.val = ⟨0, 1, (isGamma0BottomRow_iff 6 _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩ := fun x ↦ by
        rcases (isGamma0BottomRow_iff 6 x.val.c x.val.d).mp x.val.cond with ⟨hc, hd⟩ | ⟨h, _, _⟩
        exacts [Gamma0Coset.ext hc hd, absurd h x.property]
      exact Subtype.ext ((h0 a).trans (h0 b).symm)⟩
    exact Summable.of_finite

private lemma poincareInf_split' (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (τ : ℍ) :
    poincareInf 6 (g • τ) = poincareSeed (g • τ) + maassPoincareSeriesInt
      (fun p : {p : Gamma0Coset 6 // 0 < p.c} ↦ gamma0CosetRep p.val) g τ :=
  poincareInf_split_of_summable 6 g τ (summable_poincareInf_pos g hg τ)

private noncomputable def poincareDiff (τ : ℍ) : ℂ :=
  bruinierOnoP τ - (poincareInf 6 τ + poincareInf 6 (bruinierOnoW6 • τ) -
    poincareInf 6 (bruinierOnoW2 • τ) - poincareInf 6 (bruinierOnoW3 • τ))

private lemma poincareDiff_smul_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6)
    (τ : ℍ) : poincareDiff (γ • τ) = poincareDiff τ := by
  obtain ⟨γ6, hγ6, h6⟩ := exists_conj_W6_gamma0 hγ
  obtain ⟨γ2, hγ2, h2⟩ := exists_conj_W2_gamma0 hγ
  obtain ⟨γ3, hγ3, h3⟩ := exists_conj_W3_gamma0 hγ
  simp only [poincareDiff, bruinierOnoP_smul_gamma0 hγ, poincareInf_smul_gamma0 hγ, h6,
    poincareInf_smul_gamma0 hγ6, h2, poincareInf_smul_gamma0 hγ2, h3, poincareInf_smul_gamma0 hγ3]

private lemma bruinierOnoP_eq_poincareInf_signed_sum (τ : ℍ) :
    bruinierOnoP τ = poincareInf 6 τ + poincareInf 6 (bruinierOnoW6 • τ) -
      poincareInf 6 (bruinierOnoW2 • τ) - poincareInf 6 (bruinierOnoW3 • τ) := by
  have hsumG : Summable fun p : {p : Gamma0Coset 6 // 0 < p.c} ↦
      (((gamma0CosetRep p.val 1 0 : ℝ) ^ 2 + (gamma0CosetRep p.val 1 1 : ℝ) ^ 2) ^ 2)⁻¹ := by
    simpa [gamma0CosetRep_bot_left, gamma0CosetRep_bot_right] using
      summable_gamma0Coset_inv_sq_add_sq_sq 6
  have hfn : ∀ g : GL (Fin 2) ℝ, 0 < g.val.det → (fun z : ℍ ↦ poincareInf 6 (g • z)) =
      fun z ↦ poincareSeed (g • z) + maassPoincareSeriesInt
        (fun p : {p : Gamma0Coset 6 // 0 < p.c} ↦ gamma0CosetRep p.val) g z :=
    fun g hg ↦ funext (poincareInf_split' g hg)
  have hcont_g : ∀ g : GL (Fin 2) ℝ, 0 < g.val.det →
      Continuous (fun z : ℍ ↦ poincareInf 6 (g • z)) := fun g hg ↦
    (hfn g hg).symm ▸ (continuous_poincareSeed.comp (continuous_const_smul g)).add
      (continuous_maassPoincareSeriesInt _ hsumG g hg)
  have hpde_g : ∀ g : GL (Fin 2) ℝ, 0 < g.val.det → ∀ τ₀ : ℍ,
      SatisfiesSlicePDE (fun z ↦ poincareInf 6 (g • z)) τ₀ := fun g hg τ₀ ↦
    (hfn g hg).symm ▸ satisfiesSlicePDE_add (poincareSeed_smul_satisfiesSlicePDE g hg τ₀)
      (maassPoincareSeriesInt_satisfiesSlicePDE _ hsumG g hg τ₀)
  refine sub_eq_zero.mp (eq_zero_of_satisfiesSlicePDE_of_fd_cusps (f := poincareDiff) ?_ ?_ ?_ ?_
    (by positivity : 0 < Real.sqrt 3 / 12) ?_ τ)
  · exact ((continuous_maassRaise0 differentiableOn_bruinierOnoG_ofComplex).congr
      fun z ↦ (bruinierOnoP_def z).symm).sub ((((by simpa using hcont_g 1 (by simp) :
      Continuous fun z ↦ poincareInf 6 z).add (hcont_g bruinierOnoW6 det_pos_W6)).sub
      (hcont_g bruinierOnoW2 det_pos_W2)).sub (hcont_g bruinierOnoW3 det_pos_W3))
  · intro τ₀; exact satisfiesSlicePDE_sub ((show bruinierOnoP = maassRaise0 bruinierOnoG from
        funext bruinierOnoP_def) ▸
      maassRaise0_satisfiesSlicePDE differentiableOn_bruinierOnoG_ofComplex τ₀)
      (satisfiesSlicePDE_sub (satisfiesSlicePDE_sub (satisfiesSlicePDE_add
        (by simpa using hpde_g 1 (by simp) τ₀) (hpde_g bruinierOnoW6 det_pos_W6 τ₀))
        (hpde_g bruinierOnoW2 det_pos_W2 τ₀)) (hpde_g bruinierOnoW3 det_pos_W3 τ₀))
  · have hr : Tendsto (fun z : ℍ ↦ (1 : ℝ) / (2 * Real.pi * z.im)) atImInfty (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi) Filter.tendsto_comap)
    have hpi_inv : Tendsto (fun z : ℍ ↦ (1 : ℂ) / (2 * (Real.pi : ℂ) * (z.im : ℂ))) atImInfty
        (𝓝 0) := by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hr
    have hp_tend : Tendsto (fun z : ℍ ↦ bruinierOnoP z -
        (1 - 1 / (2 * (Real.pi : ℂ) * (z.im : ℂ))) *
          (Function.Periodic.qParam (1 : ℝ) (z : ℂ))⁻¹) atImInfty (𝓝 0) := by
      have h1 := (tendsto_normalizedDerivOfComplex_bruinierOnoG_add_inv_qParam_atImInfty.neg.sub
        (tendsto_bruinierOnoG_sub_inv_qParam_add_ten_atImInfty.mul hpi_inv)).add
        (hpi_inv.const_mul (10 : ℂ))
      simp only [neg_zero, mul_zero, sub_zero, add_zero] at h1
      exact h1.congr fun z ↦ by rw [bruinierOnoP_eq_neg_normalizedDeriv_sub]; ring
    have h := (((hp_tend.sub (tendsto_poincareInf_sub_principal_atImInfty 6)).sub
      tendsto_poincareInf_W6_atImInfty).add tendsto_poincareInf_W2_atImInfty).add
      tendsto_poincareInf_W3_atImInfty
    simp only [sub_zero, add_zero] at h; exact h.congr fun z ↦ by simp only [poincareDiff]; ring
  · intro k z
    rw [poincareDiff_smul_gamma0 (by rw [mem_Gamma0_six_iff, ModularGroup.coe_T_zpow]; simp)]
  · intro g z hz_im
    obtain ⟨h, i, hh, hginv⟩ := exists_mem_gamma0Six_mul_cuspRep g
    rw [hginv, mul_smul, poincareDiff_smul_gamma0 hh]
    have him : ∀ (r : ℤ) (d : ℕ) (hd : 0 < d) (hd6 : d ≤ 6),
        Real.sqrt 3 / 12 ≤ (shiftDivUpperHalfPlane r d hd z).im := fun r d hd hd6 ↦ by
      have h1 : (shiftDivUpperHalfPlane r d hd z).im = z.im / (d : ℝ) := by
        have hc := congrArg Complex.im (coe_shiftDivUpperHalfPlane r d hd z)
        change (shiftDivUpperHalfPlane r d hd z).im = (((z : ℂ) + (r : ℂ)) / (d : ℂ)).im at hc
        rw [hc, show (d : ℂ) = ((d : ℝ) : ℂ) by simp, Complex.div_ofReal_im, Complex.add_im,
          Complex.intCast_im, add_zero]; rfl
      rw [h1]; calc Real.sqrt 3 / 12 = (Real.sqrt 3 / 2) / 6 := by ring
        _ ≤ z.im / 6 := div_le_div_of_nonneg_right hz_im (by norm_num)
        _ ≤ z.im / (d : ℝ) :=
          div_le_div_of_nonneg_left z.im_pos.le (by exact_mod_cast hd) (by exact_mod_cast hd6)
    have hshift : ∀ (m : ℕ) (r : ℤ) (d : ℕ) (hd : 0 < d),
        shiftDivUpperHalfPlane r d hd (ModularGroup.T ^ m • z) =
          shiftDivUpperHalfPlane (r + (m : ℤ)) d hd z := fun m r d hd ↦ by
      ext; simp only [coe_shiftDivUpperHalfPlane, UpperHalfPlane.modular_T_zpow_smul,
        show ModularGroup.T ^ m • z = (ModularGroup.T ^ (m : ℤ)) • z by rw [zpow_natCast],
        UpperHalfPlane.coe_vadd]; push_cast; ring
    have hden : ∀ (c : ℝ) (hc : 0 < c) (w : ℍ), (c : ℂ) * (w : ℂ) + 1 ≠ 0 := fun c hc w h0 ↦ by
      have hm := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_im, zero_mul, add_zero] at hm
      linarith [mul_pos hc w.im_pos, show c * w.im = 0 from hm]
    have hW6 (w : ℍ) : poincareDiff (bruinierOnoW6 • w) = poincareDiff w := by
      simp only [poincareDiff, bruinierOnoP_smul_W6, W6_smul_W6, poincareInf_W2_W6,
        poincareInf_W3_W6]; ring
    have hW2 (w : ℍ) : poincareDiff (bruinierOnoW2 • w) = -poincareDiff w := by
      simp only [poincareDiff, bruinierOnoP_smul_W2, W2_smul_W2, poincareInf_W6_W2,
        poincareInf_W3_W2]; ring
    have hW3 (w : ℍ) : poincareDiff (bruinierOnoW3 • w) = -poincareDiff w := by
      simp only [poincareDiff, bruinierOnoP_smul_W3, W3_smul_W3, poincareInf_W6_W3,
        poincareInf_W2_W3]; ring
    rcases gamma0SixCuspRep_eq i with ⟨-, hR⟩ | ⟨m, -, hR⟩ | ⟨m, -, hR⟩ | ⟨m, -, hR⟩
    · exact ⟨z, by linarith [Real.sqrt_nonneg 3], by rw [hR, one_smul]⟩
    · refine ⟨shiftDivUpperHalfPlane (m : ℤ) 6 (by decide) z, him m 6 (by decide) le_rfl, ?_⟩
      have hS (w : ℍ) : ModularGroup.S • w =
          bruinierOnoW6 • shiftDivUpperHalfPlane 0 6 (by decide) w := by
        ext; rw [UpperHalfPlane.modular_S_smul]; simp only [coe_bruinierOnoW6_smul,
          coe_shiftDivUpperHalfPlane, Int.cast_zero, add_zero, Nat.cast_ofNat]
        field_simp [UpperHalfPlane.ne_zero w]
      rw [hR, mul_smul, hS, hW6, hshift, zero_add]
    · refine ⟨shiftDivUpperHalfPlane (1 + (m : ℤ)) 2 (by decide) z,
        him (1 + m) 2 (by decide) (by decide), ?_⟩
      have hC3 (w : ℍ) : cuspMat3 • w =
          bruinierOnoW2 • shiftDivUpperHalfPlane 1 2 (by decide) w := by
        have hd : (3 : ℂ) * (w : ℂ) + 1 ≠ 0 := by simpa using hden 3 (by norm_num) w
        ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_bruinierOnoW2_smul,
          coe_shiftDivUpperHalfPlane]; simp only [algebraMap_int_eq, Fin.isValue, coe_cuspMat3,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
          eq_intCast, Int.cast_one, ofReal_one, one_mul, Matrix.cons_val_one, Int.cast_zero,
          ofReal_zero, add_zero, Int.cast_ofNat, ofReal_ofNat, Nat.cast_ofNat]
        rw [show 6 * (((w : ℂ) + 1) / 2) - 2 = 3 * (w : ℂ) + 1 by ring, div_eq_div_iff hd hd]; ring
      rw [hR, mul_smul, hC3, hW2, norm_neg, hshift]
    · refine ⟨shiftDivUpperHalfPlane (2 + (m : ℤ)) 3 (by decide) z,
        him (2 + m) 3 (by decide) (by decide), ?_⟩
      have hC2 (w : ℍ) : cuspMat2 • w =
          bruinierOnoW3 • shiftDivUpperHalfPlane 2 3 (by decide) w := by
        have hd : (2 : ℂ) * (w : ℂ) + 1 ≠ 0 := by simpa using hden 2 (by norm_num) w
        ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_bruinierOnoW3_smul,
          coe_shiftDivUpperHalfPlane]; simp only [algebraMap_int_eq, Fin.isValue, coe_cuspMat2,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
          eq_intCast, Int.cast_one, ofReal_one, one_mul, Matrix.cons_val_one, Int.cast_zero,
          ofReal_zero, add_zero, Int.cast_ofNat, ofReal_ofNat, Nat.cast_ofNat]
        rw [show 6 * (((w : ℂ) + 2) / 3) - 3 = 2 * (w : ℂ) + 1 by ring, div_eq_div_iff hd hd]; ring
      rw [hR, mul_smul, hC2, hW3, norm_neg, hshift]
end PoincareRep

/-- Orbit unfolding: the finite Bruinier–Ono trace equals the Salié–Maass series. -/
public theorem bruinierOnoPClass_finsum_eq_tsum_salie {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun k : ℕ+ ↦
      salieSum k.val n *
        (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (k.val : ℝ))) : ℂ)) ∧
    (∑ᶠ q : BruinierOnoClassSet n, bruinierOnoPClass hn q) =
      ∑' k : ℕ+, salieSum k.val n *
        (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (k.val : ℝ))) : ℂ) := by
  have hfin : Finite (BruinierOnoClassSet n) := finite_bruinierOnoClassSet hn
  let fQ : Fintype (BruinierOnoClassSet n) := Fintype.ofFinite (BruinierOnoClassSet n)
  let rep : BruinierOnoClassSet n → BruinierOnoForm n := fun q ↦ Quotient.out q
  have hrep_mk : ∀ q, (⟦rep q⟧ : BruinierOnoClassSet n) = q := fun q ↦ Quotient.out_eq q
  have hrep_l6 : ∀ q, IsLevel6Form n (rep q).val := fun q ↦ by
    have h := (isBruinierOnoForm_iff n (rep q).val).mp (rep q).property
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hrep_b1 : ∀ q, (rep q).val.b % 12 = 1 := fun q ↦
    ((isBruinierOnoForm_iff n (rep q).val).mp (rep q).property).2.2.2
  have hrep_root : ∀ q, (rep q).property.root hn = (hrep_l6 q).root hn := fun q ↦ by
    have : NeZero (24 * n - 1) := ⟨by omega⟩
    rw [IsBruinierOnoForm.root_eq]; rfl
  let term : (BruinierOnoClassSet n × Fin 4) × Gamma0Coset 6 → ℂ := fun ⟨⟨q, j⟩, p⟩ ↦
    (alSign j : ℂ) * poincareSeed (gamma0CosetRep p • (alMat j • (hrep_l6 q).root hn))
  let fQF : Fintype (BruinierOnoClassSet n × Fin 4) := @instFintypeProd _ _ fQ inferInstance
  have hsum_term : Summable term := by
    have h1 : ∀ a : BruinierOnoClassSet n × Fin 4,
        Summable ({x : (BruinierOnoClassSet n × Fin 4) × Gamma0Coset 6 |
          x.1 = a}.indicator term) := fun a ↦ by
      rw [← summable_subtype_iff_indicator]
      let e : Gamma0Coset 6 ≃
          {x : (BruinierOnoClassSet n × Fin 4) × Gamma0Coset 6 // x.1 = a} :=
        { toFun := fun p ↦ ⟨(a, p), rfl⟩
          invFun := fun x ↦ x.val.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext h.symm rfl) }
      exact (e.summable_iff).mp
        ((summable_poincareInf (alMat a.2 • (hrep_l6 a.1).root hn)).mul_left _)
    refine (summable_sum (s := @Finset.univ _ fQF) (fun a _ ↦ h1 a)).congr fun x ↦ ?_
    rw [Finset.sum_eq_single x.1 (fun b _ hb ↦ Set.indicator_of_notMem (Ne.symm hb) _)
      (fun hx ↦ absurd (@Finset.mem_univ _ fQF _) hx), Set.indicator_of_mem rfl]
  have hLHS : (∑ᶠ q : BruinierOnoClassSet n, bruinierOnoPClass hn q) = ∑' x, term x := by
    rw [@finsum_eq_sum_of_fintype _ _ _ fQ]
    have hq_eq : ∀ q : BruinierOnoClassSet n,
        bruinierOnoPClass hn q =
          ∑ j : Fin 4, ∑' p : Gamma0Coset 6, term ((q, j), p) := fun q ↦ by
      have htn : ∀ f : Gamma0Coset 6 → ℂ, (∑' p, -f p) = -(∑' p, f p) := fun f ↦
        (tsum_neg (f := f)).trans (congrArg Neg.neg (tsum_congr fun _ ↦ rfl))
      conv_lhs => rw [← hrep_mk q]
      rw [bruinierOnoPClass_mk, hrep_root, bruinierOnoP_eq_poincareInf_signed_sum]
      simp only [Fin.sum_univ_four, term, alSign, alMat, poincareInf_def 6, one_smul,
        Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, htn]
      ring
    simp_rw [hq_eq, ← Finset.sum_product']
    rw [hsum_term.tsum_prod,
      tsum_eq_sum (s := (@Finset.univ _ fQ) ×ˢ (Finset.univ : Finset (Fin 4)))
        (fun a ha ↦ absurd (Finset.mem_product.mpr ⟨@Finset.mem_univ _ fQ a.1, Finset.mem_univ a.2⟩)
          ha)]
  let formOf : (BruinierOnoClassSet n × Fin 4) × Gamma0Coset 6 → BinaryQuadraticForm ℤ :=
    fun ⟨⟨q, j⟩, p⟩ ↦ gamma0CosetRep p • alForm j (rep q).val
  have hform_l6 : ∀ x, IsLevel6Form n (formOf x) := fun ⟨⟨q, j⟩, p⟩ ↦
    (alForm_isLevel6 hn j (hrep_l6 q)).of_gamma0 hn (gamma0CosetRep_mem_gamma0 p)
  have hform_b12 : ∀ x, (formOf x).b % 12 = alResidue x.1.2 := fun ⟨⟨q, j⟩, p⟩ ↦ by
    rw [(alForm_isLevel6 hn j (hrep_l6 q)).smul_b_emod_12 (gamma0CosetRep_mem_gamma0 p)]
    exact (alForm_b_emod_12 j (hrep_l6 q)).1.mpr (hrep_b1 q)
  have hform_root : ∀ x,
      (hform_l6 x).root hn =
        gamma0CosetRep x.2 • (alMat x.1.2 • (hrep_l6 x.1.1).root hn) := fun ⟨⟨q, j⟩, p⟩ ↦ by
    rw [(alForm_isLevel6 hn j (hrep_l6 q)).root_smul_gamma0 hn (gamma0CosetRep_mem_gamma0 p),
      alMat_smul_root hn j (hrep_l6 q)]
  have hdiv6 : ∀ {a : ℤ}, 0 < a → (6 : ℤ) ∣ a →
      0 < (a / 6).toNat ∧ a = 6 * ((a / 6).toNat : ℤ) := fun {a} ha ⟨k0, hk0⟩ ↦ by
    have hk0_pos : 0 < k0 := by omega
    have hq : a / 6 = k0 := by omega
    rw [hq]; omega
  let kOf : (BruinierOnoClassSet n × Fin 4) × Gamma0Coset 6 → ℕ+ := fun x ↦
    ⟨((formOf x).a / 6).toNat, (hdiv6 (hform_l6 x).1 (hform_l6 x).2.2).1⟩
  have hkOf_eq : ∀ x, (formOf x).a = 6 * ((kOf x).val : ℤ) := fun x ↦
    (hdiv6 (hform_l6 x).1 (hform_l6 x).2.2).2
  let bOf : (BruinierOnoClassSet n × Fin 4) × Gamma0Coset 6 → ℕ := fun x ↦
    ((formOf x).b % (12 * ((kOf x).val : ℤ))).toNat
  have hbOf_lt : ∀ x, bOf x < 12 * (kOf x).val := fun x ↦ by
    have hpos : (0 : ℤ) < 12 * ((kOf x).val : ℤ) :=
      mul_pos (by decide) (Int.natCast_pos.mpr (kOf x).pos)
    have h0 := Int.emod_nonneg (formOf x).b hpos.ne'
    have h1 := Int.emod_lt_of_pos (formOf x).b hpos
    dsimp only [bOf]; omega
  have hbOf_mod : ∀ x, (bOf x : ℤ) = (formOf x).b % (12 * ((kOf x).val : ℤ)) := fun x ↦ by
    have hpos : (0 : ℤ) < 12 * ((kOf x).val : ℤ) :=
      mul_pos (by decide) (Int.natCast_pos.mpr (kOf x).pos)
    have h0 := Int.emod_nonneg (formOf x).b hpos.ne'
    dsimp only [bOf]; omega
  have hbOf_12 : ∀ x, (bOf x : ℤ) % 12 = alResidue x.1.2 := fun x ↦ by
    have h12 : (12 : ℤ) ∣ 12 * ((kOf x).val : ℤ) := dvd_mul_right _ _
    rw [hbOf_mod x, Int.emod_emod_of_dvd _ h12]; exact hform_b12 x
  let Φ : (BruinierOnoClassSet n × Fin 4) × Gamma0Coset 6 → SaliePair n := fun x ↦
    ⟨(kOf x, bOf x), hbOf_lt x, by
      have hdisc := (hform_l6 x).2.1
      rw [BinaryQuadraticForm.discrim_def, discrim, hkOf_eq x] at hdisc
      have hsub : (bOf x : ℤ) ^ 2 - (formOf x).b ^ 2 =
          ((formOf x).b / (12 * ((kOf x).val : ℤ))) * (-12 * ((kOf x).val : ℤ)) *
            ((bOf x : ℤ) + (formOf x).b) := by
        have hdm := Int.mul_ediv_add_emod (formOf x).b (12 * ((kOf x).val : ℤ))
        rw [← hbOf_mod x] at hdm
        linear_combination ((bOf x : ℤ) + (formOf x).b) * hdm
      have heven : (2 : ℤ) ∣ ((bOf x : ℤ) + (formOf x).b) := by
        have h1 : (bOf x : ℤ) % 12 = alResidue x.1.2 := hbOf_12 x
        have h2 : (formOf x).b % 12 = alResidue x.1.2 := hform_b12 x
        have hodd : alResidue x.1.2 % 2 = 1 := by
          rcases x with ⟨⟨_, j⟩, _⟩; fin_cases j <;> simp [alResidue]
        have h1' : (bOf x : ℤ) % 2 = 1 := by omega
        have h2' : (formOf x).b % 2 = 1 := by omega
        omega
      rcases heven with ⟨s, hs⟩
      refine ⟨(formOf x).c - ((formOf x).b / (12 * ((kOf x).val : ℤ))) * s, ?_⟩
      rw [hs] at hsub
      have hD : ((24 * n - 1 : ℕ) : ℤ) = 24 * (n : ℤ) - 1 := by omega
      rw [hD]; linear_combination hsub + hdisc, by
      rw [chi12_ne_zero_iff, hbOf_12 x]
      rcases x with ⟨⟨_, j⟩, _⟩; fin_cases j <;> simp [alResidue]⟩
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rintro ⟨⟨q₁, j₁⟩, p₁⟩ ⟨⟨q₂, j₂⟩, p₂⟩ heq
      have hkb : (Φ ((q₁, j₁), p₁)).val = (Φ ((q₂, j₂), p₂)).val := congrArg Subtype.val heq
      have hk_eq : kOf ((q₁, j₁), p₁) = kOf ((q₂, j₂), p₂) := congrArg Prod.fst hkb
      have hb_eq : bOf ((q₁, j₁), p₁) = bOf ((q₂, j₂), p₂) := congrArg Prod.snd hkb
      have hj_eq : j₁ = j₂ := by
        have h1 := hbOf_12 ((q₁, j₁), p₁); have h2 := hbOf_12 ((q₂, j₂), p₂)
        rw [hb_eq] at h1
        have hres : alResidue j₁ = alResidue j₂ := h1.symm.trans h2
        fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (dsimp [alResidue] at hres; omega)
      subst hj_eq
      set Q₁' := formOf ((q₁, j₁), p₁); set Q₂' := formOf ((q₂, j₁), p₂)
      have ha_eq : Q₁'.a = Q₂'.a := by
        rw [hkOf_eq ((q₁, j₁), p₁), hkOf_eq ((q₂, j₁), p₂), hk_eq]
      have hb_mod_eq : Q₁'.b % (2 * Q₁'.a) = Q₂'.b % (2 * Q₁'.a) := by
        have h12 : 2 * Q₁'.a = 12 * ((kOf ((q₁, j₁), p₁)).val : ℤ) := by
          rw [hkOf_eq ((q₁, j₁), p₁)]; ring
        have h12' : 2 * Q₁'.a = 12 * ((kOf ((q₂, j₁), p₂)).val : ℤ) := by
          rw [← hk_eq]; exact h12
        rw [h12, ← hbOf_mod ((q₁, j₁), p₁), ← h12, h12', ← hbOf_mod ((q₂, j₁), p₂), hb_eq]
      obtain ⟨m, hm⟩ : (2 * Q₁'.a) ∣ (Q₁'.b - Q₂'.b) :=
        Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hb_mod_eq, sub_self, Int.zero_emod])
      have hT_eq : ModularGroup.T ^ m • Q₁' = Q₂' := by
        have h1 := hform_l6 ((q₁, j₁), p₁); have h2 := hform_l6 ((q₂, j₁), p₂)
        have hTa : (ModularGroup.T ^ m • Q₁').a = Q₂'.a := by
          rw [BinaryQuadraticForm.smul_a, ModularGroup.coe_T_zpow]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
            zero_mul, sq, ha_eq]
          ring
        have hTb : (ModularGroup.T ^ m • Q₁').b = Q₂'.b := by
          rw [BinaryQuadraticForm.smul_b, ModularGroup.coe_T_zpow]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
            mul_zero, add_zero, sub_zero]
          linarith
        have hTd : (ModularGroup.T ^ m • Q₁').discrim = Q₂'.discrim := by
          rw [BinaryQuadraticForm.discrim_smul, h1.2.1, h2.2.1]
        rw [BinaryQuadraticForm.discrim_def, discrim, BinaryQuadraticForm.discrim_def, discrim,
          hTa, hTb] at hTd
        have hTc : (ModularGroup.T ^ m • Q₁').c = Q₂'.c := by
          have : 4 * Q₂'.a * ((ModularGroup.T ^ m • Q₁').c - Q₂'.c) = 0 := by linarith
          have ha2_ne : 4 * Q₂'.a ≠ 0 := by have hpos : 0 < Q₂'.a := h2.1; omega
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha2_ne)
        exact BinaryQuadraticForm.ext hTa hTb hTc
      set δ : SL(2, ℤ) := (gamma0CosetRep p₂)⁻¹ * ModularGroup.T ^ m * gamma0CosetRep p₁
      have hT_mem : ModularGroup.T ^ m ∈ CongruenceSubgroup.Gamma0 6 := by
        rw [mem_Gamma0_six_iff, ModularGroup.coe_T_zpow]
        simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, dvd_zero]
      have hδ_mem : δ ∈ CongruenceSubgroup.Gamma0 6 :=
        (CongruenceSubgroup.Gamma0 6).mul_mem
          ((CongruenceSubgroup.Gamma0 6).mul_mem
            ((CongruenceSubgroup.Gamma0 6).inv_mem (gamma0CosetRep_mem_gamma0 p₂)) hT_mem)
          (gamma0CosetRep_mem_gamma0 p₁)
      have hδ_smul : δ • alForm j₁ (rep q₁).val = alForm j₁ (rep q₂).val := by
        simp only [δ, mul_smul]
        change (gamma0CosetRep p₂)⁻¹ • (ModularGroup.T ^ m • Q₁') = _
        rw [hT_eq]; exact inv_smul_smul _ _
      have hq_eq : q₁ = q₂ := by
        have h1 := congrArg (alForm j₁) hδ_smul
        rw [alForm_smul_gamma0 hn j₁ (alForm_isLevel6 hn j₁ (hrep_l6 q₁)) hδ_mem,
          alForm_invol hn j₁ (hrep_l6 q₁), alForm_invol hn j₁ (hrep_l6 q₂)] at h1
        rw [← hrep_mk q₁, ← hrep_mk q₂]
        exact (bruinierOnoClassSet_mk_eq_iff n (rep q₁) (rep q₂)).mpr
          ⟨alConj j₁ δ hδ_mem, alConj_mem_gamma0 j₁ δ hδ_mem, h1⟩
      subst hq_eq
      have hpm := stabilizer_level6_eq_pm_one hn (alForm_isLevel6 hn j₁ (hrep_l6 q₁)) hδ_smul
      have hp_eq : p₁ = p₂ := by
        have hrel : ModularGroup.T ^ m * gamma0CosetRep p₁ = gamma0CosetRep p₂ ∨
            ModularGroup.T ^ m * gamma0CosetRep p₁ = -(gamma0CosetRep p₂) := by
          rcases hpm with h1 | hm1
          · left; have := congrArg (gamma0CosetRep p₂ * ·) h1
            simpa [δ, mul_assoc] using this
          · right; have := congrArg (gamma0CosetRep p₂ * ·) hm1
            simpa [δ, mul_assoc] using this
        have hbot : ∀ (g : SL(2, ℤ)),
            (ModularGroup.T ^ m * g) 1 0 = g 1 0 ∧
            (ModularGroup.T ^ m * g) 1 1 = g 1 1 := fun g ↦ by
          constructor <;>
          · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
              ModularGroup.coe_T_zpow, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            ring
        rcases hrel with hpos | hneg
        · have hc : (p₁.c : ℤ) = (p₂.c : ℤ) := by
            rw [← gamma0CosetRep_bot_left p₁, ← gamma0CosetRep_bot_left p₂,
              ← (hbot (gamma0CosetRep p₁)).1, hpos]
          have hd : p₁.d = p₂.d := by
            rw [← gamma0CosetRep_bot_right p₁, ← gamma0CosetRep_bot_right p₂,
              ← (hbot (gamma0CosetRep p₁)).2, hpos]
          exact Gamma0Coset.ext (by exact_mod_cast hc) hd
        · have hc : (p₁.c : ℤ) = -(p₂.c : ℤ) := by
            rw [← gamma0CosetRep_bot_left p₁, ← gamma0CosetRep_bot_left p₂,
              ← (hbot (gamma0CosetRep p₁)).1, hneg]; rfl
          have hd : p₁.d = -p₂.d := by
            rw [← gamma0CosetRep_bot_right p₁, ← gamma0CosetRep_bot_right p₂,
              ← (hbot (gamma0CosetRep p₁)).2, hneg]; rfl
          rcases (isGamma0BottomRow_iff 6 p₁.c p₁.d).mp p₁.cond with ⟨_, hd1⟩ | ⟨hp1, _, _⟩
          · rcases (isGamma0BottomRow_iff 6 p₂.c p₂.d).mp p₂.cond with ⟨_, hd2⟩ | ⟨hp2, _, _⟩
              <;> omega
          · omega
      rw [hp_eq]
    · rintro ⟨⟨k, b⟩, hb_lt, ⟨c, hc⟩, hchi⟩
      set Q' : BinaryQuadraticForm ℤ := ⟨6 * (k.val : ℤ), (b : ℤ), c⟩
      have hk_pos : 0 < k.val := k.property
      have hQ' : IsLevel6Form n Q' := by
        refine ⟨by dsimp [Q']; positivity, ?_, ⟨(k.val : ℤ), rfl⟩⟩
        rw [BinaryQuadraticForm.discrim_def, discrim]; dsimp only [Q']
        have hD : ((24 * n - 1 : ℕ) : ℤ) = 24 * (n : ℤ) - 1 := by omega
        linarith
      obtain ⟨j, hj⟩ : ∃ j : Fin 4, (b : ℤ) % 12 = alResidue j := by
        rcases (chi12_ne_zero_iff (b : ℤ)).mp hchi with h | h | h | h
        · exact ⟨0, h⟩
        · exact ⟨3, h⟩
        · exact ⟨2, h⟩
        · exact ⟨1, h⟩
      have hQ0_l6 := alForm_isLevel6 hn j hQ'
      have hQ0_bo : IsBruinierOnoForm n (alForm j Q') := by
        rw [isBruinierOnoForm_iff]
        exact ⟨hQ0_l6.1, hQ0_l6.2.1, hQ0_l6.2.2, (alForm_b_emod_12 j hQ').2 hj⟩
      set q : BruinierOnoClassSet n := ⟦⟨alForm j Q', hQ0_bo⟩⟧
      obtain ⟨δ₀, hδ₀, hδ₀_eq⟩ := (bruinierOnoClassSet_mk_eq_iff n (rep q) ⟨alForm j Q', hQ0_bo⟩).mp
        (hrep_mk q)
      set δ : SL(2, ℤ) := alConj j δ₀ hδ₀
      have hδ_mem : δ ∈ CongruenceSubgroup.Gamma0 6 := alConj_mem_gamma0 j δ₀ hδ₀
      have hδ_eq : δ • alForm j (rep q).val = Q' := by
        rw [← alForm_smul_gamma0 hn j (hrep_l6 q) hδ₀, hδ₀_eq, alForm_invol hn j hQ']
      set p : Gamma0Coset 6 :=
        if h0 : δ 1 0 = 0 then ⟨0, 1, (isGamma0BottomRow_iff 6 _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
        else if hpos : 0 < δ 1 0 then
          ⟨(δ 1 0).toNat, δ 1 1, (isGamma0BottomRow_iff 6 _ _).mpr (Or.inr ⟨by omega, by
            rcases (mem_Gamma0_six_iff δ).mp hδ_mem with ⟨t, ht⟩
            exact ⟨t.toNat, by omega⟩, by
            have hcop : IsCoprime (δ 1 0) (δ 1 1) :=
              ⟨-(δ 0 1), δ 0 0, by linarith [δ.fin_two_mul_sub_mul_eq_one]⟩
            have := Int.isCoprime_iff_gcd_eq_one.mp hcop
            rwa [Int.natCast_toNat_eq_self.mpr hpos.le]⟩)⟩
        else
          ⟨(-δ 1 0).toNat, -δ 1 1, (isGamma0BottomRow_iff 6 _ _).mpr (Or.inr ⟨by omega, by
            rcases (mem_Gamma0_six_iff δ).mp hδ_mem with ⟨t, ht⟩
            exact ⟨(-t).toNat, by omega⟩, by
            have hcop : IsCoprime (-δ 1 0) (-δ 1 1) :=
              ⟨δ 0 1, -(δ 0 0), by linarith [δ.fin_two_mul_sub_mul_eq_one]⟩
            have := Int.isCoprime_iff_gcd_eq_one.mp hcop
            rwa [Int.natCast_toNat_eq_self.mpr (by omega)]⟩)⟩
      have hrel : ∃ m : ℤ, gamma0CosetRep p = ModularGroup.T ^ m * δ ∨
          gamma0CosetRep p = -(ModularGroup.T ^ m * δ) := by
        have hbot_pm : (gamma0CosetRep p 1 0 = δ 1 0 ∧ gamma0CosetRep p 1 1 = δ 1 1) ∨
            (gamma0CosetRep p 1 0 = -δ 1 0 ∧ gamma0CosetRep p 1 1 = -δ 1 1) := by
          rw [gamma0CosetRep_bot_left, gamma0CosetRep_bot_right]
          by_cases h0 : δ 1 0 = 0
          · have hpc : p.c = 0 := by simp [p, h0]
            have hpd : p.d = 1 := by simp [p, h0]
            rw [hpc, hpd]
            have hdet := δ.fin_two_mul_sub_mul_eq_one
            rw [h0, mul_zero, sub_zero] at hdet
            rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd1⟩ | ⟨_, hd1⟩
            · left; exact ⟨by simp [h0], by simp [hd1]⟩
            · right; exact ⟨by simp [h0], by simp [hd1]⟩
          · by_cases hpos' : 0 < δ 1 0
            · have hpc : p.c = (δ 1 0).toNat := by simp [p, h0, hpos']
              have hpd : p.d = δ 1 1 := by simp [p, h0, hpos']
              rw [hpc, hpd]; left; exact ⟨Int.toNat_of_nonneg hpos'.le, rfl⟩
            · have hpc : p.c = (-δ 1 0).toNat := by simp [p, h0, hpos']
              have hpd : p.d = -δ 1 1 := by simp [p, h0, hpos']
              rw [hpc, hpd]; right; exact ⟨Int.toNat_of_nonneg (by omega), rfl⟩
        set u : SL(2, ℤ) := gamma0CosetRep p * δ⁻¹
        have hu10 : u 1 0 = 0 := by
          have hmul : u 1 0 = gamma0CosetRep p 1 0 * (δ⁻¹) 0 0 +
              gamma0CosetRep p 1 1 * (δ⁻¹) 1 0 := by
            simp only [u, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
          have hi00 : (δ⁻¹) 0 0 = δ 1 1 := by rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
          have hi10 : (δ⁻¹) 1 0 = -δ 1 0 := by rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
          rw [hi00, hi10] at hmul
          rcases hbot_pm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hmul, h1, h2] <;> ring
        have hdet := u.fin_two_mul_sub_mul_eq_one
        rw [hu10, mul_zero, sub_zero] at hdet
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
        · set m0 : ℤ := u 0 1
          refine ⟨m0, Or.inl ?_⟩
          have huT : u = ModularGroup.T ^ m0 := by
            apply Subtype.ext
            rw [ModularGroup.coe_T_zpow]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [ha, hd, hu10, m0]
          calc gamma0CosetRep p = u * δ := by simp [u]
            _ = ModularGroup.T ^ m0 * δ := by rw [huT]
        · set m0 : ℤ := -u 0 1
          refine ⟨m0, Or.inr ?_⟩
          have huT : u = -(ModularGroup.T ^ m0) := by
            apply Subtype.ext
            rw [Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [ha, hd, hu10, m0]
          calc gamma0CosetRep p = u * δ := by simp [u]
            _ = -(ModularGroup.T ^ m0 * δ) := by rw [huT, neg_mul]
      refine ⟨((q, j), p), Subtype.ext ?_⟩
      rcases hrel with ⟨m, hm⟩
      have hQf : formOf ((q, j), p) = ModularGroup.T ^ m • Q' := by
        dsimp only [formOf]
        have hneg : ∀ (g : SL(2, ℤ)) (F : BinaryQuadraticForm ℤ), (-g) • F = g • F := fun g F ↦ by
          apply BinaryQuadraticForm.ext <;>
            simp only [BinaryQuadraticForm.smul_a, BinaryQuadraticForm.smul_b,
              BinaryQuadraticForm.smul_c, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply] <;>
            ring
        rcases hm with hm | hm
        · rw [hm, mul_smul, hδ_eq]
        · rw [hm, hneg, mul_smul, hδ_eq]
      have hQa : (formOf ((q, j), p)).a = 6 * (k.val : ℤ) := by
        rw [hQf, BinaryQuadraticForm.smul_a, ModularGroup.coe_T_zpow]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
          zero_mul, sq, Q']
        ring
      have hQb : (formOf ((q, j), p)).b = (b : ℤ) - 12 * (k.val : ℤ) * m := by
        rw [hQf, BinaryQuadraticForm.smul_b, ModularGroup.coe_T_zpow]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
          mul_zero, add_zero, sub_zero, Q']
        ring
      have hk_val : kOf ((q, j), p) = k := by
        apply Subtype.ext; dsimp [kOf]
        rw [hQa, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]; rfl
      refine Prod.ext hk_val ?_
      dsimp only [Φ, bOf]
      rw [hk_val, hQb, show (b : ℤ) - 12 * (k.val : ℤ) * m =
          (b : ℤ) + 12 * (k.val : ℤ) * (-m) by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg b) (by exact_mod_cast hb_lt), Int.toNat_natCast]
  let eΦ := Equiv.ofBijective Φ hΦ_bij
  let gSal : SaliePair n → ℂ := fun y ↦
    (chi12 (y.val.2 : ℤ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y.val.2 : ℂ) / ((12 * y.val.1.val : ℕ) : ℂ)) *
      (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (y.val.1.val : ℝ))) : ℂ)
  have hterm_eq : ∀ x, term x = gSal (eΦ x) := fun x ↦ by
    set k : ℕ+ := kOf x
    set b : ℕ := bOf x
    have hk_phi : (eΦ x).val.1 = k := rfl
    have hb_phi : (eΦ x).val.2 = b := rfl
    have hka : (formOf x).a = 6 * (k.val : ℤ) := hkOf_eq x
    have hb_mod : (b : ℤ) = (formOf x).b % (12 * (k.val : ℤ)) := hbOf_mod x
    have hchi_eq : chi12 (b : ℤ) = alSign x.1.2 := by
      have hbm : (b : ℤ) % 12 = alResidue x.1.2 := hbOf_12 x
      rcases x with ⟨⟨_, j⟩, _⟩
      fin_cases j <;> (dsimp only [alResidue, alSign] at hbm ⊢; simp [chi12_def, hbm])
    dsimp only [term, gSal]
    rw [hk_phi, hb_phi, ← hform_root x, poincareSeed_level6_root hn (hform_l6 x) k hka, ← hchi_eq]
    have hexp_eq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((formOf x).b : ℂ) /
        ((12 * k.val : ℕ) : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / ((12 * k.val : ℕ) : ℂ)) := by
      have hdiv := Int.mul_ediv_add_emod (formOf x).b (12 * (k.val : ℤ))
      rw [← hb_mod] at hdiv
      have hdivC : ((formOf x).b : ℂ) =
          (b : ℂ) + 12 * (k.val : ℂ) * (((formOf x).b / (12 * (k.val : ℤ)) : ℤ) : ℂ) := by
        have : (formOf x).b = (b : ℤ) + 12 * (k.val : ℤ) * ((formOf x).b / (12 * (k.val : ℤ))) := by
          linarith
        exact_mod_cast this
      have hkC : (k.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.property.ne'
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((formOf x).b : ℂ) / ((12 * k.val : ℕ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / ((12 * k.val : ℕ) : ℂ) +
        (((formOf x).b / (12 * (k.val : ℤ)) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          rw [hdivC]; push_cast; field_simp [hkC],
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_eq]; ring
  have hsum_sal : Summable gSal := (eΦ.summable_iff).mp (hsum_term.congr hterm_eq)
  let eSigma : SaliePair n ≃ Σ k : ℕ+, {b : ℕ // b < 12 * k.val ∧
      (24 * (k.val : ℤ)) ∣ ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) ∧ chi12 (b : ℤ) ≠ 0} :=
    { toFun := fun y ↦ ⟨y.val.1, ⟨y.val.2, y.property⟩⟩
      invFun := fun z ↦ ⟨(z.1, z.2.val), z.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_sigma : Summable (fun z ↦ gSal (eSigma.symm z)) :=
    (eSigma.symm.summable_iff).mpr hsum_sal
  have hfiber : ∀ k : ℕ+,
      (∑' b : {b : ℕ // b < 12 * k.val ∧
        (24 * (k.val : ℤ)) ∣ ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) ∧ chi12 (b : ℤ) ≠ 0},
        gSal (eSigma.symm ⟨k, b⟩)) =
      salieSum k.val n *
        (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (k.val : ℝ))) : ℂ) := by
    intro k
    have hfinB : Finite {b : ℕ // b < 12 * k.val ∧
        (24 * (k.val : ℤ)) ∣ ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) ∧ chi12 (b : ℤ) ≠ 0} :=
      Finite.of_injective (fun b ↦ (⟨b.val, b.property.1⟩ : Fin (12 * k.val)))
        (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))
    let fB : Fintype {b : ℕ // b < 12 * k.val ∧
        (24 * (k.val : ℤ)) ∣ ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) ∧ chi12 (b : ℤ) ≠ 0} :=
      Fintype.ofFinite _
    rw [tsum_eq_sum (s := @Finset.univ _ fB) (fun b hb ↦ absurd (@Finset.mem_univ _ fB b) hb),
      salieSum_def, Finset.sum_mul]
    simp_rw [ite_mul, zero_mul]
    have hsub_eq :
        (∑ i ∈ Finset.range (12 * k.val),
          if (24 * (k.val : ℤ)) ∣ ((i : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) then
            (chi12 (i : ℤ) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) / ((12 * k.val : ℕ) : ℂ)) *
              (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (k.val : ℝ))) : ℂ)
          else 0) =
        ∑ i ∈ (Finset.range (12 * k.val)).filter
            (fun i : ℕ ↦ (24 * (k.val : ℤ)) ∣ ((i : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) ∧
              chi12 (i : ℤ) ≠ 0),
          (chi12 (i : ℤ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) / ((12 * k.val : ℕ) : ℂ)) *
            (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (k.val : ℝ))) : ℂ) := by
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun i : ℕ ↦ (24 * (k.val : ℤ)) ∣ ((i : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) ∧
          chi12 (i : ℤ) ≠ 0) (Finset.range (12 * k.val)))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter] at hi; simp only [hi.2.1, ↓reduceIte]
      · intro i hi hnot
        simp only [Finset.mem_filter, not_and] at hnot
        by_cases hd : (24 * (k.val : ℤ)) ∣ ((i : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ))
        · have h0 : chi12 (i : ℤ) = 0 := not_not.mp (hnot hi hd)
          simp only [hd, ↓reduceIte, h0, Int.cast_zero, zero_mul]
        · simp only [hd, ↓reduceIte]
    rw [hsub_eq]
    refine Finset.sum_bij (fun b _ ↦ b.val) (fun b _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ?_) (fun b _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨b.property.1, b.property.2.1,
        b.property.2.2⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hb
      exact ⟨⟨b, hb.1, hb.2.1, hb.2.2⟩, @Finset.mem_univ _ fB _, rfl⟩
  have hsum_k : Summable (fun k : ℕ+ ↦
      salieSum k.val n *
        (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (k.val : ℝ))) : ℂ)) :=
    (hsum_sigma.sigma).congr hfiber
  refine ⟨hsum_k, ?_⟩
  rw [hLHS, tsum_congr hterm_eq, eΦ.tsum_eq, ← eSigma.symm.tsum_eq, hsum_sigma.tsum_sigma]
  exact tsum_congr hfiber

end TauCeti

public section

namespace TauCeti

/-! ### 2. Partition Generating Function and Global Primitive on $\mathbb{H}$ -/

private lemma pentagonalSeries_mul_partitionGenFun :
    PowerSeries.pentagonalSeries ℂ *
      Nat.Partition.genFun (fun _ _ ↦ (1 : ℂ)) = 1 := by
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (R := ℂ)
  have h2 := Nat.Partition.hasProd_genFun (R := ℂ) (fun _ _ ↦ (1 : ℂ))
  have hprod := h1.mul h2
  have hfac : ∀ i : ℕ,
      (1 - (PowerSeries.X : PowerSeries ℂ) ^ (i + 1)) *
        (1 + ∑' j : ℕ, (1 : ℂ) • (PowerSeries.X : PowerSeries ℂ) ^ ((i + 1) * (j + 1))) = 1 := by
    intro i
    have hsum : Summable (fun j : ℕ ↦ (PowerSeries.X : PowerSeries ℂ) ^ ((i + 1) * j)) := by
      have h0 : ((PowerSeries.X : PowerSeries ℂ) ^ (i + 1)).constantCoeff = 0 := by
        simp [PowerSeries.constantCoeff_X]
      simpa [← pow_mul] using PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero h0
    have hts : (1 : PowerSeries ℂ) +
        ∑' j : ℕ, (1 : ℂ) • (PowerSeries.X : PowerSeries ℂ) ^ ((i + 1) * (j + 1)) =
        ∑' j : ℕ, (PowerSeries.X : PowerSeries ℂ) ^ ((i + 1) * j) := by
      rw [hsum.tsum_eq_zero_add]; simp
    rw [hts, sub_mul, one_mul, ← hsum.tsum_mul_left]
    have hshift :
        (∑' j : ℕ, (PowerSeries.X : PowerSeries ℂ) ^ (i + 1) *
          (PowerSeries.X : PowerSeries ℂ) ^ ((i + 1) * j)) =
        ∑' j : ℕ, (PowerSeries.X : PowerSeries ℂ) ^ ((i + 1) * (j + 1)) :=
      tsum_congr fun j ↦ by rw [← pow_add]; congr 1; ring
    rw [hshift, hsum.tsum_eq_zero_add]; simp
  exact (hprod.congr_fun fun i ↦ (hfac i).symm).unique (by simp [HasProd])

private lemma multiset_sum_eq_sum_count (s : Multiset ℕ) :
    s.sum = ∑ d ∈ s.toFinset, s.count d * d := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have h1 : ∀ d ∈ s.toFinset, (a ::ₘ s).count d * d =
          s.count d * d + if d = a then a else 0 := fun d _ ↦ by
        rw [Multiset.count_cons]; split_ifs with h <;> subst_vars <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ (fun _ ↦ a),
        ite_eq_left ha]; ring
    · rw [Finset.sum_insert ha]
      have ha' : a ∉ s := fun h ↦ ha (Multiset.mem_toFinset.mpr h)
      rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha', zero_add, one_mul]
      congr 1; refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hne : d ≠ a := fun h ↦ ha (h ▸ hd)
      rw [Multiset.count_cons_of_ne hne]

private lemma summable_partition_mul_pow_real {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ (Fintype.card (Nat.Partition m) : ℝ) * r ^ m) := by
  have heu_pos : 0 < eulerFunction r := by
    have hhp := hasProd_eulerFunction (x := r) (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
    have hτ_im : 0 < (Complex.I * ((-Real.log r / (2 * Real.pi) : ℝ) : ℂ)).im := by
      have hlog : Real.log r < 0 := Real.log_neg hr0 hr1
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      positivity [Real.pi_pos, neg_pos.mpr hlog]
    have hq_eq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (Complex.I * ((-Real.log r / (2 * Real.pi) : ℝ) : ℂ))) = (r : ℂ) := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I *
          (Complex.I * ((-Real.log r / (2 * Real.pi) : ℝ) : ℂ)) = ((Real.log r : ℝ) : ℂ) by
            push_cast; ring_nf; rw [Complex.I_sq]; field_simp [Real.pi_ne_zero],
        ← Complex.ofReal_exp, Real.exp_log hr0]
    have heta := ModularForm.eta_ne_zero hτ_im
    have heu_ne : eulerFunction (r : ℂ) ≠ 0 := by
      rw [ModularForm.eta, Function.Periodic.qParam] at heta
      have htp : ∏' n : ℕ, (1 - ModularForm.eta_q n
          (Complex.I * ((-Real.log r / (2 * Real.pi) : ℝ) : ℂ))) = eulerFunction (r : ℂ) := by
        rw [eulerFunction_eq_tprod (by simpa [abs_of_pos hr0] using hr1)]
        refine tprod_congr fun n ↦ ?_
        rw [ModularForm.eta_q_eq_pow, hq_eq]
      rw [htp] at heta
      exact right_ne_zero_of_mul heta
    have heu_coe : ((eulerFunction r : ℝ) : ℂ) = eulerFunction (r : ℂ) := by
      have h1 : Tendsto (fun s : Finset ℕ ↦ ∏ n ∈ s, (1 - (r : ℂ) ^ (n + 1)))
          (SummationFilter.unconditional ℕ).filter (𝓝 ((eulerFunction r : ℝ) : ℂ)) :=
        ((Complex.continuous_ofReal.tendsto (eulerFunction r)).comp hhp).congr fun s ↦ by
          simp [Function.comp_apply]
      have h2 := hasProd_eulerFunction (x := (r : ℂ)) (by simpa [abs_of_pos hr0] using hr1)
      exact tendsto_nhds_unique h1 h2
    have hne : eulerFunction r ≠ 0 := fun h0 ↦ heu_ne (by rw [← heu_coe, h0, Complex.ofReal_zero])
    have hge : 0 ≤ eulerFunction r := by
      refine ge_of_tendsto' hhp fun s ↦ Finset.prod_nonneg fun j _ ↦ ?_
      have : r ^ (j + 1) ≤ 1 := pow_le_one₀ hr0.le hr1.le
      linarith
    exact lt_of_le_of_ne hge hne.symm
  refine summable_of_sum_range_le (c := (eulerFunction r)⁻¹)
    (fun m ↦ by positivity) fun M ↦ ?_
  have hprod_le : eulerFunction r ≤ ∏ j ∈ Finset.range M, (1 - r ^ (j + 1)) := by
    have hhp := hasProd_eulerFunction (x := r) (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
    have htend : Tendsto (fun N ↦ ∏ j ∈ Finset.range N, (1 - r ^ (j + 1))) atTop
        (𝓝 (eulerFunction r)) :=
      hhp.comp tendsto_finset_range
    have hanti : Antitone (fun N ↦ ∏ j ∈ Finset.range N, (1 - r ^ (j + 1))) :=
      antitone_nat_of_succ_le fun N ↦ by
        rw [Finset.prod_range_succ]
        exact mul_le_of_le_one_right
          (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
          (by linarith [pow_pos hr0 (N + 1)])
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨M, fun N hN ↦ hanti hN⟩)
  have hinv_le : (∏ j ∈ Finset.range M, (1 - r ^ (j + 1))⁻¹) ≤ (eulerFunction r)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    exact inv_anti₀ heu_pos hprod_le
  have hgeom_le : ∀ j ∈ Finset.range M,
      (∑ a ∈ Finset.range (M + 1), (r ^ (j + 1)) ^ a) ≤ (1 - r ^ (j + 1))⁻¹ := fun j _ ↦ by
    have hrj : r ^ (j + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero j)
    rw [← tsum_geometric_of_lt_one (pow_nonneg hr0.le _) hrj]
    exact (summable_geometric_of_lt_one (pow_nonneg hr0.le _) hrj).sum_le_tsum _
      (fun a _ ↦ pow_nonneg (pow_nonneg hr0.le _) _)
  have hfin_le : (∑ m ∈ Finset.range M, (Fintype.card (Nat.Partition m) : ℝ) * r ^ m) ≤
      ∏ j ∈ Finset.range M, ∑ a ∈ Finset.range (M + 1), (r ^ (j + 1)) ^ a := by
    rw [Finset.prod_sum]
    set S : Finset (Σ m : Fin M, Nat.Partition m.val) := Finset.univ
    have hcard_sum :
        (∑ m ∈ Finset.range M, (Fintype.card (Nat.Partition m) : ℝ) * r ^ m) =
        ∑ x ∈ S, r ^ x.1.val := by
      rw [← Fin.sum_univ_eq_sum_range (f := fun m ↦ (Fintype.card (Nat.Partition m) : ℝ) * r ^ m)]
      symm
      rw [show S = Finset.univ.sigma (fun m : Fin M ↦ (Finset.univ : Finset (Nat.Partition m.val)))
        by ext ⟨m, p⟩; simp [S], Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard_sum]
    let f : (Σ m : Fin M, Nat.Partition m.val) → (j : ℕ) → j ∈ Finset.range M → ℕ :=
      fun x j _ ↦ Multiset.count (j + 1) x.2.parts
    have hf_mem : ∀ x ∈ S, f x ∈ (Finset.range M).pi (fun _ ↦ Finset.range (M + 1)) := fun x _ ↦ by
      rw [Finset.mem_pi]
      intro j _
      rw [Finset.mem_range]
      have hle : Multiset.count (j + 1) x.2.parts * (j + 1) ≤ x.2.parts.sum := by
        rw [multiset_sum_eq_sum_count]
        by_cases hmem : j + 1 ∈ x.2.parts.toFinset
        · exact Finset.single_le_sum (f := fun d ↦ Multiset.count d x.2.parts * d)
            (fun d _ ↦ Nat.zero_le _) hmem
        · rw [Multiset.mem_toFinset] at hmem
          rw [Multiset.count_eq_zero.mpr hmem, zero_mul]; exact Nat.zero_le _
      rw [x.2.parts_sum] at hle
      have hlt : x.1.val < M := x.1.isLt
      nlinarith
    have hf_inj : Set.InjOn f S := fun x _ y _ hxy ↦ by
      have hcnt : ∀ d : ℕ, Multiset.count d x.2.parts = Multiset.count d y.2.parts := fun d ↦ by
        rcases d with _ | j
        · rw [Multiset.count_eq_zero.mpr (fun h0 ↦ (x.2.parts_pos h0).ne' rfl),
            Multiset.count_eq_zero.mpr (fun h0 ↦ (y.2.parts_pos h0).ne' rfl)]
        · by_cases hj : j < M
          · exact congrFun (congrFun hxy j) (Finset.mem_range.mpr hj)
          · have hx0 : j + 1 ∉ x.2.parts := fun hm ↦ by
              have hle := Multiset.le_sum_of_mem hm
              rw [x.2.parts_sum] at hle; omega
            have hy0 : j + 1 ∉ y.2.parts := fun hm ↦ by
              have hle := Multiset.le_sum_of_mem hm
              rw [y.2.parts_sum] at hle; omega
            rw [Multiset.count_eq_zero.mpr hx0, Multiset.count_eq_zero.mpr hy0]
      have hparts : x.2.parts = y.2.parts := Multiset.ext.mpr hcnt
      have hm_eq : x.1.val = y.1.val := by rw [← x.2.parts_sum, ← y.2.parts_sum, hparts]
      have hm_fin : x.1 = y.1 := Fin.ext hm_eq
      rcases x with ⟨mx, px⟩; rcases y with ⟨my, py⟩
      dsimp only at hm_fin hparts; subst hm_fin
      congr 1; exact Nat.Partition.ext hparts
    have hpow_eq : ∀ x ∈ S,
        r ^ x.1.val = ∏ j ∈ (Finset.range M).attach, (r ^ (j.val +
            1)) ^ (f x j.val j.property) := fun x _ ↦ by
      simp_rw [← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [← x.2.parts_sum, multiset_sum_eq_sum_count]
      have hsub : x.2.parts.toFinset ⊆ (Finset.range M).image (· + 1) := fun d hd ↦ by
        rw [Multiset.mem_toFinset] at hd
        have hpos := x.2.parts_pos hd
        have hle := Multiset.le_sum_of_mem hd
        rw [x.2.parts_sum] at hle
        exact Finset.mem_image.mpr ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
      rw [Finset.sum_subset hsub (fun d _ hd ↦ by
        rw [Multiset.mem_toFinset] at hd
        rw [Multiset.count_eq_zero.mpr hd, zero_mul])]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
      rw [← Finset.sum_attach (s := Finset.range M)
        (f := fun j ↦ Multiset.count (j + 1) x.2.parts * (j + 1))]
      refine Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; ring
    set G : ((j : ℕ) → j ∈ Finset.range M → ℕ) → ℝ :=
      fun g ↦ ∏ j ∈ (Finset.range M).attach, (r ^ (j.val + 1)) ^ (g j.val j.property)
    have hsub_im : S.image f ⊆ (Finset.range M).pi (fun _ ↦ Finset.range (M + 1)) := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨x, hx, rfl⟩
      exact hf_mem x hx
    calc ∑ x ∈ S, r ^ x.1.val
        = ∑ x ∈ S, G (f x) := Finset.sum_congr rfl hpow_eq
      _ = ∑ g ∈ S.image f, G g := (Finset.sum_image hf_inj).symm
      _ ≤ ∑ g ∈ (Finset.range M).pi (fun _ ↦ Finset.range (M + 1)), G g :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_im
            (fun g _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
  calc ∑ m ∈ Finset.range M, (Fintype.card (Nat.Partition m) : ℝ) * r ^ m
      ≤ ∏ j ∈ Finset.range M, ∑ a ∈ Finset.range (M + 1), (r ^ (j + 1)) ^ a := hfin_le
    _ ≤ ∏ j ∈ Finset.range M, (1 - r ^ (j + 1))⁻¹ := by
        gcongr with j hj; exact hgeom_le j hj
    _ ≤ (eulerFunction r)⁻¹ := hinv_le

/-- Euler's partition generating function identity on the open unit disk `‖q‖ < 1`. -/
theorem hasSum_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ (Fintype.card (Nat.Partition m) : ℂ) * q ^ m) (eulerFunction q)⁻¹ := by
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖(Fintype.card (Nat.Partition m) : ℂ) * q ^ m‖) := by
    by_cases hq0 : q = 0
    · subst hq0
      refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      simp [zero_pow (Finset.notMem_singleton.mp hm)]
    · have hr0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      refine (summable_partition_mul_pow_real hr0 hq).congr fun m ↦ ?_
      rw [norm_mul, Complex.norm_natCast, norm_pow]
  have hpent_norm :
      Summable (fun m : ℕ ↦ ‖(PowerSeries.pentagonalSeries ℂ).coeff m * q ^ m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    rw [norm_mul, norm_pow]
    have hcoeff : ‖(PowerSeries.pentagonalSeries ℂ).coeff m‖ ≤ 1 := by
      by_cases hm : m ∈ Set.range pentagonal
      · rcases hm with ⟨k, rfl⟩
        rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.negOnePow_def]
        rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have : (((-1 : ℤˣ) ^ (t + t) : ℤˣ) : ℤ) = 1 := by
            rw [← two_mul, zpow_mul]; norm_num
          rw [this]; norm_num
        · have : (((-1 : ℤˣ) ^ (2 * t + 1) : ℤˣ) : ℤ) = -1 := by
            rw [zpow_add, zpow_mul]; norm_num
          rw [this]; norm_num
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hm, norm_zero]; exact zero_le_one
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) m) hcoeff
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hpent_norm hnorm_sum
  have hanti : ∀ m : ℕ,
      (∑ k ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((PowerSeries.pentagonalSeries ℂ).coeff k.1 * q ^ k.1) *
          ((Fintype.card (Nat.Partition k.2) : ℂ) * q ^ k.2)) =
      if m = 0 then 1 else 0 := fun m ↦ by
    have hcoeff_mul :
        (∑ k ∈ Finset.HasAntidiagonal.antidiagonal m,
          (PowerSeries.pentagonalSeries ℂ).coeff k.1 *
            (Fintype.card (Nat.Partition k.2) : ℂ)) = if m = 0 then 1 else 0 := by
      have h1 := congrArg (PowerSeries.coeff m) pentagonalSeries_mul_partitionGenFun
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h1
      simpa [Nat.Partition.coeff_genFun] using h1
    have h2 :
        (∑ k ∈ Finset.HasAntidiagonal.antidiagonal m,
          ((PowerSeries.pentagonalSeries ℂ).coeff k.1 * q ^ k.1) *
            ((Fintype.card (Nat.Partition k.2) : ℂ) * q ^ k.2)) =
        (∑ k ∈ Finset.HasAntidiagonal.antidiagonal m,
          (PowerSeries.pentagonalSeries ℂ).coeff k.1 *
            (Fintype.card (Nat.Partition k.2) : ℂ)) * q ^ m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hk
      rw [← hk, pow_add]; ring
    rw [h2, hcoeff_mul]; split_ifs with hm0 <;> simp [hm0]
  have hone : eulerFunction q * (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℂ) * q ^ m) = 1 := by
    rw [← (hasSum_eulerFunction_pentagonalSeries hq).tsum_eq, hprod]
    simp_rw [hanti]
    exact (hasSum_ite_eq 0 (1 : ℂ)).tsum_eq
  have hval : (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℂ) * q ^ m) = (eulerFunction q)⁻¹ :=
    eq_inv_of_mul_eq_one_right hone
  rw [← hval]; exact hnorm_sum.of_norm.hasSum

/-- Rademacher integrand $e^{-\pi i (24n - 1)\tau / 12} / \eta(\tau)$ on the upper half-plane. -/
noncomputable def partIntegrand (n : ℕ) (τ : ℂ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * τ / 12) / ModularForm.eta τ

@[simp] theorem partIntegrand_def (n : ℕ) (τ : ℂ) :
    partIntegrand n τ =
      Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * τ / 12) /
        ModularForm.eta τ := by rfl

/-- Explicit global primitive of `partIntegrand n` on $\mathbb{H}$. -/
noncomputable def partPrimitive (n : ℕ) (τ : ℂ) : ℂ :=
  (Fintype.card (Nat.Partition n) : ℂ) * τ +
    ∑' m : ℕ, if m = n then 0 else
      ((Fintype.card (Nat.Partition m) : ℂ) /
        (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ))) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * τ)

@[simp] theorem partPrimitive_def (n : ℕ) (τ : ℂ) :
    partPrimitive n τ =
      (Fintype.card (Nat.Partition n) : ℂ) * τ +
        ∑' m : ℕ, if m = n then 0 else
          ((Fintype.card (Nat.Partition m) : ℂ) /
            (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ))) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * τ) := by
  rfl

theorem partIntegrand_eq_tsum {n : ℕ} (hn : 1 ≤ n) {τ : ℂ} (hτ : 0 < τ.im) :
    partIntegrand n τ =
      ∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * τ) := by
  set q : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)
  have hq : ‖q‖ < 1 := by
    rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * τ).re = -2 * Real.pi * τ.im by
      simp [Complex.mul_re, Complex.mul_im]]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have heta : ModularForm.eta τ =
      Complex.exp ((Real.pi : ℂ) * Complex.I * τ / 12) * eulerFunction q := by
    rw [ModularForm.eta, Function.Periodic.qParam, eulerFunction_eq_tprod hq]
    congr 1
    · congr 1; push_cast; ring
    · exact tprod_congr fun m ↦ by rw [ModularForm.eta_q_eq_pow]
  have hpref :
      Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * τ / 12) /
        Complex.exp ((Real.pi : ℂ) * Complex.I * τ / 12) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * τ) := by
    rw [← Complex.exp_sub]; congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ 24 * n)]; push_cast; ring
  rw [partIntegrand_def, heta, div_mul_eq_div_div, hpref, div_eq_mul_inv,
    ← (hasSum_partition_mul_pow hq).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [mul_left_comm, ← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 2; push_cast; ring

theorem partPrimitive_add_one (n : ℕ) (τ : ℂ) :
    partPrimitive n (τ + 1) - partPrimitive n τ = (Fintype.card (Nat.Partition n) : ℂ) := by
  have hper : ∀ m : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (τ + 1)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * τ) := fun m ↦ by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (τ + 1) =
      2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * τ +
      (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [partPrimitive_def, hper]; ring

theorem hasDerivAt_partPrimitive {n : ℕ} (hn : 1 ≤ n) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (partPrimitive n) (partIntegrand n τ) τ := by
  set y₀ : ℝ := τ.im / 2
  have hy₀ : 0 < y₀ := half_pos hτ
  set r : ℝ := Real.exp (-2 * Real.pi * y₀)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  set g : ℕ → ℂ → ℂ := fun m w ↦
    if m = n then 0 else
      ((Fintype.card (Nat.Partition m) : ℂ) /
        (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ))) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * w)
  set g' : ℕ → ℂ → ℂ := fun m w ↦
    if m = n then 0 else
      (Fintype.card (Nat.Partition m) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * w)
  have hg_deriv : ∀ m w, HasDerivAt (g m) (g' m w) w := fun m w ↦ by
    dsimp only [g, g']
    split_ifs with hm
    · exact hasDerivAt_const w 0
    · set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)
      have hc : c ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) ?_
        exact Int.cast_ne_zero.mpr (by omega)
      have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z)) (Complex.exp (c * w) * c) w := by
        simpa using (hasDerivAt_id w |>.const_mul c).cexp
      convert h1.const_mul ((Fintype.card (Nat.Partition m) : ℂ) / c) using 1
      field_simp [hc]
  set V : Set ℂ := {w : ℂ | y₀ < w.im ∧ w.im < τ.im + 1}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hV_pre : IsPreconnected V :=
    ((convex_halfSpace_im_gt y₀).inter (convex_halfSpace_im_lt (τ.im + 1))).isPreconnected
  have hτV : τ ∈ V := ⟨by dsimp [y₀]; linarith, by linarith⟩
  set uV : ℕ → ℝ := fun m ↦
    (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (2 * Real.pi * (n : ℝ) * (τ.im + 1)) * r ^ m
  have huV : Summable uV :=
    ((summable_partition_mul_pow_real hr0 hr1).mul_left
      (Real.exp (2 * Real.pi * (n : ℝ) * (τ.im + 1)))).congr fun m ↦ by dsimp [uV]; ring
  have hbdV : ∀ m w, w ∈ V → ‖g' m w‖ ≤ uV m := fun m w hw ↦ by
    dsimp only [g', uV]
    split_ifs
    · rw [norm_zero]; positivity
    · rw [norm_mul, Complex.norm_natCast, Complex.norm_exp,
        show (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * w).re =
          -2 * Real.pi * ((m : ℝ) - (n : ℝ)) * w.im by
            simp [Complex.mul_re, Complex.mul_im]]
      have hpm : 0 ≤ 2 * Real.pi * (m : ℝ) := by positivity [Real.pi_pos]
      have hpn : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity [Real.pi_pos]
      have h1 : -2 * Real.pi * ((m : ℝ) - (n : ℝ)) * w.im ≤
          2 * Real.pi * (n : ℝ) * (τ.im + 1) + (m : ℝ) * (-2 * Real.pi * y₀) := by
        have hm_le : 2 * Real.pi * (m : ℝ) * y₀ ≤ 2 * Real.pi * (m : ℝ) * w.im :=
          mul_le_mul_of_nonneg_left hw.1.le hpm
        have hn_le : 2 * Real.pi * (n : ℝ) * w.im ≤ 2 * Real.pi * (n : ℝ) * (τ.im + 1) :=
          mul_le_mul_of_nonneg_left hw.2.le hpn
        linarith
      calc (Fintype.card (Nat.Partition m) : ℝ) *
            Real.exp (-2 * Real.pi * ((m : ℝ) - (n : ℝ)) * w.im)
          ≤ (Fintype.card (Nat.Partition m) : ℝ) *
            Real.exp (2 * Real.pi * (n : ℝ) * (τ.im + 1) + (m : ℝ) * (-2 * Real.pi * y₀)) := by
              gcongr
        _ = uV m := by rw [Real.exp_add, Real.exp_natCast_mul]; simp only [uV, r]; ring
  have hg0 : Summable (fun m ↦ g m τ) := by
    refine Summable.of_norm_bounded (huV.mul_left (2 * Real.pi)⁻¹) fun m ↦ ?_
    dsimp only [g]
    split_ifs with hm
    · rw [norm_zero]; positivity [Real.pi_pos]
    · have hmn : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |(m : ℤ) - (n : ℤ)| := by
          rcases lt_or_gt_of_ne hm with hlt | hgt
          · rw [abs_of_neg (by omega : (m : ℤ) - (n : ℤ) < 0)]; omega
          · rw [abs_of_pos (by omega : 0 < (m : ℤ) - (n : ℤ))]; omega
        exact_mod_cast h1
      have hden : 2 * Real.pi ≤ ‖2 * (Real.pi : ℂ) * Complex.I *
          (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
        push_cast; nlinarith [Real.pi_pos]
      have hbd := hbdV m τ hτV
      simp only [g', hm, ↓reduceIte] at hbd
      rw [div_mul_eq_mul_div, norm_div]
      calc ‖(Fintype.card (Nat.Partition m) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * τ)‖ /
            ‖2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)‖
          ≤ uV m / (2 * Real.pi) :=
            div_le_div₀ (by positivity) hbd (by positivity [Real.pi_pos]) hden
        _ = (2 * Real.pi)⁻¹ * uV m := by ring
  have hts_deriv := hasDerivAt_tsum_of_isPreconnected huV hV_open hV_pre
    (fun m w _ ↦ hg_deriv m w) hbdV hτV hg0 hτV
  have hlin : HasDerivAt (fun w : ℂ ↦ (Fintype.card (Nat.Partition n) : ℂ) * w)
      (Fintype.card (Nat.Partition n) : ℂ) τ := by
    simpa using (hasDerivAt_id τ).const_mul (Fintype.card (Nat.Partition n) : ℂ)
  have htot := hlin.add hts_deriv
  have hval : (Fintype.card (Nat.Partition n) : ℂ) + ∑' m : ℕ, g' m τ = partIntegrand n τ := by
    rw [partIntegrand_eq_tsum hn hτ]
    have hsum_all : Summable (fun m : ℕ ↦ (Fintype.card (Nat.Partition m) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * τ)) := by
      refine Summable.of_norm_bounded huV fun m ↦ ?_
      by_cases hm : m = n
      · subst hm
        simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
          Complex.norm_natCast, uV, r]
        have hpm : 0 ≤ 2 * Real.pi * (m : ℝ) := by positivity [Real.pi_pos]
        have h1 : Real.exp (2 * Real.pi * (m : ℝ) * (τ.im + 1)) *
            Real.exp (-2 * Real.pi * y₀) ^ m ≥ 1 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          exact Real.one_le_exp (by nlinarith [show y₀ ≤ τ.im + 1 by dsimp [y₀]; linarith])
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Nat.Partition m))]
      · have := hbdV m τ hτV; simpa [g', hm] using this
    rw [hsum_all.tsum_eq_add_tsum_ite n]
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, g']
  rwa [hval] at htot

end TauCeti
