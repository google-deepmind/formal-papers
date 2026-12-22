/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.Jordan.SpinFactor
public import PaperLib.Analysis.JordanBanach.Exponential
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import PaperLib.Analysis.JordanBanach.ExponentialCalculus
import PaperLib.Analysis.JordanBanach.SpinCliffordEmbed
import PaperLib.Analysis.OperatorAlgebras.JordanBanach.CoordRepresentation
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Module.Complexification

/-!
# The Shirshov–Cohn Theorem for JB-Algebras, Base Cases, and Quadratic Estimates

This module proves the two-generator Shirshov–Cohn $C^*$-embedding theorem for unital
JB-algebras (Hanche-Olsen and Størmer 1984, *Jordan Operator Algebras*, Theorem 7.2.5)
unconditionally under standard Lean axioms, together with its base cases, hypothesis-sharpness
counterexamples, and sharp quadratic-operator and Lie–Trotter estimates:

1. **Base cases**:
   `JBAlgebra.shirshovCohn_of_isJC`, `JBAlgebra.shirshovCohn_of_isJC_range_isClosed`,
   `JBAlgebra.shirshovCohn_singleGen_continuousMap` (explicit $C(\Delta, \mathbb{C})$ isomorphism
   when `[Nontrivial A]`), `JBAlgebra.shirshovCohn_singleGen`, and
   `JBAlgebra.shirshovCohn_adjoinTwo_self`.
2. **Hypothesis-sharpness counterexamples**:
   `Complex.not_exists_jordanAlgHom_cstarSelfAdjoint`,
   `Complex.not_exists_isometry_jordanAlgHom_cstarSelfAdjoint`,
   `Complex.not_exists_isometry_adjoinTwo_cstarSelfAdjoint` (`ℂ` as a real Jordan–Banach algebra),
   and `CommJordan.SpinFactor.exists_jordanBanach_norm_quadOp_gt` /
   `CommJordan.SpinFactor.not_exists_isometry_adjoinTwo_cstarSelfAdjoint` on
   `SpinFactor ((3: ℝ)⁻¹ • dotProductBilin ℝ ℝ)` equipped with `‖x‖ = |x.scalar| + ‖x.vec‖`.
3. **Shirshov–Cohn theorem**: `JBAlgebra.shirshovCohn`.
4. **Sharp quadratic-operator and Lie–Trotter estimates**
:
   `JBAlgebra.shirshovCohn_range_isClosed`, `JBAlgebra.norm_quadOp_le`,
   `JBAlgebra.norm_quadOpCLM_le`, `JBAlgebra.norm_quadOp_quadOp_le`,
   `JBAlgebra.exists_cstar_telescoping`, `JBAlgebra.norm_quadOp_exp_half_le`, and
   `JBAlgebra.norm_unitalMulPow_quadOp_exp_half_sub_exp_add_le`.

## Main declarations

* `JBAlgebra.shirshovCohn_of_isJC`, `JBAlgebra.shirshovCohn_of_isJC_range_isClosed`,
  `JBAlgebra.shirshovCohn_singleGen_continuousMap`, `JBAlgebra.shirshovCohn_singleGen`,
  `JBAlgebra.shirshovCohn_adjoinTwo_self`
* `Complex.not_exists_jordanAlgHom_cstarSelfAdjoint`,
  `Complex.not_exists_isometry_jordanAlgHom_cstarSelfAdjoint`,
  `Complex.not_exists_isometry_adjoinTwo_cstarSelfAdjoint`
* `CommJordan.SpinFactor.l1NormedAddCommGroup`, `CommJordan.SpinFactor.l1CompleteSpace`,
  `CommJordan.SpinFactor.l1NormedSpace`, `CommJordan.SpinFactor.l1_norm_mul_le`,
  `CommJordan.SpinFactor.l1JordanBanachAlgebra`, `CommJordan.SpinFactor.threeInvDotBilin`,
  `CommJordan.SpinFactor.exists_jordanBanach_norm_quadOp_gt`,
  `CommJordan.SpinFactor.not_exists_isometry_adjoinTwo_cstarSelfAdjoint`
* `JBAlgebra.shirshovCohn`
* `JBAlgebra.shirshovCohn_range_isClosed`, `JBAlgebra.norm_quadOp_le`,
  `JBAlgebra.norm_quadOpCLM_le`, `JBAlgebra.norm_quadOp_quadOp_le`,
  `JBAlgebra.exists_cstar_telescoping`, `JBAlgebra.norm_quadOp_exp_half_le`,
  `JBAlgebra.norm_unitalMulPow_quadOp_exp_half_sub_exp_add_le`

## References

* Sarah Chehade, Shuzhou Wang, Zhenhua Wang, *Suzuki Type Estimates for Exponentiated Sums and
  Generalized Lie-Trotter Formulas in JB-Algebras*, arXiv:2306.13168 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology PaperLib.CommJordan PaperLib.JordanBanach
open PaperLib (NormSymAlg)
open scoped JordanAlgHom Nat

/-! ### 1. Helper Lemmas (under standard Lean axioms) -/

section StandardLeanAxiomsHelpers

private lemma isClosed_range_of_isometry {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] {f : X → Y} (hf : Isometry f) : IsClosed (Set.range f) :=
  hf.isClosedEmbedding.isClosed_range

private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (x y : R) {n : ℕ} (hn : 0 < n) :
    x ^ n - y ^ n = ∑ k ∈ Finset.range n, x ^ k * (x - y) * y ^ (n - 1 - k) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    clear hn
    induction m with
    | zero => simp
    | succ m ih =>
      have hid : x ^ (m + 2) - y ^ (m + 2) =
          (x ^ (m + 1) - y ^ (m + 1)) * y + x ^ (m + 1) * (x - y) := by
        simp only [pow_succ, sub_mul, mul_sub]; abel
      rw [hid, ih, Nat.add_sub_cancel, Finset.sum_mul]
      conv_rhs => rw [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc (x ^ k * (x - y)), ← pow_succ, show m - k + 1 = m + 1 - k by omega]

private lemma ofNormSym_unitalMulPow {B : Type*} [CStarAlgebra B]
    (x : CStarAlgebra.selfAdjointSubalgebra B) (k : ℕ) :
    NormSymAlg.ofNormSym ((unitalMulPow x k : CStarAlgebra.selfAdjointSubalgebra B) :
      NormSymAlg ℝ B) = (NormSymAlg.ofNormSym (x : NormSymAlg ℝ B)) ^ k := by
  cases k with
  | zero => simp [NormSymAlg.ofNormSym_one]
  | succ m =>
    rw [unitalMulPow_succ]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [rightMulPow_succ, ClosedJordanSubalgebra.coe_mul, NormSymAlg.ofNormSym_mul,
        ih, ← pow_succ', ← pow_succ, ← two_smul ℝ, smul_smul, invOf_eq_inv,
        inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

private lemma coe_quadOp_selfAdjoint {B : Type*} [CStarAlgebra B]
    (x y : CStarAlgebra.selfAdjointSubalgebra B) :
    ((CommJordan.quadOp ℝ x y : CStarAlgebra.selfAdjointSubalgebra B) : NormSymAlg ℝ B) =
      CommJordan.quadOp ℝ (x : NormSymAlg ℝ B) (y : NormSymAlg ℝ B) := by
  simp only [CommJordan.quadOp_apply, ClosedJordanSubalgebra.coe_sub,
    ClosedJordanSubalgebra.coe_smul, ClosedJordanSubalgebra.coe_mul]

private lemma ofNormSym_exp {B : Type*} [CStarAlgebra B]
    (x : CStarAlgebra.selfAdjointSubalgebra B) :
    NormSymAlg.ofNormSym ((JordanBanach.exp ℝ x : CStarAlgebra.selfAdjointSubalgebra B) :
      NormSymAlg ℝ B) = NormedSpace.exp (NormSymAlg.ofNormSym (x : NormSymAlg ℝ B)) := by
  let L : CStarAlgebra.selfAdjointSubalgebra B →L[ℝ] B :=
    { toFun := fun z ↦ NormSymAlg.ofNormSym (z : NormSymAlg ℝ B)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := (Isometry.of_dist_eq (fun _ _ ↦ rfl) :
        Isometry (fun z : CStarAlgebra.selfAdjointSubalgebra B ↦
          NormSymAlg.ofNormSym (z : NormSymAlg ℝ B))).continuous }
  have hsum : HasSum (fun n ↦ L (JordanBanach.expTerm ℝ x n)) (L (JordanBanach.exp ℝ x)) :=
    (JordanBanach.hasSum_exp ℝ x).map L L.continuous
  have hterm : (fun n ↦ L (JordanBanach.expTerm ℝ x n)) =
      fun n ↦ (n !⁻¹ : ℝ) • (NormSymAlg.ofNormSym (x : NormSymAlg ℝ B)) ^ n := by
    ext n; change L ((n !⁻¹ : ℝ) • unitalMulPow x n) = _
    rw [map_smul]; exact congrArg ((n !⁻¹ : ℝ) • ·) (ofNormSym_unitalMulPow x n)
  rw [hterm] at hsum
  exact hsum.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _)

private lemma norm_cauchyMul_ring_le_of_zero_eq_one {B : Type*} [NormedRing B]
    {f g : ℕ → B} {α β : ℕ → ℝ} (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hα0 : α 0 = 1) (hβ0 : β 0 = 1)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ α n) (hg : ∀ n, 0 < n → ‖g n‖ ≤ β n) {p : ℕ} (hp : 0 < p) :
    ‖JordanBanach.cauchyMul f g p‖ ≤ JordanBanach.cauchyMul α β p := by
  rw [JordanBanach.cauchyMul_def, JordanBanach.cauchyMul_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij hij ↦ ?_)
  have hsum : ij.1 + ij.2 = p := Finset.mem_antidiagonal.mp hij
  rcases Nat.eq_zero_or_pos ij.1 with hi0 | hi_pos
  · rw [hi0, hf0, one_mul, hα0, one_mul]; exact hg ij.2 (by omega)
  · rcases Nat.eq_zero_or_pos ij.2 with hj0 | hj_pos
    · rw [hj0, hg0, mul_one, hβ0, mul_one]; exact hf ij.1 hi_pos
    · exact (norm_mul_le _ _).trans (mul_le_mul (hf ij.1 hi_pos) (hg ij.2 hj_pos)
        (norm_nonneg _) (le_trans (norm_nonneg _) (hf ij.1 hi_pos)))

private lemma summable_norm_of_pos_le {B : Type*} [NormedAddCommGroup B] {f : ℕ → B} {r : ℝ}
    (h : ∀ n, 0 < n → ‖f n‖ ≤ r ^ n / (n ! : ℝ)) : Summable fun n ↦ ‖f n‖ := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ h (n + 1) n.succ_pos)
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial r))

private lemma norm_exp_half_mul_exp_mul_exp_half_sub_exp_add_le
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (a b : B) (t : ℝ) :
    ‖NormedSpace.exp ((t / 2) • a) * NormedSpace.exp (t • b) *
        NormedSpace.exp ((t / 2) • a) - NormedSpace.exp (t • (a + b))‖ ≤
      |t| ^ 3 * (‖a‖ + ‖b‖) ^ 3 / 3 * Real.exp (|t| * (‖a‖ + ‖b‖)) := by
  let u : B := (t / 2) • a
  let v : B := t • b
  let e : B → ℕ → B := fun x n ↦ (n !⁻¹ : ℝ) • x ^ n
  let f₁ : ℕ → B := JordanBanach.cauchyMul (e u) (e v)
  let f₂ : ℕ → B := JordanBanach.cauchyMul f₁ (e u)
  let g : ℕ → B := fun n ↦ f₂ n - e (t • (a + b)) n
  let r : ℝ := |t| * (‖a‖ + ‖b‖)
  let α : ℕ → ℝ := fun n ↦ 2 * (r ^ n / (n ! : ℝ))
  have hr_eq : ‖u‖ + ‖v‖ + ‖u‖ = r := by
    dsimp only [u, v, r]; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have he0 : ∀ x : B, e x 0 = 1 := fun x ↦ by simp [e]
  have he_le : ∀ x : B, ∀ n, 0 < n → ‖e x n‖ ≤ ‖x‖ ^ n / (n ! : ℝ) := fun x n hn ↦ by
    rw [show e x n = (n !⁻¹ : ℝ) • x ^ n from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' x hn) (by positivity)
  have he_norm : ∀ x : B, Summable fun n ↦ ‖e x n‖ := fun x ↦ summable_norm_of_pos_le (he_le x)
  have hf1_le : ∀ n, 0 < n → ‖f₁ n‖ ≤ (‖u‖ + ‖v‖) ^ n / (n ! : ℝ) := fun n hn ↦
    (norm_cauchyMul_ring_le_of_zero_eq_one (he0 u) (he0 v) (by simp) (by simp)
      (he_le u) (he_le v) hn).trans_eq (Real.cauchyMul_pow_div_factorial ‖u‖ ‖v‖ n)
  have hf1_norm : Summable fun n ↦ ‖f₁ n‖ := summable_norm_of_pos_le hf1_le
  have hf2_le : ∀ n, 0 < n → ‖f₂ n‖ ≤ r ^ n / (n ! : ℝ) := fun n hn ↦
    (norm_cauchyMul_ring_le_of_zero_eq_one (by simp [f₁, he0]) (he0 u) (by simp) (by simp)
      hf1_le (he_le u) hn).trans_eq (by rw [Real.cauchyMul_pow_div_factorial, hr_eq])
  have hf2_norm : Summable fun n ↦ ‖f₂ n‖ := summable_norm_of_pos_le hf2_le
  have htsum_mul : ∀ {p q : ℕ → B}, (Summable fun n ↦ ‖p n‖) → (Summable fun n ↦ ‖q n‖) →
      (∑' n, p n) * (∑' n, q n) = ∑' n, JordanBanach.cauchyMul p q n := fun {p q} hp hq ↦ by
    have hprod : Summable fun x : ℕ × ℕ ↦ ‖p x.1 * q x.2‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ norm_mul_le _ _)
        (hp.mul_of_nonneg hq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
    exact hp.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hq.of_norm hprod.of_norm
  have htsum2 : NormedSpace.exp u * NormedSpace.exp v * NormedSpace.exp u = ∑' n, f₂ n := by
    rw [(NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) u).tsum_eq.symm,
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) v).tsum_eq.symm,
      htsum_mul (he_norm u) (he_norm v), htsum_mul hf1_norm (he_norm u)]
  have h2u_v : (2 : ℝ) • u + v = t • (a + b) := by
    dsimp only [u, v]; rw [smul_smul, show (2 : ℝ) * (t / 2) = t by ring, smul_add]
  have hg_eq : ∀ k < 3, g k = 0 := by
    intro k hk
    have he1 : ∀ x : B, e x 1 = x := fun x ↦ by simp [e]
    have he2 : ∀ x : B, e x 2 = (2⁻¹ : ℝ) • (x * x) := fun x ↦ by
      simp [e, Nat.factorial_two, sq]
    have hf1_0 : f₁ 0 = 1 := by simp [f₁, he0]
    have hf1_1 : f₁ 1 = u + v := by simp [f₁, JordanBanach.cauchyMul_one, he0, he1, add_comm]
    have hf1_2 : f₁ 2 = (2⁻¹ : ℝ) • (u * u) + u * v + (2⁻¹ : ℝ) • (v * v) := by
      simp only [f₁, JordanBanach.cauchyMul_two, he0, he1, he2, one_mul, mul_one]; abel
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp [g, f₂, hf1_0, he0]
    · simp only [g, f₂, JordanBanach.cauchyMul_one, hf1_0, hf1_1, he0, he1, one_mul, mul_one,
        ← h2u_v, two_smul]; abel
    · have hhalf : (2⁻¹ : ℝ) • (u * u) + (2⁻¹ : ℝ) • (u * u) = u * u := by
        rw [← add_smul]; norm_num
      have h2_eq : (2 : ℝ) • (u * u) = u * u + ((2⁻¹ : ℝ) • (u * u) + (2⁻¹ : ℝ) • (u * u)) := by
        rw [hhalf, two_smul]
      have hf2_2 : f₂ 2 = (2 : ℝ) • (u * u) + (u * v + v * u) + (2⁻¹ : ℝ) • (v * v) := by
        simp only [f₂, JordanBanach.cauchyMul_two, hf1_0, hf1_1, hf1_2, he0, he1, he2, one_mul,
          mul_one, add_mul]
        rw [h2_eq]
        abel
      have hrhs_2 : e (t • (a + b)) 2 =
          (2 : ℝ) • (u * u) + (u * v + v * u) + (2⁻¹ : ℝ) • (v * v) := by
        rw [← h2u_v, he2]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
          smul_smul]; norm_num; module
      rw [show g 2 = f₂ 2 - e (t • (a + b)) 2 from rfl, hf2_2, hrhs_2, sub_self]
  have hg_le : ∀ n, 3 ≤ n → ‖g n‖ ≤ α n := fun n hn ↦ by
    have h2 : ‖e (t • (a + b)) n‖ ≤ r ^ n / (n ! : ℝ) := by
      refine (he_le _ n (by omega)).trans ?_
      have hnorm : ‖t • (a + b)‖ ≤ r := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_add_le a b) (abs_nonneg t)
      gcongr
    exact (norm_sub_le _ _).trans ((add_le_add (hf2_le n (by omega)) h2).trans_eq
      (by dsimp only [α]; ring))
  have hg_norm : Summable fun n ↦ ‖g n‖ :=
    (hf2_norm.add (he_norm (t • (a + b)))).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_sub_le _ _)
  have htsum_g : NormedSpace.exp u * NormedSpace.exp v * NormedSpace.exp u -
      NormedSpace.exp (t • (a + b)) = ∑' n, g n := by
    rw [htsum2, (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • (a + b))).tsum_eq.symm,
      ← hf2_norm.of_norm.tsum_sub (he_norm (t • (a + b))).of_norm]
  have htail := JordanBanach.norm_tsum_sub_sum_range_le_of_ge (g := fun _ ↦ (0 : B))
    hg_norm hg_le ((Real.summable_pow_div_factorial r).mul_left 2) hg_eq
  have htsum_α : (∑' n, α n) = 2 * Real.exp r := by
    dsimp only [α]; rw [tsum_mul_left]; congr 1
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
      (Real.exp_sub_sum_range_eq_tsum r 0).symm
  have hsum_α : ∑ k ∈ Finset.range 3, α k = 2 * (1 + r + r ^ 2 / 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [α, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat]; ring
  simp only [Finset.sum_const_zero, sub_zero, htsum_α, hsum_α, ← mul_sub, ← htsum_g] at htail
  calc
    ‖NormedSpace.exp u * NormedSpace.exp v * NormedSpace.exp u -
        NormedSpace.exp (t • (a + b))‖
        ≤ 2 * (Real.exp r - 1 - r - r ^ 2 / 2) := by simpa only [sub_add_eq_sub_sub] using htail
    _ ≤ 2 * (r ^ 3 / 6 * Real.exp r) := by gcongr; exact Real.exp_sub_quadratic_le (by positivity)
    _ = |t| ^ 3 * (‖a‖ + ‖b‖) ^ 3 / 3 * Real.exp (|t| * (‖a‖ + ‖b‖)) := by
          dsimp only [r]; ring

end StandardLeanAxiomsHelpers

/-! ### 2. Base Cases (under standard Lean axioms) -/

namespace JBAlgebra

section BaseCases

/-- **Special JB-algebra base case (standard Lean axioms only):** if `A` embeds isometrically into
`CStarAlgebra.selfAdjointSubalgebra B` via `ι`, then the restriction of `ι` to every
two-generated closed Jordan subalgebra `adjoinTwo ℝ a b` is an isometric unital Jordan
homomorphism. -/
theorem shirshovCohn_of_isJC {A B : Type*} [JBAlgebra A] [CStarAlgebra B]
    (ι : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B) (hι : Isometry ι) (a b : A) :
    Isometry (ι.comp (CommJordan.ClosedJordanSubalgebra.subtypeHom
      (ClosedJordanSubalgebra.adjoinTwo ℝ a b))) :=
  hι.comp (CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom
    (ClosedJordanSubalgebra.adjoinTwo ℝ a b))

/-- **Special JB-algebra closed-range base case (standard Lean axioms only):** the isometric
  restriction of `ι` to
`adjoinTwo ℝ a b` has norm-closed range in `CStarAlgebra.selfAdjointSubalgebra B`. -/
theorem shirshovCohn_of_isJC_range_isClosed {A B : Type*} [JBAlgebra A] [CStarAlgebra B]
    (ι : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B) (hι : Isometry ι) (a b : A) :
    IsClosed (Set.range (ι.comp (CommJordan.ClosedJordanSubalgebra.subtypeHom
      (ClosedJordanSubalgebra.adjoinTwo ℝ a b)))) :=
  isClosed_range_of_isometry (shirshovCohn_of_isJC ι hι a b)

section SingleGenConstruction

open TauCeti TauCeti.Complexification WeakDual

private def leftMulComplexOp {A : Type*} [JBAlgebra A] {a : A}
    (z : Complexification (CommJordan.SingleGenSubalgebra ℝ a)) :
    Complexification (CommJordan.SingleGenSubalgebra ℝ a) →L[ℂ]
      Complexification (CommJordan.SingleGenSubalgebra ℝ a) :=
  (ContinuousLinearMap.mul ℝ (CommJordan.SingleGenSubalgebra ℝ a) z.re).complexify +
    Complex.I • (ContinuousLinearMap.mul ℝ (CommJordan.SingleGenSubalgebra ℝ a) z.im).complexify

private lemma leftMulComplexOp_apply_re {A : Type*} [JBAlgebra A] {a : A}
    (z w : Complexification (CommJordan.SingleGenSubalgebra ℝ a)) :
    (leftMulComplexOp z w).re = z.re * w.re - z.im * w.im := by
  simp [leftMulComplexOp, sub_eq_add_neg]

private lemma leftMulComplexOp_apply_im {A : Type*} [JBAlgebra A] {a : A}
    (z w : Complexification (CommJordan.SingleGenSubalgebra ℝ a)) :
    (leftMulComplexOp z w).im = z.re * w.im + z.im * w.re := by
  simp [leftMulComplexOp]

private lemma leftMulComplexOp_ofReal {A : Type*} [JBAlgebra A] {a : A}
    (x : CommJordan.SingleGenSubalgebra ℝ a) :
    leftMulComplexOp (ofReal x) =
      (ContinuousLinearMap.mul ℝ (CommJordan.SingleGenSubalgebra ℝ a) x).complexify := by
  ext w <;> simp [leftMulComplexOp_apply_re, leftMulComplexOp_apply_im]

private lemma norm_leftMulComplexOp_le {A : Type*} [JBAlgebra A] {a : A}
    (z : Complexification (CommJordan.SingleGenSubalgebra ℝ a)) :
    ‖leftMulComplexOp z‖ ≤ 2 * ‖z‖ := by
  have hre : ‖(ContinuousLinearMap.mul ℝ (CommJordan.SingleGenSubalgebra ℝ a) z.re).complexify‖ ≤
      ‖z‖ := by
    rw [ContinuousLinearMap.norm_complexify]
    exact (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans (norm_re_le z)
  have him : ‖Complex.I •
      (ContinuousLinearMap.mul ℝ (CommJordan.SingleGenSubalgebra ℝ a) z.im).complexify‖ ≤ ‖z‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, ContinuousLinearMap.norm_complexify]
    exact (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans (norm_im_le z)
  exact (norm_add_le _ _).trans ((add_le_add hre him).trans_eq (by ring))

private lemma norm_le_norm_leftMulComplexOp {A : Type*} [JBAlgebra A] [Nontrivial A] {a : A}
    (z : Complexification (CommJordan.SingleGenSubalgebra ℝ a)) :
    ‖z‖ ≤ ‖leftMulComplexOp z‖ := by
  have h1 : ‖ofReal (1 : CommJordan.SingleGenSubalgebra ℝ a)‖ = 1 := by
    rw [norm_ofReal]; change ‖(1 : A)‖ = 1; exact PaperLib.CommJordan.JBAlgebra.norm_one
  have hev : leftMulComplexOp z (ofReal 1) = z := by
    ext <;> simp [leftMulComplexOp_apply_re, leftMulComplexOp_apply_im]
  calc
    ‖z‖ = ‖leftMulComplexOp z (ofReal 1)‖ := by rw [hev]
    _ ≤ ‖leftMulComplexOp z‖ * ‖ofReal (1 : CommJordan.SingleGenSubalgebra ℝ a)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖leftMulComplexOp z‖ := by rw [h1, mul_one]

private lemma leftMulComplexOp_add {A : Type*} [JBAlgebra A] {a : A}
    (z₁ z₂ : Complexification (CommJordan.SingleGenSubalgebra ℝ a)) :
    leftMulComplexOp (z₁ + z₂) = leftMulComplexOp z₁ + leftMulComplexOp z₂ := by
  refine ContinuousLinearMap.ext fun w ↦ Complexification.ext ?_ ?_ <;>
    simp [add_apply, leftMulComplexOp_apply_re, leftMulComplexOp_apply_im, add_mul] <;> ring

private lemma leftMulComplexOp_neg {A : Type*} [JBAlgebra A] {a : A}
    (z : Complexification (CommJordan.SingleGenSubalgebra ℝ a)) :
    leftMulComplexOp (-z) = -leftMulComplexOp z := by
  refine ContinuousLinearMap.ext fun w ↦ Complexification.ext ?_ ?_ <;>
    simp [neg_apply, leftMulComplexOp_apply_re, leftMulComplexOp_apply_im] <;> ring

private lemma leftMulComplexOp_smul {A : Type*} [JBAlgebra A] {a : A}
    (c : ℂ) (z : Complexification (CommJordan.SingleGenSubalgebra ℝ a)) :
    leftMulComplexOp (c • z) = c • leftMulComplexOp z := by
  refine ContinuousLinearMap.ext fun w ↦ Complexification.ext ?_ ?_ <;>
    · simp only [smul_apply, smul_re, smul_im, leftMulComplexOp_apply_re,
        leftMulComplexOp_apply_im, sub_mul, add_mul, smul_mul_assoc]
      module

private lemma leftMulComplexOp_mul {A : Type*} [JBAlgebra A] {a : A}
    (z₁ z₂ : Complexification (CommJordan.SingleGenSubalgebra ℝ a)) :
    leftMulComplexOp ⟨z₁.re * z₂.re - z₁.im * z₂.im, z₁.re * z₂.im + z₁.im * z₂.re⟩ =
      leftMulComplexOp z₁ * leftMulComplexOp z₂ := by
  refine ContinuousLinearMap.ext fun w ↦ Complexification.ext ?_ ?_ <;>
    simp only [mul_apply_eq_comp, leftMulComplexOp_apply_re, leftMulComplexOp_apply_im] <;> ring

private structure SingleGenComplex {A : Type*} [JBAlgebra A] [Nontrivial A] (a : A) where
  val : Complexification (CommJordan.SingleGenSubalgebra ℝ a)

namespace SingleGenComplex

variable {A : Type*} [JBAlgebra A] [Nontrivial A] {a : A}

@[ext] private theorem ext {x y : SingleGenComplex a} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance instZero : Zero (SingleGenComplex a) := ⟨⟨0⟩⟩

private instance instOne : One (SingleGenComplex a) := ⟨⟨ofReal 1⟩⟩

private instance instAdd : Add (SingleGenComplex a) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance instNeg : Neg (SingleGenComplex a) := ⟨fun x ↦ ⟨-x.val⟩⟩

private instance instSub : Sub (SingleGenComplex a) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance instMul : Mul (SingleGenComplex a) :=
  ⟨fun x y ↦ ⟨⟨x.val.re * y.val.re - x.val.im * y.val.im,
    x.val.re * y.val.im + x.val.im * y.val.re⟩⟩⟩

private instance instSMul : SMul ℂ (SingleGenComplex a) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

private instance instNatCast : NatCast (SingleGenComplex a) :=
  ⟨fun n ↦ ⟨ofReal (n : CommJordan.SingleGenSubalgebra ℝ a)⟩⟩

private instance instIntCast : IntCast (SingleGenComplex a) :=
  ⟨fun z ↦ ⟨ofReal (z : CommJordan.SingleGenSubalgebra ℝ a)⟩⟩

private instance instNorm : Norm (SingleGenComplex a) := ⟨fun x ↦ ‖leftMulComplexOp x.val‖⟩

private instance instDist : Dist (SingleGenComplex a) := ⟨fun x y ↦ ‖x - y‖⟩

private instance instEDist : EDist (SingleGenComplex a) := ⟨fun x y ↦ ENNReal.ofReal (dist x y)⟩

@[simp] private lemma val_zero : (0 : SingleGenComplex a).val = 0 := rfl

@[simp] private lemma val_one : (1 : SingleGenComplex a).val = ofReal 1 := rfl

@[simp] private lemma val_add (x y : SingleGenComplex a) : (x + y).val = x.val + y.val := rfl

@[simp] private lemma val_neg (x : SingleGenComplex a) : (-x).val = -x.val := rfl

@[simp] private lemma val_sub (x y : SingleGenComplex a) : (x - y).val = x.val - y.val := rfl

@[simp] private lemma val_mul_re (x y : SingleGenComplex a) :
    (x * y).val.re = x.val.re * y.val.re - x.val.im * y.val.im := rfl

@[simp] private lemma val_mul_im (x y : SingleGenComplex a) :
    (x * y).val.im = x.val.re * y.val.im + x.val.im * y.val.re := rfl

@[simp] private lemma val_smul (c : ℂ) (x : SingleGenComplex a) : (c • x).val = c • x.val := rfl

@[simp] private lemma val_natCast (n : ℕ) :
    (n : SingleGenComplex a).val = ofReal (n : CommJordan.SingleGenSubalgebra ℝ a) := rfl

@[simp] private lemma val_intCast (z : ℤ) :
    (z : SingleGenComplex a).val = ofReal (z : CommJordan.SingleGenSubalgebra ℝ a) := rfl

private instance instAddCommGroup : AddCommGroup (SingleGenComplex a) where
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul n x := ⟨n • x.val⟩; nsmul_zero _ := ext (AddMonoid.nsmul_zero _)
  nsmul_succ _ _ := ext (AddMonoid.nsmul_succ _ _); zsmul z x := ⟨z • x.val⟩
  zsmul_zero' _ := ext (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)

private instance instCommRing : CommRing (SingleGenComplex a) where
  __ := instAddCommGroup
  left_distrib _ _ _ := ext <| Complexification.ext (by simp; ring) (by simp; ring)
  right_distrib _ _ _ := ext <| Complexification.ext (by simp; ring) (by simp; ring)
  zero_mul _ := ext <| Complexification.ext (by simp) (by simp)
  mul_zero _ := ext <| Complexification.ext (by simp) (by simp)
  one_mul _ := ext <| Complexification.ext (by simp) (by simp)
  mul_one _ := ext <| Complexification.ext (by simp) (by simp)
  mul_assoc _ _ _ := ext <| Complexification.ext (by simp; ring) (by simp; ring)
  mul_comm _ _ := ext <| Complexification.ext (by simp; ring) (by simp; ring)
  natCast_zero := ext <| Complexification.ext (by simp) (by simp)
  natCast_succ _ := ext <| Complexification.ext (by simp) (by simp)
  intCast_ofNat _ := ext <| Complexification.ext (by simp) (by simp)
  intCast_negSucc _ := ext <| Complexification.ext (by simp) (by simp)

private instance instNormedAddCommGroup : NormedAddCommGroup (SingleGenComplex a) where
  __ := instAddCommGroup
  dist_self x := by
    change ‖leftMulComplexOp (x.val - x.val)‖ = 0; rw [sub_self]
    have h0 : leftMulComplexOp (0 : Complexification (CommJordan.SingleGenSubalgebra ℝ a)) = 0 :=
      ContinuousLinearMap.ext fun _ ↦ Complexification.ext (by simp [leftMulComplexOp_apply_re])
        (by simp [leftMulComplexOp_apply_im])
    rw [h0, norm_zero]
  dist_comm x y := by
    change ‖leftMulComplexOp (x.val - y.val)‖ = ‖leftMulComplexOp (y.val - x.val)‖
    rw [← neg_sub x.val y.val, leftMulComplexOp_neg, norm_neg]
  dist_triangle x y z := by
    change ‖leftMulComplexOp (x.val - z.val)‖ ≤
      ‖leftMulComplexOp (x.val - y.val)‖ + ‖leftMulComplexOp (y.val - z.val)‖
    rw [show x.val - z.val = (x.val - y.val) + (y.val - z.val) by abel, leftMulComplexOp_add]
    exact norm_add_le _ _
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {x y} h := by
    change ‖leftMulComplexOp (x.val - y.val)‖ = 0 at h
    exact ext (sub_eq_zero.mp (norm_le_zero_iff.mp (h ▸ norm_le_norm_leftMulComplexOp _)))
  dist_eq x y := by
    change ‖leftMulComplexOp (x.val - y.val)‖ = ‖leftMulComplexOp (-x.val + y.val)‖
    rw [neg_add_eq_sub, ← neg_sub x.val y.val, leftMulComplexOp_neg, norm_neg]

private instance instNormedCommRing : NormedCommRing (SingleGenComplex a) where
  __ := instCommRing
  __ := instNormedAddCommGroup
  norm_mul_le x y := by
    change ‖leftMulComplexOp (x * y).val‖ ≤ ‖leftMulComplexOp x.val‖ * ‖leftMulComplexOp y.val‖
    rw [show (x * y).val = ⟨x.val.re * y.val.re - x.val.im * y.val.im,
      x.val.re * y.val.im + x.val.im * y.val.re⟩ from rfl, leftMulComplexOp_mul]
    exact ContinuousLinearMap.opNorm_comp_le _ _

private instance instAlgebra : Algebra ℂ (SingleGenComplex a) where
  __ := instSMul
  algebraMap :=
    { toFun := fun c ↦ ⟨c • ofReal 1⟩
      map_one' := ext (one_smul ℂ _)
      map_mul' := fun _ _ ↦ ext <| Complexification.ext
        (by simp [Complex.mul_re, smul_smul]; module)
        (by simp [Complex.mul_im, smul_smul]; module)
      map_zero' := ext (zero_smul ℂ _)
      map_add' := fun _ _ ↦ ext (add_smul _ _ _) }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := ext <| Complexification.ext (by simp) (by simp [add_comm])

private instance instNormedAlgebra : NormedAlgebra ℂ (SingleGenComplex a) where
  __ := instAlgebra
  norm_smul_le c x := by
    change ‖leftMulComplexOp (c • x.val)‖ ≤ ‖c‖ * ‖leftMulComplexOp x.val‖
    rw [leftMulComplexOp_smul]; exact norm_smul_le c (leftMulComplexOp x.val)

private instance instCompleteSpace : CompleteSpace (SingleGenComplex a) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hcu : CauchySeq (fun n ↦ (u n).val) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      refine fun ε hε ↦ (hu ε hε).imp fun N hN m hm n hn ↦ ?_
      calc
        dist (u m).val (u n).val = ‖(u m).val - (u n).val‖ := dist_eq_norm _ _
        _ ≤ ‖leftMulComplexOp ((u m).val - (u n).val)‖ := norm_le_norm_leftMulComplexOp _
        _ < ε := hN m hm n hn
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcu
    rw [Metric.tendsto_atTop] at hz
    refine ⟨⟨z⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hz (ε / 2) (half_pos hε)
    exact ⟨N, fun n hn ↦ by
      calc
        dist (u n) ⟨z⟩ = ‖leftMulComplexOp ((u n).val - z)‖ := rfl
        _ ≤ 2 * ‖(u n).val - z‖ := norm_leftMulComplexOp_le _
        _ = 2 * dist (u n).val z := by rw [dist_eq_norm]
        _ < 2 * (ε / 2) := by gcongr; exact hN n hn
        _ = ε := by ring⟩

private instance instNontrivial : Nontrivial (SingleGenComplex a) :=
  ⟨⟨1, 0, fun h ↦ by
    have hre := congrArg (fun z : SingleGenComplex a ↦ z.val.re.val) h
    simp only [val_one, ofReal_re, CommJordan.SingleGenSubalgebra.val_one, val_zero, zero_re,
      CommJordan.SingleGenSubalgebra.val_zero] at hre
    exact one_ne_zero hre⟩⟩

private instance instNormOneClass : NormOneClass (SingleGenComplex a) where
  norm_one := by
    change ‖leftMulComplexOp (ofReal 1)‖ = 1
    rw [leftMulComplexOp_ofReal, ContinuousLinearMap.norm_complexify]
    have h1 : ‖(1 : CommJordan.SingleGenSubalgebra ℝ a)‖ = 1 := by
      change ‖(1 : A)‖ = 1; exact PaperLib.CommJordan.JBAlgebra.norm_one
    have hle : ‖ContinuousLinearMap.mul ℝ (CommJordan.SingleGenSubalgebra ℝ a) 1‖ ≤ 1 := by
      simpa only [h1] using
        ContinuousLinearMap.opNorm_mul_apply_le ℝ (CommJordan.SingleGenSubalgebra ℝ a) 1
    refine le_antisymm hle ?_
    simpa only [ContinuousLinearMap.mul_apply', mul_one, h1] using
      ContinuousLinearMap.le_opNorm
        (ContinuousLinearMap.mul ℝ (CommJordan.SingleGenSubalgebra ℝ a) 1) 1

private def ofRealHom (a : A) : CommJordan.SingleGenSubalgebra ℝ a →+* SingleGenComplex a where
  toFun x := ⟨ofReal x⟩
  map_one' := rfl
  map_mul' _ _ := ext <| Complexification.ext (by simp) (by simp)
  map_zero' := ext <| Complexification.ext (by simp) (by simp)
  map_add' _ _ := ext <| Complexification.ext (by simp) (by simp)

@[simp]
private lemma ofRealHom_apply (x : CommJordan.SingleGenSubalgebra ℝ a) :
    ofRealHom a x = ⟨ofReal x⟩ := rfl

private lemma ofRealHom_smul (r : ℝ) (x : CommJordan.SingleGenSubalgebra ℝ a) :
    ofRealHom a (r • x) = (r : ℂ) • ofRealHom a x :=
  ext <| Complexification.ext
    (by simp only [ofRealHom_apply, val_smul, ofReal_re, Complexification.smul_re,
      Complex.ofReal_re, Complex.ofReal_im, ofReal_im, zero_smul, sub_zero])
    (by simp only [ofRealHom_apply, val_smul, ofReal_im, Complexification.smul_im,
      Complex.ofReal_im, Complex.ofReal_re, ofReal_re, zero_smul, smul_zero, add_zero])

private lemma norm_ofRealHom (x : CommJordan.SingleGenSubalgebra ℝ a) :
    ‖ofRealHom a x‖ = ‖x‖ := by
  change ‖leftMulComplexOp (ofReal x)‖ = ‖x‖
  rw [leftMulComplexOp_ofReal, ContinuousLinearMap.norm_complexify]
  have h1 : ‖(1 : CommJordan.SingleGenSubalgebra ℝ a)‖ = 1 := by
    change ‖(1 : A)‖ = 1; exact JBAlgebra.norm_one
  refine le_antisymm (ContinuousLinearMap.opNorm_mul_apply_le ℝ _ x) ?_
  simpa only [ContinuousLinearMap.mul_apply', mul_one, h1] using
    ContinuousLinearMap.le_opNorm
      (ContinuousLinearMap.mul ℝ (CommJordan.SingleGenSubalgebra ℝ a) x) 1

private lemma character_ofRealHom_im_eq_zero (χ : characterSpace ℂ (SingleGenComplex a))
    (x : CommJordan.SingleGenSubalgebra ℝ a) : (χ (ofRealHom a x)).im = 0 := by
  let +nondep : NormedAlgebra ℚ (CommJordan.SingleGenSubalgebra ℝ a) :=
    TauCeti.normedAlgebraRatOfReal
  by_contra hβ
  set α : ℝ := (χ (ofRealHom a x)).re
  set β : ℝ := (χ (ofRealHom a x)).im
  let u : CommJordan.SingleGenSubalgebra ℝ a := β⁻¹ • (x - α • 1)
  have hχ_u : χ (ofRealHom a u) = Complex.I := by
    have hlin : ofRealHom a u =
        ((β⁻¹ : ℝ) : ℂ) • (ofRealHom a x - (α : ℂ) • (1 : SingleGenComplex a)) := by
      rw [show u = β⁻¹ • (x - α • 1) from rfl, ofRealHom_smul, map_sub, ofRealHom_smul, map_one]
    rw [hlin, map_smul, map_sub, map_smul, map_one, smul_eq_mul, smul_eq_mul, mul_one]
    apply Complex.ext
    · simp [α]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
        Complex.sub_re, sub_zero, zero_mul, add_zero, Complex.I_im, β]
      exact inv_mul_cancel₀ hβ
  have hχ_uu : χ (ofRealHom a (u * u)) = -1 := by rw [map_mul, map_mul, hχ_u, Complex.I_mul_I]
  let t : ℝ := ‖u‖ ^ 2 + 1
  have ht_pos : 0 < t := by positivity
  let f : CommJordan.SingleGenSubalgebra ℝ a := 1 - t⁻¹ • (u * u)
  have hball : f ∈ Metric.ball (1 : CommJordan.SingleGenSubalgebra ℝ a) 1 := by
    rw [Metric.mem_ball, dist_eq_norm, show f - 1 = -(t⁻¹ • (u * u)) by simp [f], norm_neg,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have huu : ‖u * u‖ = ‖u‖ ^ 2 := by
      change ‖u.val * u.val‖ = ‖u.val‖ ^ 2; exact JBAlgebra.norm_mul_self u.val
    rw [huu, ← div_eq_inv_mul, div_lt_one ht_pos]
    dsimp only [t]; linarith
  let w : CommJordan.SingleGenSubalgebra ℝ a :=
    Real.sqrt t • NormedSpace.exp ((2⁻¹ : ℝ) • NormedSpace.log f)
  have hww : w * w = t • 1 - u * u := by
    let l : CommJordan.SingleGenSubalgebra ℝ a := (2⁻¹ : ℝ) • NormedSpace.log f
    have h2l : l + l = NormedSpace.log f := by dsimp only [l]; rw [← add_smul]; norm_num
    have hexp_sq : NormedSpace.exp l * NormedSpace.exp l = f := by
      rw [← NormedSpace.exp_add_of_commute (Commute.all l l), h2l,
        NormedSpace.exp_log_of_mem_ball hball]
    calc
      w * w = (Real.sqrt t * Real.sqrt t) • (NormedSpace.exp l * NormedSpace.exp l) := by
            dsimp only [w, l]; rw [smul_mul_smul_comm]
      _ = t • f := by rw [Real.mul_self_sqrt ht_pos.le, hexp_sq]
      _ = t • 1 - u * u := by
            dsimp only [f]; rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  have hnorm_le : ‖t • 1 - u * u‖ ≤ t := by
    have hpos_jb : ‖w.val * w.val‖ ≤ ‖w.val * w.val + u.val * u.val‖ :=
      JBAlgebra.norm_mul_self_le_add w.val u.val
    have h1 : ‖(1 : CommJordan.SingleGenSubalgebra ℝ a)‖ = 1 := by
      change ‖(1 : A)‖ = 1; exact JBAlgebra.norm_one
    calc
      ‖t • 1 - u * u‖ = ‖w * w‖ := by rw [hww]
      _ ≤ ‖w * w + u * u‖ := hpos_jb
      _ = ‖t • (1 : CommJordan.SingleGenSubalgebra ℝ a)‖ := by rw [hww, sub_add_cancel]
      _ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, h1, mul_one]
  have hχ_val : χ (ofRealHom a (t • 1 - u * u)) = ((t + 1 : ℝ) : ℂ) := by
    rw [map_sub, ofRealHom_smul, map_sub, map_smul, map_one, map_one, hχ_uu, smul_eq_mul, mul_one]
    push_cast; ring
  have hspec_le := spectrum.norm_le_norm_of_mem (hχ_val ▸ CharacterSpace.apply_mem_spectrum χ _)
  rw [norm_ofRealHom, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hspec_le
  linarith

private lemma isSelfAdjoint_gelfandTransform_ofRealHom
    (a : A) (x : CommJordan.SingleGenSubalgebra ℝ a) :
    IsSelfAdjoint (gelfandTransform ℂ (SingleGenComplex a) (ofRealHom a x)) := by
  rw [isSelfAdjoint_iff]; ext χ
  change star (χ (ofRealHom a x)) = χ (ofRealHom a x)
  rw [RCLike.star_def, Complex.conj_eq_iff_im]
  exact character_ofRealHom_im_eq_zero χ x

omit [Nontrivial A] in
private lemma norm_pow_two_pow_singleGen {a : A}
    (x : CommJordan.SingleGenSubalgebra ℝ a) (m : ℕ) :
    ‖x ^ (2 ^ m)‖ = ‖x‖ ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, pow_two, pow_mul, pow_two]
    have hsq : ‖(x ^ (2 ^ m)) * (x ^ (2 ^ m))‖ = ‖x ^ (2 ^ m)‖ ^ 2 := by
      change ‖(x ^ (2 ^ m)).val * (x ^ (2 ^ m)).val‖ = ‖(x ^ (2 ^ m)).val‖ ^ 2
      exact JBAlgebra.norm_mul_self _
    rw [hsq, ih, pow_two]

private lemma norm_gelfandTransform_ofRealHom (a : A)
    (x : CommJordan.SingleGenSubalgebra ℝ a) :
    ‖gelfandTransform ℂ (SingleGenComplex a) (ofRealHom a x)‖ = ‖x‖ := by
  have hsa := isSelfAdjoint_gelfandTransform_ofRealHom a x
  rw [← hsa.toReal_spectralRadius_complex_eq_norm,
    spectralRadius_eq_of_unital, spectrum.gelfandTransform_eq,
    ← spectralRadius_eq_of_unital, spectrum.spectralRadius_eq_gelfandRadius]
  have hgelf : gelfandRadius (ofRealHom a x) = ‖x‖ := by
    have ht2 : Tendsto (fun m : ℕ ↦ ‖(ofRealHom a x) ^ (2 ^ m)‖ ^ ((2 ^ m : ℕ) : ℝ)⁻¹)
        atTop (𝓝 (gelfandRadius (ofRealHom a x))) :=
      (tendsto_gelfandRadius _).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hconst : (fun m : ℕ ↦ ‖(ofRealHom a x) ^ (2 ^ m)‖ ^ ((2 ^ m : ℕ) : ℝ)⁻¹) =
        fun _ ↦ ‖x‖ := by
      ext m
      rw [← map_pow, norm_ofRealHom, norm_pow_two_pow_singleGen,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero m (by norm_num))), Real.rpow_one]
    rw [hconst] at ht2
    exact tendsto_nhds_unique ht2 tendsto_const_nhds
  rw [hgelf, ENNReal.toReal_ofReal (norm_nonneg x)]

private def realCMapHom (a : A) :
    CommJordan.SingleGenSubalgebra ℝ a →ₐ[ℝ]
      C(WeakDual.characterSpace ℂ (SingleGenComplex a), ℝ) where
  toFun x :=
    { toFun := fun χ ↦ (χ (ofRealHom a x)).re
      continuous_toFun := Complex.continuous_re.comp
        (WeakDual.gelfandTransform ℂ (SingleGenComplex a) (ofRealHom a x)).continuous }
  map_one' := by ext χ; change (χ (ofRealHom a 1)).re = 1; rw [map_one, map_one, Complex.one_re]
  map_mul' x y := by
    ext χ
    change (χ (ofRealHom a (x * y))).re = (χ (ofRealHom a x)).re * (χ (ofRealHom a y)).re
    rw [map_mul, map_mul, Complex.mul_re, character_ofRealHom_im_eq_zero χ x,
      character_ofRealHom_im_eq_zero χ y, mul_zero, sub_zero]
  map_zero' := by ext χ; change (χ (ofRealHom a 0)).re = 0; rw [map_zero, map_zero, Complex.zero_re]
  map_add' x y := by
    ext χ
    change (χ (ofRealHom a (x + y))).re = (χ (ofRealHom a x)).re + (χ (ofRealHom a y)).re
    rw [map_add, map_add, Complex.add_re]
  commutes' r := by
    ext χ
    change (χ (ofRealHom a (r • 1))).re =
      (algebraMap ℝ C(characterSpace ℂ (SingleGenComplex a), ℝ) r) χ
    rw [ofRealHom_smul, map_one, map_smul, map_one, smul_eq_mul, mul_one, Complex.ofReal_re]
    simp

end SingleGenComplex

end SingleGenConstruction

/-- **One-generator $C(\Delta, \mathbb{C})$ base case (standard Lean axioms only):** for any
nontrivial unital JB-algebra `A` and `a : A`, there exists a nonempty compact Hausdorff space `Δ`
such that `ClosedJordanSubalgebra.singleGen ℝ a` is isometrically unital-Jordan-isomorphic to
`CStarAlgebra.selfAdjointSubalgebra C(Δ, ℂ)`. -/
theorem shirshovCohn_singleGen_continuousMap.{u} {A : Type u} [JBAlgebra A] [Nontrivial A]
    (a : A) :
    ∃ (Δ : Type u) (_ : TopologicalSpace Δ) (_ : CompactSpace Δ) (_ : T2Space Δ)
      (_ : Nonempty Δ)
      (Φ : _root_.CommJordan.ClosedJordanSubalgebra.singleGen ℝ a →ⱼ[ℝ]
        CStarAlgebra.selfAdjointSubalgebra C(Δ, ℂ)),
      Isometry Φ ∧ Function.Bijective Φ := by
  let Δ : Type u := WeakDual.characterSpace ℂ (SingleGenComplex a)
  let instNE : Nonempty Δ := inferInstance
  let toSG : _root_.CommJordan.ClosedJordanSubalgebra.singleGen ℝ a →ⱼ[ℝ]
      CommJordan.SingleGenSubalgebra ℝ a :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let Φ : _root_.CommJordan.ClosedJordanSubalgebra.singleGen ℝ a →ⱼ[ℝ]
      CStarAlgebra.selfAdjointSubalgebra C(Δ, ℂ) :=
    { toFun := fun x ↦
        ⟨NormSymAlg.toNormSym ℝ (WeakDual.gelfandTransform ℂ (SingleGenComplex a)
          (SingleGenComplex.ofRealHom a (toSG x))),
          CStarAlgebra.mem_selfAdjointSubalgebra.mpr (by
            simpa only [NormSymAlg.ofNormSym_toNormSym] using
              SingleGenComplex.isSelfAdjoint_gelfandTransform_ofRealHom a (toSG x))⟩
      map_one' := by
        ext1; apply NormSymAlg.ext
        change NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _) = NormSymAlg.ofNormSym 1
        simp only [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_one, map_one]
      map_mul' := fun x y ↦ by
        ext1; apply NormSymAlg.ext
        change NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _) =
          NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _ * NormSymAlg.toNormSym ℝ _)
        rw [NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym,
          NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym,
          mul_comm (WeakDual.gelfandTransform ℂ _ _) (WeakDual.gelfandTransform ℂ _ _),
          ← two_smul ℝ, smul_smul, invOf_eq_inv, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          one_smul, ← map_mul, ← map_mul, map_mul toSG, mul_comm (toSG x) (toSG y)]
      map_zero' := by
        ext1; apply NormSymAlg.ext
        change NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _) = NormSymAlg.ofNormSym 0
        simp only [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_zero, map_zero]
      map_add' := fun x y ↦ by
        ext1; apply NormSymAlg.ext
        change NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _) =
          NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _ + NormSymAlg.toNormSym ℝ _)
        simp only [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_add, map_add]
      map_smul' := fun r x ↦ by
        ext1; apply NormSymAlg.ext
        change NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _) =
          NormSymAlg.ofNormSym (r • NormSymAlg.toNormSym ℝ _)
        simp only [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_smul,
          SingleGenComplex.ofRealHom_smul, map_smul]; rfl }
  have hΦ_iso : Isometry Φ := by
    refine AddMonoidHomClass.isometry_of_norm Φ fun x ↦ ?_
    change ‖NormSymAlg.toNormSym ℝ (WeakDual.gelfandTransform ℂ (SingleGenComplex a)
      (SingleGenComplex.ofRealHom a (toSG x)))‖ = ‖x‖
    rw [NormSymAlg.norm_toNormSym, SingleGenComplex.norm_gelfandTransform_ofRealHom]; rfl
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨hΦ_iso.injective, fun g ↦ ?_⟩
    let gC : C(Δ, ℂ) := NormSymAlg.ofNormSym (g : NormSymAlg ℝ C(Δ, ℂ))
    have hgC_sa : IsSelfAdjoint gC := CStarAlgebra.mem_selfAdjointSubalgebra.mp g.property
    let gR : C(Δ, ℝ) := ⟨fun χ ↦ (gC χ).re, Complex.continuous_re.comp gC.continuous⟩
    let ψ := SingleGenComplex.realCMapHom a
    have hψ_iso : Isometry ψ := by
      refine AddMonoidHomClass.isometry_of_norm ψ fun x ↦ ?_
      have hre_eq : ∀ χ : Δ, ‖ψ x χ‖ = ‖WeakDual.gelfandTransform ℂ (SingleGenComplex a)
          (SingleGenComplex.ofRealHom a x) χ‖ := fun χ ↦ by
        change ‖(χ (SingleGenComplex.ofRealHom a x)).re‖ = ‖χ (SingleGenComplex.ofRealHom a x)‖
        have him := SingleGenComplex.character_ofRealHom_im_eq_zero χ x
        rw [← Complex.norm_real]
        exact congrArg norm (Complex.ext rfl him.symm)
      rw [ContinuousMap.norm_eq_iSup_norm]
      simp_rw [hre_eq]
      rw [← ContinuousMap.norm_eq_iSup_norm]
      exact SingleGenComplex.norm_gelfandTransform_ofRealHom a x
    have hsep : ψ.range.SeparatesPoints := by
      intro χ₁ χ₂ hne
      by_contra! hall
      apply hne
      ext z
      have hdecomp : z = SingleGenComplex.ofRealHom a z.val.re +
          Complex.I • SingleGenComplex.ofRealHom a z.val.im :=
        SingleGenComplex.ext (by
          simpa only [SingleGenComplex.val_add, SingleGenComplex.val_smul,
            SingleGenComplex.ofRealHom_apply] using
            (TauCeti.Complexification.re_add_I_smul_im z.val).symm)
      have heq_real : ∀ u : CommJordan.SingleGenSubalgebra ℝ a,
          χ₁ (SingleGenComplex.ofRealHom a u) = χ₂ (SingleGenComplex.ofRealHom a u) := fun u ↦
        Complex.ext (hall (ψ u) ⟨ψ u, ⟨u, rfl⟩, rfl⟩)
          ((SingleGenComplex.character_ofRealHom_im_eq_zero χ₁ u).trans
            (SingleGenComplex.character_ofRealHom_im_eq_zero χ₂ u).symm)
      rw [hdecomp, map_add, map_add, map_smul, map_smul, heq_real z.val.re, heq_real z.val.im]
    have hclosed : IsClosed (ψ.range : Set C(Δ, ℝ)) := by
      change IsClosed (Set.range ψ); exact isClosed_range_of_isometry hψ_iso
    have htop : ψ.range = ⊤ := by
      rw [← ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints ψ.range hsep]
      exact SetLike.coe_injective hclosed.closure_eq.symm
    obtain ⟨u, hu⟩ := show gR ∈ ψ.range by rw [htop]; trivial
    refine ⟨⟨u.val, u.mem⟩, ?_⟩
    ext1; apply NormSymAlg.ext
    change WeakDual.gelfandTransform ℂ (SingleGenComplex a) (SingleGenComplex.ofRealHom a u) = gC
    ext χ
    have hre : (χ (SingleGenComplex.ofRealHom a u)).re = (gC χ).re :=
      congrArg (fun f : C(Δ, ℝ) ↦ f χ) hu
    have him_g : (gC χ).im = 0 := by
      have hstar : star (gC χ) = gC χ := congrArg (fun f : C(Δ, ℂ) ↦ f χ) hgC_sa.star_eq
      rwa [RCLike.star_def, Complex.conj_eq_iff_im] at hstar
    exact Complex.ext hre
      ((SingleGenComplex.character_ofRealHom_im_eq_zero χ u).trans him_g.symm)
  exact ⟨Δ, inferInstance, inferInstance, inferInstance, instNE, Φ, hΦ_iso, hΦ_bij⟩

/-- **One-generator base case (standard Lean axioms only):** for any unital JB-algebra `A : Type u`
  and `a : A`,
there exist a commutative unital complex $C^*$-algebra `B : Type u` and an isometric unital Jordan
homomorphism `ClosedJordanSubalgebra.singleGen ℝ a →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B`. -/
theorem shirshovCohn_singleGen.{u} {A : Type u} [JBAlgebra A] (a : A) :
    ∃ (B : Type u) (_ : CommCStarAlgebra B)
      (Φ : _root_.CommJordan.ClosedJordanSubalgebra.singleGen ℝ a →ⱼ[ℝ]
        CStarAlgebra.selfAdjointSubalgebra B),
      Isometry Φ := by
  by_cases hnt : Nontrivial A
  · obtain ⟨Δ, _, _, _, _, Φ, hΦ, _⟩ := shirshovCohn_singleGen_continuousMap a
    exact ⟨C(Δ, ℂ), inferInstance, Φ, hΦ⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    let B : Type u := PEmpty.{u + 1} → ℂ
    have instSubB : Subsingleton B := ⟨fun f g ↦ funext fun x ↦ PEmpty.elim x⟩
    have instSubSA : Subsingleton (CStarAlgebra.selfAdjointSubalgebra B) :=
      ⟨fun _ _ ↦ Subtype.ext (NormSymAlg.ext (Subsingleton.elim _ _))⟩
    have instSubJ :
        Subsingleton (_root_.CommJordan.ClosedJordanSubalgebra.singleGen ℝ a) :=
      ⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    let Φ : _root_.CommJordan.ClosedJordanSubalgebra.singleGen ℝ a →ⱼ[ℝ]
        CStarAlgebra.selfAdjointSubalgebra B :=
      { toFun := fun _ ↦ 0
        map_one' := Subsingleton.elim _ _, map_mul' := fun _ _ ↦ Subsingleton.elim _ _
        map_zero' := rfl, map_add' := fun _ _ ↦ Subsingleton.elim _ _
        map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
    refine ⟨B, inferInstance, Φ, Isometry.of_dist_eq fun x y ↦ ?_⟩
    rw [Subsingleton.elim x y, dist_self, dist_self]

private lemma mem_singleGen_of_mem_adjoinTwo_self {A : Type*} [JBAlgebra A] {a x : A}
    (hx : x ∈ ClosedJordanSubalgebra.adjoinTwo ℝ a a) :
    x ∈ _root_.CommJordan.ClosedJordanSubalgebra.singleGen ℝ a := by
  have hle : ClosedJordanSubalgebra.adjoinTwo ℝ a a ≤
      _root_.CommJordan.ClosedJordanSubalgebra.singleGen ℝ a :=
    ClosedJordanSubalgebra.adjoin_le ℝ (by
      rintro y (hy | hy) <;> rw [hy] <;>
        exact _root_.CommJordan.ClosedJordanSubalgebra.mem_singleGen_self ℝ a)
  exact hle hx

/-- **Equal-generators base case (standard Lean axioms only):** the two-generated closed subalgebra
`adjoinTwo ℝ a a` embeds isometrically into `CStarAlgebra.selfAdjointSubalgebra B` for a
commutative $C^*$-algebra `B`. -/
theorem shirshovCohn_adjoinTwo_self.{u} {A : Type u} [JBAlgebra A] (a : A) :
    ∃ (B : Type u) (_ : CommCStarAlgebra B)
      (Φ : ClosedJordanSubalgebra.adjoinTwo ℝ a a →ⱼ[ℝ]
        CStarAlgebra.selfAdjointSubalgebra B),
      Isometry Φ := by
  obtain ⟨B, instB, Φ₀, hΦ₀⟩ := shirshovCohn_singleGen a
  let castHom : ClosedJordanSubalgebra.adjoinTwo ℝ a a →ⱼ[ℝ]
      _root_.CommJordan.ClosedJordanSubalgebra.singleGen ℝ a :=
    { toFun := fun x ↦ ⟨x.val, mem_singleGen_of_mem_adjoinTwo_self x.property⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨B, instB, Φ₀.comp castHom, hΦ₀.comp (Isometry.of_dist_eq fun _ _ ↦ rfl)⟩

end BaseCases

end JBAlgebra

/-! ### 3. Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section Counterexamples

/-- **Positivity-axiom sharpness (`ℂ`, general homomorphisms, standard Lean axioms):** for any
nontrivial complex $C^*$-algebra `B`, there exists no unital real Jordan algebra homomorphism from
`ℂ` into `CStarAlgebra.selfAdjointSubalgebra B` (even without assuming continuity or isometry). -/
theorem Complex.not_exists_jordanAlgHom_cstarSelfAdjoint.{u} :
    ¬ ∃ (B : Type u) (_ : CStarAlgebra B) (_ : Nontrivial B),
      Nonempty (ℂ →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B) := by
  rintro ⟨B, _, _, ⟨Φ⟩⟩
  let x : CStarAlgebra.selfAdjointSubalgebra B := Φ Complex.I
  have hsum : (1 : CStarAlgebra.selfAdjointSubalgebra B) * 1 + x * x = 0 := by
    rw [one_mul, ← map_one Φ]
    change Φ 1 + Φ Complex.I * Φ Complex.I = 0
    rw [← map_mul, ← map_add, Complex.I_mul_I, add_neg_cancel, map_zero]
  have hle : ‖(1 : CStarAlgebra.selfAdjointSubalgebra B)‖ ≤ 0 := by
    have hpos := JBAlgebra.norm_mul_self_le_add (1 : CStarAlgebra.selfAdjointSubalgebra B) x
    rw [hsum, norm_zero, one_mul] at hpos
    exact hpos
  have h10 : (1 : CStarAlgebra.selfAdjointSubalgebra B) = 0 := norm_le_zero_iff.mp hle
  have h1B : (1 : B) = 0 := by
    have hval := congrArg (fun z : CStarAlgebra.selfAdjointSubalgebra B ↦
      NormSymAlg.ofNormSym (z : NormSymAlg ℝ B)) h10
    simpa only [ClosedJordanSubalgebra.coe_one, NormSymAlg.ofNormSym_one,
      ClosedJordanSubalgebra.coe_zero, NormSymAlg.ofNormSym_zero] using hval
  exact one_ne_zero h1B

/-- **Positivity-axiom sharpness (`ℂ`, isometric embeddings, standard Lean axioms):** equipping `ℂ`
with its real Jordan–Banach structure `PaperLib.JordanBanach.jordanBanachAlgebraComplexReal`,
there exist no $C^*$-algebra `B` and isometric unital Jordan homomorphism
`ℂ →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B`. -/
theorem Complex.not_exists_isometry_jordanAlgHom_cstarSelfAdjoint.{u} :
    ¬ ∃ (B : Type u) (_ : CStarAlgebra B)
      (Φ : ℂ →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B), Isometry Φ := by
  rintro ⟨B, _, Φ, hΦ⟩
  have hnt : Nontrivial B := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h1 : Φ (1 : ℂ) = Φ (0 : ℂ) := Subtype.ext (NormSymAlg.ext (Subsingleton.elim _ _))
    exact one_ne_zero (hΦ.injective h1)
  exact Complex.not_exists_jordanAlgHom_cstarSelfAdjoint ⟨B, inferInstance, hnt, ⟨Φ⟩⟩

/-- **Shirshov–Cohn sharpness against `jordanBanachAlgebraComplexReal` (standard Lean axioms
only):** in `ℂ` equipped with `PaperLib.JordanBanach.jordanBanachAlgebraComplexReal`, the closed
two-generated Jordan subalgebra `adjoinTwo ℝ (1 : ℂ) Complex.I` admits no isometric unital Jordan
homomorphism into `CStarAlgebra.selfAdjointSubalgebra B`. -/
theorem Complex.not_exists_isometry_adjoinTwo_cstarSelfAdjoint.{u} :
    ¬ ∃ (B : Type u) (_ : CStarAlgebra B)
      (Φ : @ClosedJordanSubalgebra.adjoinTwo ℝ ℂ _
        PaperLib.JordanBanach.jordanBanachAlgebraComplexReal 1 Complex.I →ⱼ[ℝ]
        CStarAlgebra.selfAdjointSubalgebra B), Isometry Φ := by
  let _ := PaperLib.JordanBanach.jordanBanachAlgebraComplexReal
  rintro ⟨B, _, Φ, hΦ⟩
  let S := ClosedJordanSubalgebra.adjoinTwo ℝ (1 : ℂ) Complex.I
  let iS : S := ⟨Complex.I, ClosedJordanSubalgebra.right_mem_adjoinTwo ℝ 1 Complex.I⟩
  have hsum : (1 : S) + iS * iS = 0 := Subtype.ext (by
    simp only [ClosedJordanSubalgebra.coe_add, ClosedJordanSubalgebra.coe_one,
      ClosedJordanSubalgebra.coe_mul, ClosedJordanSubalgebra.coe_zero, iS,
      Complex.I_mul_I, add_neg_cancel])
  have hsumΦ : (1 : CStarAlgebra.selfAdjointSubalgebra B) * 1 + Φ iS * Φ iS = 0 := by
    rw [one_mul, ← map_one Φ, ← map_mul, ← map_add, hsum, map_zero]
  have hle : ‖(1 : CStarAlgebra.selfAdjointSubalgebra B)‖ ≤ 0 := by
    have hpos := JBAlgebra.norm_mul_self_le_add (1 : CStarAlgebra.selfAdjointSubalgebra B) (Φ iS)
    rw [hsumΦ, norm_zero, one_mul] at hpos
    exact hpos
  have hnorm1 : ‖(1 : CStarAlgebra.selfAdjointSubalgebra B)‖ = 1 := by
    rw [← map_one Φ, ← dist_zero_right, ← map_zero Φ, hΦ.dist_eq, dist_zero_right]
    change ‖(1 : ℂ)‖ = 1
    exact norm_one
  linarith

end Counterexamples

namespace CommJordan.SpinFactor

open _root_.CommJordan

section L1NormedSpinFactor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The $\ell^1$-product normed additive commutative group structure `‖x‖ = |x.scalar| + ‖x.vec‖`
on `CommJordan.SpinFactor B`. -/
@[instance_reducible]
def l1NormedAddCommGroup (B : LinearMap.BilinForm ℝ V) :
    NormedAddCommGroup (PaperLib.CommJordan.SpinFactor B) where
  __ := PaperLib.CommJordan.SpinFactor.instAddCommGroup
  norm x := |x.scalar| + ‖x.vec‖
  dist x y := |x.scalar - y.scalar| + ‖x.vec - y.vec‖
  edist x y := ENNReal.ofReal (|x.scalar - y.scalar| + ‖x.vec - y.vec‖)
  dist_self x := by simp
  dist_comm x y := by rw [abs_sub_comm, norm_sub_rev]
  dist_triangle x y z := by
    have hs : |x.scalar - z.scalar| ≤ |x.scalar - y.scalar| + |y.scalar - z.scalar| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (x.scalar - y.scalar) (y.scalar - z.scalar)
    have hv := norm_sub_le_norm_sub_add_norm_sub x.vec y.vec z.vec
    linarith
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {x y} h := by
    have hs_nn : 0 ≤ |x.scalar - y.scalar| := abs_nonneg _
    have hv_nn : 0 ≤ ‖x.vec - y.vec‖ := norm_nonneg _
    exact PaperLib.CommJordan.SpinFactor.ext (sub_eq_zero.mp (abs_eq_zero.mp (by linarith)))
      (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
  dist_eq x y := by
    change |x.scalar - y.scalar| + ‖x.vec - y.vec‖ = |-x.scalar + y.scalar| + ‖-x.vec + y.vec‖
    rw [neg_add_eq_sub, neg_add_eq_sub, abs_sub_comm, norm_sub_rev]

/-- Norm formula `‖x‖ = |x.scalar| + ‖x.vec‖` for `l1NormedAddCommGroup`. -/
theorem l1Norm_def (B : LinearMap.BilinForm ℝ V) (x : PaperLib.CommJordan.SpinFactor B) :
    let _ := l1NormedAddCommGroup B
    ‖x‖ = |x.scalar| + ‖x.vec‖ := rfl

/-- The $\ell^1$-product normed space structure over `ℝ` on `CommJordan.SpinFactor B`. -/
@[instance_reducible]
def l1NormedSpace (B : LinearMap.BilinForm ℝ V) :
    let _ := l1NormedAddCommGroup B
    NormedSpace ℝ (PaperLib.CommJordan.SpinFactor B) :=
  let _ := l1NormedAddCommGroup B
  { __ := (PaperLib.CommJordan.SpinFactor.instModule :
      Module ℝ (PaperLib.CommJordan.SpinFactor B))
    norm_smul_le := fun r x ↦ by
      change |r * x.scalar| + ‖r • x.vec‖ ≤ ‖r‖ * (|x.scalar| + ‖x.vec‖)
      rw [abs_mul, norm_smul, Real.norm_eq_abs, mul_add] }

/-- Completeness of `CommJordan.SpinFactor B` under `l1NormedAddCommGroup` when `V` is complete. -/
theorem l1CompleteSpace (B : LinearMap.BilinForm ℝ V) [CompleteSpace V] :
    let _ := l1NormedAddCommGroup B
    CompleteSpace (PaperLib.CommJordan.SpinFactor B) := by
  let _ := l1NormedAddCommGroup B
  let _ := l1NormedSpace B
  let e : PaperLib.CommJordan.SpinFactor B ≃L[ℝ] ℝ × V :=
    LinearEquiv.toContinuousLinearEquivOfBounds
      { toFun := fun x ↦ (x.scalar, x.vec), invFun := fun p ↦ ⟨p.1, p.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } 1 2
      (fun x ↦ by
        rw [one_mul, Prod.norm_def, max_le_iff]
        exact ⟨by change |x.scalar| ≤ |x.scalar| + ‖x.vec‖; linarith [norm_nonneg x.vec],
          by change ‖x.vec‖ ≤ |x.scalar| + ‖x.vec‖; linarith [abs_nonneg x.scalar]⟩)
      (fun p ↦ by
        change |p.1| + ‖p.2‖ ≤ 2 * ‖p‖
        have h1 : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
        have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
        linarith)
  exact (e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective).2 inferInstance

/-- Submultiplicativity estimate for the $\ell^1$-product norm on `CommJordan.SpinFactor B`
whenever `|B u v| ≤ ‖u‖ * ‖v‖`. -/
theorem l1_norm_mul_le {B : LinearMap.BilinForm ℝ V}
    (hB : ∀ u v : V, |B u v| ≤ ‖u‖ * ‖v‖) (x y : PaperLib.CommJordan.SpinFactor B) :
    |x.scalar * y.scalar + B x.vec y.vec| + ‖x.scalar • y.vec + y.scalar • x.vec‖ ≤
      (|x.scalar| + ‖x.vec‖) * (|y.scalar| + ‖y.vec‖) := by
  calc
    |x.scalar * y.scalar + B x.vec y.vec| + ‖x.scalar • y.vec + y.scalar • x.vec‖
        ≤ (|x.scalar * y.scalar| + |B x.vec y.vec|) +
            (‖x.scalar • y.vec‖ + ‖y.scalar • x.vec‖) :=
          add_le_add (abs_add_le _ _) (norm_add_le _ _)
    _ ≤ (|x.scalar| * |y.scalar| + ‖x.vec‖ * ‖y.vec‖) +
          (|x.scalar| * ‖y.vec‖ + |y.scalar| * ‖x.vec‖) := by
        rw [abs_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr; exact hB x.vec y.vec
    _ = (|x.scalar| + ‖x.vec‖) * (|y.scalar| + ‖y.vec‖) := by ring

/-- Unital real Jordan–Banach algebra structure on `CommJordan.SpinFactor B` under the
$\ell^1$-product norm whenever `B` is symmetric and satisfies `|B u v| ≤ ‖u‖ * ‖v‖`. -/
@[instance_reducible]
def l1JordanBanachAlgebra (B : LinearMap.BilinForm ℝ V) [CompleteSpace V] [Fact B.IsSymm]
    (hB : ∀ u v : V, |B u v| ≤ ‖u‖ * ‖v‖) :
    let _ := l1NormedAddCommGroup B
    JordanBanachAlgebra ℝ (PaperLib.CommJordan.SpinFactor B) :=
  let _ := l1NormedAddCommGroup B
  { __ := PaperLib.CommJordan.SpinFactor.instNonAssocCommRing
    __ := l1NormedAddCommGroup B
    __ := l1CompleteSpace B
    __ := l1NormedSpace B
    __ := PaperLib.CommJordan.SpinFactor.instSMulCommClass
    __ := PaperLib.CommJordan.SpinFactor.instIsScalarTower
    __ := PaperLib.CommJordan.SpinFactor.instIsCommJordan
    norm_mul_le := l1_norm_mul_le hB }

end L1NormedSpinFactor

section SpinFactorCounterexample

/-- The standard Euclidean dot product on `Fin 3 → ℝ`, scaled by `3⁻¹` so that it is bounded
by `‖u‖ * ‖v‖` in the `Pi` sup-norm. -/
def threeInvDotBilin : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  (3 : ℝ)⁻¹ • dotProductBilin ℝ ℝ

/-- Defining formula for `CommJordan.SpinFactor.threeInvDotBilin`. -/
theorem threeInvDotBilin_def :
    threeInvDotBilin = (3 : ℝ)⁻¹ • dotProductBilin ℝ ℝ := rfl

/-- Pointwise evaluation of `CommJordan.SpinFactor.threeInvDotBilin`. -/
@[simp, grind =]
theorem threeInvDotBilin_apply (u v : Fin 3 → ℝ) :
    threeInvDotBilin u v = (3 : ℝ)⁻¹ * (u ⬝ᵥ v) := rfl

/-- Symmetry `Fact` instance for `threeInvDotBilin`. -/
instance instFactIsSymmThreeInvDotBilin : Fact threeInvDotBilin.IsSymm :=
  ⟨⟨fun u v ↦ by simp [dotProduct_comm u v]⟩⟩

/-- Concrete $\ell^1$-sup `NormedAddCommGroup` on `SpinFactor threeInvDotBilin`. -/
instance instNormedAddCommGroupThreeInvDotBilin :
    NormedAddCommGroup (PaperLib.CommJordan.SpinFactor threeInvDotBilin) :=
  l1NormedAddCommGroup _

/-- Concrete `NormedSpace ℝ` on `SpinFactor threeInvDotBilin`. -/
instance instNormedSpaceThreeInvDotBilin :
    NormedSpace ℝ (PaperLib.CommJordan.SpinFactor threeInvDotBilin) :=
  l1NormedSpace _

/-- Concrete `CompleteSpace` on `SpinFactor threeInvDotBilin`. -/
instance instCompleteSpaceThreeInvDotBilin :
    CompleteSpace (PaperLib.CommJordan.SpinFactor threeInvDotBilin) :=
  l1CompleteSpace _

/-- Concrete `JordanBanachAlgebra ℝ` on `SpinFactor threeInvDotBilin` equipped with
`‖x‖ = |x.scalar| + ‖x.vec‖` and the `Pi` sup-norm on `Fin 3 → ℝ`. -/
instance instJordanBanachAlgebraThreeInvDotBilin :
    JordanBanachAlgebra ℝ (PaperLib.CommJordan.SpinFactor threeInvDotBilin) :=
  l1JordanBanachAlgebra threeInvDotBilin fun u v ↦ by
    rw [threeInvDotBilin_apply, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ)⁻¹)]
    have hterm : ∀ i : Fin 3, |u i * v i| ≤ ‖u‖ * ‖v‖ := fun i ↦ by
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)
        (abs_nonneg _) (norm_nonneg u)
    have hdot : |u ⬝ᵥ v| ≤ 3 * (‖u‖ * ‖v‖) := by
      rw [dotProduct, Fin.sum_univ_three]
      calc
        |u 0 * v 0 + u 1 * v 1 + u 2 * v 2|
            ≤ (|u 0 * v 0| + |u 1 * v 1|) + |u 2 * v 2| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (‖u‖ * ‖v‖ + ‖u‖ * ‖v‖) + ‖u‖ * ‖v‖ :=
              add_le_add (add_le_add (hterm 0) (hterm 1)) (hterm 2)
        _ = 3 * (‖u‖ * ‖v‖) := by ring
    calc
      (3 : ℝ)⁻¹ * |u ⬝ᵥ v| ≤ (3 : ℝ)⁻¹ * (3 * (‖u‖ * ‖v‖)) := by gcongr
      _ = ‖u‖ * ‖v‖ := by ring

/-- Norm evaluation formula `‖x‖ = |x.scalar| + ‖x.vec‖` on `SpinFactor threeInvDotBilin`. -/
@[simp, grind =]
theorem norm_threeInvDotBilin (x : PaperLib.CommJordan.SpinFactor threeInvDotBilin) :
    ‖x‖ = |x.scalar| + ‖x.vec‖ := rfl

/-- **JB-sharpness for quadratic operator bounds (standard Lean axioms only):** on the 3-dimensional
spin factor `SpinFactor threeInvDotBilin` (`(3 : ℝ)⁻¹ • dotProductBilin ℝ ℝ`) equipped with the
submultiplicative $\ell^1$-sup norm, `JordanBanachAlgebra ℝ` holds while
`‖a‖ ^ 2 * ‖b‖ < ‖_root_.CommJordan.quadOp ℝ a b‖` at `a = ⟨0, ![1, 1, 1]⟩` and
`b = ⟨0, ![1, -1, -1]⟩` (`1 < 5 / 3`). -/
theorem exists_jordanBanach_norm_quadOp_gt :
    ∃ a b : PaperLib.CommJordan.SpinFactor threeInvDotBilin,
      ‖a‖ ^ 2 * ‖b‖ < ‖_root_.CommJordan.quadOp ℝ a b‖ := by
  let a : PaperLib.CommJordan.SpinFactor threeInvDotBilin := ⟨0, ![1, 1, 1]⟩
  let b : PaperLib.CommJordan.SpinFactor threeInvDotBilin := ⟨0, ![1, -1, -1]⟩
  have ha_vec : ‖a.vec‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by fin_cases i <;> norm_num [a])
    (by
      simpa only [a, Real.norm_eq_abs, Matrix.cons_val_zero, abs_one] using
        norm_le_pi_norm a.vec 0)
  have hb_vec : ‖b.vec‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by fin_cases i <;> norm_num [b])
    (by
      simpa only [b, Real.norm_eq_abs, Matrix.cons_val_zero, abs_one] using
        norm_le_pi_norm b.vec 0)
  have hBaa : threeInvDotBilin a.vec a.vec = 1 := by
    simp [a, dotProduct, Fin.sum_univ_three]; norm_num
  have hBab : threeInvDotBilin a.vec b.vec = -(3 : ℝ)⁻¹ := by
    simp [a, b, dotProduct, Fin.sum_univ_three]
  have hq : _root_.CommJordan.quadOp ℝ a b =
      ⟨0, ![-(5 / 3 : ℝ), (1 / 3 : ℝ), (1 / 3 : ℝ)]⟩ := by
    rw [PaperLib.CommJordan.SpinFactor.quadOp_apply]
    refine PaperLib.CommJordan.SpinFactor.ext (by simp [a, b]) (funext fun i ↦ ?_)
    simp only [a, b, hBaa, hBab, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_add]
    fin_cases i <;> norm_num
  have hq_norm : ‖_root_.CommJordan.quadOp ℝ a b‖ = 5 / 3 := by
    rw [hq, norm_threeInvDotBilin, abs_zero, zero_add]
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by fin_cases i <;> norm_num) ?_
    have h0 := norm_le_pi_norm (![-(5 / 3 : ℝ), (1 / 3 : ℝ), (1 / 3 : ℝ)] : Fin 3 → ℝ) 0
    simpa only [Real.norm_eq_abs, Matrix.cons_val_zero, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3)] using h0
  refine ⟨a, b, ?_⟩
  rw [norm_threeInvDotBilin a, norm_threeInvDotBilin b, ha_vec, hb_vec, hq_norm]
  norm_num [a, b]

/-- **JB-sharpness for the Shirshov–Cohn embedding (standard Lean axioms only):** in the
Jordan–Banach algebra `SpinFactor threeInvDotBilin` equipped with the $\ell^1$-sup norm, there exist
`a, b` whose closed two-generated subalgebra `adjoinTwo ℝ a b` admits no isometric unital Jordan
homomorphism into `CStarAlgebra.selfAdjointSubalgebra C`. -/
theorem not_exists_isometry_adjoinTwo_cstarSelfAdjoint.{u} :
    ∃ a b : PaperLib.CommJordan.SpinFactor threeInvDotBilin,
      ¬ ∃ (C : Type u) (_ : CStarAlgebra C)
        (Φ : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ]
          CStarAlgebra.selfAdjointSubalgebra C), Isometry Φ := by
  obtain ⟨a, b, hgt⟩ := exists_jordanBanach_norm_quadOp_gt
  refine ⟨a, b, ?_⟩
  rintro ⟨C, _, Φ, hΦ⟩
  let S := ClosedJordanSubalgebra.adjoinTwo ℝ a b
  let a' : S := ⟨a, ClosedJordanSubalgebra.left_mem_adjoinTwo ℝ a b⟩
  let b' : S := ⟨b, ClosedJordanSubalgebra.right_mem_adjoinTwo ℝ a b⟩
  have hle := NormSymAlg.norm_quadOp_le_of_isometry
    ((_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom
      (CStarAlgebra.selfAdjointSubalgebra C)).comp Φ)
    ((_root_.CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom
      (CStarAlgebra.selfAdjointSubalgebra C)).comp hΦ) a' b'
  have hq : (_root_.CommJordan.quadOp ℝ a' b' :
      PaperLib.CommJordan.SpinFactor threeInvDotBilin) = _root_.CommJordan.quadOp ℝ a b := by
    simpa only [_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom_apply] using
      (_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom S).map_quadOp a' b'
  change ‖_root_.CommJordan.quadOp ℝ a' b'‖ ≤ ‖a'‖ ^ 2 * ‖b'‖ at hle
  rw [← ClosedJordanSubalgebra.norm_coe S (_root_.CommJordan.quadOp ℝ a' b'), hq] at hle
  change ‖_root_.CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖ at hle
  linarith

end SpinFactorCounterexample

end CommJordan.SpinFactor

/-! ### 4. Shirshov–Cohn Theorem -/

namespace JBAlgebra

/-- **Shirshov–Cohn theorem for JB-algebras** (Hanche-Olsen and Størmer 1984,
*Jordan Operator Algebras*, Monographs and Studies in Mathematics, Vol. 21, Pitman, Boston,
Theorem 7.2.5): for any unital JB-algebra `A` and elements `a, b : A`, the closed unital Jordan
subalgebra `ClosedJordanSubalgebra.adjoinTwo ℝ a b` generated by `a` and `b` admits an isometric
unital Jordan algebra homomorphism into `CStarAlgebra.selfAdjointSubalgebra B` for some unital
complex $C^*$-algebra `B`. -/
theorem shirshovCohn.{u} {A : Type u} [JBAlgebra A] (a b : A) :
    ∃ (B : Type u) (_ : CStarAlgebra B)
      (Φ : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ]
        CStarAlgebra.selfAdjointSubalgebra B),
      Isometry Φ :=
  (SpinCliffordEmbed.shirshovCohn_iff_adjoinTwo_separating a b).mpr fun _ hx ↦
    PaperLib.JBAlgebra.TypeIFactorCoord.exists_cstar_rep_ne_zero a b hx

/-! ### 5. Quadratic-Operator & Lie–Trotter Estimates -/

/-- Closed-range $C^*$-realization: every two-generated closed JB-subalgebra embeds isometrically
onto a norm-closed unital real Jordan subalgebra of `CStarAlgebra.selfAdjointSubalgebra B`. -/
theorem shirshovCohn_range_isClosed.{u} {A : Type u} [JBAlgebra A] (a b : A) :
    ∃ (B : Type u) (_ : CStarAlgebra B)
      (Φ : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ]
        CStarAlgebra.selfAdjointSubalgebra B),
      Isometry Φ ∧ IsClosed (Set.range Φ) := by
  obtain ⟨B, instB, Φ, hΦ⟩ := shirshovCohn a b
  exact ⟨B, instB, Φ, hΦ, isClosed_range_of_isometry hΦ⟩

/-- Sharp quadratic operator pointwise norm bound `‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖`
in any unital JB-algebra. -/
theorem norm_quadOp_le {A : Type*} [JBAlgebra A] (a b : A) :
    ‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖ := by
  obtain ⟨B, _, Φ, hΦ⟩ := shirshovCohn a b
  let S := ClosedJordanSubalgebra.adjoinTwo ℝ a b
  let a' : S := ⟨a, ClosedJordanSubalgebra.left_mem_adjoinTwo ℝ a b⟩
  let b' : S := ⟨b, ClosedJordanSubalgebra.right_mem_adjoinTwo ℝ a b⟩
  have hle := NormSymAlg.norm_quadOp_le_of_isometry
    ((_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom
      (CStarAlgebra.selfAdjointSubalgebra B)).comp Φ)
    ((_root_.CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom
      (CStarAlgebra.selfAdjointSubalgebra B)).comp hΦ) a' b'
  have hq : (CommJordan.quadOp ℝ a' b' : A) = CommJordan.quadOp ℝ a b := by
    simpa only [_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom_apply] using
      (_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom S).map_quadOp a' b'
  calc
    ‖CommJordan.quadOp ℝ a b‖ = ‖CommJordan.quadOp ℝ a' b'‖ := by
          rw [← hq, ClosedJordanSubalgebra.norm_coe]
    _ ≤ ‖a'‖ ^ 2 * ‖b'‖ := hle
    _ = ‖a‖ ^ 2 * ‖b‖ := rfl

/-- Sharp operator norm bound `‖PaperLib.JordanBanach.quadOpCLM ℝ a‖ ≤ ‖a‖ ^ 2` in any unital
JB-algebra. -/
theorem norm_quadOpCLM_le {A : Type*} [JBAlgebra A] (a : A) :
    ‖PaperLib.JordanBanach.quadOpCLM ℝ a‖ ≤ ‖a‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ by
    simpa only [PaperLib.JordanBanach.quadOpCLM_apply] using norm_quadOp_le a b

/-- Sharp iterated quadratic operator norm bound
`‖CommJordan.quadOp ℝ a (CommJordan.quadOp ℝ b c)‖ ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 * ‖c‖`
in any unital JB-algebra. -/
theorem norm_quadOp_quadOp_le {A : Type*} [JBAlgebra A] (a b c : A) :
    ‖CommJordan.quadOp ℝ a (CommJordan.quadOp ℝ b c)‖ ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 * ‖c‖ := by
  calc
    ‖CommJordan.quadOp ℝ a (CommJordan.quadOp ℝ b c)‖
        ≤ ‖a‖ ^ 2 * ‖CommJordan.quadOp ℝ b c‖ := norm_quadOp_le a _
    _ ≤ ‖a‖ ^ 2 * (‖b‖ ^ 2 * ‖c‖) :=
          mul_le_mul_of_nonneg_left (norm_quadOp_le b c) (by positivity)
    _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 * ‖c‖ := by ring

/-- Associative $C^*$-telescoping for `a^[n] - b^[n]` inside an isometric Shirshov–Cohn
$C^*$-realization `Φ : adjoinTwo ℝ a b →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B`. -/
theorem exists_cstar_telescoping.{u} {A : Type u} [JBAlgebra A] (a b : A) :
    ∃ (B : Type u) (_ : CStarAlgebra B)
      (Φ : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ]
        CStarAlgebra.selfAdjointSubalgebra B),
      Isometry Φ ∧
        ∀ n : ℕ, 0 < n →
          let a' : ClosedJordanSubalgebra.adjoinTwo ℝ a b :=
            ⟨a, ClosedJordanSubalgebra.left_mem_adjoinTwo ℝ a b⟩
          let b' : ClosedJordanSubalgebra.adjoinTwo ℝ a b :=
            ⟨b, ClosedJordanSubalgebra.right_mem_adjoinTwo ℝ a b⟩
          let aB : B := NormSymAlg.ofNormSym ((Φ a' : CStarAlgebra.selfAdjointSubalgebra B) :
            NormSymAlg ℝ B)
          let bB : B := NormSymAlg.ofNormSym ((Φ b' : CStarAlgebra.selfAdjointSubalgebra B) :
            NormSymAlg ℝ B)
          NormSymAlg.ofNormSym
            (((unitalMulPow (Φ a') n - unitalMulPow (Φ b') n :
              CStarAlgebra.selfAdjointSubalgebra B) : NormSymAlg ℝ B)) =
            ∑ k ∈ Finset.range n, aB ^ k * (aB - bB) * bB ^ (n - 1 - k) ∧
          NormSymAlg.ofNormSym
            ((Φ (unitalMulPow a' n - unitalMulPow b' n) :
              CStarAlgebra.selfAdjointSubalgebra B) : NormSymAlg ℝ B) =
            ∑ k ∈ Finset.range n, aB ^ k * (aB - bB) * bB ^ (n - 1 - k) := by
  obtain ⟨B, instB, Φ, hΦ⟩ := shirshovCohn a b
  refine ⟨B, instB, Φ, hΦ, fun n hn ↦ ?_⟩
  intro a' b' aB bB
  have h1 : NormSymAlg.ofNormSym
      (((unitalMulPow (Φ a') n - unitalMulPow (Φ b') n :
        CStarAlgebra.selfAdjointSubalgebra B) : NormSymAlg ℝ B)) =
      ∑ k ∈ Finset.range n, aB ^ k * (aB - bB) * bB ^ (n - 1 - k) := by
    rw [ClosedJordanSubalgebra.coe_sub, NormSymAlg.ofNormSym_sub,
      ofNormSym_unitalMulPow, ofNormSym_unitalMulPow]
    exact pow_sub_pow_eq_sum aB bB hn
  have h2 : Φ (unitalMulPow a' n - unitalMulPow b' n) =
      unitalMulPow (Φ a') n - unitalMulPow (Φ b') n := by
    rw [map_sub, JordanAlgHom.map_unitalMulPow, JordanAlgHom.map_unitalMulPow]
  exact ⟨h1, by rw [h2]; exact h1⟩

/-- Exponential norm bound
`‖CommJordan.quadOp ℝ (JordanBanach.exp ℝ ((t / (2 * n)) • a)) (JordanBanach.exp ℝ ((t / n) • b))‖`
`≤ Real.exp (|t| * (‖a‖ + ‖b‖) / n)` in any unital JB-algebra for `0 < n`. -/
theorem norm_quadOp_exp_half_le {A : Type*} [JBAlgebra A] (a b : A) (t : ℝ) {n : ℕ}
    (hn : 0 < n) :
    ‖CommJordan.quadOp ℝ (JordanBanach.exp ℝ ((t / (2 * (n : ℝ))) • a))
        (JordanBanach.exp ℝ ((t / (n : ℝ)) • b))‖ ≤
      Real.exp (|t| * (‖a‖ + ‖b‖) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha_exp : ‖JordanBanach.exp ℝ ((t / (2 * (n : ℝ))) • a)‖ ^ 2 ≤
      Real.exp (|t| * ‖a‖ / (n : ℝ)) := by
    calc
      ‖JordanBanach.exp ℝ ((t / (2 * (n : ℝ))) • a)‖ ^ 2
          ≤ (Real.exp ‖(t / (2 * (n : ℝ))) • a‖) ^ 2 := by
            gcongr; exact JBAlgebra.norm_exp_le _
      _ = Real.exp (2 * ‖(t / (2 * (n : ℝ))) • a‖) := by
            rw [← Real.exp_natCast_mul]; push_cast; rfl
      _ = Real.exp (|t| * ‖a‖ / (n : ℝ)) := by
            congr 1; rw [norm_smul, Real.norm_eq_abs, abs_div,
              abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]; ring
  have hb_exp : ‖JordanBanach.exp ℝ ((t / (n : ℝ)) • b)‖ ≤
      Real.exp (|t| * ‖b‖ / (n : ℝ)) := by
    refine (JBAlgebra.norm_exp_le _).trans_eq ?_
    congr 1; rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos]; ring
  calc
    ‖CommJordan.quadOp ℝ (JordanBanach.exp ℝ ((t / (2 * (n : ℝ))) • a))
        (JordanBanach.exp ℝ ((t / (n : ℝ)) • b))‖
        ≤ ‖JordanBanach.exp ℝ ((t / (2 * (n : ℝ))) • a)‖ ^ 2 *
            ‖JordanBanach.exp ℝ ((t / (n : ℝ)) • b)‖ := norm_quadOp_le _ _
    _ ≤ Real.exp (|t| * ‖a‖ / (n : ℝ)) * Real.exp (|t| * ‖b‖ / (n : ℝ)) := by gcongr
    _ = Real.exp (|t| * (‖a‖ + ‖b‖) / (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

/-- Second-order $O(1/n^2)$ convergence rate for the quadratic Lie–Trotter formula in any
unital JB-algebra for `0 < n`:
`‖unitalMulPow (quadOp ℝ (exp ℝ ((t / (2 * n)) • a)) (exp ℝ ((t / n) • b))) n -`
`exp ℝ (t • (a + b))‖ ≤`
`|t| ^ 3 * (‖a‖ + ‖b‖) ^ 3 / (3 * n ^ 2) * Real.exp (2 * |t| * (‖a‖ + ‖b‖))`. -/
theorem norm_unitalMulPow_quadOp_exp_half_sub_exp_add_le {A : Type*} [JBAlgebra A]
    (a b : A) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖unitalMulPow
        (CommJordan.quadOp ℝ (JordanBanach.exp ℝ ((t / (2 * (n : ℝ))) • a))
          (JordanBanach.exp ℝ ((t / (n : ℝ)) • b))) n -
        JordanBanach.exp ℝ (t • (a + b))‖ ≤
      |t| ^ 3 * (‖a‖ + ‖b‖) ^ 3 / (3 * (n : ℝ) ^ 2) *
        Real.exp (2 * |t| * (‖a‖ + ‖b‖)) := by
  let S := ClosedJordanSubalgebra.adjoinTwo ℝ a b
  let a' : S := ⟨a, ClosedJordanSubalgebra.left_mem_adjoinTwo ℝ a b⟩
  let b' : S := ⟨b, ClosedJordanSubalgebra.right_mem_adjoinTwo ℝ a b⟩
  let s : ℝ := t / (n : ℝ)
  let x' : S := CommJordan.quadOp ℝ (JordanBanach.exp ℝ ((s / 2) • a'))
    (JordanBanach.exp ℝ (s • b'))
  let y' : S := JordanBanach.exp ℝ (s • (a' + b'))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hs2 : t / (2 * (n : ℝ)) = s / 2 := by dsimp only [s]; ring
  have hval_x : (x' : A) = CommJordan.quadOp ℝ (JordanBanach.exp ℝ ((t / (2 * (n : ℝ))) • a))
      (JordanBanach.exp ℝ ((t / (n : ℝ)) • b)) := by
    have ha : _root_.CommJordan.ClosedJordanSubalgebra.subtypeHom S
        (JordanBanach.exp ℝ ((s / 2) • a')) =
        JordanBanach.exp ℝ ((t / (2 * (n : ℝ))) • a) := by
      rw [JordanBanach.map_exp_of_isometry
        (_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom S)
        (_root_.CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom S), map_smul, hs2]
      rfl
    have hb : _root_.CommJordan.ClosedJordanSubalgebra.subtypeHom S
        (JordanBanach.exp ℝ (s • b')) =
        JordanBanach.exp ℝ ((t / (n : ℝ)) • b) := by
      rw [JordanBanach.map_exp_of_isometry
        (_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom S)
        (_root_.CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom S), map_smul]
      rfl
    change _root_.CommJordan.ClosedJordanSubalgebra.subtypeHom S x' = _
    dsimp only [x']
    rw [JordanAlgHom.map_quadOp, ha, hb]
  have hval_y : (y' : A) = JordanBanach.exp ℝ (s • (a + b)) := by
    change _root_.CommJordan.ClosedJordanSubalgebra.subtypeHom S y' = _; dsimp only [y']
    rw [JordanBanach.map_exp_of_isometry
      (_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom S)
      (_root_.CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom S), map_smul, map_add]
    rfl
  have hy_pow : unitalMulPow (y' : A) n = JordanBanach.exp ℝ (t • (a + b)) := by
    rw [hval_y, JordanBanach.unitalMulPow_exp, smul_smul, mul_div_cancel₀ _ hn_ne]
  have hy_norm : ‖(y' : A)‖ ≤ Real.exp (|t| * (‖a‖ + ‖b‖) / (n : ℝ)) := by
    rw [hval_y]
    refine (JBAlgebra.norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_eq_abs]
    dsimp only [s]; rw [abs_div, abs_of_pos hn_pos, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_add_le a b) (abs_nonneg t))
      hn_pos.le
  obtain ⟨B, _, Φ, hΦ⟩ := shirshovCohn a b
  let aB : B := NormSymAlg.ofNormSym ((Φ a' : CStarAlgebra.selfAdjointSubalgebra B) :
    NormSymAlg ℝ B)
  let bB : B := NormSymAlg.ofNormSym ((Φ b' : CStarAlgebra.selfAdjointSubalgebra B) :
    NormSymAlg ℝ B)
  have hnorm_ab : ‖aB‖ = ‖a‖ ∧ ‖bB‖ = ‖b‖ := by
    constructor <;>
    · rw [NormSymAlg.norm_ofNormSym, PaperLib.CommJordan.ClosedJordanSubalgebra.norm_coe,
        ← dist_zero_right, ← map_zero Φ, hΦ.dist_eq, dist_zero_right]; rfl
  have hΦx : NormSymAlg.ofNormSym ((Φ x' : CStarAlgebra.selfAdjointSubalgebra B) :
      NormSymAlg ℝ B) = NormedSpace.exp ((s / 2) • aB) * NormedSpace.exp (s • bB) *
        NormedSpace.exp ((s / 2) • aB) := by
    dsimp only [x']
    rw [JordanAlgHom.map_quadOp, coe_quadOp_selfAdjoint, NormSymAlg.ofNormSym_quadOp,
      JordanBanach.map_exp_of_isometry Φ hΦ, JordanBanach.map_exp_of_isometry Φ hΦ,
      ofNormSym_exp, ofNormSym_exp, map_smul, map_smul]
    rfl
  have hΦy : NormSymAlg.ofNormSym ((Φ y' : CStarAlgebra.selfAdjointSubalgebra B) :
      NormSymAlg ℝ B) = NormedSpace.exp (s • (aB + bB)) := by
    dsimp only [y']; rw [JordanBanach.map_exp_of_isometry Φ hΦ, ofNormSym_exp, map_smul, map_add]
    rfl
  have hdiff : ‖(x' : A) - (y' : A)‖ ≤
      |t| ^ 3 * (‖a‖ + ‖b‖) ^ 3 / (3 * (n : ℝ) ^ 3) *
        Real.exp (|t| * (‖a‖ + ‖b‖) / (n : ℝ)) := by
    have heq_norm : ‖(x' : A) - (y' : A)‖ =
        ‖NormSymAlg.ofNormSym ((Φ x' : CStarAlgebra.selfAdjointSubalgebra B) : NormSymAlg ℝ B) -
          NormSymAlg.ofNormSym ((Φ y' : CStarAlgebra.selfAdjointSubalgebra B) :
            NormSymAlg ℝ B)‖ := by
      have hdist := (hΦ.dist_eq x' y').symm
      rw [dist_eq_norm, dist_eq_norm] at hdist
      change ‖(x' : A) - (y' : A)‖ = ‖Φ x' - Φ y'‖ at hdist
      rw [hdist, ← PaperLib.CommJordan.ClosedJordanSubalgebra.norm_coe _ (Φ x' - Φ y'),
        PaperLib.CommJordan.ClosedJordanSubalgebra.coe_sub, ← NormSymAlg.norm_ofNormSym,
        NormSymAlg.ofNormSym_sub]
    rw [heq_norm, hΦx, hΦy]
    have hB := norm_exp_half_mul_exp_mul_exp_half_sub_exp_add_le aB bB s
    rw [hnorm_ab.1, hnorm_ab.2] at hB
    refine hB.trans_eq ?_
    dsimp only [s]
    have hexp : |t / (n : ℝ)| * (‖a‖ + ‖b‖) = |t| * (‖a‖ + ‖b‖) / (n : ℝ) := by
      rw [abs_div, abs_of_pos hn_pos]; ring
    rw [hexp, abs_div, abs_of_pos hn_pos, div_pow]
    ring
  have hmax : max ‖(x' : A)‖ ‖(y' : A)‖ ≤ Real.exp (|t| * (‖a‖ + ‖b‖) / (n : ℝ)) :=
    max_le (hval_x ▸ norm_quadOp_exp_half_le a b t hn) hy_norm
  have hmax_pow : max ‖(x' : A)‖ ‖(y' : A)‖ ^ (n - 1) ≤ Real.exp (|t| * (‖a‖ + ‖b‖)) := by
    calc
      max ‖(x' : A)‖ ‖(y' : A)‖ ^ (n - 1)
          ≤ (Real.exp (|t| * (‖a‖ + ‖b‖) / (n : ℝ))) ^ (n - 1) :=
            pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax _
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * (|t| * (‖a‖ + ‖b‖) / (n : ℝ))) :=
            (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (|t| * (‖a‖ + ‖b‖)) := Real.exp_le_exp.mpr <| by
            have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            calc
              ((n - 1 : ℕ) : ℝ) * (|t| * (‖a‖ + ‖b‖) / (n : ℝ))
                  ≤ (n : ℝ) * (|t| * (‖a‖ + ‖b‖) / (n : ℝ)) :=
                    mul_le_mul_of_nonneg_right hle_n (by positivity)
              _ = |t| * (‖a‖ + ‖b‖) := mul_div_cancel₀ _ hn_ne
  rw [← hval_x, ← hy_pow]
  calc
    ‖unitalMulPow (x' : A) n - unitalMulPow (y' : A) n‖
        ≤ (n : ℝ) * ‖(x' : A) - (y' : A)‖ * max ‖(x' : A)‖ ‖(y' : A)‖ ^ (n - 1) :=
          JordanBanach.norm_unitalMulPow_sub_unitalMulPow_le_max (x' : A) (y' : A) hn
    _ ≤ (n : ℝ) * (|t| ^ 3 * (‖a‖ + ‖b‖) ^ 3 / (3 * (n : ℝ) ^ 3) *
          Real.exp (|t| * (‖a‖ + ‖b‖) / (n : ℝ))) * Real.exp (|t| * (‖a‖ + ‖b‖)) := by gcongr
    _ ≤ (n : ℝ) * (|t| ^ 3 * (‖a‖ + ‖b‖) ^ 3 / (3 * (n : ℝ) ^ 3) *
          Real.exp (|t| * (‖a‖ + ‖b‖))) * Real.exp (|t| * (‖a‖ + ‖b‖)) := by
          gcongr; exact div_le_self (by positivity) (by exact_mod_cast hn)
    _ = |t| ^ 3 * (‖a‖ + ‖b‖) ^ 3 / (3 * (n : ℝ) ^ 2) *
          Real.exp (2 * |t| * (‖a‖ + ‖b‖)) := by
          rw [show 2 * |t| * (‖a‖ + ‖b‖) = |t| * (‖a‖ + ‖b‖) + |t| * (‖a‖ + ‖b‖) by ring,
            Real.exp_add]
          field_simp [hn_ne]

end JBAlgebra

end
