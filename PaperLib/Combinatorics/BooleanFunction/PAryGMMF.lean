module

public import PaperLib.Combinatorics.BooleanFunction.PAryDual

import Mathlib.Data.List.GetD

/-!
# Quadratic and GMMF $p$-ary Bent Functions and Fast Walsh Transform

This module develops explicit constructions and fast spectral computation for $p$-ary bent
functions over odd primes $p$:

1. **Diagonal quadratic $p$-ary bent functions**:
   `BooleanFunction.quadForm` ($Q_d(x) = \sum_i d_i x_i^2$), exact Walsh transform
   `BooleanFunction.paryWalshTransform_quadForm`, bentness `BooleanFunction.isPAryBent_quadForm`,
   exact KSW dual `BooleanFunction.paryBentDual_quadForm`, weak regularity and dual-bentness
   (`BooleanFunction.isWeaklyRegularBent_quadForm`, `BooleanFunction.isPAryDualBent_quadForm`), and
   existence of both type $(+)$ and type $(-)$ quadratic bent functions for every dimension
   $m + 1 \ge 1$ (`BooleanFunction.exists_quadForm_isBentTypePlus`,
   `BooleanFunction.exists_quadForm_isBentTypeMinus`).
2. **Disjoint-support plateaued and Generalized Maiorana–McFarland (GMMF) constructions**:
   `BooleanFunction.isPAryBent_of_plateaued_disjointSupport`, `BooleanFunction.gmmfFun`
   ($f(x, y, z) = B_2(\phi_x(y), z) + h(x, y)$), exact Walsh transform
   `BooleanFunction.paryWalshTransform_gmmfFun`, bentness `BooleanFunction.isPAryBent_gmmfFun`,
   exact KSW sign/dual identification `BooleanFunction.paryBentSign_and_dual_gmmfFun`,
   Özbudak–Pelen dual-bent GMMF closure `BooleanFunction.isPAryDualBent_gmmfFun_refl`, and the
   existence of infinite families of non-weakly regular dual-bent $p$-ary functions
   (`BooleanFunction.exists_nonWeaklyRegularBent_and_dualBent_gmmf`, plus the concrete 4-variable
   ternary example `BooleanFunction.ternaryFourVarGMMF`).
3. **Butterfly Fast $p$-ary Walsh–Hadamard transform**:
   `BooleanFunction.fastPAryWalsh` operating on length-$p$ cyclotomic coefficient lists in
   $\mathbb{Z}[\zeta_p]/(\zeta_p^p - 1)$ in $O(n \cdot p^{n+1})$ integer operations, together with
   its spectral correctness theorem `BooleanFunction.paryWalshTransform_eq_fastPAryWalsh`.

## Main declarations

- `BooleanFunction.quadForm`, `BooleanFunction.paryWalshTransform_quadForm`,
  `BooleanFunction.isPAryBent_quadForm`, `BooleanFunction.paryBentDual_quadForm`,
  `BooleanFunction.isWeaklyRegularBent_quadForm`, `BooleanFunction.isPAryDualBent_quadForm`,
  `BooleanFunction.exists_quadForm_isBentTypePlus`,
  `BooleanFunction.exists_quadForm_isBentTypeMinus`: diagonal quadratic $p$-ary bent functions.
- `BooleanFunction.isPAryBent_of_plateaued_disjointSupport`, `BooleanFunction.gmmfFun`,
  `BooleanFunction.paryWalshTransform_gmmfFun`, `BooleanFunction.isPAryBent_gmmfFun`,
  `BooleanFunction.paryBentSign_and_dual_gmmfFun`, `BooleanFunction.isPAryDualBent_gmmfFun_refl`,
  `BooleanFunction.exists_nonWeaklyRegularBent_and_dualBent_gmmf`,
  `BooleanFunction.ternaryFourVarGMMF`: disjoint-support plateaued and GMMF non-weakly regular
  dual-bent constructions.
- `BooleanFunction.fastPAryWalsh`, `BooleanFunction.paryWalshTransform_eq_fastPAryWalsh`:
  butterfly Fast $p$-ary Walsh–Hadamard transform and spectral equivalence.

## References

* Rumi Melih Pelen, *Three Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions*,
  arXiv:2201.07113 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

open Finset

/-! ### Diagonal Quadratic Forms, Plateaued and GMMF Constructions, and Fast Walsh -/

section QuadGMMFAndFastWalsh

/-- Diagonal quadratic form $Q_d(x) := \sum_{i : \mathrm{Fin}\ n} d_i x_i^2$ on
$\mathrm{Fin}\ n \to \mathrm{ZMod}\ p$. -/
def quadForm {p n : ℕ} (d : Fin n → ZMod p) (x : Fin n → ZMod p) : ZMod p :=
  ∑ i : Fin n, d i * x i ^ 2

/-- Definitional unfolding of `BooleanFunction.quadForm`. -/
lemma quadForm_def {p n : ℕ} (d : Fin n → ZMod p) (x : Fin n → ZMod p) :
    quadForm d x = ∑ i : Fin n, d i * x i ^ 2 :=
  rfl

/-- Evaluating `BooleanFunction.quadForm` at $0$ gives $0$. -/
@[simp]
lemma quadForm_zero {p n : ℕ} (d : Fin n → ZMod p) : quadForm d 0 = 0 := by
  simp [quadForm_def]

/-- `BooleanFunction.quadForm` is an even function: $Q_d(-x) = Q_d(x)$. -/
@[simp]
lemma quadForm_neg_arg {p n : ℕ} (d : Fin n → ZMod p) (x : Fin n → ZMod p) :
    quadForm d (-x) = quadForm d x := by
  simp [quadForm_def]

private lemma pRootOfUnityZMod_sum {p : ℕ} {ι : Type*} (s : Finset ι) (g : ι → ZMod p) :
    pRootOfUnityZMod p (∑ i ∈ s, g i) = ∏ i ∈ s, pRootOfUnityZMod p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, pRootOfUnityZMod_add, ih]

/-- Exact Walsh transform of a nondegenerate diagonal quadratic form
$Q_d(x) = \sum_{i=1}^n d_i x_i^2$ ($d_i \ne 0$ for all $i$) over an odd prime $p$. -/
theorem paryWalshTransform_quadForm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ}
    {d : Fin n → ZMod p} (hd : ∀ i, d i ≠ 0) (α : Fin n → ZMod p) :
    paryWalshTransform (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) α =
      ((∏ i : Fin n, legendreSym p (d i).val : ℤ) : ℂ) *
        (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) * kswBaseFactor p n *
        Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
        pRootOfUnityZMod p (∑ i : Fin n, -(4 * d i)⁻¹ * α i ^ 2) := by
  classical
  have hp : p.Prime := Fact.out
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := by
      have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      exact this
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2_ne h2_ne
  have hfactor :
      paryWalshTransform (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) α =
        ∏ i : Fin n, ∑ t : ZMod p, pRootOfUnityZMod p (d i * t ^ 2 - α i * t) := by
    rw [paryWalshTransform_dotProductBilin, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [quadForm_def, dotProduct, ← Finset.sum_sub_distrib, pRootOfUnityZMod_sum]
  have h1d (i : Fin n) :
      (∑ t : ZMod p, pRootOfUnityZMod p (d i * t ^ 2 - α i * t)) =
        pRootOfUnityZMod p (-(4 * d i)⁻¹ * α i ^ 2) *
          ((legendreSym p (d i).val : ℂ) *
            (if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * Real.sqrt p)) := by
    have h2d : 2 * d i ≠ 0 := mul_ne_zero h2_ne (hd i)
    have h4d : 4 * d i ≠ 0 := mul_ne_zero h4_ne (hd i)
    have hsq_id : d i * ((2 * d i)⁻¹ ^ 2) = (4 * d i)⁻¹ := by
      apply mul_left_cancel₀ h4d
      rw [mul_inv_cancel₀ h4d]
      calc (4 * d i) * (d i * (2 * d i)⁻¹ ^ 2)
        _ = ((2 * d i) * (2 * d i)⁻¹) ^ 2 := by ring
        _ = 1 := by rw [mul_inv_cancel₀ h2d, one_pow]
    have hcomp (u : ZMod p) :
        d i * (u + (2 * d i)⁻¹ * α i) ^ 2 - α i * (u + (2 * d i)⁻¹ * α i) =
          -(4 * d i)⁻¹ * α i ^ 2 + d i * u ^ 2 := by
      have hmid : d i * (2 * u * ((2 * d i)⁻¹ * α i)) = α i * u := by
        calc d i * (2 * u * ((2 * d i)⁻¹ * α i))
          _ = ((2 * d i) * (2 * d i)⁻¹) * (α i * u) := by ring
          _ = α i * u := by rw [mul_inv_cancel₀ h2d, one_mul]
      have hlin : α i * ((2 * d i)⁻¹ * α i) = (2 * (d i * (2 * d i)⁻¹ ^ 2)) * α i ^ 2 := by
        calc α i * ((2 * d i)⁻¹ * α i)
          _ = ((2 * d i) * (2 * d i)⁻¹) * (2 * d i)⁻¹ * α i ^ 2 := by
            rw [mul_inv_cancel₀ h2d, one_mul]; ring
          _ = (2 * (d i * (2 * d i)⁻¹ ^ 2)) * α i ^ 2 := by ring
      calc d i * (u + (2 * d i)⁻¹ * α i) ^ 2 - α i * (u + (2 * d i)⁻¹ * α i)
        _ = d i * u ^ 2 + d i * (2 * u * ((2 * d i)⁻¹ * α i)) +
              (d i * (2 * d i)⁻¹ ^ 2) * α i ^ 2 - α i * u - α i * ((2 * d i)⁻¹ * α i) := by ring
        _ = d i * u ^ 2 + α i * u + (4 * d i)⁻¹ * α i ^ 2 - α i * u -
              (2 * (4 * d i)⁻¹) * α i ^ 2 := by rw [hmid, hlin, hsq_id]
        _ = -(4 * d i)⁻¹ * α i ^ 2 + d i * u ^ 2 := by ring
    rw [← Equiv.sum_comp (Equiv.addRight ((2 * d i)⁻¹ * α i))]
    change ∑ u : ZMod p,
        pRootOfUnityZMod p
          (d i * (u + (2 * d i)⁻¹ * α i) ^ 2 - α i * (u + (2 * d i)⁻¹ * α i)) = _
    simp_rw [hcomp, pRootOfUnityZMod_add, ← Finset.mul_sum,
      sum_pRootOfUnityZMod_mul_sq hp2 (hd i)]
  rw [hfactor]
  simp_rw [h1d, Finset.prod_mul_distrib, ← pRootOfUnityZMod_sum]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two hp2
  have hsplit :
      (if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * Real.sqrt p) =
        (Complex.I ^ ((p - 1) / 2 % 2)) * (Real.sqrt p : ℂ) := by
    by_cases hmod4 : p % 4 = 1
    · have hev : (p - 1) / 2 % 2 = 0 := by omega
      simp [hmod4, hev]
    · have hodd2 : (p - 1) / 2 % 2 = 1 := by omega
      simp [hmod4, hodd2]
  have hmod_p : p % 2 = 1 := by omega
  have hgauss_pow :
      (if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * Real.sqrt p) ^ n =
        (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) * kswBaseFactor p n *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) := by
    rw [hsplit, mul_pow, I_pow_pred_div_two_mod_two_pow hmod_p n]
    congr 1
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast (Real.sqrt p) n,
      Real.sqrt_eq_rpow (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 2
    ring
  rw [hgauss_pow, Int.cast_prod]
  ring

private lemma prod_legendreSym_eq_one_or_neg_one {p : ℕ} [Fact p.Prime] {n : ℕ}
    {d : Fin n → ZMod p} (hd : ∀ i, d i ≠ 0) :
    (∏ i : Fin n, legendreSym p (d i).val) = 1 ∨
      (∏ i : Fin n, legendreSym p (d i).val) = -1 := by
  have hp : p.Prime := Fact.out
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have heach : ∀ i : Fin n, legendreSym p (d i).val = 1 ∨ legendreSym p (d i).val = -1 := by
    intro i
    have hi_z : (((d i).val : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      exact hd i
    exact legendreSym.eq_one_or_neg_one p hi_z
  suffices h : ∀ s : Finset (Fin n),
      (∏ i ∈ s, legendreSym p (d i).val) = 1 ∨ (∏ i ∈ s, legendreSym p (d i).val) = -1 from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases heach a with h1 | h1 <;> rcases ih with h2 | h2 <;> rw [h1, h2] <;> norm_num

private lemma quadForm_walsh_ksw_form {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ}
    {d : Fin n → ZMod p} (hd : ∀ i, d i ≠ 0) (α : Fin n → ZMod p) :
    let s_prod : ℤ := ∏ i : Fin n, legendreSym p (d i).val
    let bFlip : Bool := decide (Even (((p - 1) / 2) * (n / 2)))
    let bProd : Bool := decide (s_prod = 1)
    paryWalshTransform (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) α =
      (if (bProd == bFlip) then 1 else -1) *
        kswBaseFactor p (Module.finrank (ZMod p) (Fin n → ZMod p)) *
        Complex.ofReal
          ((p : ℝ) ^ ((Module.finrank (ZMod p) (Fin n → ZMod p) : ℝ) / 2)) *
        pRootOfUnityZMod p (∑ i : Fin n, -(4 * d i)⁻¹ * α i ^ 2) := by
  intro s_prod bFlip bProd
  have hs_pm : s_prod = 1 ∨ s_prod = -1 := prod_legendreSym_eq_one_or_neg_one hd
  have hbFlip : (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) = if bFlip then 1 else -1 := by
    dsimp only [bFlip]
    by_cases hev : Even (((p - 1) / 2) * (n / 2))
    · simp [hev, hev.neg_one_pow]
    · simp [hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
  have hbProd : (s_prod : ℂ) = if bProd then 1 else -1 := by
    dsimp only [bProd]
    rcases hs_pm with h1 | hneg
    · simp [h1]
    · simp [hneg]
  have hs_comb :
      (s_prod : ℂ) * (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) =
        if (bProd == bFlip) then 1 else -1 := by
    rw [hbProd, hbFlip]
    cases bProd <;> cases bFlip <;> norm_num
  have hfin : Module.finrank (ZMod p) (Fin n → ZMod p) = n := by
    rw [Module.finrank_pi, Fintype.card_fin]
  rw [paryWalshTransform_quadForm hp2 hd α, hfin]
  change (s_prod : ℂ) * (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) * kswBaseFactor p n *
    Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
    pRootOfUnityZMod p (∑ i : Fin n, -(4 * d i)⁻¹ * α i ^ 2) = _
  rw [hs_comb]

/-- Every nondegenerate diagonal quadratic form $Q_d(x) = \sum_{i=1}^n d_i x_i^2$ ($d_i \ne 0$)
is **$p$-ary bent** with respect to the dot-product bilinear form. -/
theorem isPAryBent_quadForm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ}
    {d : Fin n → ZMod p} (hd : ∀ i, d i ≠ 0) :
    IsPAryBent (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) := by
  have hp : p.Prime := Fact.out
  intro α
  have hfin : Module.finrank (ZMod p) (Fin n → ZMod p) = n := by
    rw [Module.finrank_pi, Fintype.card_fin]
  rw [paryWalshTransform_quadForm hp2 hd α, hfin]
  have hleg_norm : ‖((∏ i : Fin n, legendreSym p (d i).val : ℤ) : ℂ)‖ = 1 := by
    rcases prod_legendreSym_eq_one_or_neg_one hd with h1 | hneg
    · rw [h1]
      norm_num
    · rw [hneg]
      norm_num
  have hneg1 : ‖(-1 : ℂ) ^ (((p - 1) / 2) * (n / 2))‖ = 1 := by simp
  have hrpow_nonneg : 0 ≤ (p : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  simp only [norm_mul, hleg_norm, one_mul, hneg1, norm_kswBaseFactor, mul_one,
    Complex.norm_of_nonneg hrpow_nonneg, norm_pRootOfUnityZMod]

/-- Exact KSW dual of the diagonal quadratic bent function $Q_d(x) = \sum_{i=1}^n d_i x_i^2$:
$Q_d^*(\alpha) = \sum_{i=1}^n -(4 d_i)^{-1} \alpha_i^2$. -/
theorem paryBentDual_quadForm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ}
    {d : Fin n → ZMod p} (hd : ∀ i, d i ≠ 0) (α : Fin n → ZMod p) :
    paryBentDual (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) α =
      ∑ i : Fin n, -(4 * d i)⁻¹ * α i ^ 2 :=
  (eq_paryBentSign_and_paryBentDual_of_eq hp2 (quadForm_walsh_ksw_form hp2 hd α)).2

/-- Every nondegenerate diagonal quadratic bent function is weakly regular (hence dual-bent). -/
theorem isWeaklyRegularBent_quadForm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ}
    {d : Fin n → ZMod p} (hd : ∀ i, d i ≠ 0) :
    IsWeaklyRegularBent (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) :=
  ⟨isPAryBent_quadForm hp2 hd, _, fun α ↦
    (eq_paryBentSign_and_paryBentDual_of_eq hp2 (quadForm_walsh_ksw_form hp2 hd α)).1⟩

private lemma isSymm_dotBilin_prime (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] :
    LinearMap.BilinForm.IsSymm
      (dotProductBilin (ZMod p) (ZMod p) : LinearMap.BilinForm (ZMod p) (ι → ZMod p)) :=
  ⟨fun x y ↦ dotProduct_comm x y⟩

/-- Every nondegenerate diagonal quadratic bent function is dual-bent. -/
theorem isPAryDualBent_quadForm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ}
    {d : Fin n → ZMod p} (hd : ∀ i, d i ≠ 0) :
    IsPAryDualBent (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) :=
  IsWeaklyRegularBent.isPAryDualBent hp2
    (B := (dotProductBilin (ZMod p) (ZMod p) : LinearMap.BilinForm (ZMod p) (Fin n → ZMod p)))
    (isSymm_dotBilin_prime p (Fin n)) (nondegenerate_dotProductBilin p (Fin n))
    (isWeaklyRegularBent_quadForm hp2 hd)

private lemma exists_quadForm_with_sign {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (m : ℕ)
    (target : Bool) :
    ∃ d : Fin (m + 1) → ZMod p,
      (∀ i, d i ≠ 0) ∧
        IsWeaklyRegularBent (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) ∧
        paryBentSign (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) 0 = target := by
  have hp : p.Prime := Fact.out
  have hne : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨nsq, hnsq⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by simpa [ZMod.ringChar_zmod_n] using hp2)
  have hnsq_ne : nsq ≠ 0 := fun h0 ↦ hnsq ⟨0, by simp [h0]⟩
  have hleg_nsq : legendreSym p nsq.val = -1 := by
    rw [legendreSym.eq_neg_one_iff']
    simpa [ZMod.natCast_zmod_val] using hnsq
  let bFlip : Bool := decide (Even (((p - 1) / 2) * ((m + 1) / 2)))
  let c0 : ZMod p := if (target == bFlip) then 1 else nsq
  let d : Fin (m + 1) → ZMod p := fun i ↦ if i = 0 then c0 else 1
  have hd : ∀ i, d i ≠ 0 := by
    intro i
    dsimp only [d, c0]
    split_ifs <;> simp [hnsq_ne]
  have hprod : (∏ i : Fin (m + 1), legendreSym p (d i).val) =
      if (target == bFlip) then 1 else -1 := by
    rw [Fin.prod_univ_succ]
    have htail : (∏ i : Fin m, legendreSym p (d i.succ).val) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      dsimp only [d]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero i)), ZMod.val_one]
      norm_num
    rw [htail, mul_one]
    dsimp only [d, c0]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    cases htb : (target == bFlip)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true)]
      exact hleg_nsq
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ZMod.val_one]
      norm_num
  refine ⟨d, hd, isWeaklyRegularBent_quadForm hp2 hd, ?_⟩
  have hbFlip : (-1 : ℂ) ^ (((p - 1) / 2) * ((m + 1) / 2)) = if bFlip then 1 else -1 := by
    dsimp only [bFlip]
    by_cases hev : Even (((p - 1) / 2) * ((m + 1) / 2))
    · simp [hev, hev.neg_one_pow]
    · simp [hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
  have hs_comb :
      ((∏ i : Fin (m + 1), legendreSym p (d i).val : ℤ) : ℂ) *
        (-1 : ℂ) ^ (((p - 1) / 2) * ((m + 1) / 2)) =
        if target then 1 else -1 := by
    rw [hprod, hbFlip]
    cases target <;> cases bFlip <;> simp
  have hfin : Module.finrank (ZMod p) (Fin (m + 1) → ZMod p) = m + 1 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hwalsh0 :
      paryWalshTransform (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) 0 =
        (if target then 1 else -1) *
          kswBaseFactor p (Module.finrank (ZMod p) (Fin (m + 1) → ZMod p)) *
          Complex.ofReal
            ((p : ℝ) ^ ((Module.finrank (ZMod p) (Fin (m + 1) → ZMod p) : ℝ) / 2)) *
          pRootOfUnityZMod p
            (∑ i : Fin (m + 1), -(4 * d i)⁻¹ * (0 : Fin (m + 1) → ZMod p) i ^ 2) := by
    rw [paryWalshTransform_quadForm hp2 hd 0, hfin]
    calc ((∏ i : Fin (m + 1), legendreSym p (d i).val : ℤ) : ℂ) *
          (-1 : ℂ) ^ (((p - 1) / 2) * ((m + 1) / 2)) * kswBaseFactor p (m + 1) *
          Complex.ofReal ((p : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)) *
          pRootOfUnityZMod p
            (∑ i : Fin (m + 1), -(4 * d i)⁻¹ * (0 : Fin (m + 1) → ZMod p) i ^ 2)
      _ = (((∏ i : Fin (m + 1), legendreSym p (d i).val : ℤ) : ℂ) *
            (-1 : ℂ) ^ (((p - 1) / 2) * ((m + 1) / 2))) *
          kswBaseFactor p (m + 1) * Complex.ofReal ((p : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)) *
          pRootOfUnityZMod p
            (∑ i : Fin (m + 1), -(4 * d i)⁻¹ * (0 : Fin (m + 1) → ZMod p) i ^ 2) := by ring
      _ = _ := by rw [hs_comb]
  exact (eq_paryBentSign_and_paryBentDual_of_eq hp2 hwalsh0).1

/-- For every odd prime $p$ and every dimension $m + 1 \ge 1$, there exists a nondegenerate
diagonal quadratic bent function of **type $(+)$** on
$\mathrm{Fin}\ (m + 1) \to \mathrm{ZMod}\ p$. -/
theorem exists_quadForm_isBentTypePlus {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (m : ℕ) :
    ∃ d : Fin (m + 1) → ZMod p,
      (∀ i, d i ≠ 0) ∧
        IsBentTypePlus (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) := by
  obtain ⟨d, hd, hwr, hsign⟩ := exists_quadForm_with_sign hp2 m true
  exact ⟨d, hd, hwr.1, hsign⟩

/-- For every odd prime $p$ and every dimension $m + 1 \ge 1$, there exists a nondegenerate
diagonal quadratic bent function of **type $(-)$** on
$\mathrm{Fin}\ (m + 1) \to \mathrm{ZMod}\ p$. -/
theorem exists_quadForm_isBentTypeMinus {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (m : ℕ) :
    ∃ d : Fin (m + 1) → ZMod p,
      (∀ i, d i ≠ 0) ∧
        IsBentTypeMinus (dotProductBilin (ZMod p) (ZMod p)) (quadForm d) := by
  obtain ⟨d, hd, hwr, hsign⟩ := exists_quadForm_with_sign hp2 m false
  exact ⟨d, hd, hwr.1, hsign⟩

/-- **Disjoint-support plateaued bent construction**: if $f : V_1 \times V_2 \to \mathrm{ZMod}\ p$
restricts on each $x_1$-slice $g_{x_1}(x_2) := f(x_1, x_2)$ so that for every $\alpha_2 \in V_2$
there is a unique $x_1 \in V_1$ with $W_{g_{x_1}}(\alpha_2) \ne 0$, and at that active fiber
$\|W_{g_{x_1}}(\alpha_2)\| = p^{(\dim V_1 + \dim V_2)/2}$, then $f$ is **$p$-ary bent** on
$(V_1 \times V_2, B_1.\mathrm{prod}\ B_2)$. -/
theorem isPAryBent_of_plateaued_disjointSupport {p : ℕ} [Fact p.Prime] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [FiniteDimensional (ZMod p) V₁] [Fintype V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] [FiniteDimensional (ZMod p) V₂] [Fintype V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    {f : V₁ × V₂ → ZMod p}
    (hsupp : ∀ α₂ : V₂, ∃! x₁ : V₁, paryWalshTransform B₂ (fun x₂ ↦ f (x₁, x₂)) α₂ ≠ 0)
    (hamp : ∀ (x₁ : V₁) (α₂ : V₂),
      paryWalshTransform B₂ (fun x₂ ↦ f (x₁, x₂)) α₂ ≠ 0 →
        ‖paryWalshTransform B₂ (fun x₂ ↦ f (x₁, x₂)) α₂‖ =
          (p : ℝ) ^ (((Module.finrank (ZMod p) V₁ + Module.finrank (ZMod p) V₂ : ℕ) : ℝ) / 2)) :
    IsPAryBent (B₁.prod B₂) f := by
  classical
  rintro ⟨α₁, α₂⟩
  obtain ⟨x₁, hx₁_ne, hx₁_uniq⟩ := hsupp α₂
  have hwalsh :
      paryWalshTransform (B₁.prod B₂) f (α₁, α₂) =
        pRootOfUnityZMod p (-B₁ α₁ x₁) * paryWalshTransform B₂ (fun x₂ ↦ f (x₁, x₂)) α₂ := by
    rw [paryWalshTransform_def, Fintype.sum_prod_type]
    have hinner (y₁ : V₁) :
        (∑ y₂ : V₂, pRootOfUnityZMod p (f (y₁, y₂) - (B₁.prod B₂) (α₁, α₂) (y₁, y₂))) =
          pRootOfUnityZMod p (-B₁ α₁ y₁) * paryWalshTransform B₂ (fun x₂ ↦ f (y₁, x₂)) α₂ := by
      rw [paryWalshTransform_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      rw [LinearMap.BilinForm.prod_apply, ← pRootOfUnityZMod_add]
      congr 1
      ring
    simp_rw [hinner]
    rw [Finset.sum_eq_single x₁]
    · intro y₁ _ hy₁
      have h0 : paryWalshTransform B₂ (fun x₂ ↦ f (y₁, x₂)) α₂ = 0 := by
        by_contra hne0
        exact hy₁ (hx₁_uniq y₁ hne0)
      rw [h0, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ x₁) hmem
  rw [hwalsh, norm_mul, norm_pRootOfUnityZMod, one_mul, hamp x₁ α₂ hx₁_ne, Module.finrank_prod]

/-- **Generalized Maiorana–McFarland (GMMF) construction**: on $V_1 \times V_2 \times V_2$, given a
bilinear form $B_2$ on $V_2$, a family of permutations $\phi : V_1 \to V_2 \simeq V_2$, and a
function $h : V_1 \to V_2 \to \mathrm{ZMod}\ p$,
$$f(x, y, z) := B_2(\phi_x(y), z) + h(x, y).$$ -/
def gmmfFun {p : ℕ} {V₁ V₂ : Type*} [AddCommGroup V₂] [Module (ZMod p) V₂]
    (B₂ : LinearMap.BilinForm (ZMod p) V₂) (φ : V₁ → V₂ ≃ V₂)
    (h : V₁ → V₂ → ZMod p) (xyz : V₁ × V₂ × V₂) : ZMod p :=
  B₂ (φ xyz.1 xyz.2.1) xyz.2.2 + h xyz.1 xyz.2.1

/-- Definitional unfolding of `BooleanFunction.gmmfFun`. -/
lemma gmmfFun_def {p : ℕ} {V₁ V₂ : Type*} [AddCommGroup V₂] [Module (ZMod p) V₂]
    (B₂ : LinearMap.BilinForm (ZMod p) V₂) (φ : V₁ → V₂ ≃ V₂)
    (h : V₁ → V₂ → ZMod p) (x : V₁) (y z : V₂) :
    gmmfFun B₂ φ h (x, y, z) = B₂ (φ x y) z + h x y :=
  rfl

/-- Exact Walsh transform of `BooleanFunction.gmmfFun` on $V_1 \times V_2 \times V_2$ when $B_2$
is nondegenerate:
$$W_{\mathrm{gmmfFun}\ B_2\ \phi\ h}(\alpha, \beta, \gamma) =
  p^{\dim V_2} \cdot
    W_{x \mapsto h(x, \phi_x^{-1}(\gamma)) - B_2(\beta, \phi_x^{-1}(\gamma))}(\alpha).$$ -/
theorem paryWalshTransform_gmmfFun {p : ℕ} [Fact p.Prime] {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module (ZMod p) V₁] [Fintype V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
    [FiniteDimensional (ZMod p) V₂] [Fintype V₂]
    (B₁ : LinearMap.BilinForm (ZMod p) V₁) {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_nd : B₂.Nondegenerate) (φ : V₁ → V₂ ≃ V₂) (h : V₁ → V₂ → ZMod p)
    (α : V₁) (β γ : V₂) :
    paryWalshTransform (B₁.prod (B₂.prod B₂)) (gmmfFun B₂ φ h) (α, β, γ) =
      Complex.ofReal ((p : ℝ) ^ (Module.finrank (ZMod p) V₂)) *
        paryWalshTransform B₁ (fun x ↦ h x ((φ x).symm γ) - B₂ β ((φ x).symm γ)) α := by
  classical
  rw [paryWalshTransform_def, Fintype.sum_prod_type]
  have houter (x : V₁) :
      (∑ yz : V₂ × V₂,
          pRootOfUnityZMod p
            (gmmfFun B₂ φ h (x, yz) - (B₁.prod (B₂.prod B₂)) (α, β, γ) (x, yz))) =
        Complex.ofReal ((p : ℝ) ^ (Module.finrank (ZMod p) V₂)) *
          pRootOfUnityZMod p ((h x ((φ x).symm γ) - B₂ β ((φ x).symm γ)) - B₁ α x) := by
    rw [Fintype.sum_prod_type]
    have hinner (y : V₂) :
        (∑ z : V₂,
            pRootOfUnityZMod p
              (gmmfFun B₂ φ h (x, y, z) - (B₁.prod (B₂.prod B₂)) (α, β, γ) (x, y, z))) =
          pRootOfUnityZMod p (h x y - B₂ β y - B₁ α x) *
            ∑ z : V₂, pRootOfUnityZMod p (B₂ (φ x y) z - B₂ γ z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [gmmfFun_def, LinearMap.BilinForm.prod_apply, LinearMap.BilinForm.prod_apply,
        ← pRootOfUnityZMod_add]
      congr 1
      ring
    simp_rw [hinner, sum_pRootOfUnityZMod_bilin hB₂_nd, mul_ite, mul_zero]
    rw [Finset.sum_eq_single ((φ x).symm γ)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, card_eq_pow_finrank (p := p)]
      rw [mul_comm, Complex.ofReal_pow, Complex.ofReal_natCast, Nat.cast_pow]
    · intro y _ hy
      exact ite_eq_right_iff.mpr fun h_eq ↦
        absurd ((Equiv.eq_symm_apply (φ x)).mpr h_eq) hy
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [houter, ← Finset.mul_sum, paryWalshTransform_def]

/-- **GMMF bentness theorem**: `BooleanFunction.gmmfFun B₂ φ h` is $p$-ary bent on
$(V_1 \times V_2 \times V_2, B_1.\mathrm{prod}\ (B_2.\mathrm{prod}\ B_2))$ whenever every fiber
$x \mapsto h(x, \phi_x^{-1}(\gamma)) - B_2(\beta, \phi_x^{-1}(\gamma))$ is $p$-ary bent on
$(V_1, B_1)$. -/
theorem isPAryBent_gmmfFun {p : ℕ} [Fact p.Prime] {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module (ZMod p) V₁] [FiniteDimensional (ZMod p) V₁] [Fintype V₁] [AddCommGroup V₂]
    [Module (ZMod p) V₂] [FiniteDimensional (ZMod p) V₂] [Fintype V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_nd : B₂.Nondegenerate) {φ : V₁ → V₂ ≃ V₂} {h : V₁ → V₂ → ZMod p}
    (hfib : ∀ (β γ : V₂), IsPAryBent B₁ (fun x ↦ h x ((φ x).symm γ) - B₂ β ((φ x).symm γ))) :
    IsPAryBent (B₁.prod (B₂.prod B₂)) (gmmfFun B₂ φ h) := by
  have hp : p.Prime := Fact.out
  rintro ⟨α, β, γ⟩
  rw [paryWalshTransform_gmmfFun B₁ hB₂_nd φ h α β γ, norm_mul,
    Complex.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _), hfib β γ α,
    Module.finrank_prod, Module.finrank_prod]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [← Real.rpow_natCast (p : ℝ) (Module.finrank (ZMod p) V₂),
    ← Real.rpow_add hp_pos]
  congr 1
  push_cast
  ring

/-- Exact KSW dual and sign identification for `BooleanFunction.gmmfFun`. -/
theorem paryBentSign_and_dual_gmmfFun {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [FiniteDimensional (ZMod p) V₁] [Fintype V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] [FiniteDimensional (ZMod p) V₂] [Fintype V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_nd : B₂.Nondegenerate) {φ : V₁ → V₂ ≃ V₂} {h : V₁ → V₂ → ZMod p}
    (hfib : ∀ (β γ : V₂), IsPAryBent B₁ (fun x ↦ h x ((φ x).symm γ) - B₂ β ((φ x).symm γ)))
    (α : V₁) (β γ : V₂) :
    paryBentSign (B₁.prod (B₂.prod B₂)) (gmmfFun B₂ φ h) (α, β, γ) =
        paryBentSign B₁ (fun x ↦ h x ((φ x).symm γ) - B₂ β ((φ x).symm γ)) α ∧
      paryBentDual (B₁.prod (B₂.prod B₂)) (gmmfFun B₂ φ h) (α, β, γ) =
        paryBentDual B₁ (fun x ↦ h x ((φ x).symm γ) - B₂ β ((φ x).symm γ)) α := by
  have hp : p.Prime := Fact.out
  obtain ⟨rp, hrp⟩ := hp.odd_of_ne_two hp2
  have hmod_p : p % 2 = 1 := by omega
  let n₁ := Module.finrank (ZMod p) V₁
  let n₂ := Module.finrank (ZMod p) V₂
  have hdim : Module.finrank (ZMod p) (V₁ × V₂ × V₂) = n₁ + 2 * n₂ := by
    rw [Module.finrank_prod, Module.finrank_prod]
    ring
  have hbase : kswBaseFactor p (Module.finrank (ZMod p) (V₁ × V₂ × V₂)) = kswBaseFactor p n₁ := by
    rw [hdim]
    exact kswBaseFactor_add_two_mul hmod_p n₁ n₂
  have hrpow :
      Complex.ofReal
          ((p : ℝ) ^ ((Module.finrank (ZMod p) (V₁ × V₂ × V₂) : ℝ) / 2)) =
        Complex.ofReal ((p : ℝ) ^ n₂) * Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    rw [hdim, ← Complex.ofReal_mul, ← Real.rpow_natCast (p : ℝ) n₂, ← Real.rpow_add hp_pos]
    congr 2
    push_cast
    ring
  have hwalsh :
      paryWalshTransform (B₁.prod (B₂.prod B₂)) (gmmfFun B₂ φ h) (α, β, γ) =
        (if paryBentSign B₁ (fun x ↦ h x ((φ x).symm γ) - B₂ β ((φ x).symm γ)) α then 1 else -1) *
          kswBaseFactor p (Module.finrank (ZMod p) (V₁ × V₂ × V₂)) *
          Complex.ofReal
            ((p : ℝ) ^ ((Module.finrank (ZMod p) (V₁ × V₂ × V₂) : ℝ) / 2)) *
          pRootOfUnityZMod p
            (paryBentDual B₁ (fun x ↦ h x ((φ x).symm γ) - B₂ β ((φ x).symm γ)) α) := by
    rw [paryWalshTransform_gmmfFun B₁ hB₂_nd φ h α β γ,
      paryWalshTransform_eq_ksw hp2 (hfib β γ) α, hbase, hrpow]
    change Complex.ofReal ((p : ℝ) ^ n₂) *
      ((if paryBentSign B₁ _ α then 1 else -1) * kswBaseFactor p n₁ *
        Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) * pRootOfUnityZMod p (paryBentDual B₁ _ α)) = _
    ring
  exact eq_paryBentSign_and_paryBentDual_of_eq hp2 hwalsh

/-- Shifting a $p$-ary bent function by a constant preserves bentness, preserves the KSW sign, and
shifts the KSW dual by that constant. -/
lemma isPAryBent_add_const {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {g : V → ZMod p} (hg : IsPAryBent B g) (c : ZMod p) :
    IsPAryBent B (fun x ↦ g x + c) ∧
      (∀ α : V, paryBentSign B (fun x ↦ g x + c) α = paryBentSign B g α) ∧
      (∀ α : V, paryBentDual B (fun x ↦ g x + c) α = paryBentDual B g α + c) := by
  have hwalsh (α : V) :
      paryWalshTransform B (fun x ↦ g x + c) α =
        pRootOfUnityZMod p c * paryWalshTransform B g α := by
    rw [paryWalshTransform_def, paryWalshTransform_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← pRootOfUnityZMod_add]
    congr 1
    ring
  have hbent : IsPAryBent B (fun x ↦ g x + c) := by
    intro α
    rw [hwalsh α, norm_mul, norm_pRootOfUnityZMod, one_mul]
    exact hg α
  have hksw (α : V) :
      paryWalshTransform B (fun x ↦ g x + c) α =
        (if paryBentSign B g α then 1 else -1) *
          kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p (paryBentDual B g α + c) := by
    rw [hwalsh α, paryWalshTransform_eq_ksw hp2 hg α, pRootOfUnityZMod_add]
    ring
  exact ⟨hbent, fun α ↦ (eq_paryBentSign_and_paryBentDual_of_eq hp2 (hksw α)).1,
    fun α ↦ (eq_paryBentSign_and_paryBentDual_of_eq hp2 (hksw α)).2⟩

/-- **Özbudak–Pelen dual-bent GMMF theorem**: for $\phi_x(y) = y$ and $h(x, y) = u_y(x)$ where
each $u_y : V_1 \to \mathrm{ZMod}\ p$ is **dual-bent** on $(V_1, B_1)$, the GMMF function
$f(x, y, z) = B_2(y, z) + u_y(x)$ is **dual-bent** on $(V_1 \times V_2 \times V_2,
B_1.\mathrm{prod}\ (B_2.\mathrm{prod}\ B_2))$ whenever $B_2$ is symmetric and nondegenerate. -/
theorem isPAryDualBent_gmmfFun_refl {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [FiniteDimensional (ZMod p) V₁] [Fintype V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] [FiniteDimensional (ZMod p) V₂] [Fintype V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate) {u : V₂ → V₁ → ZMod p}
    (hu : ∀ y : V₂, IsPAryDualBent B₁ (u y)) :
    IsPAryDualBent (B₁.prod (B₂.prod B₂))
      (gmmfFun B₂ (fun _ ↦ Equiv.refl V₂) (fun x y ↦ u y x)) := by
  classical
  have hp : p.Prime := Fact.out
  let B := B₁.prod (B₂.prod B₂)
  let f := gmmfFun B₂ (fun _ ↦ Equiv.refl V₂) (fun x y ↦ u y x)
  change IsPAryDualBent B f
  have hfib : ∀ (β γ : V₂),
      IsPAryBent B₁ (fun x ↦ u ((Equiv.refl V₂).symm γ) x - B₂ β ((Equiv.refl V₂).symm γ)) := by
    intro β γ
    have hfun :
        (fun x ↦ u ((Equiv.refl V₂).symm γ) x - B₂ β ((Equiv.refl V₂).symm γ)) =
          fun x ↦ u γ x + -B₂ β γ := by
      ext x
      simp [sub_eq_add_neg]
    rw [hfun]
    exact (isPAryBent_add_const hp2 (hu γ).1 (-B₂ β γ)).1
  have hbent : IsPAryBent B f := isPAryBent_gmmfFun hB₂_nd hfib
  refine ⟨hbent, ?_⟩
  have hdual_eq :
      paryBentDual B f =
        fun αβγ : V₁ × V₂ × V₂ ↦ paryBentDual B₁ (u αβγ.2.2) αβγ.1 - B₂ αβγ.2.1 αβγ.2.2 := by
    ext ⟨α, β, γ⟩
    have hc := (paryBentSign_and_dual_gmmfFun hp2 hB₂_nd
      (φ := fun _ ↦ Equiv.refl V₂) (h := fun x y ↦ u y x) hfib α β γ).2
    have hshift := (isPAryBent_add_const hp2 (hu γ).1 (-B₂ β γ)).2.2 α
    have hfun :
        (fun x ↦ u ((Equiv.refl V₂).symm γ) x - B₂ β ((Equiv.refl V₂).symm γ)) =
          fun x ↦ u γ x + -B₂ β γ := by
      ext x
      simp [sub_eq_add_neg]
    rw [hfun] at hc
    exact hc.trans (hshift.trans (sub_eq_add_neg _ _).symm)
  rw [hdual_eq]
  rintro ⟨x', y', z'⟩
  have hwalsh_dual :
      paryWalshTransform B
          (fun αβγ : V₁ × V₂ × V₂ ↦ paryBentDual B₁ (u αβγ.2.2) αβγ.1 - B₂ αβγ.2.1 αβγ.2.2)
          (x', y', z') =
        Complex.ofReal ((p : ℝ) ^ (Module.finrank (ZMod p) V₂)) *
          pRootOfUnityZMod p (B₂ z' y') *
          paryWalshTransform B₁ (paryBentDual B₁ (u (-y'))) x' := by
    rw [paryWalshTransform_def, Fintype.sum_prod_type]
    have hswap :
        (∑ α : V₁, ∑ βγ : V₂ × V₂,
            pRootOfUnityZMod p
              ((paryBentDual B₁ (u βγ.2) α - B₂ βγ.1 βγ.2) -
                B (x', y', z') (α, βγ))) =
          ∑ γ : V₂,
            (pRootOfUnityZMod p (-B₂ z' γ) * paryWalshTransform B₁ (paryBentDual B₁ (u γ)) x') *
              ∑ β : V₂, pRootOfUnityZMod p (B₂ (-y') β - B₂ γ β) := by
      simp_rw [Fintype.sum_prod_type]
      have h1 :
          (∑ α : V₁, ∑ β : V₂, ∑ γ : V₂,
              pRootOfUnityZMod p
                ((paryBentDual B₁ (u γ) α - B₂ β γ) - B (x', y', z') (α, β, γ))) =
            ∑ α : V₁, ∑ γ : V₂, ∑ β : V₂,
              pRootOfUnityZMod p
                ((paryBentDual B₁ (u γ) α - B₂ β γ) - B (x', y', z') (α, β, γ)) :=
        Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
      have h2 :
          (∑ α : V₁, ∑ γ : V₂, ∑ β : V₂,
              pRootOfUnityZMod p
                ((paryBentDual B₁ (u γ) α - B₂ β γ) - B (x', y', z') (α, β, γ))) =
            ∑ γ : V₂, ∑ α : V₁, ∑ β : V₂,
              pRootOfUnityZMod p
                ((paryBentDual B₁ (u γ) α - B₂ β γ) - B (x', y', z') (α, β, γ)) :=
        Finset.sum_comm
      rw [h1, h2]
      refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_comm.trans
        ((Finset.sum_congr rfl fun β _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm)
      rw [paryWalshTransform_def]
      calc (∑ α : V₁,
            pRootOfUnityZMod p ((paryBentDual B₁ (u γ) α - B₂ β γ) - B (x', y', z') (α, β, γ)))
        _ = ∑ α : V₁,
              (pRootOfUnityZMod p (-B₂ z' γ) *
                pRootOfUnityZMod p (paryBentDual B₁ (u γ) α - B₁ x' α)) *
              pRootOfUnityZMod p (B₂ (-y') β - B₂ γ β) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← pRootOfUnityZMod_add, ← pRootOfUnityZMod_add,
            LinearMap.BilinForm.prod_apply, LinearMap.BilinForm.prod_apply,
            map_neg B₂ y', LinearMap.neg_apply (B₂ y') β, hB₂_symm.eq β γ, hB₂_symm.eq y' β]
          congr 1
          ring
        _ = (pRootOfUnityZMod p (-B₂ z' γ) *
              ∑ α : V₁, pRootOfUnityZMod p (paryBentDual B₁ (u γ) α - B₁ x' α)) *
              pRootOfUnityZMod p (B₂ (-y') β - B₂ γ β) := by
          rw [← Finset.sum_mul, Finset.mul_sum]
    have hinner_sum (γ : V₂) :
        (∑ β : V₂, pRootOfUnityZMod p (B₂ (-y') β - B₂ γ β)) =
          if (-y') = γ then (Fintype.card V₂ : ℂ) else 0 :=
      sum_pRootOfUnityZMod_bilin hB₂_nd (-y') γ
    have hsum_γ :
        (∑ γ : V₂,
            (pRootOfUnityZMod p (-B₂ z' γ) * paryWalshTransform B₁ (paryBentDual B₁ (u γ)) x') *
              ∑ β : V₂, pRootOfUnityZMod p (B₂ (-y') β - B₂ γ β)) =
          (pRootOfUnityZMod p (-B₂ z' (-y')) *
              paryWalshTransform B₁ (paryBentDual B₁ (u (-y'))) x') *
            (Fintype.card V₂ : ℂ) := by
      rw [Finset.sum_eq_single (-y')]
      · rw [hinner_sum (-y'), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · intro γ _ hγ
        rw [hinner_sum γ, ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hγ), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hswap, hsum_γ]
    simp only [card_eq_pow_finrank (p := p), map_neg, neg_neg, Complex.ofReal_pow,
      Complex.ofReal_natCast, Nat.cast_pow]
    ring
  rw [hwalsh_dual]
  have hn1 : ‖Complex.ofReal ((p : ℝ) ^ (Module.finrank (ZMod p) V₂))‖ =
      (p : ℝ) ^ (Module.finrank (ZMod p) V₂) :=
    Complex.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _)
  have hn2 : ‖pRootOfUnityZMod p (B₂ z' y')‖ = 1 := norm_pRootOfUnityZMod p _
  have hn3 : ‖paryWalshTransform B₁ (paryBentDual B₁ (u (-y'))) x'‖ =
      (p : ℝ) ^ ((Module.finrank (ZMod p) V₁ : ℝ) / 2) := (hu (-y')).2 x'
  rw [norm_mul, norm_mul, hn1, hn2, mul_one, hn3, Module.finrank_prod, Module.finrank_prod]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [← Real.rpow_natCast (p : ℝ) (Module.finrank (ZMod p) V₂), ← Real.rpow_add hp_pos]
  congr 1
  push_cast
  ring

private lemma isNonWeaklyRegularBent_and_dual_of_pos_neg {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p}
    (hdual : IsPAryDualBent B f) {x y : V}
    (hx : x ∈ paryBentPosSet B f) (hy : y ∈ paryBentNegSet B f) :
    IsNonWeaklyRegularBent B f ∧ IsPAryDualBent B f :=
  ⟨isNonWeaklyRegularBent_iff_nonempty_pos_neg.mpr ⟨hdual.1, ⟨x, hx⟩, ⟨y, hy⟩⟩, hdual⟩

/-- **Non-weakly regular dual-bent GMMF existence theorem**: for every odd prime $p$, every
$m \ge 1$ ($n_1 = m$), and every $k \ge 1$ ($n_2 = k$), there exists a function on
$(\mathrm{Fin}\ m \to \mathrm{ZMod}\ p) \times (\mathrm{Fin}\ k \to \mathrm{ZMod}\ p) \times
(\mathrm{Fin}\ k \to \mathrm{ZMod}\ p)$ that is simultaneously **non-weakly regular bent** and
**dual-bent**. -/
theorem exists_nonWeaklyRegularBent_and_dualBent_gmmf {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (m k : ℕ) :
    ∃ f : ((Fin (m + 1) → ZMod p) × (Fin (k + 1) → ZMod p) × (Fin (k + 1) → ZMod p)) → ZMod p,
      let B₁ : LinearMap.BilinForm (ZMod p) (Fin (m + 1) → ZMod p) :=
        dotProductBilin (ZMod p) (ZMod p)
      let B₂ : LinearMap.BilinForm (ZMod p) (Fin (k + 1) → ZMod p) :=
        dotProductBilin (ZMod p) (ZMod p)
      IsNonWeaklyRegularBent (B₁.prod (B₂.prod B₂)) f ∧
        IsPAryDualBent (B₁.prod (B₂.prod B₂)) f := by
  have hp : p.Prime := Fact.out
  have hne : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨d_plus, hd_plus, hplus⟩ := exists_quadForm_isBentTypePlus hp2 m
  obtain ⟨d_minus, hd_minus, hminus⟩ := exists_quadForm_isBentTypeMinus hp2 m
  let B₁ : LinearMap.BilinForm (ZMod p) (Fin (m + 1) → ZMod p) :=
    dotProductBilin (ZMod p) (ZMod p)
  let B₂ : LinearMap.BilinForm (ZMod p) (Fin (k + 1) → ZMod p) :=
    dotProductBilin (ZMod p) (ZMod p)
  let u : (Fin (k + 1) → ZMod p) → (Fin (m + 1) → ZMod p) → ZMod p :=
    fun y ↦ if y = 0 then quadForm d_plus else quadForm d_minus
  have hu : ∀ y, IsPAryDualBent B₁ (u y) := by
    intro y
    dsimp only [u]
    split_ifs
    · exact isPAryDualBent_quadForm hp2 hd_plus
    · exact isPAryDualBent_quadForm hp2 hd_minus
  let f := gmmfFun B₂ (fun _ ↦ Equiv.refl _) (fun x y ↦ u y x)
  have hdual : IsPAryDualBent (B₁.prod (B₂.prod B₂)) f :=
    isPAryDualBent_gmmfFun_refl hp2 (B₁ := B₁) (B₂ := B₂)
      (isSymm_dotBilin_prime p (Fin (k + 1))) (nondegenerate_dotProductBilin p (Fin (k + 1))) hu
  have hfib : ∀ (β γ : Fin (k + 1) → ZMod p),
      IsPAryBent B₁ (fun x ↦ u ((Equiv.refl _).symm γ) x - B₂ β ((Equiv.refl _).symm γ)) := by
    intro β γ
    simpa [sub_eq_add_neg] using (isPAryBent_add_const hp2 (hu γ).1 (-B₂ β γ)).1
  let e1 : Fin (k + 1) → ZMod p := Pi.single 0 1
  have he1_ne : e1 ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [e1] at this
  have hpos_0 : (0, 0, 0) ∈ paryBentPosSet (B₁.prod (B₂.prod B₂)) f := by
    rw [mem_paryBentPosSet_iff]
    have hs := (paryBentSign_and_dual_gmmfFun hp2 (B₁ := B₁) (B₂ := B₂)
      (nondegenerate_dotProductBilin p (Fin (k + 1)))
      (φ := fun _ ↦ Equiv.refl _) (h := fun x y ↦ u y x) hfib 0 0 0).1
    have hfun :
        (fun x ↦ u ((Equiv.refl _).symm 0) x - B₂ 0 ((Equiv.refl _).symm 0)) =
          fun x ↦ u 0 x + -B₂ 0 0 := by
      ext x
      simp [sub_eq_add_neg]
    have hshift := (isPAryBent_add_const hp2 (hu 0).1 (-B₂ 0 0)).2.1 0
    have hu0 : u 0 = quadForm d_plus := by simp [u]
    dsimp only [f]
    rw [hs, hfun, hshift, hu0]
    exact hplus.2
  have hneg_1 : (0, 0, e1) ∈ paryBentNegSet (B₁.prod (B₂.prod B₂)) f := by
    rw [mem_paryBentNegSet_iff]
    have hs := (paryBentSign_and_dual_gmmfFun hp2 (B₁ := B₁) (B₂ := B₂)
      (nondegenerate_dotProductBilin p (Fin (k + 1)))
      (φ := fun _ ↦ Equiv.refl _) (h := fun x y ↦ u y x) hfib 0 0 e1).1
    have hfun :
        (fun x ↦ u ((Equiv.refl _).symm e1) x - B₂ 0 ((Equiv.refl _).symm e1)) =
          fun x ↦ u e1 x + -B₂ 0 e1 := by
      ext x
      simp [sub_eq_add_neg]
    have hshift := (isPAryBent_add_const hp2 (hu e1).1 (-B₂ 0 e1)).2.1 0
    have hue1 : u e1 = quadForm d_minus := by simp [u, he1_ne]
    dsimp only [f]
    rw [hs, hfun, hshift, hue1]
    exact hminus.2
  exact ⟨f, isNonWeaklyRegularBent_and_dual_of_pos_neg hdual hpos_0 hneg_1⟩

/-! ### Butterfly Fast $p$-ary Walsh–Hadamard Transform (`fastPAryWalsh`) -/

/-- Base-$p$ integer index of `α : Fin n → ZMod p` with `α 0` as the most significant digit. -/
def vecToNat {p : ℕ} : {n : ℕ} → (Fin n → ZMod p) → ℕ
  | 0, _ => 0
  | n + 1, α => (α 0).val * p ^ n + vecToNat (Fin.tail α)

lemma vecToNat_lt {p : ℕ} [NeZero p] : {n : ℕ} → (α : Fin n → ZMod p) → vecToNat α < p ^ n
  | 0, _ => by simp [vecToNat]
  | n + 1, α => by
    simp only [vecToNat]
    have h0 : (α 0).val ≤ p - 1 := Nat.le_pred_of_lt (ZMod.val_lt (α 0))
    have htail : vecToNat (Fin.tail α) < p ^ n := vecToNat_lt (Fin.tail α)
    calc (α 0).val * p ^ n + vecToNat (Fin.tail α)
      _ < (p - 1) * p ^ n + p ^ n :=
        add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (p ^ n) h0) htail
      _ = (p - 1 + 1) * p ^ n := by rw [add_mul, one_mul]
      _ = p ^ (n + 1) := by rw [Nat.sub_add_cancel (NeZero.pos p), pow_succ']

/-- Zero polynomial coefficient vector of length $p$ in $\mathbb{Z}[\zeta_p]/(\zeta_p^p - 1)$. -/
def polyZero (p : ℕ) : List ℤ :=
  List.replicate p 0

/-- Monomial $\zeta_p^a$ represented as a length-$p$ coefficient list in
$\mathbb{Z}[\zeta_p]/(\zeta_p^p - 1)$. -/
def polyUnit (p a : ℕ) : List ℤ :=
  (List.range p).map (fun r ↦ if r = a % p then 1 else 0)

/-- Multiplication by $\zeta_p^{-s}$ on length-$p$ cyclotomic coefficient lists: coefficient $r$
receives old coefficient $(r + s) \bmod p$. -/
def polyShift (p s : ℕ) (v : List ℤ) : List ℤ :=
  (List.range p).map (fun r ↦ v.getD ((r + s) % p) 0)

/-- Coefficientwise addition of length-$p$ cyclotomic coefficient lists. -/
def polyAdd (u v : List ℤ) : List ℤ :=
  List.zipWith (· + ·) u v

/-- Evaluation of a length-$p$ integer coefficient list at $\zeta_p = \mathrm{pRootOfUnity}\ p$. -/
noncomputable def polyDecode (p : ℕ) (v : List ℤ) : ℂ :=
  ∑ r ∈ Finset.range p, (v.getD r 0 : ℂ) * pRootOfUnity p ^ r

/-- Butterfly table of length-$p$ cyclotomic coefficient lists for all $p^n$ Walsh coefficients of
$f : (\mathrm{Fin}\ n \to \mathrm{ZMod}\ p) \to \mathrm{ZMod}\ p$, computed in
$O(n \cdot p^{n+1})$ integer operations. -/
def fastPAryWalshTable (p : ℕ) : (n : ℕ) → ((Fin n → ZMod p) → ZMod p) → List (List ℤ)
  | 0, f => [polyUnit p (f (fun i ↦ Fin.elim0 i)).val]
  | n + 1, f =>
    let subTables : List (List (List ℤ)) :=
      (List.range p).map (fun x₀ ↦ fastPAryWalshTable p n (fun x' ↦ f (Fin.cons (x₀ : ZMod p) x')))
    (List.range p).flatMap (fun α₀ ↦
      (List.range p).foldl
        (fun acc x₀ ↦
          List.zipWith polyAdd acc ((subTables.getD x₀ []).map (polyShift p (α₀ * x₀))))
        (List.replicate (p ^ n) (polyZero p)))

/-- Coefficient vector of $W_f(\alpha)$ in the power basis $1, \zeta_p, \dots, \zeta_p^{p-1}$
computed by the butterfly Fast $p$-ary Walsh–Hadamard transform. -/
def fastPAryWalshCoeffs {p n : ℕ} (f : (Fin n → ZMod p) → ZMod p) (α : Fin n → ZMod p) : List ℤ :=
  (fastPAryWalshTable p n f).getD (vecToNat α) []

/-- **Butterfly Fast $p$-ary Walsh–Hadamard transform** of
$f : (\mathrm{Fin}\ n \to \mathrm{ZMod}\ p) \to \mathrm{ZMod}\ p$ at $\alpha$. -/
noncomputable def fastPAryWalsh {p n : ℕ} (f : (Fin n → ZMod p) → ZMod p)
    (α : Fin n → ZMod p) : ℂ :=
  polyDecode p (fastPAryWalshCoeffs f α)

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (n : ℕ) (d : α) (hn : n < l.length) :
    l.getD n d = l[n] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]

private lemma list_getD_replicate {α : Type*} (n : ℕ) (x d : α) {i : ℕ} (hi : i < n) :
    (List.replicate n x).getD i d = x := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma list_getD_append_left {α : Type*} (l l' : List α) (d : α) (n : ℕ)
    (hn : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn]

private lemma list_getD_append_right {α : Type*} (l l' : List α) (d : α) (n : ℕ)
    (hn : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hn]

private lemma polyDecode_polyZero (p : ℕ) : polyDecode p (polyZero p) = 0 := by
  rw [polyDecode]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [polyZero, list_getD_replicate p 0 0 (Finset.mem_range.mp hr)]
  simp

private lemma polyDecode_polyUnit {p : ℕ} [NeZero p] (a : ℕ) :
    polyDecode p (polyUnit p a) = pRootOfUnity p ^ a := by
  rw [polyDecode]
  have hmod_lt : a % p < p := Nat.mod_lt a (NeZero.pos p)
  rw [Finset.sum_eq_single (a % p)]
  · rw [polyUnit, list_getD_eq_getElem _ _ _ (by simp [hmod_lt])]
    simp only [List.getElem_map, List.getElem_range, ↓reduceIte, Int.cast_one, one_mul]
    conv_rhs => rw [← Nat.div_add_mod a p]
    rw [pow_add, pow_mul, pRootOfUnity_pow p (NeZero.ne p), one_pow, one_mul]
  · intro r hr hne
    rw [polyUnit, list_getD_eq_getElem _ _ _ (by simp [Finset.mem_range.mp hr])]
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_range.mpr hmod_lt) hmem

private lemma polyDecode_polyAdd {p : ℕ} {u v : List ℤ} (hu : u.length = p) (hv : v.length = p) :
    polyDecode p (polyAdd u v) = polyDecode p u + polyDecode p v := by
  simp only [polyDecode, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrp : r < p := Finset.mem_range.mp hr
  rw [polyAdd, list_getD_eq_getElem _ _ _ (by simp [hu, hv, hrp]),
    list_getD_eq_getElem u r 0 (by omega), list_getD_eq_getElem v r 0 (by omega)]
  simp [add_mul]

private lemma polyDecode_polyShift {p : ℕ} [NeZero p] (s : ℕ) (v : List ℤ) :
    polyDecode p (polyShift p s v) =
      pRootOfUnityZMod p (-((s : ZMod p))) * polyDecode p v := by
  have hbij (g : ℕ → ℂ) :
      (∑ r ∈ Finset.range p, g r) = ∑ a : ZMod p, g a.val := by
    refine Finset.sum_bij (fun r _ ↦ (r : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      (fun a _ ↦ ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), by simp⟩)
      (fun r hr ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)])
    rw [Finset.mem_range] at hr₁ hr₂
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] at hv
  rw [polyDecode, polyDecode, hbij, hbij, Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (s : ZMod p))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha_lt : a.val < p := ZMod.val_lt a
  rw [polyShift, list_getD_eq_getElem _ _ _ (by simp [ha_lt])]
  simp only [List.getElem_map, List.getElem_range, Equiv.coe_addRight]
  have hmod : (a.val + s) % p = (a + (s : ZMod p)).val := by
    rw [ZMod.val_add, ZMod.val_natCast]
    exact (Nat.add_mod_mod a.val s p).symm
  rw [hmod]
  change (v.getD (a + (s : ZMod p)).val 0 : ℂ) * pRootOfUnityZMod p a =
    pRootOfUnityZMod p (-(s : ZMod p)) *
      ((v.getD (a + (s : ZMod p)).val 0 : ℂ) * pRootOfUnityZMod p (a + (s : ZMod p)))
  rw [pRootOfUnityZMod_add]
  have hcancel : pRootOfUnityZMod p (-(s : ZMod p)) * pRootOfUnityZMod p (s : ZMod p) = 1 := by
    rw [← pRootOfUnityZMod_add, neg_add_cancel, pRootOfUnityZMod_zero]
  calc (v.getD (a + (s : ZMod p)).val 0 : ℂ) * pRootOfUnityZMod p a
    _ = (pRootOfUnityZMod p (-(s : ZMod p)) * pRootOfUnityZMod p (s : ZMod p)) *
          ((v.getD (a + (s : ZMod p)).val 0 : ℂ) * pRootOfUnityZMod p a) := by
      rw [hcancel, one_mul]
    _ = _ := by ring

private lemma getD_flatMap_range {α : Type*} (p M : ℕ) (F : ℕ → List α)
    (hlen : ∀ k < p, (F k).length = M) {a b : ℕ} (ha : a < p) (hb : b < M) (d : α) :
    ((List.range p).flatMap F).getD (a * M + b) d = (F a).getD b d := by
  induction p generalizing a with
  | zero => omega
  | succ p ih =>
    have hlen_prefix : ((List.range p).flatMap F).length = p * M := by
      have hlen' : ∀ k < p, (F k).length = M := fun k hk ↦ hlen k (Nat.lt_succ_of_lt hk)
      clear ih ha a hlen
      induction p with
      | zero => simp
      | succ p ihp =>
        rw [List.range_succ, List.flatMap_append, List.length_append,
          ihp (fun k hk ↦ hlen' k (Nat.lt_succ_of_lt hk)),
          List.flatMap_singleton, hlen' p (Nat.lt_add_one p), Nat.succ_mul]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hap | ha_eq
    · have hlt_pref : a * M + b < ((List.range p).flatMap F).length := by
        rw [hlen_prefix]
        have ha1 : a ≤ p - 1 := Nat.le_pred_of_lt hap
        calc a * M + b < (p - 1) * M + M :=
              add_lt_add_of_le_of_lt (Nat.mul_le_mul_right M ha1) hb
          _ = (p - 1 + 1) * M := by rw [add_mul, one_mul]
          _ = p * M := by rw [Nat.sub_add_cancel (by omega)]
      rw [list_getD_append_left ((List.range p).flatMap F) (F p) d (a * M + b) hlt_pref]
      exact ih (fun k hk ↦ hlen k (Nat.lt_succ_of_lt hk)) hap
    · have hge_pref : ((List.range p).flatMap F).length ≤ p * M + b := by
        rw [hlen_prefix]
        exact Nat.le_add_right _ _
      rw [ha_eq, list_getD_append_right ((List.range p).flatMap F) (F p) d (p * M + b) hge_pref,
        hlen_prefix, Nat.add_sub_cancel_left]

private lemma subTables_getD (p n : ℕ) (f : (Fin (n + 1) → ZMod p) → ZMod p)
    (k : ℕ) (hk : k < p) :
    ((List.range p).map
      (fun x₀ ↦ fastPAryWalshTable p n (fun x' ↦ f (Fin.cons (x₀ : ZMod p) x')))).getD k [] =
      fastPAryWalshTable p n (fun x' ↦ f (Fin.cons (k : ZMod p) x')) := by
  rw [list_getD_eq_getElem _ k [] (by simp [hk]), List.getElem_map]
  refine congrArg (fun z : ZMod p ↦ fastPAryWalshTable p n (fun x' ↦ f (Fin.cons z x'))) ?_
  simp only [Bind.bind, Pure.pure, ← List.map_eq_flatMap, List.getElem_map, List.getElem_range]

private lemma fastPAryWalshTable_props (p : ℕ) :
    ∀ (n : ℕ) (f : (Fin n → ZMod p) → ZMod p),
      (fastPAryWalshTable p n f).length = p ^ n ∧
      (∀ v ∈ fastPAryWalshTable p n f, v.length = p)
  | 0, f => by
    simp [fastPAryWalshTable, polyUnit]
  | n + 1, f => by
    let subTables :=
      (List.range p).map (fun x₀ ↦ fastPAryWalshTable p n (fun x' ↦ f (Fin.cons (x₀ : ZMod p) x')))
    have hsub_item (x₀ : ℕ) (hx₀ : x₀ < p) :
        (subTables.getD x₀ []).length = p ^ n ∧
          ∀ v ∈ subTables.getD x₀ [], v.length = p := by
      rw [subTables_getD p n f x₀ hx₀]
      exact fastPAryWalshTable_props p n _
    let row (α₀ : ℕ) (k : ℕ) : List (List ℤ) :=
      (List.range k).foldl
        (fun acc x₀ ↦
          List.zipWith polyAdd acc ((subTables.getD x₀ []).map (polyShift p (α₀ * x₀))))
        (List.replicate (p ^ n) (polyZero p))
    have hrow_props (α₀ : ℕ) (k : ℕ) (hk : k ≤ p) :
        (row α₀ k).length = p ^ n ∧ ∀ v ∈ row α₀ k, v.length = p := by
      induction k with
      | zero =>
        refine ⟨by simp [row], fun v hv ↦ ?_⟩
        simp only [row, List.range_zero, List.foldl_nil, List.mem_replicate] at hv
        rw [hv.2]
        simp [polyZero]
      | succ k ihk =>
        obtain ⟨ih_len, ih_mem⟩ := ihk (Nat.le_of_succ_le hk)
        obtain ⟨hs_len, _⟩ := hsub_item k (Nat.lt_of_succ_le hk)
        have hstep : row α₀ (k + 1) =
            List.zipWith polyAdd (row α₀ k)
              ((subTables.getD k []).map (polyShift p (α₀ * k))) := by
          simp [row, List.range_succ, List.foldl_append]
        rw [hstep]
        refine ⟨?_, fun v hv ↦ ?_⟩
        · simp only [List.length_zipWith, List.length_map, ih_len, hs_len, Nat.min_self]
        · rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
          rw [List.getElem_zipWith, List.getElem_map]
          have hidx_len : idx < (row α₀ k).length ∧ idx < (subTables.getD k []).length := by
            simp only [List.length_zipWith, List.length_map] at hidx
            omega
          simp only [polyAdd, List.length_zipWith, ih_mem _ (List.getElem_mem hidx_len.1),
            polyShift, List.length_map, List.length_range, Nat.min_self]
    have hflat_len :
        ((List.range p).flatMap (fun α₀ ↦ row α₀ p)).length = p ^ (n + 1) := by
      have hgen (k : ℕ) (hk : k ≤ p) :
          ((List.range k).flatMap (fun α₀ ↦ row α₀ p)).length = k * p ^ n := by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.flatMap_append, List.length_append,
            ihk (Nat.le_of_succ_le hk), List.flatMap_singleton, (hrow_props k p le_rfl).1,
            Nat.succ_mul]
      simpa [pow_succ'] using hgen p le_rfl
    refine ⟨hflat_len, fun v hv ↦ ?_⟩
    rcases List.mem_flatMap.mp hv with ⟨α₀, _, hv_row⟩
    exact (hrow_props α₀ p le_rfl).2 v hv_row

private lemma polyDecode_getD_fastPAryWalshTable {p : ℕ} [NeZero p] :
    ∀ (n : ℕ) (f : (Fin n → ZMod p) → ZMod p) (α : Fin n → ZMod p),
      polyDecode p ((fastPAryWalshTable p n f).getD (vecToNat α) []) =
        paryWalshTransform (dotProductBilin (ZMod p) (ZMod p)) f α
  | 0, f, α => by
    have huniq : ∀ x : Fin 0 → ZMod p, x = fun i ↦ Fin.elim0 i := fun x ↦ funext fun i ↦ Fin.elim0 i
    simp only [fastPAryWalshTable, vecToNat, List.getD_cons_zero, polyDecode_polyUnit,
      paryWalshTransform_def]
    rw [Finset.sum_eq_single (fun i ↦ Fin.elim0 i)]
    · simp [pRootOfUnityZMod_def]
    · intro x _ hx
      exact absurd (huniq x) hx
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  | n + 1, f, α => by
    let subTables :=
      (List.range p).map (fun x₀ ↦ fastPAryWalshTable p n (fun x' ↦ f (Fin.cons (x₀ : ZMod p) x')))
    let row (α₀ : ℕ) (k : ℕ) : List (List ℤ) :=
      (List.range k).foldl
        (fun acc x₀ ↦
          List.zipWith polyAdd acc ((subTables.getD x₀ []).map (polyShift p (α₀ * x₀))))
        (List.replicate (p ^ n) (polyZero p))
    have hrow_props (α₀ : ℕ) (k : ℕ) (hk : k ≤ p) :
        (row α₀ k).length = p ^ n ∧ ∀ v ∈ row α₀ k, v.length = p := by
      induction k with
      | zero =>
        refine ⟨by simp [row], fun v hv ↦ ?_⟩
        simp only [row, List.range_zero, List.foldl_nil, List.mem_replicate] at hv
        rw [hv.2]
        simp [polyZero]
      | succ k ihk =>
        obtain ⟨ih_len, ih_mem⟩ := ihk (Nat.le_of_succ_le hk)
        have hget : subTables.getD k [] =
            fastPAryWalshTable p n (fun x' ↦ f (Fin.cons (k : ZMod p) x')) :=
          subTables_getD p n f k (Nat.lt_of_succ_le hk)
        obtain ⟨hs_len, _⟩ := fastPAryWalshTable_props p n (fun x' ↦ f (Fin.cons (k : ZMod p) x'))
        have hstep : row α₀ (k + 1) =
            List.zipWith polyAdd (row α₀ k)
              ((subTables.getD k []).map (polyShift p (α₀ * k))) := by
          simp [row, List.range_succ, List.foldl_append]
        rw [hstep]
        refine ⟨?_, fun v hv ↦ ?_⟩
        · rw [hget]
          simp only [List.length_zipWith, List.length_map, ih_len, hs_len, Nat.min_self]
        · rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
          rw [List.getElem_zipWith, List.getElem_map]
          have hidx_len : idx < (row α₀ k).length ∧ idx < (subTables.getD k []).length := by
            simp only [List.length_zipWith, List.length_map] at hidx
            omega
          simp only [polyAdd, List.length_zipWith, ih_mem _ (List.getElem_mem hidx_len.1),
            polyShift, List.length_map, List.length_range, Nat.min_self]
    have hrow_decode (α₀ : ℕ) (k : ℕ) (hk : k ≤ p) (j : ℕ) (hj : j < p ^ n) :
        polyDecode p ((row α₀ k).getD j []) =
          ∑ x₀ ∈ Finset.range k,
            pRootOfUnityZMod p (-((α₀ * x₀ : ℕ) : ZMod p)) *
              polyDecode p
                ((fastPAryWalshTable p n (fun x' ↦ f (Fin.cons (x₀ : ZMod p) x'))).getD j []) := by
      induction k with
      | zero =>
        simp only [row, List.range_zero, List.foldl_nil,
          list_getD_replicate (p ^ n) (polyZero p) [] hj, Finset.range_zero, Finset.sum_empty]
        exact polyDecode_polyZero p
      | succ k ihk =>
        have hk_lt : k < p := Nat.lt_of_succ_le hk
        obtain ⟨ih_len, ih_mem⟩ := hrow_props α₀ k (Nat.le_of_succ_le hk)
        have hget : subTables.getD k [] =
            fastPAryWalshTable p n (fun x' ↦ f (Fin.cons (k : ZMod p) x')) :=
          subTables_getD p n f k hk_lt
        obtain ⟨hs_len, _⟩ :=
          fastPAryWalshTable_props p n (fun x' ↦ f (Fin.cons (k : ZMod p) x'))
        have hstep : row α₀ (k + 1) =
            List.zipWith polyAdd (row α₀ k)
              ((subTables.getD k []).map (polyShift p (α₀ * k))) := by
          simp [row, List.range_succ, List.foldl_append]
        have hu_mem : (row α₀ k).getD j [] ∈ row α₀ k := by
          rw [list_getD_eq_getElem (row α₀ k) j [] (by omega)]
          exact List.getElem_mem _
        have hzip_len :
            j < (List.zipWith polyAdd (row α₀ k)
              ((subTables.getD k []).map (polyShift p (α₀ * k)))).length := by
          rw [List.length_zipWith, List.length_map, hget, ih_len, hs_len, Nat.min_self]
          exact hj
        have hget_zip :
            (row α₀ (k + 1)).getD j [] =
              polyAdd ((row α₀ k).getD j [])
                (polyShift p (α₀ * k)
                  ((fastPAryWalshTable p n
                    (fun x' ↦ f (Fin.cons (k : ZMod p) x'))).getD j [])) := by
          rw [hstep, list_getD_eq_getElem _ j [] hzip_len,
            List.getElem_zipWith, List.getElem_map,
            ← list_getD_eq_getElem (row α₀ k) j [] (by omega), ← hget,
            ← list_getD_eq_getElem (subTables.getD k []) j [] (by rw [hget]; omega)]
        rw [hget_zip, polyDecode_polyAdd (ih_mem _ hu_mem) (by simp [polyShift]),
          polyDecode_polyShift, ihk (Nat.le_of_succ_le hk), Finset.sum_range_succ]
    have hflat_get :=
      getD_flatMap_range p (p ^ n) (fun α₀ ↦ row α₀ p)
        (fun k hk ↦ (hrow_props k p le_rfl).1) (ZMod.val_lt (α 0)) (vecToNat_lt (Fin.tail α)) []
    change polyDecode p (((List.range p).flatMap (fun α₀ ↦ row α₀ p)).getD
      ((α 0).val * p ^ n + vecToNat (Fin.tail α)) []) = _
    rw [hflat_get, hrow_decode (α 0).val p le_rfl (vecToNat (Fin.tail α)) (vecToNat_lt _)]
    have hbij :
        (∑ x₀ ∈ Finset.range p,
            pRootOfUnityZMod p (-(((α 0).val * x₀ : ℕ) : ZMod p)) *
              polyDecode p
                ((fastPAryWalshTable p n (fun x' ↦ f (Fin.cons (x₀ : ZMod p) x'))).getD
                  (vecToNat (Fin.tail α)) [])) =
          ∑ x₀ : ZMod p,
            pRootOfUnityZMod p (-(α 0 * x₀)) *
              paryWalshTransform (dotProductBilin (ZMod p) (ZMod p))
                (fun x' ↦ f (Fin.cons x₀ x')) (Fin.tail α) := by
      refine Finset.sum_bij (fun x₀ _ ↦ (x₀ : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
        (fun a _ ↦ ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), by simp⟩)
        (fun x₀ _ ↦ ?_)
      · rw [Finset.mem_range] at hx₁ hx₂
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt hx₁, ZMod.val_natCast_of_lt hx₂] at hv
      · rw [polyDecode_getD_fastPAryWalshTable n _ (Fin.tail α)]
        simp [Nat.cast_mul]
    rw [hbij, paryWalshTransform_dotProductBilin,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ ZMod p)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    rw [paryWalshTransform_dotProductBilin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    simp only [Fin.consEquiv_apply, ← pRootOfUnityZMod_add]
    congr 1
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    ring

/-- Correctness of `BooleanFunction.fastPAryWalsh`: for any prime $p$ and any function
$f : (\mathrm{Fin}\ n \to \mathrm{ZMod}\ p) \to \mathrm{ZMod}\ p$, `fastPAryWalsh f α` equals
the $p$-ary Walsh transform $W_f(\alpha)$ with respect to the dot-product bilinear form. -/
theorem paryWalshTransform_eq_fastPAryWalsh {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : (Fin n → ZMod p) → ZMod p) (α : Fin n → ZMod p) :
    paryWalshTransform (dotProductBilin (ZMod p) (ZMod p)) f α = fastPAryWalsh f α :=
  (polyDecode_getD_fastPAryWalshTable n f α).symm

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete 4-variable ternary ($p = 3$, $n = 4$) non-weakly regular dual-bent GMMF function
$f(x, y, z) = y_0 z_0 + u_y(x)$ on $\mathbb{F}_3^2 \times \mathbb{F}_3^1 \times \mathbb{F}_3^1$
(where $u_0(x) = x_0^2 + x_1^2$ is type $(-)$ and $u_y(x) = x_0^2 + 2 x_1^2$ for $y \ne 0$ is
type $(+)$). -/
def ternaryFourVarGMMF
    (xyz : (Fin 2 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) : ZMod 3 :=
  gmmfFun (dotProductBilin (ZMod 3) (ZMod 3)) (fun _ ↦ Equiv.refl (Fin 1 → ZMod 3))
    (fun x y ↦ if y = 0 then x 0 ^ 2 + x 1 ^ 2 else x 0 ^ 2 + 2 * x 1 ^ 2) xyz

/-- `BooleanFunction.ternaryFourVarGMMF` is simultaneously **non-weakly regular bent** and
**dual-bent** over $\mathbb{F}_3$. -/
theorem ternaryFourVarGMMF_nonWeaklyRegular_and_dualBent :
    let B₁ : LinearMap.BilinForm (ZMod 3) (Fin 2 → ZMod 3) :=
      dotProductBilin (ZMod 3) (ZMod 3)
    let B₂ : LinearMap.BilinForm (ZMod 3) (Fin 1 → ZMod 3) :=
      dotProductBilin (ZMod 3) (ZMod 3)
    IsNonWeaklyRegularBent (B₁.prod (B₂.prod B₂)) ternaryFourVarGMMF ∧
      IsPAryDualBent (B₁.prod (B₂.prod B₂)) ternaryFourVarGMMF := by
  have hp2 : (3 : ℕ) ≠ 2 := by decide
  let d_plus : Fin 2 → ZMod 3 := ![1, 1]
  let d_minus : Fin 2 → ZMod 3 := ![1, 2]
  have hd_plus : ∀ i, d_plus i ≠ 0 := by decide
  have hd_minus : ∀ i, d_minus i ≠ 0 := by decide
  have hq_plus : quadForm d_plus = fun x : Fin 2 → ZMod 3 ↦ x 0 ^ 2 + x 1 ^ 2 := by
    ext x
    simp [quadForm_def, d_plus, Fin.sum_univ_two]
  have hq_minus : quadForm d_minus = fun x : Fin 2 → ZMod 3 ↦ x 0 ^ 2 + 2 * x 1 ^ 2 := by
    ext x
    simp [quadForm_def, d_minus, Fin.sum_univ_two]
  have hfin2 : Module.finrank (ZMod 3) (Fin 2 → ZMod 3) = 2 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hplus_sign :
      paryBentSign (dotProductBilin (ZMod 3) (ZMod 3)) (quadForm d_plus) 0 = false := by
    have h0 := paryWalshTransform_quadForm hp2 hd_plus 0
    have hleg : (∏ i : Fin 2, legendreSym 3 (d_plus i).val) = 1 := by decide
    have hpow : (-1 : ℂ) ^ (((3 - 1) / 2) * (2 / 2)) = -1 := by norm_num
    rw [hleg, hpow] at h0
    have hwalsh :
        paryWalshTransform (dotProductBilin (ZMod 3) (ZMod 3)) (quadForm d_plus) 0 =
          (if false then 1 else -1) *
            kswBaseFactor 3 (Module.finrank (ZMod 3) (Fin 2 → ZMod 3)) *
            Complex.ofReal
              ((3 : ℝ) ^ ((Module.finrank (ZMod 3) (Fin 2 → ZMod 3) : ℝ) / 2)) *
            pRootOfUnityZMod 3 (∑ i : Fin 2, -(4 * d_plus i)⁻¹ * (0 : Fin 2 → ZMod 3) i ^ 2) := by
      rw [h0, hfin2]
      norm_num
    exact (eq_paryBentSign_and_paryBentDual_of_eq hp2 hwalsh).1
  have hminus_sign :
      paryBentSign (dotProductBilin (ZMod 3) (ZMod 3)) (quadForm d_minus) 0 = true := by
    have h0 := paryWalshTransform_quadForm hp2 hd_minus 0
    have hleg : (∏ i : Fin 2, legendreSym 3 (d_minus i).val) = -1 := by decide
    have hpow : (-1 : ℂ) ^ (((3 - 1) / 2) * (2 / 2)) = -1 := by norm_num
    rw [hleg, hpow] at h0
    have hwalsh :
        paryWalshTransform (dotProductBilin (ZMod 3) (ZMod 3)) (quadForm d_minus) 0 =
          (if true then 1 else -1) *
            kswBaseFactor 3 (Module.finrank (ZMod 3) (Fin 2 → ZMod 3)) *
            Complex.ofReal
              ((3 : ℝ) ^ ((Module.finrank (ZMod 3) (Fin 2 → ZMod 3) : ℝ) / 2)) *
            pRootOfUnityZMod 3 (∑ i : Fin 2, -(4 * d_minus i)⁻¹ * (0 : Fin 2 → ZMod 3) i ^ 2) := by
      rw [h0, hfin2]
      norm_num
    exact (eq_paryBentSign_and_paryBentDual_of_eq hp2 hwalsh).1
  let B₁ : LinearMap.BilinForm (ZMod 3) (Fin 2 → ZMod 3) :=
    dotProductBilin (ZMod 3) (ZMod 3)
  let B₂ : LinearMap.BilinForm (ZMod 3) (Fin 1 → ZMod 3) :=
    dotProductBilin (ZMod 3) (ZMod 3)
  let u : (Fin 1 → ZMod 3) → (Fin 2 → ZMod 3) → ZMod 3 :=
    fun y ↦ if y = 0 then quadForm d_plus else quadForm d_minus
  have hu : ∀ y, IsPAryDualBent B₁ (u y) := by
    intro y
    dsimp only [u]
    split_ifs
    · exact isPAryDualBent_quadForm hp2 hd_plus
    · exact isPAryDualBent_quadForm hp2 hd_minus
  have hwit_eq :
      ternaryFourVarGMMF = gmmfFun B₂ (fun _ ↦ Equiv.refl _) (fun x y ↦ u y x) := by
    ext ⟨x, y, z⟩
    dsimp only [ternaryFourVarGMMF, gmmfFun, B₂, u]
    rw [hq_plus, hq_minus]
    split_ifs <;> rfl
  rw [hwit_eq]
  have hdual : IsPAryDualBent (B₁.prod (B₂.prod B₂))
      (gmmfFun B₂ (fun _ ↦ Equiv.refl _) (fun x y ↦ u y x)) :=
    isPAryDualBent_gmmfFun_refl hp2 (B₁ := B₁) (B₂ := B₂)
      (isSymm_dotBilin_prime 3 (Fin 1)) (nondegenerate_dotProductBilin 3 (Fin 1)) hu
  have hfib : ∀ (β γ : Fin 1 → ZMod 3),
      IsPAryBent B₁ (fun x ↦ u ((Equiv.refl _).symm γ) x - B₂ β ((Equiv.refl _).symm γ)) := by
    intro β γ
    simpa [sub_eq_add_neg] using (isPAryBent_add_const hp2 (hu γ).1 (-B₂ β γ)).1
  let e1 : Fin 1 → ZMod 3 := Pi.single 0 1
  have he1_ne : e1 ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [e1] at this
  have hpos_0 : (0, 0, e1) ∈ paryBentPosSet (B₁.prod (B₂.prod B₂))
      (gmmfFun B₂ (fun _ ↦ Equiv.refl _) (fun x y ↦ u y x)) := by
    rw [mem_paryBentPosSet_iff]
    have hs := (paryBentSign_and_dual_gmmfFun hp2 (B₁ := B₁) (B₂ := B₂)
      (nondegenerate_dotProductBilin 3 (Fin 1))
      (φ := fun _ ↦ Equiv.refl _) (h := fun x y ↦ u y x) hfib 0 0 e1).1
    have hshift := (isPAryBent_add_const hp2 (hu e1).1 (-B₂ 0 e1)).2.1 0
    have hue1 : u e1 = quadForm d_minus := by simp [u, he1_ne]
    simpa [hs, hshift, hue1] using hminus_sign
  have hneg_1 : (0, 0, 0) ∈ paryBentNegSet (B₁.prod (B₂.prod B₂))
      (gmmfFun B₂ (fun _ ↦ Equiv.refl _) (fun x y ↦ u y x)) := by
    rw [mem_paryBentNegSet_iff]
    have hs := (paryBentSign_and_dual_gmmfFun hp2 (B₁ := B₁) (B₂ := B₂)
      (nondegenerate_dotProductBilin 3 (Fin 1))
      (φ := fun _ ↦ Equiv.refl _) (h := fun x y ↦ u y x) hfib 0 0 0).1
    have hshift := (isPAryBent_add_const hp2 (hu 0).1 (-B₂ 0 0)).2.1 0
    have hu0 : u 0 = quadForm d_plus := by simp [u]
    simpa [hs, hshift, hu0] using hplus_sign
  exact isNonWeaklyRegularBent_and_dual_of_pos_neg hdual hpos_0 hneg_1

end QuadGMMFAndFastWalsh

end BooleanFunction
