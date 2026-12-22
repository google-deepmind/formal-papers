module

public import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution

import PaperLib.NumberTheory.DirichletCharacter.PrimitiveCount
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Composite-Modulus Vaughan Character-Sum Mean Value

This module proves the composite-modulus Vaughan mean-value estimate for primitive twisted
Chebyshev sums $\psi(Z, \chi)$ over arbitrary intervals of conductors $d \in [D_1, D_2]$:
combining Vaughan's four-term decomposition (`DirichletCharacter.vonMangoldt_sum_eq_vaughan`),
the Pólya–Vinogradov bound on small conductors, and the composite hyperbolic bilinear Large Sieve
(`LargeSieve.hyperbolicBilinear_largeSieve_le`) yields
$\sum_{d=D_1}^{D_2} \varphi(d)^{-1} \sum_{\chi\text{ prim mod }d} \|\psi(Z, \chi)\| \le
C_{\mathrm{BV}} (\log Z)^6 (Z / D_1 + Z^{5/6} + D_2 \sqrt{Z})$.

## Main declarations

- `Chebyshev.exists_sum_composite_primitive_psiTwist_le`: composite-modulus Vaughan mean-value
  bound for primitive `Chebyshev.psiTwist` sums.

## References

* Yong-Gao Chen, Yuchen Ding, *Quantitative results of the Romanov type representation
  functions*, arXiv:2204.12287 (2022) (source licensed under CC BY 4.0).
-/

public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Real LargeSieve
open DirichletCharacter (IsPrimitive vaughanTypeISum vaughanTypeISum_def
  vonMangoldt_sum_eq_vaughan)
open scoped DirichletCharacter

namespace Chebyshev

private lemma sqrt_sq_add_mul_le_aux {D W' W B S : ℝ} (hD : 0 ≤ D) (hW : 0 ≤ W) (hWW' : W' ≤ W)
    (hB : 0 ≤ B) (hS_nn : 0 ≤ S) (hS : S ≤ B * W) :
    Real.sqrt ((D ^ 2 + W') * S) ≤ Real.sqrt B * (D * Real.sqrt W + W) := by
  calc Real.sqrt ((D ^ 2 + W') * S)
      ≤ Real.sqrt ((D ^ 2 + W) * (B * W)) :=
        Real.sqrt_le_sqrt (mul_le_mul (by linarith) hS hS_nn (by positivity))
    _ = Real.sqrt B * Real.sqrt (D ^ 2 * W + W ^ 2) := by
        rw [show (D ^ 2 + W) * (B * W) = B * (D ^ 2 * W + W ^ 2) by ring, Real.sqrt_mul hB]
    _ ≤ Real.sqrt B * (D * Real.sqrt W + W) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have hadd : Real.sqrt (D ^ 2 * W + W ^ 2) ≤
            Real.sqrt (D ^ 2 * W) + Real.sqrt (W ^ 2) := by
          simp only [Real.sqrt_eq_rpow]
          exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num)
            (by norm_num)
        exact hadd.trans_eq (by rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD, Real.sqrt_sq hW])

private lemma ratio_mul_sqrt_mul_le_aux {r u v X Y : ℝ} (hr : r ≤ 2) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hX : 0 ≤ X) (huv : u * v ≤ 2 * X) (hvY : v ≤ 2 * Y) :
    r * (Real.sqrt u * v) ≤ 4 * Real.sqrt (X * Y) := by
  have h1 : Real.sqrt u * v = Real.sqrt ((u * v) * v) := by
    rw [Real.sqrt_mul (mul_nonneg hu hv), Real.sqrt_mul hu, mul_assoc, Real.mul_self_sqrt hv]
  have h2 : Real.sqrt ((u * v) * v) ≤ 2 * Real.sqrt (X * Y) := by
    refine (Real.sqrt_le_sqrt (mul_le_mul huv hvY hv (by positivity))).trans_eq ?_
    rw [show (2 * X) * (2 * Y) = (2 : ℝ) ^ 2 * (X * Y) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h1]
  exact (mul_le_mul hr h2 (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)

private lemma composite_dyadicBlock_bilinear_le {N A B M_min M_star : ℕ}
    (hA1 : 1 ≤ A) (hAB : A ≤ B) (hB2A : B ≤ 2 * A) (hMmin : 1 ≤ M_min)
    (α β : ℕ → ℂ) {B_α B_β : ℝ} (hBα_nn : 0 ≤ B_α) (hBβ_nn : 0 ≤ B_β)
    (hα_hi : ∀ m, M_star < m → α m = 0) (hβ_hi : ∀ k, M_star < k → β k = 0)
    (hα_l2 : ∀ M : ℕ, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖α m‖ ^ 2) ≤ B_α * M)
    (hβ_l2 : ∀ K : ℕ, 1 ≤ K → (∑ k ∈ Icc 1 K, ‖β k‖ ^ 2) ≤ B_β * K) (i j : ℕ) :
    (∑ q ∈ Icc A B, ((q.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖hyperbolicBilinearSum α β (2 ^ i * M_min) (2 ^ i * M_min)
          (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N χ‖) ≤
      64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) * Real.sqrt (B_α * B_β) *
        ((N : ℝ) / A + 2 * Real.sqrt ((N : ℝ) * M_star) + (B : ℝ) * Real.sqrt N) := by
  let M_i : ℕ := 2 ^ i * M_min
  let W_j : ℕ := 2 ^ j
  have hMi_1 : 1 ≤ M_i := Nat.mul_pos (pow_pos Nat.two_pos i) hMmin
  have hWj_1 : 1 ≤ W_j := pow_pos Nat.two_pos j
  by_cases hact : ∃ m ∈ Ioc M_i (M_i + M_i),
      ∃ k ∈ (Ioc (dyadicEndpoint j) (dyadicEndpoint (j + 1))).filter (fun k ↦ m * k ≤ N),
        α m ≠ 0 ∧ β k ≠ 0
  · obtain ⟨m₀, hm₀, k₀, hk₀, hα0, hβ0⟩ := hact
    rcases mem_filter.mp hk₀ with ⟨hk₀I, hm₀k₀⟩
    have hm₀_gt : M_i < m₀ := (mem_Ioc.mp hm₀).1
    have hm₀_star : m₀ ≤ M_star := by by_contra hc; exact hα0 (hα_hi m₀ (not_le.mp hc))
    have hk₀_star : k₀ ≤ M_star := by by_contra hc; exact hβ0 (hβ_hi k₀ (not_le.mp hc))
    have hMi_star : M_i ≤ M_star := hm₀_gt.le.trans hm₀_star
    have hWj_star : W_j ≤ 2 * M_star :=
      (pow_two_le_two_mul_of_mem_Ioc_dyadicEndpoint hk₀I).trans (Nat.mul_le_mul_left 2 hk₀_star)
    have hprod_2N : M_i * W_j ≤ 2 * N :=
      ((Nat.mul_le_mul hm₀_gt.le (pow_two_le_two_mul_of_mem_Ioc_dyadicEndpoint hk₀I)).trans_eq
        (by ring : m₀ * (2 * k₀) = 2 * (m₀ * k₀))).trans (Nat.mul_le_mul_left 2 hm₀k₀)
    refine (hyperbolicBilinear_largeSieve_le hA1 hAB hMi_1 M_i
      (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N α β).trans ?_
    have hlog_le : (Nat.log 2 M_i : ℝ) + 2 ≤ ((Nat.log 2 M_star + 2 : ℕ) : ℝ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (b := 2) hMi_star) 2
    have hα_sum : (∑ m ∈ Ioc M_i (M_i + M_i), ‖α m‖ ^ 2) ≤ B_α * (2 * (M_i : ℝ)) := by
      have hsub : Ioc M_i (M_i + M_i) ⊆ Icc 1 (2 * M_i) := fun m hm ↦
        mem_Icc.mpr ⟨by have := (mem_Ioc.mp hm).1; omega, by have := (mem_Ioc.mp hm).2; omega⟩
      exact ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
        (hα_l2 (2 * M_i) (by omega))).trans_eq (by push_cast; ring)
    have hβ_sum : (∑ k ∈ Ioc (dyadicEndpoint j) (dyadicEndpoint (j + 1)), ‖β k‖ ^ 2) ≤
        B_β * W_j := by
      have hsub : Ioc (dyadicEndpoint j) (dyadicEndpoint (j + 1)) ⊆ Icc 1 W_j := fun k hk ↦
        mem_Icc.mpr ⟨by have := (mem_Ioc.mp hk).1; omega,
          (mem_Ioc.mp hk).2.trans (dyadicEndpoint_succ j).le⟩
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans (hβ_l2 W_j hWj_1)
    have hsqrt_α : Real.sqrt (((B : ℝ) ^ 2 + (2 * M_i : ℕ)) *
        ∑ m ∈ Ioc M_i (M_i + M_i), ‖α m‖ ^ 2) ≤
        2 * Real.sqrt B_α * ((B : ℝ) * Real.sqrt M_i + M_i) := by
      refine (sqrt_sq_add_mul_le_aux (Nat.cast_nonneg B) (by positivity) (by push_cast; linarith)
        hBα_nn (sum_nonneg fun _ _ ↦ sq_nonneg _) hα_sum).trans ?_
      have h2s : Real.sqrt (2 * (M_i : ℝ)) ≤ 2 * Real.sqrt M_i := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_right
          (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
      exact (mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_left h2s (Nat.cast_nonneg B)] :
          (B : ℝ) * Real.sqrt (2 * (M_i : ℝ)) + 2 * (M_i : ℝ) ≤
            2 * ((B : ℝ) * Real.sqrt M_i + M_i))
        (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hsqrt_β : Real.sqrt (((B : ℝ) ^ 2 +
        (dyadicEndpoint (j + 1) - dyadicEndpoint j : ℕ)) *
        ∑ k ∈ Ioc (dyadicEndpoint j) (dyadicEndpoint (j + 1)), ‖β k‖ ^ 2) ≤
        Real.sqrt B_β * ((B : ℝ) * Real.sqrt W_j + W_j) :=
      sqrt_sq_add_mul_le_aux (Nat.cast_nonneg B) (Nat.cast_nonneg W_j)
        (by exact_mod_cast dyadicEndpoint_sub_le j) hBβ_nn (sum_nonneg fun _ _ ↦ sq_nonneg _) hβ_sum
    have hA_pos : (0 : ℝ) < A := by exact_mod_cast hA1
    have hratio : (B : ℝ) / A ≤ 2 := (div_le_iff₀ hA_pos).mpr (by exact_mod_cast hB2A)
    have hprod_real : (M_i : ℝ) * W_j ≤ 2 * N := by exact_mod_cast hprod_2N
    have hsqrt_prod : Real.sqrt M_i * Real.sqrt W_j ≤ 2 * Real.sqrt N := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg M_i), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have h4terms : ((A : ℝ)⁻¹) * ((B : ℝ) * Real.sqrt M_i + M_i) *
        ((B : ℝ) * Real.sqrt W_j + W_j) ≤
        8 * ((N : ℝ) / A + 2 * Real.sqrt ((N : ℝ) * M_star) + (B : ℝ) * Real.sqrt N) := by
      rw [show ((A : ℝ)⁻¹) * ((B : ℝ) * Real.sqrt M_i + M_i) * ((B : ℝ) * Real.sqrt W_j + W_j) =
          ((B : ℝ) / A) * (B : ℝ) * (Real.sqrt M_i * Real.sqrt W_j) +
          ((B : ℝ) / A) * (Real.sqrt M_i * W_j) +
          ((B : ℝ) / A) * (M_i * Real.sqrt W_j) +
          ((M_i : ℝ) * W_j) / A by field_simp; ring]
      have ht1 : ((B : ℝ) / A) * (B : ℝ) * (Real.sqrt M_i * Real.sqrt W_j) ≤
          4 * (B : ℝ) * Real.sqrt N :=
        (mul_le_mul (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg B))
          hsqrt_prod (by positivity) (by positivity)).trans_eq (by ring)
      have ht2 := ratio_mul_sqrt_mul_le_aux hratio (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) hprod_real (by exact_mod_cast hWj_star : (W_j : ℝ) ≤ 2 * M_star)
      have ht3 : ((B : ℝ) / A) * ((M_i : ℝ) * Real.sqrt W_j) ≤
          4 * Real.sqrt ((N : ℝ) * M_star) := by
        rw [mul_comm (M_i : ℝ) (Real.sqrt W_j)]
        exact ratio_mul_sqrt_mul_le_aux hratio (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (mul_comm (W_j : ℝ) M_i ▸ hprod_real)
          (by linarith [Nat.cast_le (α := ℝ).mpr hMi_star, Nat.cast_nonneg (α := ℝ) M_star])
      have ht4 : ((M_i : ℝ) * W_j) / A ≤ 2 * ((N : ℝ) / A) :=
        (div_le_div_of_nonneg_right hprod_real hA_pos.le).trans_eq (by ring)
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) A),
        Real.sqrt_nonneg ((N : ℝ) * M_star),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (Real.sqrt_nonneg N)]
    have hc1 : 4 * ((Nat.log 2 M_i : ℝ) + 2) / (A : ℝ) ≤
        4 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) / (A : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hA_pos.le
    have hstep := mul_le_mul (mul_le_mul hc1 hsqrt_α (Real.sqrt_nonneg _) (by positivity))
      hsqrt_β (Real.sqrt_nonneg _) (by positivity)
    have hrew : (4 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) / (A : ℝ)) *
        (2 * Real.sqrt B_α * ((B : ℝ) * Real.sqrt M_i + M_i)) *
        (Real.sqrt B_β * ((B : ℝ) * Real.sqrt W_j + W_j)) =
        8 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) * Real.sqrt (B_α * B_β) *
          (((A : ℝ)⁻¹) * ((B : ℝ) * Real.sqrt M_i + M_i) *
            ((B : ℝ) * Real.sqrt W_j + W_j)) := by rw [Real.sqrt_mul hBα_nn]; ring
    exact (hstep.trans_eq hrew).trans
      ((mul_le_mul_of_nonneg_left h4terms (by positivity)).trans_eq (by ring))
  · have hzero : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
        hyperbolicBilinearSum α β M_i M_i (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N χ = 0 :=
      fun {q} χ ↦ by
        rw [hyperbolicBilinearSum_def]
        refine sum_eq_zero fun m hm ↦ sum_eq_zero fun k hk ↦ ?_
        by_cases hαz : α m = 0
        · simp [hαz]
        · have hβz : β k = 0 := by by_contra hc; exact hact ⟨m, hm, k, hk, hαz, hc⟩
          simp [hβz]
    rw [sum_eq_zero fun q _ ↦ by rw [sum_eq_zero fun χ _ ↦ by rw [hzero χ, norm_zero], mul_zero]]
    positivity

private lemma composite_shell_bilinear_le {N A B M_min M_star : ℕ}
    (hA1 : 1 ≤ A) (hAB : A ≤ B) (hB2A : B ≤ 2 * A) (hMmin : 1 ≤ M_min)
    (α β : ℕ → ℂ) {B_α B_β : ℝ} (hBα_nn : 0 ≤ B_α) (hBβ_nn : 0 ≤ B_β)
    (hα_supp : ∀ m, m ≤ M_min ∨ M_star < m → α m = 0) (hβ_supp : ∀ k, M_star < k → β k = 0)
    (hα_l2 : ∀ M : ℕ, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖α m‖ ^ 2) ≤ B_α * M)
    (hβ_l2 : ∀ K : ℕ, 1 ≤ K → (∑ k ∈ Icc 1 K, ‖β k‖ ^ 2) ≤ B_β * K) :
    (∑ q ∈ Icc A B, ((q.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖∑ m ∈ Icc 1 N, ∑ k ∈ (Icc 1 N).filter (fun k ↦ m * k ≤ N),
          α m * β k * χ ((m * k : ℕ) : ZMod q)‖) ≤
      64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) * (((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2) *
        Real.sqrt (B_α * B_β) *
        ((N : ℝ) / A + 2 * Real.sqrt ((N : ℝ) * M_star) + (B : ℝ) * Real.sqrt N) := by
  let L_N : ℕ := Nat.log 2 N + 1
  let blk (q i j : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
    ‖hyperbolicBilinearSum α β (2 ^ i * M_min) (2 ^ i * M_min)
      (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N χ‖
  let BlockBound : ℝ := 64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) * Real.sqrt (B_α * B_β) *
    ((N : ℝ) / A + 2 * Real.sqrt ((N : ℝ) * M_star) + (B : ℝ) * Real.sqrt N)
  calc _ ≤ ∑ q ∈ Icc A B, ((q.totient : ℝ)⁻¹) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
            ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1), blk q i j χ :=
        sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (sum_le_sum fun χ _ ↦ norm_sum_bilinear_le_sum_hyperbolicBilinearSum hMmin α β
            (fun m hm ↦ hα_supp m (Or.inl hm)) χ) (by positivity)
    _ = ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1),
          ∑ q ∈ Icc A B, ((q.totient : ℝ)⁻¹) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive, blk q i j χ := by
        have h1 : ∀ q ∈ Icc A B, ((q.totient : ℝ)⁻¹) *
            (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
              ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1), blk q i j χ) =
            ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1), ((q.totient : ℝ)⁻¹) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
                blk q i j χ := fun q _ ↦ by
          rw [sum_comm]
          simp_rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive),
            mul_sum]
        rw [sum_congr rfl h1, sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ _ ∈ range L_N, ∑ _ ∈ range (L_N + 1), BlockBound :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
          composite_dyadicBlock_bilinear_le hA1 hAB hB2A hMmin α β hBα_nn hBβ_nn
            (fun m hm ↦ hα_supp m (Or.inr hm)) hβ_supp hα_l2 hβ_l2 i j
    _ = (L_N : ℝ) * (((L_N + 1 : ℕ) : ℝ) * BlockBound) := by
        simp [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by
        have hLN_le : (L_N : ℝ) ≤ ((Nat.log 2 N + 2 : ℕ) : ℝ) := by
          dsimp [L_N]; push_cast; linarith
        have hLN1_eq : ((L_N + 1 : ℕ) : ℝ) = ((Nat.log 2 N + 2 : ℕ) : ℝ) := rfl
        rw [hLN1_eq]
        have hsq : (L_N : ℝ) * ((Nat.log 2 N + 2 : ℕ) : ℝ) ≤ ((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hLN_le (Nat.cast_nonneg _)
        have hBB : 0 ≤ BlockBound := by dsimp [BlockBound]; positivity
        calc (L_N : ℝ) * (((Nat.log 2 N + 2 : ℕ) : ℝ) * BlockBound)
            = ((L_N : ℝ) * ((Nat.log 2 N + 2 : ℕ) : ℝ)) * BlockBound := by ring
          _ ≤ ((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2 * BlockBound := mul_le_mul_of_nonneg_right hsq hBB
          _ = _ := by dsimp [BlockBound]; ring

private lemma vaughan_shell_cutoff_bounds {Z : ℝ} (hZ : 3 ≤ Z) {A B : ℕ}
    (hA2 : 2 ≤ A) (hAB : A ≤ B) (hB2A : B ≤ 2 * A) (hB_sqrt : (B : ℝ) ≤ Real.sqrt Z) :
    ∃ U : ℕ, 1 ≤ U ∧ (U : ℝ) ≤ 2 * Z ^ (1 / 3 : ℝ) ∧
      (B : ℝ) * (U : ℝ) * Real.sqrt B ≤ 8 * Z ^ (5 / 6 : ℝ) ∧
      ((max (U ^ 2) (⌊Z⌋₊ / U) : ℕ) : ℝ) ≤ 4 * Z ∧
      Real.sqrt ((⌊Z⌋₊ : ℝ) * (max (U ^ 2) (⌊Z⌋₊ / U) : ℕ)) ≤
        2 * Z ^ (5 / 6 : ℝ) + (A : ℝ) * Real.sqrt Z := by
  let w : ℝ := Z ^ (1 / 6 : ℝ)
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hw_pos : 0 < w := by linarith
  have hw2 : w ^ 2 = Z ^ (1 / 3 : ℝ) := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hw5 : w ^ 5 = Z ^ (5 / 6 : ℝ) := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hw6 : w ^ 6 = Z := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hw6_nn : 0 ≤ w ^ 6 := by positivity
  have hNZ : (⌊Z⌋₊ : ℝ) ≤ Z := Nat.floor_le (by linarith)
  have hB2A_r : (B : ℝ) ≤ 2 * A := by exact_mod_cast hB2A
  have hsqrtB_le : Real.sqrt B ≤ 2 * Real.sqrt A := by
    calc Real.sqrt B ≤ Real.sqrt (2 * (A : ℝ)) := Real.sqrt_le_sqrt hB2A_r
      _ = Real.sqrt 2 * Real.sqrt A := Real.sqrt_mul zero_le_two _
      _ ≤ 2 * Real.sqrt A := mul_le_mul_of_nonneg_right
          (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
  by_cases hA_low : (A : ℝ) ≤ w ^ 2
  · let U : ℕ := ⌊w ^ 2⌋₊ + 1
    have hU_ge1 : (1 : ℝ) ≤ U := Nat.one_le_cast.mpr (Nat.succ_pos _)
    have hU_gt : w ^ 2 < U := by dsimp [U]; push_cast; exact Nat.lt_floor_add_one _
    have hU_le : (U : ℝ) ≤ 2 * w ^ 2 := by
      dsimp [U]; push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ w ^ 2), one_le_pow₀ hw1 (n := 2)]
    refine ⟨U, Nat.succ_pos _, hw2 ▸ hU_le, ?_, ?_, ?_⟩
    · have hsqrtA : Real.sqrt A ≤ w := by
        calc Real.sqrt A ≤ Real.sqrt (w ^ 2) := Real.sqrt_le_sqrt hA_low
          _ = w := Real.sqrt_sq hw_pos.le
      rw [← hw5]
      calc (B : ℝ) * U * Real.sqrt B ≤ (2 * w ^ 2) * (2 * w ^ 2) * (2 * w) :=
            mul_le_mul (mul_le_mul (hB2A_r.trans (by linarith)) hU_le
              (Nat.cast_nonneg _) (by positivity))
              (hsqrtB_le.trans (by linarith)) (Real.sqrt_nonneg _) (by positivity)
        _ = 8 * w ^ 5 := by ring
    · rw [Nat.cast_max, max_le_iff]
      have hdiv_le_Z : ((⌊Z⌋₊ / U : ℕ) : ℝ) ≤ 4 * Z := by
        calc ((⌊Z⌋₊ / U : ℕ) : ℝ) ≤ (⌊Z⌋₊ : ℝ) / U := Nat.cast_div_le
          _ ≤ (⌊Z⌋₊ : ℝ) := div_le_self (Nat.cast_nonneg _) hU_ge1
          _ ≤ Z := hNZ
          _ ≤ 4 * Z := by linarith
      refine ⟨?_, hdiv_le_Z⟩
      rw [← hw6]
      have : ((U ^ 2 : ℕ) : ℝ) ≤ 4 * w ^ 4 := by push_cast; nlinarith
      linarith [pow_le_pow_right₀ hw1 (by decide : 4 ≤ 6)]
    · have hMs : ((max (U ^ 2) (⌊Z⌋₊ / U) : ℕ) : ℝ) ≤ 4 * w ^ 4 := by
        rw [Nat.cast_max, max_le_iff]
        refine ⟨by push_cast; nlinarith, ?_⟩
        have hdiv : (⌊Z⌋₊ : ℝ) / U ≤ w ^ 4 := (div_le_iff₀ (by positivity)).mpr
          (by linarith [hNZ, hw6, mul_le_mul_of_nonneg_left hU_gt.le (by positivity : 0 ≤ w ^ 4)])
        exact (Nat.cast_div_le.trans hdiv).trans (by linarith [show 0 ≤ w ^ 4 by positivity])
      rw [← hw5]
      have hsq : Real.sqrt ((⌊Z⌋₊ : ℝ) * (max (U ^ 2) (⌊Z⌋₊ / U) : ℕ)) ≤ 2 * w ^ 5 := by
        calc Real.sqrt ((⌊Z⌋₊ : ℝ) * (max (U ^ 2) (⌊Z⌋₊ / U) : ℕ))
            ≤ Real.sqrt ((2 * w ^ 5) ^ 2) := Real.sqrt_le_sqrt
              ((mul_le_mul (hNZ.trans_eq hw6.symm) hMs (Nat.cast_nonneg _)
                (by positivity)).trans_eq (by ring))
          _ = 2 * w ^ 5 := Real.sqrt_sq (by positivity)
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (Real.sqrt_nonneg Z)]
  · push Not at hA_low
    let U : ℕ := ⌊Z / (A : ℝ) ^ 2⌋₊ + 1
    have hU_ge1 : (1 : ℝ) ≤ U := Nat.one_le_cast.mpr (Nat.succ_pos _)
    have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr (by omega)
    have hA_le_sqrt : (A : ℝ) ≤ Real.sqrt Z := (Nat.cast_le.mpr hAB).trans hB_sqrt
    have hZA2_ge1 : 1 ≤ Z / (A : ℝ) ^ 2 := (one_le_div (by positivity)).mpr
      ((pow_le_pow_left₀ hA_pos.le hA_le_sqrt 2).trans_eq (Real.sq_sqrt (by linarith)))
    have hU_gt : Z / (A : ℝ) ^ 2 < U := by dsimp [U]; push_cast; exact Nat.lt_floor_add_one _
    have hU_le_ZA2 : (U : ℝ) ≤ 2 * (Z / (A : ℝ) ^ 2) := by
      dsimp [U]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ Z / (A : ℝ) ^ 2)]
    have hZA2_lt : Z / (A : ℝ) ^ 2 < w ^ 2 := (div_lt_iff₀ (by positivity)).mpr
      (by rw [← hw6]; nlinarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hA_low
        (by positivity) (by decide : 2 ≠ 0)) (by positivity : 0 < w ^ 2)])
    have hU_le_w2 : (U : ℝ) ≤ 2 * w ^ 2 := by linarith
    refine ⟨U, Nat.succ_pos _, hw2 ▸ hU_le_w2, ?_, ?_, ?_⟩
    · have hsqrtA_gt : w < Real.sqrt A := by
        rw [← Real.sqrt_sq hw_pos.le]; exact Real.sqrt_lt_sqrt (by positivity) hA_low
      rw [← hw5]
      have h1 : (B : ℝ) * U * Real.sqrt B ≤ 8 * w ^ 6 / Real.sqrt A := by
        calc (B : ℝ) * U * Real.sqrt B
            ≤ (2 * A) * (2 * (Z / (A : ℝ) ^ 2)) * (2 * Real.sqrt A) :=
              mul_le_mul (mul_le_mul hB2A_r hU_le_ZA2 (Nat.cast_nonneg _) (by positivity))
                hsqrtB_le (Real.sqrt_nonneg _) (by positivity)
          _ = 8 * w ^ 6 * (Real.sqrt A / (A : ℝ)) := by rw [← hw6]; field_simp; ring
          _ = 8 * w ^ 6 / Real.sqrt A := by
              nth_rw 2 [← Real.mul_self_sqrt hA_pos.le]
              field_simp [(Real.sqrt_pos.mpr hA_pos).ne']
      exact h1.trans ((div_le_iff₀ (Real.sqrt_pos.mpr hA_pos)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_left hsqrtA_gt.le (by positivity : 0 ≤ 8 * w ^ 5)]))
    · rw [Nat.cast_max, max_le_iff]
      have hdiv_le_Z : ((⌊Z⌋₊ / U : ℕ) : ℝ) ≤ 4 * Z := by
        calc ((⌊Z⌋₊ / U : ℕ) : ℝ) ≤ (⌊Z⌋₊ : ℝ) / U := Nat.cast_div_le
          _ ≤ (⌊Z⌋₊ : ℝ) := div_le_self (Nat.cast_nonneg _) hU_ge1
          _ ≤ Z := hNZ
          _ ≤ 4 * Z := by linarith
      refine ⟨?_, hdiv_le_Z⟩
      rw [← hw6]
      have : ((U ^ 2 : ℕ) : ℝ) ≤ 4 * w ^ 4 := by push_cast; nlinarith
      linarith [pow_le_pow_right₀ hw1 (by decide : 4 ≤ 6)]
    · rw [Nat.cast_max]
      rcases le_total ((U ^ 2 : ℕ) : ℝ) ((⌊Z⌋₊ / U : ℕ) : ℝ) with hmax | hmax
      · rw [max_eq_right hmax]
        have hdiv : ((⌊Z⌋₊ / U : ℕ) : ℝ) ≤ (A : ℝ) ^ 2 := by
          refine Nat.cast_div_le.trans ((div_le_iff₀ (by positivity)).mpr ?_)
          have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (A : ℝ) ^ 2)).mp hU_gt
          linarith
        have hsq : Real.sqrt ((⌊Z⌋₊ : ℝ) * ((⌊Z⌋₊ / U : ℕ) : ℝ)) ≤ (A : ℝ) * Real.sqrt Z := by
          calc Real.sqrt ((⌊Z⌋₊ : ℝ) * ((⌊Z⌋₊ / U : ℕ) : ℝ))
              ≤ Real.sqrt (Z * (A : ℝ) ^ 2) := Real.sqrt_le_sqrt
                (mul_le_mul hNZ hdiv (Nat.cast_nonneg _) (by linarith))
            _ = (A : ℝ) * Real.sqrt Z := by
                rw [mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA_pos.le]
        linarith [Real.rpow_nonneg (by linarith : 0 ≤ Z) (5 / 6 : ℝ)]
      · rw [max_eq_left hmax, ← hw5]
        have hU2 : ((U ^ 2 : ℕ) : ℝ) ≤ 4 * w ^ 4 := by push_cast; nlinarith
        have hsq : Real.sqrt ((⌊Z⌋₊ : ℝ) * ((U ^ 2 : ℕ) : ℝ)) ≤ 2 * w ^ 5 := by
          calc Real.sqrt ((⌊Z⌋₊ : ℝ) * ((U ^ 2 : ℕ) : ℝ))
              ≤ Real.sqrt ((2 * w ^ 5) ^ 2) := Real.sqrt_le_sqrt
                ((mul_le_mul (hNZ.trans_eq hw6.symm) hU2 (Nat.cast_nonneg _)
                  (by positivity)).trans_eq (by ring))
            _ = 2 * w ^ 5 := Real.sqrt_sq (by positivity)
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (Real.sqrt_nonneg Z)]

private lemma norm_vaughanTypeISum_composite_le {d : ℕ} (hd2 : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) {N U : ℕ} {Z : ℝ}
    (hZ : 3 ≤ Z) (hNZ : (N : ℝ) ≤ Z) (hdZ : (d : ℝ) ≤ Z) :
    ‖vaughanTypeISum U U N χ‖ ≤ 4 * (U : ℝ) * Real.sqrt d * (Real.log Z) ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hlogZ1 : 1 ≤ Real.log Z :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hZ)
  have h1logd : 1 + Real.log d ≤ 2 * Real.log Z := by
    have : Real.log d ≤ Real.log Z := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hdZ
    linarith
  have hlogN_Z : Real.log N ≤ Real.log Z := by
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · simp; linarith
    · exact Real.log_le_log (Nat.cast_pos.mpr hN_pos) hNZ
  rw [vaughanTypeISum_def]
  have hb1 : ‖∑ a ∈ Icc 1 (min N U), ((moebius a : ℤ) : ℂ) * χ (a : ZMod d) *
      ∑ m ∈ Icc 1 (N / a), (Real.log m : ℂ) * χ (m : ZMod d)‖ ≤
      2 * (U : ℝ) * Real.sqrt d * (Real.log Z) ^ 2 := by
    calc _ ≤ ∑ _a ∈ Icc 1 (min N U), (2 * Real.sqrt d * (Real.log Z) ^ 2) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ ?_)
          rw [norm_mul, norm_mul, Complex.norm_intCast]
          have hcoef : ‖(moebius a : ℝ)‖ * ‖χ (a : ZMod d)‖ ≤ 1 :=
            (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
              (by rw [Real.norm_eq_abs, ← Int.cast_abs]; exact_mod_cast abs_moebius_le_one)
          have hinner : ‖∑ m ∈ Icc 1 (N / a), (Real.log m : ℂ) * χ (m : ZMod d)‖ ≤
              2 * Real.sqrt d * (Real.log Z) ^ 2 := by
            rcases Nat.eq_zero_or_pos (N / a) with h0 | hpos
            · rw [h0]
              simp only [Order.lt_one_iff, Icc_eq_empty_of_lt, natCast_log, sum_empty, norm_zero]
              positivity
            · have hpv := hprim.norm_sum_Icc_log_mul_le_polyaVinogradov hd2
                (Y := ((N / a : ℕ) : ℝ)) (Nat.one_le_cast.mpr hpos)
              rw [Nat.floor_natCast] at hpv
              have hlog_na : Real.log (N / a : ℕ) ≤ Real.log Z :=
                (Real.log_le_log (Nat.cast_pos.mpr hpos)
                  (Nat.cast_le.mpr (Nat.div_le_self N a))).trans hlogN_Z
              calc _ ≤ Real.sqrt d * (1 + Real.log d) * Real.log (N / a : ℕ) := hpv
                _ ≤ Real.sqrt d * (2 * Real.log Z) * Real.log Z :=
                    mul_le_mul (mul_le_mul_of_nonneg_left h1logd (Real.sqrt_nonneg _)) hlog_na
                      (Real.log_natCast_nonneg _) (by positivity)
                _ = 2 * Real.sqrt d * (Real.log Z) ^ 2 := by ring
          exact (mul_le_mul hcoef hinner (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = ((min N U : ℕ) : ℝ) * (2 * Real.sqrt d * (Real.log Z) ^ 2) := by simp
      _ ≤ 2 * (U : ℝ) * Real.sqrt d * (Real.log Z) ^ 2 :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right N U))
            (by positivity)).trans_eq (by ring)
  have hb2 : ‖∑ b ∈ Icc 1 (min N U),
      (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d) *
        ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)‖ ≤
      2 * (U : ℝ) * Real.sqrt d * (Real.log Z) ^ 2 := by
    calc _ ≤ ∑ _b ∈ Icc 1 (min N U), (2 * Real.sqrt d * (Real.log Z) ^ 2) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun b hb ↦ ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hb_log : |vaughanWeightA (U : ℝ) (U : ℝ) b| ≤ Real.log Z :=
            (abs_vaughanWeightA_le_log_nat (U : ℝ) (U : ℝ) b).trans
              ((Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hb).1)
                (Nat.cast_le.mpr ((mem_Icc.mp hb).2.trans (min_le_left _ _)))).trans hlogN_Z)
          have hcoef : |vaughanWeightA (U : ℝ) (U : ℝ) b| * ‖χ (b : ZMod d)‖ ≤ Real.log Z :=
            (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans hb_log
          have hbij : (∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)) =
              ∑ n ∈ Ioc (0 : ℤ) ((N / b : ℕ) : ℤ), χ n :=
            sum_nbij (fun m : ℕ ↦ (m : ℤ))
              (fun m hm ↦ mem_Ioc.mpr ⟨by exact_mod_cast (mem_Icc.mp hm).1,
                by exact_mod_cast (mem_Icc.mp hm).2⟩)
              (fun _ _ _ _ h ↦ Int.ofNat.inj h)
              (fun n hn ↦ ⟨n.toNat, mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega,
                by have := (mem_Ioc.mp hn).2; simp only [Int.toNat_le]; omega⟩,
                Int.toNat_of_nonneg (by have := (mem_Ioc.mp hn).1; omega)⟩)
              (fun _ _ ↦ by simp)
          have hpv : ‖∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)‖ ≤
              2 * Real.sqrt d * Real.log Z := by
            rw [hbij]
            exact (hprim.norm_sum_Ioc_le_polyaVinogradov hd2 0 ((N / b : ℕ) : ℤ)).trans
              ((mul_le_mul_of_nonneg_left h1logd (Real.sqrt_nonneg _)).trans_eq (by ring))
          exact (mul_le_mul hcoef hpv (norm_nonneg _) (by positivity)).trans_eq (by ring)
      _ = ((min N U : ℕ) : ℝ) * (2 * Real.sqrt d * (Real.log Z) ^ 2) := by simp
      _ ≤ 2 * (U : ℝ) * Real.sqrt d * (Real.log Z) ^ 2 :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right N U))
            (by positivity)).trans_eq (by ring)
  exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

private lemma nat_log_two_le_two_mul_log_aux {Z : ℝ} {K : ℕ} (hZ : 3 ≤ Z) (hKZ : (K : ℝ) ≤ Z) :
    (Nat.log 2 K : ℝ) ≤ 2 * Real.log Z := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · have : 0 < Real.log Z := Real.log_pos (by linarith)
    simp only [Nat.log_zero_right, Nat.cast_zero]; positivity
  have hpow : (2 : ℝ) ^ Nat.log 2 K ≤ Z := by
    have h1 : ((2 ^ Nat.log 2 K : ℕ) : ℝ) ≤ K := Nat.cast_le.mpr (Nat.pow_log_le_self 2 hK_pos.ne')
    rw [Nat.cast_pow, Nat.cast_ofNat] at h1; exact h1.trans hKZ
  have hlp := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlp; nlinarith

private lemma composite_shell_vaughan_le {Z : ℝ} (hZ : 3 ≤ Z) {D₁ D₂ A B : ℕ}
    (hD₁ : 1 ≤ D₁) (hA2 : 2 ≤ A) (hD₁A : D₁ ≤ A) (hAB : A ≤ B) (hB2A : B ≤ 2 * A)
    (hBD₂ : B ≤ D₂) (hB_sqrt : (B : ℝ) ≤ Real.sqrt Z) :
    (∑ d ∈ Icc A B, ((d.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
        ‖Chebyshev.psiTwist χ Z‖) ≤
      (2 ^ 20 : ℝ) * (Real.log Z) ^ 5 *
        (Z / (D₁ : ℝ) + Z ^ (5 / 6 : ℝ) + (D₂ : ℝ) * Real.sqrt Z) := by
  obtain ⟨U, hU1, _, hBU_sqrt, hMs_4Z, hsqrt_NMs⟩ :=
    vaughan_shell_cutoff_bounds hZ hA2 hAB hB2A hB_sqrt
  let N : ℕ := ⌊Z⌋₊
  have hN1 : 1 ≤ N := by have : 3 ≤ N := Nat.le_floor hZ; omega
  have hNZ : (N : ℝ) ≤ Z := Nat.floor_le (by linarith)
  have hlogZ1 : 1 ≤ Real.log Z :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hZ)
  have hlogN_Z : Real.log N ≤ Real.log Z := Real.log_le_log (Nat.cast_pos.mpr hN1) hNZ
  let M_star : ℕ := max (U ^ 2) (N / U)
  let lgZ : ℝ := Real.log Z
  let Core : ℝ := Z / (D₁ : ℝ) + Z ^ (5 / 6 : ℝ) + (D₂ : ℝ) * Real.sqrt Z
  have hCore_nn : 0 ≤ Core := by dsimp [Core]; positivity
  -- Short pieces (terms 1 + 2 of Vaughan)
  have hshort : (∑ d ∈ Icc A B, ((d.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
        (‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖ +
          ‖vaughanTypeISum U U N χ‖)) ≤ 40 * lgZ ^ 5 * Core := by
    have hcard_AB : ((Icc A B).card : ℝ) ≤ B := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : B + 1 - A ≤ B)
    have hper_d : ∀ d ∈ Icc A B, ((d.totient : ℝ)⁻¹) *
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          (‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖ +
            ‖vaughanTypeISum U U N χ‖)) ≤ 5 * (U : ℝ) * Real.sqrt B * lgZ ^ 2 := by
      intro d hd
      rcases mem_Icc.mp hd with ⟨hdA, hdB⟩
      have hd2 : 2 ≤ d := hA2.trans hdA
      have : NeZero d := ⟨by omega⟩
      have htot_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
      have hcard_prim : (((univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive).card : ℝ) ≤
          d.totient := by
        have h1 := card_filter_le (univ : Finset (DirichletCharacter ℂ d)) IsPrimitive
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at h1
        exact_mod_cast h1
      have hchi : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          ‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖ +
            ‖vaughanTypeISum U U N χ‖ ≤ 5 * (U : ℝ) * Real.sqrt B * lgZ ^ 2 := fun χ hχ ↦ by
        have hS1 : ‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
            (U : ℝ) * Real.sqrt B * lgZ ^ 2 := by
          have h1 : ‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
              (U : ℝ) * lgZ := by
            calc _ ≤ ∑ _n ∈ Icc 1 (min N U), lgZ :=
                  (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ by
                    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
                    exact (mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)).trans
                      (vonMangoldt_le_log.trans
                        ((Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
                          (Nat.cast_le.mpr ((mem_Icc.mp hn).2.trans (min_le_left _ _)))).trans
                          hlogN_Z)))
              _ = ((min N U : ℕ) : ℝ) * lgZ := by simp
              _ ≤ (U : ℝ) * lgZ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right N U))
                  (by positivity)
          have hsqB1 : 1 ≤ Real.sqrt B := by
            rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg B)]; norm_num; omega
          have hL12 : lgZ ≤ lgZ ^ 2 := le_self_pow₀ hlogZ1 two_ne_zero
          calc ‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖
              ≤ (U : ℝ) * lgZ := h1
            _ = ((U : ℝ) * 1) * lgZ := by ring
            _ ≤ ((U : ℝ) * Real.sqrt B) * lgZ ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hsqB1 (Nat.cast_nonneg U)) hL12
                  (by positivity) (by positivity)
        have hdZ : (d : ℝ) ≤ Z := ((Nat.cast_le.mpr hdB).trans hB_sqrt).trans
          (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
        have hS2 : ‖vaughanTypeISum U U N χ‖ ≤ 4 * (U : ℝ) * Real.sqrt B * lgZ ^ 2 :=
          (norm_vaughanTypeISum_composite_le hd2 (mem_filter.mp hχ).2 hZ hNZ hdZ).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (Nat.cast_le.mpr hdB)) (by positivity)) (by positivity))
        linarith
      have hns := sum_le_card_nsmul _ _ _ hchi
      rw [nsmul_eq_mul] at hns
      exact (mul_le_mul_of_nonneg_left (hns.trans (mul_le_mul_of_nonneg_right hcard_prim
        (by positivity))) (by positivity)).trans_eq (inv_mul_cancel_left₀ htot_pos.ne' _)
    have hns_d := sum_le_card_nsmul _ _ _ hper_d
    rw [nsmul_eq_mul] at hns_d
    have hZ56_Core : Z ^ (5 / 6 : ℝ) ≤ Core := by
      dsimp [Core]; linarith [show 0 ≤ Z / D₁ by positivity,
        show 0 ≤ (D₂ : ℝ) * Real.sqrt Z by positivity]
    have hL25 : lgZ ^ 2 ≤ lgZ ^ 5 := pow_le_pow_right₀ hlogZ1 (by decide)
    calc _ ≤ (B : ℝ) * (5 * (U : ℝ) * Real.sqrt B * lgZ ^ 2) :=
          hns_d.trans (mul_le_mul_of_nonneg_right hcard_AB (by positivity))
      _ = 5 * ((B : ℝ) * U * Real.sqrt B) * lgZ ^ 2 := by ring
      _ ≤ 5 * (8 * Z ^ (5 / 6 : ℝ)) * lgZ ^ 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBU_sqrt (by norm_num)) hL25
            (by positivity) (by positivity)
      _ ≤ 40 * lgZ ^ 5 * Core := by
          have := mul_le_mul_of_nonneg_left hZ56_Core (by positivity : 0 ≤ 40 * lgZ ^ 5)
          linarith
  -- Log-product and core scale bounds for Long Type I and Type II
  have hlog_prod3 : ((Nat.log 2 M_star + 2 : ℕ) : ℝ) * (((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2) ≤
      96 * lgZ ^ 3 := by
    have h1 : ((Nat.log 2 N + 2 : ℕ) : ℝ) ≤ 4 * lgZ := by
      push_cast; linarith [nat_log_two_le_two_mul_log_aux hZ hNZ]
    have h2 : ((Nat.log 2 M_star + 2 : ℕ) : ℝ) ≤ 6 * lgZ := by
      rcases Nat.eq_zero_or_pos M_star with h0 | hpos
      · simp [h0]; linarith
      have hpow : (2 : ℝ) ^ Nat.log 2 M_star ≤ 4 * Z :=
        (by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne' :
          (2 ^ Nat.log 2 M_star : ℝ) ≤ M_star).trans hMs_4Z
      have hlp := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith),
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlp
      push_cast at hlp ⊢; nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
    have hsq : ((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2 ≤ 16 * lgZ ^ 2 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans_eq (by ring)
    exact (mul_le_mul h2 hsq (by positivity) (by positivity)).trans_eq (by ring)
  have hcore_shell :
      (N : ℝ) / A + 2 * Real.sqrt ((N : ℝ) * M_star) + (B : ℝ) * Real.sqrt N ≤ 4 * Core := by
    have h1 : (N : ℝ) / A ≤ Z / D₁ :=
      (div_le_div_of_nonneg_right hNZ (Nat.cast_nonneg A)).trans
        (div_le_div_of_nonneg_left (by linarith) (Nat.cast_pos.mpr hD₁) (Nat.cast_le.mpr hD₁A))
    have h2 : (B : ℝ) * Real.sqrt N ≤ (D₂ : ℝ) * Real.sqrt Z :=
      mul_le_mul (Nat.cast_le.mpr hBD₂) (Real.sqrt_le_sqrt hNZ) (Real.sqrt_nonneg _)
        (Nat.cast_nonneg _)
    have h3 : (A : ℝ) * Real.sqrt Z ≤ (D₂ : ℝ) * Real.sqrt Z :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hAB.trans hBD₂)) (Real.sqrt_nonneg _)
    have h4 : Real.sqrt ((N : ℝ) * M_star) ≤ 2 * Z ^ (5 / 6 : ℝ) + (A : ℝ) * Real.sqrt Z :=
      hsqrt_NMs
    dsimp [Core]
    linarith [h1, h2, h3, h4, show 0 ≤ Z / D₁ by positivity,
      show 0 ≤ Z ^ (5 / 6 : ℝ) by positivity, show 0 ≤ (D₂ : ℝ) * Real.sqrt Z by positivity]
  -- Long Type I
  let α₃ : ℕ → ℂ := fun b ↦
    if U < b ∧ b ≤ min N (U ^ 2) then (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) else 0
  let β₃ : ℕ → ℂ := fun m ↦ if 1 ≤ m ∧ m ≤ N / U then 1 else 0
  have hS3 : (∑ d ∈ Icc A B, ((d.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
        ‖∑ b ∈ Ioc U (min N (U ^ 2)),
          (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d) *
            ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)‖) ≤ 24576 * lgZ ^ 5 * Core := by
    have hS3_eq : ∀ {d : ℕ} (χ : DirichletCharacter ℂ d),
        (∑ b ∈ Ioc U (min N (U ^ 2)),
          (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d) *
            ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)) =
        ∑ b ∈ Icc 1 N, ∑ m ∈ (Icc 1 N).filter (fun m ↦ b * m ≤ N),
          α₃ b * β₃ m * χ ((b * m : ℕ) : ZMod d) := fun {d} χ ↦ by
      have hdom : Ioc U (min N (U ^ 2)) = (Icc 1 N).filter (fun b ↦ U < b ∧ b ≤ min N (U ^ 2)) := by
        ext b; simp only [mem_Ioc, mem_filter, mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨by omega, h2.trans (min_le_left _ _)⟩, h1, h2⟩,
          fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [hdom, sum_filter]
      refine sum_congr rfl fun b _ ↦ ?_
      by_cases hb_c : U < b ∧ b ≤ min N (U ^ 2)
      · simp only [hb_c, and_self, ↓reduceIte]
        have hb_pos : 0 < b := by omega
        have hm_dom : Icc 1 (N / b) = (Icc 1 N).filter (fun m ↦ b * m ≤ N) := by
          ext m; simp only [mem_Icc, mem_filter, Nat.le_div_iff_mul_le hb_pos, mul_comm m b]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (Nat.le_mul_of_pos_left m hb_pos).trans h2⟩, h2⟩,
            fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        rw [hm_dom, Finset.mul_sum]
        refine sum_congr rfl fun m hm ↦ ?_
        rcases mem_filter.mp hm with ⟨hmI, hbm⟩
        have hm_divU : m ≤ N / U := (Nat.le_div_iff_mul_le hU1).mpr
          (mul_comm m U ▸ (Nat.mul_le_mul_right m hb_c.1.le).trans hbm)
        simp only [α₃, β₃, hb_c, and_self, ↓reduceIte, (mem_Icc.mp hmI).1, hm_divU,
          Nat.cast_mul, map_mul]; ring
      · simp only [hb_c, ↓reduceIte]; symm
        exact Finset.sum_eq_zero fun m _ ↦ by
          dsimp only [α₃]; rw [ite_eq_right_iff.mpr fun h ↦ (hb_c h).elim, zero_mul, zero_mul]
    simp_rw [hS3_eq]
    have hα3_l2 : ∀ M, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖α₃ m‖ ^ 2) ≤ lgZ ^ 2 * M := fun M _ ↦ by
      calc _ ≤ ∑ _m ∈ Icc 1 M, lgZ ^ 2 := sum_le_sum fun m _ ↦ by
            dsimp [α₃]; split_ifs with hc
            · rw [Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _)
                ((abs_vaughanWeightA_le_log_nat (U : ℝ) (U : ℝ) m).trans
                  ((Real.log_le_log (Nat.cast_pos.mpr (by omega))
                    (Nat.cast_le.mpr (hc.2.trans (min_le_left _ _)))).trans hlogN_Z)) 2
            · rw [norm_zero, zero_pow two_ne_zero]; positivity
        _ = lgZ ^ 2 * M := by simp [mul_comm]
    have hβ3_l2 : ∀ K, 1 ≤ K → (∑ k ∈ Icc 1 K, ‖β₃ k‖ ^ 2) ≤ 1 * (K : ℝ) := fun K _ ↦ by
      calc _ ≤ ∑ _k ∈ Icc 1 K, (1 : ℝ) := sum_le_sum fun k _ ↦ by dsimp [β₃]; split_ifs <;> simp
        _ = 1 * (K : ℝ) := by simp
    refine (composite_shell_bilinear_le (by omega) hAB hB2A hU1 α₃ β₃ (by positivity) (by norm_num)
      (fun b hb ↦ by
        simp only [α₃, ite_eq_right_iff]; rintro ⟨h1, h2⟩
        have hle_ms : b ≤ M_star := (h2.trans (min_le_right _ _)).trans (le_max_left _ _)
        rcases hb with hb1 | hb2
        · exact absurd (hb1.trans_lt h1) (lt_irrefl _)
        · exact absurd (hle_ms.trans_lt hb2) (lt_irrefl _))
      (fun m hm ↦ by
        simp only [β₃, ite_eq_right_iff]; rintro ⟨_, hm_div⟩
        exact absurd ((hm_div.trans (le_max_right (U ^ 2) (N / U))).trans_lt hm) (lt_irrefl _))
      hα3_l2 hβ3_l2).trans ?_
    rw [mul_one, Real.sqrt_sq (by positivity : 0 ≤ lgZ)]
    have hstep1 : 64 * (((Nat.log 2 M_star + 2 : ℕ) : ℝ) * (((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2)) *
        lgZ ≤ 6144 * lgZ ^ 4 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_prod3 (by norm_num))
        (by positivity)).trans_eq (by ring)
    rw [mul_assoc (64 : ℝ)]
    refine (mul_le_mul hstep1 hcore_shell (by positivity) (by positivity)).trans ?_
    have hL45 : lgZ ^ 4 ≤ lgZ ^ 5 := pow_le_pow_right₀ hlogZ1 (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hL45 hCore_nn]
  -- Long Type II (using Chebyshev.psi_le_const_mul_self to keep lgZ^5!)
  let α₄ : ℕ → ℂ := fun m ↦ if U < m ∧ m ≤ N / U then (vaughanWeightB (U : ℝ) m : ℂ) else 0
  let β₄ : ℕ → ℂ := fun r ↦ if U < r ∧ r ≤ N / U then (vonMangoldt r : ℂ) else 0
  have hS4 : (∑ d ∈ Icc A B, ((d.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
        ‖∑ m ∈ Ioc U N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
          (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)‖) ≤
      319488 * lgZ ^ 5 * Core := by
    have hS4_eq : ∀ {d : ℕ} (χ : DirichletCharacter ℂ d),
        (∑ m ∈ Ioc U N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
          (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) =
        ∑ m ∈ Icc 1 N, ∑ r ∈ (Icc 1 N).filter (fun r ↦ m * r ≤ N),
          α₄ m * β₄ r * χ ((m * r : ℕ) : ZMod d) := fun {d} χ ↦ by
      have hm_dom : Ioc U N = (Icc 1 N).filter (fun m ↦ U < m) := by
        ext m; simp only [mem_Ioc, mem_filter, mem_Icc]; omega
      nth_rw 1 [hm_dom]; rw [sum_filter]
      refine sum_congr rfl fun m _ ↦ ?_
      by_cases hmU : U < m
      · simp only [hmU, ↓reduceIte]
        have hr_dom : (Ioc U N).filter (fun r ↦ m * r ≤ N) =
            (Icc 1 N).filter (fun r ↦ m * r ≤ N ∧ U < r) := by
          ext r; simp only [mem_filter, mem_Ioc, mem_Icc]; omega
        rw [hr_dom, ← filter_filter, sum_filter]
        refine sum_congr rfl fun r hr ↦ ?_
        have hmr : m * r ≤ N := (mem_filter.mp hr).2
        by_cases hrU : U < r
        · have hm_div : m ≤ N / U :=
            (Nat.le_div_iff_mul_le hU1).mpr ((Nat.mul_le_mul_left m hrU.le).trans hmr)
          have hr_div : r ≤ N / U := (Nat.le_div_iff_mul_le hU1).mpr
            (mul_comm r U ▸ (Nat.mul_le_mul_right r hmU.le).trans hmr)
          simp [α₄, β₄, hmU, hrU, hm_div, hr_div]
        · simp [β₄, hrU]
      · simp only [hmU, ↓reduceIte]; symm; exact sum_eq_zero fun _ _ ↦ by simp [α₄, hmU]
    simp_rw [hS4_eq]
    have h1log2N : 1 + Real.log (2 * (N : ℝ)) ≤ 3 * lgZ := by
      rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
      linarith [Real.log_two_lt_d9]
    have hα4_le_N : ∀ M, 1 ≤ M → M ≤ N → (∑ m ∈ Icc 1 M, ‖α₄ m‖ ^ 2) ≤ 27 * lgZ ^ 3 * M :=
      fun M hM1 hMN ↦ by
        calc (∑ m ∈ Icc 1 M, ‖α₄ m‖ ^ 2)
            ≤ ∑ m ∈ Icc 1 M, (m.divisors.card : ℝ) ^ 2 := sum_le_sum fun m _ ↦ by
                dsimp [α₄]; split_ifs
                · rw [Complex.norm_real, Real.norm_eq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    (abs_vaughanWeightB_le_card_divisors (U : ℝ) m) 2
                · simp
          _ ≤ (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) ^ 3 :=
              Nat.sum_Icc_card_divisors_sq_le_two_mul hM1
          _ ≤ (M : ℝ) * (3 * lgZ) ^ 3 := by
              refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 3) (Nat.cast_nonneg _)
              · linarith [Real.log_nonneg (x := 2 * (M : ℝ))
                  (by exact_mod_cast (by omega : 1 ≤ 2 * M))]
              · exact (add_le_add_right (Real.log_le_log (by positivity)
                  (by exact_mod_cast Nat.mul_le_mul_left 2 hMN)) 1).trans h1log2N
          _ = 27 * lgZ ^ 3 * M := by ring
    have hα4_l2 : ∀ M, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖α₄ m‖ ^ 2) ≤ 27 * lgZ ^ 3 * M :=
      fun M hM1 ↦ by
        by_cases hMN : M ≤ N
        · exact hα4_le_N M hM1 hMN
        · rw [← sum_subset (Icc_subset_Icc_right (not_le.mp hMN).le) fun m hm1 hm2 ↦ by
            have h1 : ¬ m ≤ N / U := not_le.mpr ((Nat.div_le_self N U).trans_lt
              (by simp only [mem_Icc] at hm1 hm2; omega))
            simp [α₄, h1]]
          exact (hα4_le_N N hN1 le_rfl).trans
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (not_le.mp hMN).le) (by positivity))
    have hβ4_le_N : ∀ K, 1 ≤ K → K ≤ N → (∑ k ∈ Icc 1 K, ‖β₄ k‖ ^ 2) ≤ 6 * lgZ * K :=
      fun K _ hKN ↦ by
        have hlog4 : Real.log 4 + 4 ≤ 6 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
          push_cast; linarith [Real.log_two_lt_d9]
        calc (∑ k ∈ Icc 1 K, ‖β₄ k‖ ^ 2)
            ≤ ∑ k ∈ Icc 1 K, vonMangoldt k * lgZ := sum_le_sum fun k hk ↦ by
                dsimp [β₄]; split_ifs
                · rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, sq]
                  exact mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans
                    ((Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hk).1)
                      (Nat.cast_le.mpr ((mem_Icc.mp hk).2.trans hKN))).trans hlogN_Z))
                    vonMangoldt_nonneg
                · rw [norm_zero, zero_pow two_ne_zero]; positivity
          _ = Chebyshev.psi (K : ℝ) * lgZ := by
              rw [← sum_mul, Chebyshev.psi, Nat.floor_natCast,
                show Icc 1 K = Ioc 0 K by ext k; simp [mem_Icc, mem_Ioc]; omega]
          _ ≤ (6 * (K : ℝ)) * lgZ := mul_le_mul_of_nonneg_right
              ((Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg K)).trans
                (mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg K))) (by positivity)
          _ = 6 * lgZ * K := by ring
    have hβ4_l2 : ∀ K, 1 ≤ K → (∑ k ∈ Icc 1 K, ‖β₄ k‖ ^ 2) ≤ 6 * lgZ * K := fun K hK1 ↦ by
      by_cases hKN : K ≤ N
      · exact hβ4_le_N K hK1 hKN
      · rw [← sum_subset (Icc_subset_Icc_right (not_le.mp hKN).le) fun k hk1 hk2 ↦ by
          have h1 : ¬ k ≤ N / U := not_le.mpr ((Nat.div_le_self N U).trans_lt
            (by simp only [mem_Icc] at hk1 hk2; omega))
          simp [β₄, h1]]
        exact (hβ4_le_N N hN1 le_rfl).trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (not_le.mp hKN).le) (by positivity))
    refine (composite_shell_bilinear_le (by omega) hAB hB2A hU1 α₄ β₄ (by positivity)
      (by positivity)
      (fun m hm ↦ by
        simp only [α₄, ite_eq_right_iff]; rintro ⟨hm_gt, hm_div⟩
        rcases hm with hm1 | hm2
        · exact absurd (hm1.trans_lt hm_gt) (lt_irrefl _)
        · exact absurd ((hm_div.trans (le_max_right (U ^ 2) (N / U))).trans_lt hm2) (lt_irrefl _))
      (fun r hr ↦ by
        simp only [β₄, ite_eq_right_iff]; rintro ⟨_, hr_div⟩
        exact absurd ((hr_div.trans (le_max_right (U ^ 2) (N / U))).trans_lt hr) (lt_irrefl _))
      hα4_l2 hβ4_l2).trans ?_
    have hsqrt_162 : Real.sqrt (27 * lgZ ^ 3 * (6 * lgZ)) ≤ 13 * lgZ ^ 2 := by
      calc Real.sqrt (27 * lgZ ^ 3 * (6 * lgZ))
          ≤ Real.sqrt ((13 * lgZ ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (lgZ ^ 2)])
        _ = 13 * lgZ ^ 2 := Real.sqrt_sq (by positivity)
    rw [mul_assoc (64 : ℝ)]
    have hstep1 : 64 * (((Nat.log 2 M_star + 2 : ℕ) : ℝ) * (((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2)) *
        Real.sqrt (27 * lgZ ^ 3 * (6 * lgZ)) ≤ 79872 * lgZ ^ 5 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hlog_prod3 (by norm_num)) hsqrt_162
        (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul hstep1 hcore_shell (by positivity) (by positivity)).trans_eq (by ring)
  -- Assemble all 4 Vaughan pieces on `Icc A B`
  have hvaughan_pt : ∀ d ∈ Icc A B, ((d.totient : ℝ)⁻¹) *
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
        ‖Chebyshev.psiTwist χ Z‖) ≤
      ((d.totient : ℝ)⁻¹) *
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          (‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖ +
            ‖vaughanTypeISum U U N χ‖)) +
      ((d.totient : ℝ)⁻¹) *
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          ‖∑ b ∈ Ioc U (min N (U ^ 2)),
            (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d) *
              ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)‖) +
      ((d.totient : ℝ)⁻¹) *
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          ‖∑ m ∈ Ioc U N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
            (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)‖) := by
    intro d _
    rw [← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ ↦ ?_) (by positivity)
    have hpsi_eq : Chebyshev.psiTwist χ Z =
        ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod d) := by
      rw [Chebyshev.psiTwist_def,
        show Ioc 0 N = Icc 1 N by ext n; simp [mem_Ioc, mem_Icc]; omega]
    rw [hpsi_eq, vonMangoldt_sum_eq_vaughan U U N χ, show U * U = U ^ 2 by ring]
    exact (norm_add_le _ _).trans (add_le_add_left
      ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
  have hsum_all := sum_le_sum hvaughan_pt
  rw [sum_add_distrib, sum_add_distrib] at hsum_all
  refine (hsum_all.trans (add_le_add (add_le_add hshort hS3) hS4)).trans ?_
  have hL5_nn : 0 ≤ lgZ ^ 5 * Core := by positivity
  linarith [mul_le_mul_of_nonneg_right
    (by norm_num : (40 + 24576 + 319488 : ℝ) ≤ 2 ^ 20) hL5_nn]

private lemma composite_large_moduli_psiTwist_le {Z : ℝ} (hZ : 3 ≤ Z) {D_hi D₂ : ℕ}
    (hDhi_gt : Real.sqrt Z < D_hi) (hDhi_le : D_hi ≤ D₂) :
    (∑ d ∈ Icc D_hi D₂, ((d.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
        ‖Chebyshev.psiTwist χ Z‖) ≤
      24 * (D₂ : ℝ) * Real.sqrt Z * Real.log Z := by
  have hDhi1 : 1 ≤ D_hi := by
    by_contra h0; have hd0 : D_hi = 0 := by omega
    rw [hd0, Nat.cast_zero] at hDhi_gt; linarith [Real.sqrt_nonneg Z]
  let N : ℕ := ⌊Z⌋₊
  have hNZ : (N : ℝ) ≤ Z := Nat.floor_le (by linarith)
  have hlogZ1 : 1 ≤ Real.log Z :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hZ)
  have hΛ_l2 : (∑ k ∈ Ioc 0 N, ‖(vonMangoldt k : ℂ)‖ ^ 2) ≤ 6 * Z * Real.log Z := by
    have hlog4 : Real.log 4 + 4 ≤ 6 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_lt_d9]
    calc (∑ k ∈ Ioc 0 N, ‖(vonMangoldt k : ℂ)‖ ^ 2)
        ≤ ∑ k ∈ Ioc 0 N, vonMangoldt k * Real.log Z := sum_le_sum fun k hk ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, sq]
            exact mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans
              (Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hk).1)
                ((Nat.cast_le.mpr (mem_Ioc.mp hk).2).trans hNZ))) vonMangoldt_nonneg
      _ = Chebyshev.psi Z * Real.log Z := by rw [← sum_mul, Chebyshev.psi]
      _ ≤ (6 * Z) * Real.log Z := mul_le_mul_of_nonneg_right
          ((Chebyshev.psi_le_const_mul_self (by linarith)).trans
            (mul_le_mul_of_nonneg_right hlog4 (by linarith))) (by positivity)
      _ = 6 * Z * Real.log Z := by ring
  have hshell : ∀ {A B : ℕ}, D_hi ≤ A → A ≤ B → B + 1 ≤ 2 * A →
      (∑ d ∈ Icc A B, ((d.totient : ℝ)⁻¹) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          ‖Chebyshev.psiTwist χ Z‖) ≤ 12 * (A : ℝ) * Real.sqrt Z * Real.log Z := by
    intro A B hDA hAB hB2A
    have hA1 : 1 ≤ A := hDhi1.trans hDA
    have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr hA1
    let S := (Icc A B).sigma (fun d ↦ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive)
    let u : (d : ℕ) × DirichletCharacter ℂ d → ℝ := fun p ↦ (Real.sqrt ((p.1 : ℝ) * p.1.totient))⁻¹
    let v : (d : ℕ) × DirichletCharacter ℂ d → ℝ := fun p ↦
      Real.sqrt ((p.1 : ℝ) / p.1.totient) * ‖Chebyshev.psiTwist p.2 Z‖
    have hrew : (∑ d ∈ Icc A B, ((d.totient : ℝ)⁻¹) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          ‖Chebyshev.psiTwist χ Z‖) = ∑ p ∈ S, u p * v p := by
      dsimp [S]; rw [sum_sigma]
      refine sum_congr rfl fun d hd ↦ ?_
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (hA1.trans (mem_Icc.mp hd).1)
      have htot_pos : (0 : ℝ) < d.totient :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (hA1.trans (mem_Icc.mp hd).1))
      rw [mul_sum]
      refine sum_congr rfl fun χ _ ↦ ?_
      dsimp [u, v]
      rw [Real.sqrt_mul hd_pos.le, Real.sqrt_div hd_pos.le, mul_inv]
      have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      have hst : Real.sqrt d.totient ≠ 0 := (Real.sqrt_pos.mpr htot_pos).ne'
      have hsq : Real.sqrt d.totient ^ 2 = d.totient := Real.sq_sqrt htot_pos.le
      field_simp [hsd, hst]; rw [hsq]; ring
    have hu_sq : (∑ p ∈ S, u p ^ 2) ≤ 1 := by
      dsimp [S, u]; rw [sum_sigma]
      calc (∑ d ∈ Icc A B, ∑ _χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
            ((Real.sqrt ((d : ℝ) * d.totient))⁻¹) ^ 2)
          ≤ ∑ d ∈ Icc A B, (d : ℝ)⁻¹ := sum_le_sum fun d hd ↦ by
              have hd1 : 1 ≤ d := hA1.trans (mem_Icc.mp hd).1
              have : NeZero d := ⟨by omega⟩
              have htot_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
              have hcard :
                  (((univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive).card : ℝ) ≤
                    d.totient := by
                have h1 := card_filter_le (univ : Finset (DirichletCharacter ℂ d)) IsPrimitive
                rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
                  DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at h1
                exact_mod_cast h1
              rw [sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt (by positivity), mul_inv]
              exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
                (by field_simp [htot_pos.ne'])
        _ ≤ ∑ _d ∈ Icc A B, (A : ℝ)⁻¹ := sum_le_sum fun d hd ↦
              inv_anti₀ hA_pos (Nat.cast_le.mpr (mem_Icc.mp hd).1)
        _ ≤ 1 := by
            rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
            exact (div_le_one hA_pos).mpr (by exact_mod_cast (by omega : B + 1 - A ≤ A))
    have hv_sq : (∑ p ∈ S, v p ^ 2) ≤ (12 * (A : ℝ) * Real.sqrt Z * Real.log Z) ^ 2 := by
      dsimp [S, v]; rw [sum_sigma]
      have hls : (∑ d ∈ Icc A B, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          (Real.sqrt ((d : ℝ) / d.totient) * ‖Chebyshev.psiTwist χ Z‖) ^ 2) ≤
          4 * ((B : ℝ) ^ 2 + (N - 0 : ℕ)) * ∑ k ∈ Ioc 0 N, ‖(vonMangoldt k : ℂ)‖ ^ 2 := by
        calc _ = ∑ d ∈ Icc A B, ((d : ℝ) / d.totient) *
                ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
                  ‖∑ k ∈ Ioc 0 N, (vonMangoldt k : ℂ) * χ (k : ZMod d)‖ ^ 2 :=
              sum_congr rfl fun d _ ↦ by
                rw [mul_sum]
                exact sum_congr rfl fun χ _ ↦ by
                  rw [mul_pow, Real.sq_sqrt (by positivity), Chebyshev.psiTwist_def]
          _ ≤ ∑ d ∈ Icc 1 B, ((d : ℝ) / d.totient) *
                ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
                  ‖∑ k ∈ Ioc 0 N, (vonMangoldt k : ℂ) * χ (k : ZMod d)‖ ^ 2 :=
              sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left hA1) fun _ _ _ ↦
                mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ ≤ _ := largeSieve_Ioc_four_mul_le (hA1.trans hAB) 0 N (fun k ↦ (vonMangoldt k : ℂ))
      have hZA2 : Z ≤ (A : ℝ) ^ 2 := by
        have hlt : Real.sqrt Z < A := hDhi_gt.trans_le (Nat.cast_le.mpr hDA)
        exact (Real.sq_sqrt (by linarith)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg Z)
          hlt.le 2)
      have hBN_5A2 : (B : ℝ) ^ 2 + (N - 0 : ℕ) ≤ 5 * (A : ℝ) ^ 2 := by
        have hB_le : (B : ℝ) ≤ 2 * A := by exact_mod_cast (by omega : B ≤ 2 * A)
        have hB2 : (B : ℝ) ^ 2 ≤ 4 * (A : ℝ) ^ 2 :=
          (pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le 2).trans_eq (by ring)
        rw [Nat.sub_zero]; linarith [hNZ, hZA2]
      calc _ ≤ 4 * (5 * (A : ℝ) ^ 2) * (6 * Z * Real.log Z) :=
            hls.trans (mul_le_mul (by linarith) hΛ_l2 (sum_nonneg fun _ _ ↦ sq_nonneg _)
              (by positivity))
        _ = 120 * (A : ℝ) ^ 2 * Z * Real.log Z := by ring
        _ ≤ 144 * (A : ℝ) ^ 2 * Z * (Real.log Z) ^ 2 := by
            have h12 : Real.log Z ≤ (Real.log Z) ^ 2 := le_self_pow₀ hlogZ1 two_ne_zero
            calc 120 * (A : ℝ) ^ 2 * Z * Real.log Z
                ≤ 120 * (A : ℝ) ^ 2 * Z * (Real.log Z) ^ 2 :=
                  mul_le_mul_of_nonneg_left h12 (by positivity)
              _ ≤ 144 * (A : ℝ) ^ 2 * Z * (Real.log Z) ^ 2 := by
                  have : 0 ≤ (A : ℝ) ^ 2 * Z * (Real.log Z) ^ 2 := by positivity
                  linarith
        _ = (12 * (A : ℝ) * Real.sqrt Z * Real.log Z) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hcs : (∑ p ∈ S, u p * v p) ≤
        Real.sqrt (∑ p ∈ S, u p ^ 2) * Real.sqrt (∑ p ∈ S, v p ^ 2) := by
      rw [← Real.sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq S u v)
    rw [hrew]
    calc (∑ p ∈ S, u p * v p)
        ≤ Real.sqrt 1 * Real.sqrt ((12 * (A : ℝ) * Real.sqrt Z * Real.log Z) ^ 2) :=
          hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hu_sq) (Real.sqrt_le_sqrt hv_sq)
            (Real.sqrt_nonneg _) (by positivity))
      _ = 12 * (A : ℝ) * Real.sqrt Z * Real.log Z := by
          rw [Real.sqrt_one, one_mul, Real.sqrt_sq (by positivity)]
  let L_hi : ℕ := Nat.log 2 (D₂ / D_hi)
  have hdiv_pos : 0 < D₂ / D_hi := Nat.div_pos hDhi_le hDhi1
  have h2L_le : 2 ^ L_hi * D_hi ≤ D₂ :=
    (Nat.mul_le_mul_right D_hi (Nat.pow_log_le_self 2 hdiv_pos.ne')).trans
      (Nat.div_mul_le_self D₂ D_hi)
  have hcov : Icc D_hi D₂ ⊆ (range (L_hi + 1)).biUnion
      (fun r ↦ Icc (2 ^ r * D_hi) (min D₂ (2 ^ (r + 1) * D_hi - 1))) := by
    intro d hd
    rcases mem_Icc.mp hd with ⟨hd_lo, hd_hi⟩
    let r : ℕ := Nat.log 2 (d / D_hi)
    have hr_le : r ≤ L_hi := Nat.log_mono_right (Nat.div_le_div_right hd_hi)
    have hd_div_pos : 0 < d / D_hi := Nat.div_pos hd_lo hDhi1
    have hlo : 2 ^ r * D_hi ≤ d :=
      (Nat.mul_le_mul_right D_hi (Nat.pow_log_le_self 2 hd_div_pos.ne')).trans
        (Nat.div_mul_le_self d D_hi)
    have hhi : d ≤ 2 ^ (r + 1) * D_hi - 1 := by
      have hlt : d / D_hi < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self one_lt_two _
      have hlt_d : d < (d / D_hi + 1) * D_hi := by
        have := Nat.div_add_mod d D_hi; have := Nat.mod_lt d hDhi1; nlinarith
      have hle_mul : (d / D_hi + 1) * D_hi ≤ 2 ^ (r + 1) * D_hi :=
        Nat.mul_le_mul_right D_hi hlt
      omega
    exact mem_biUnion.mpr ⟨r, mem_range.mpr (Nat.lt_succ_of_le hr_le),
      mem_Icc.mpr ⟨hlo, le_min hd_hi hhi⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(range (L_hi + 1)))
      (fun r ↦ Icc (2 ^ r * D_hi) (min D₂ (2 ^ (r + 1) * D_hi - 1))) := by
    intro r₁ _ r₂ _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine disjoint_left.mpr fun d h1 h2 ↦ ?_
      have hle1 := (mem_Icc.mp h1).2.trans (min_le_right _ _)
      have hle2 := (Nat.mul_le_mul_right D_hi
        (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_of_lt hlt))).trans (mem_Icc.mp h2).1
      rw [Nat.succ_eq_add_one] at hle2
      have : 0 < 2 ^ (r₁ + 1) * D_hi := Nat.mul_pos (pow_pos Nat.two_pos _) hDhi1; omega
    · refine disjoint_left.mpr fun d h1 h2 ↦ ?_
      have hle2 := (mem_Icc.mp h2).2.trans (min_le_right _ _)
      have hle1 := (Nat.mul_le_mul_right D_hi
        (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_of_lt hgt))).trans (mem_Icc.mp h1).1
      rw [Nat.succ_eq_add_one] at hle1
      have : 0 < 2 ^ (r₂ + 1) * D_hi := Nat.mul_pos (pow_pos Nat.two_pos _) hDhi1; omega
  have hgeom_nat : (∑ r ∈ range (L_hi + 1), (2 : ℝ) ^ r) ≤ 2 * (2 : ℝ) ^ L_hi := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L_hi by positivity,
      show (2 : ℝ) ^ (L_hi + 1) = 2 * (2 : ℝ) ^ L_hi by ring]
  calc _ ≤ ∑ r ∈ range (L_hi + 1),
          ∑ d ∈ Icc (2 ^ r * D_hi) (min D₂ (2 ^ (r + 1) * D_hi - 1)),
            ((d.totient : ℝ)⁻¹) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
                ‖Chebyshev.psiTwist χ Z‖ :=
        (sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦
          mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq
          (sum_biUnion hdisj)
    _ ≤ ∑ r ∈ range (L_hi + 1), 12 * ((2 : ℝ) ^ r * D_hi) * Real.sqrt Z * Real.log Z := by
        refine sum_le_sum fun r _ ↦ ?_
        by_cases hemp : min D₂ (2 ^ (r + 1) * D_hi - 1) < 2 ^ r * D_hi
        · rw [Icc_eq_empty_of_lt hemp, sum_empty]; positivity
        · refine (hshell (Nat.le_mul_of_pos_left D_hi (pow_pos Nat.two_pos r)) (not_lt.mp hemp)
            ?_).trans_eq (by push_cast; ring)
          have h1 : min D₂ (2 ^ (r + 1) * D_hi - 1) + 1 ≤ 2 ^ (r + 1) * D_hi := by
            have := min_le_right D₂ (2 ^ (r + 1) * D_hi - 1)
            have hpos : 0 < 2 ^ (r + 1) * D_hi := Nat.mul_pos (pow_pos Nat.two_pos _) hDhi1
            omega
          exact h1.trans_eq (by ring)
    _ = 12 * ((∑ r ∈ range (L_hi + 1), (2 : ℝ) ^ r) * D_hi) * Real.sqrt Z * Real.log Z := by
        simp only [mul_sum, sum_mul]
    _ ≤ 12 * (2 * (D₂ : ℝ)) * Real.sqrt Z * Real.log Z := by
        have h1 : (∑ r ∈ range (L_hi + 1), (2 : ℝ) ^ r) * D_hi ≤ 2 * (D₂ : ℝ) := by
          calc (∑ r ∈ range (L_hi + 1), (2 : ℝ) ^ r) * D_hi
              ≤ (2 * (2 : ℝ) ^ L_hi) * D_hi :=
                  mul_le_mul_of_nonneg_right hgeom_nat (Nat.cast_nonneg _)
            _ = 2 * (((2 ^ L_hi * D_hi : ℕ) : ℝ)) := by push_cast; ring
            _ ≤ 2 * (D₂ : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h2L_le) zero_le_two
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by norm_num)) (Real.sqrt_nonneg Z)) (by positivity)
    _ = 24 * (D₂ : ℝ) * Real.sqrt Z * Real.log Z := by ring

/-- **Composite-modulus Vaughan mean-value theorem for primitive twisted Chebyshev sums.**
There exists an absolute constant $C_{\mathrm{BV}} > 0$ such that for all integers
$1 \le D_1 \le D_2$ and real $Z \ge 3$,
$\sum_{d=D_1}^{D_2} \varphi(d)^{-1} \sum_{\chi\text{ prim mod }d} \|\psi(Z, \chi)\|
  \le C_{\mathrm{BV}} (\log Z)^6 (Z / D_1 + Z^{5/6} + D_2 \sqrt{Z})$. -/
theorem exists_sum_composite_primitive_psiTwist_le :
    ∃ C_BV : ℝ, 0 < C_BV ∧ ∀ {D₁ D₂ : ℕ}, 1 ≤ D₁ → D₁ ≤ D₂ → ∀ {Z : ℝ}, 3 ≤ Z →
      (∑ d ∈ Finset.Icc D₁ D₂, ((d.totient : ℝ)⁻¹) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          ‖Chebyshev.psiTwist χ Z‖) ≤
        C_BV * (Real.log Z) ^ 6 *
          (Z / (D₁ : ℝ) + Z ^ (5 / 6 : ℝ) + (D₂ : ℝ) * Real.sqrt Z) := by
  refine ⟨3 * 2 ^ 20 + 30, by positivity, fun {D₁ D₂} hD₁ hD₂ {Z} hZ ↦ ?_⟩
  let f (d : ℕ) : ℝ := ((d.totient : ℝ)⁻¹) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
      ‖Chebyshev.psiTwist χ Z‖
  have hf_nn : ∀ d, 0 ≤ f d := fun d ↦
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hlogZ1 : 1 ≤ Real.log Z :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hZ)
  let Core : ℝ := Z / (D₁ : ℝ) + Z ^ (5 / 6 : ℝ) + (D₂ : ℝ) * Real.sqrt Z
  have hCore_nn : 0 ≤ Core := by dsimp [Core]; positivity
  let D_lo : ℕ := max 2 D₁
  let D_mid : ℕ := min D₂ ⌊Real.sqrt Z⌋₊
  let D_hi : ℕ := max D₁ (⌊Real.sqrt Z⌋₊ + 1)
  have hcov_top : Icc D₁ D₂ ⊆
      (if D₁ = 1 then {1} else ∅) ∪ Icc D_lo D_mid ∪ Icc D_hi D₂ := fun d hd ↦ by
    rcases mem_Icc.mp hd with ⟨hd1, hd2⟩
    rcases eq_or_ne d 1 with rfl | hd_ne1
    · have hD1_eq : D₁ = 1 := by omega
      simp [hD1_eq]
    · by_cases hfl : d ≤ ⌊Real.sqrt Z⌋₊
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_Icc.mpr ⟨max_le (by omega) hd1, le_min hd2 hfl⟩))))
      · exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨max_le hd1 (by omega), hd2⟩))
  have hsum_split : (∑ d ∈ Icc D₁ D₂, f d) ≤
      (∑ d ∈ (if D₁ = 1 then {1} else ∅), f d) +
      (∑ d ∈ Icc D_lo D_mid, f d) + (∑ d ∈ Icc D_hi D₂, f d) := by
    have hU := fun (A B : Finset ℕ) ↦ Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
    have hle : ∀ (A B : Finset ℕ), ∑ d ∈ A ∪ B, f d ≤ ∑ d ∈ A, f d + ∑ d ∈ B, f d :=
      fun A B ↦ by linarith [hU A B, show 0 ≤ ∑ d ∈ A ∩ B, f d from sum_nonneg fun d _ ↦ hf_nn d]
    calc (∑ d ∈ Icc D₁ D₂, f d)
        ≤ ∑ d ∈ ((if D₁ = 1 then {1} else ∅) ∪ Icc D_lo D_mid) ∪ Icc D_hi D₂, f d :=
          sum_le_sum_of_subset_of_nonneg hcov_top fun d _ _ ↦ hf_nn d
      _ ≤ (∑ d ∈ (if D₁ = 1 then {1} else ∅) ∪ Icc D_lo D_mid, f d) +
            ∑ d ∈ Icc D_hi D₂, f d := hle _ _
      _ ≤ ((∑ d ∈ (if D₁ = 1 then {1} else ∅), f d) +
            (∑ d ∈ Icc D_lo D_mid, f d)) + (∑ d ∈ Icc D_hi D₂, f d) :=
          add_le_add (hle _ _) le_rfl
  have hp0 : (∑ d ∈ (if D₁ = 1 then {1} else ∅), f d) ≤ 6 * (Real.log Z) ^ 6 * Core := by
    split_ifs with h1
    · subst h1
      rw [sum_singleton]
      have hu1 : (univ : Finset (DirichletCharacter ℂ 1)).filter IsPrimitive = {1} := by
        ext χ
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim χ 1,
          fun h ↦ h ▸ DirichletCharacter.isPrimitive_one_level_one⟩
      have hlog4 : Real.log 4 + 4 ≤ 6 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        push_cast; linarith [Real.log_two_lt_d9]
      have hf1 : f 1 ≤ 6 * Z := by
        simp only [f, show (1 : ℕ).totient = 1 from Nat.totient_one, Nat.cast_one, inv_one,
          one_mul, hu1, sum_singleton, psiTwist_modOne, Complex.norm_real,
          Real.norm_of_nonneg (Chebyshev.psi_nonneg Z)]
        exact (Chebyshev.psi_le_const_mul_self (by linarith)).trans
          (mul_le_mul_of_nonneg_right hlog4 (by linarith))
      have hZ_Core : Z ≤ Core := by
        dsimp [Core]; rw [Nat.cast_one, div_one]
        linarith [show 0 ≤ Z ^ (5 / 6 : ℝ) by positivity,
          show 0 ≤ (D₂ : ℝ) * Real.sqrt Z by positivity]
      have h1L6 : 1 ≤ (Real.log Z) ^ 6 := one_le_pow₀ hlogZ1
      calc f 1 ≤ 6 * Z := hf1
        _ ≤ 6 * ((Real.log Z) ^ 6 * Core) := mul_le_mul_of_nonneg_left
            ((le_mul_of_one_le_left (by linarith) h1L6).trans
              (mul_le_mul_of_nonneg_left hZ_Core (by positivity))) (by norm_num)
        _ = 6 * (Real.log Z) ^ 6 * Core := by ring
    · rw [sum_empty]; positivity
  have hp1 : (∑ d ∈ Icc D_lo D_mid, f d) ≤ (3 * 2 ^ 20 : ℝ) * (Real.log Z) ^ 6 * Core := by
    by_cases hmid_emp : D_mid < D_lo
    · rw [Icc_eq_empty_of_lt hmid_emp, sum_empty]; positivity
    have hDlo_le : D_lo ≤ D_mid := not_lt.mp hmid_emp
    have hDlo2 : 2 ≤ D_lo := le_max_left _ _
    let L_M : ℕ := Nat.log 2 D_mid + 1
    let sh (r : ℕ) := Icc (2 ^ r * D_lo) (min D_mid (2 ^ (r + 1) * D_lo - 1))
    have hcov_mid : Icc D_lo D_mid ⊆ (range L_M).biUnion sh := fun d hd ↦ by
      rcases mem_Icc.mp hd with ⟨hd_lo, hd_hi⟩
      let r : ℕ := Nat.log 2 (d / D_lo)
      have hr_lt : r < L_M := Nat.lt_succ_of_le
        (Nat.log_mono_right ((Nat.div_le_self d D_lo).trans hd_hi))
      have hpos : 0 < d / D_lo := Nat.div_pos hd_lo (by omega)
      have hlo : 2 ^ r * D_lo ≤ d :=
        (Nat.mul_le_mul_right D_lo (Nat.pow_log_le_self 2 hpos.ne')).trans
          (Nat.div_mul_le_self d D_lo)
      have hhi : d ≤ 2 ^ (r + 1) * D_lo - 1 := by
        have hlt : d / D_lo < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self one_lt_two _
        have hlt_d : d < (d / D_lo + 1) * D_lo := by
          have := Nat.div_add_mod d D_lo; have := Nat.mod_lt d (by omega : 0 < D_lo); nlinarith
        have hmul := Nat.mul_le_mul_right D_lo (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_eq_add_one] at hmul; omega
      exact mem_biUnion.mpr ⟨r, mem_range.mpr hr_lt, mem_Icc.mpr ⟨hlo, le_min hd_hi hhi⟩⟩
    have hdisj_mid : Set.PairwiseDisjoint (↑(range L_M)) sh := fun r₁ _ r₂ _ hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine disjoint_left.mpr fun d h1 h2 ↦ ?_
        have hle1 := (mem_Icc.mp h1).2.trans (min_le_right _ _)
        have hle2 := (Nat.mul_le_mul_right D_lo
          (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_of_lt hlt))).trans (mem_Icc.mp h2).1
        rw [Nat.succ_eq_add_one] at hle2
        have : 0 < 2 ^ (r₁ + 1) * D_lo := Nat.mul_pos (pow_pos Nat.two_pos _) (by omega); omega
      · refine disjoint_left.mpr fun d h1 h2 ↦ ?_
        have hle2 := (mem_Icc.mp h2).2.trans (min_le_right _ _)
        have hle1 := (Nat.mul_le_mul_right D_lo
          (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_of_lt hgt))).trans (mem_Icc.mp h1).1
        rw [Nat.succ_eq_add_one] at hle1
        have : 0 < 2 ^ (r₂ + 1) * D_lo := Nat.mul_pos (pow_pos Nat.two_pos _) (by omega); omega
    have hLM_le : (L_M : ℝ) ≤ 3 * Real.log Z := by
      have hDm_Z : (D_mid : ℝ) ≤ Z :=
        ((Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (Real.sqrt_nonneg Z))).trans
          (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
      dsimp [L_M]; push_cast; linarith [nat_log_two_le_two_mul_log_aux hZ hDm_Z]
    calc (∑ d ∈ Icc D_lo D_mid, f d)
        ≤ ∑ r ∈ range L_M, ∑ d ∈ sh r, f d :=
          (sum_le_sum_of_subset_of_nonneg hcov_mid fun d _ _ ↦ hf_nn d).trans_eq
            (sum_biUnion hdisj_mid)
      _ ≤ ∑ _r ∈ range L_M, ((2 ^ 20 : ℝ) * (Real.log Z) ^ 5 * Core) := by
          refine sum_le_sum fun r _ ↦ ?_
          by_cases hemp : min D_mid (2 ^ (r + 1) * D_lo - 1) < 2 ^ r * D_lo
          · dsimp [sh]; rw [Icc_eq_empty_of_lt hemp, sum_empty]; positivity
          · have hA_ge : D_lo ≤ 2 ^ r * D_lo := Nat.le_mul_of_pos_left _ (pow_pos Nat.two_pos r)
            exact composite_shell_vaughan_le hZ hD₁ (hDlo2.trans hA_ge)
              ((le_max_right 2 D₁).trans hA_ge) (not_lt.mp hemp)
              (by
                have h1 := min_le_right D_mid (2 ^ (r + 1) * D_lo - 1)
                have h2 : 2 ^ (r + 1) * D_lo = 2 * (2 ^ r * D_lo) := by ring
                omega)
              ((min_le_left _ _).trans (min_le_left _ _))
              ((Nat.cast_le.mpr ((min_le_left _ _).trans (min_le_right _ _))).trans
                (Nat.floor_le (Real.sqrt_nonneg Z)))
      _ = (L_M : ℝ) * ((2 ^ 20 : ℝ) * (Real.log Z) ^ 5 * Core) := by simp
      _ ≤ (3 * Real.log Z) * ((2 ^ 20 : ℝ) * (Real.log Z) ^ 5 * Core) :=
          mul_le_mul_of_nonneg_right hLM_le (by positivity)
      _ = (3 * 2 ^ 20 : ℝ) * (Real.log Z) ^ 6 * Core := by ring
  have hp2 : (∑ d ∈ Icc D_hi D₂, f d) ≤ 24 * (Real.log Z) ^ 6 * Core := by
    by_cases hhi_emp : D₂ < D_hi
    · rw [Icc_eq_empty_of_lt hhi_emp, sum_empty]; positivity
    have hDhi_gt : Real.sqrt Z < D_hi := (Nat.lt_floor_add_one (Real.sqrt Z)).trans_le
      (by exact_mod_cast (le_max_right D₁ (⌊Real.sqrt Z⌋₊ + 1)))
    have h1 := composite_large_moduli_psiTwist_le hZ hDhi_gt (not_lt.mp hhi_emp)
    have hD2_Core : (D₂ : ℝ) * Real.sqrt Z ≤ Core := by
      dsimp [Core]; linarith [show 0 ≤ Z / D₁ by positivity,
        show 0 ≤ Z ^ (5 / 6 : ℝ) by positivity]
    have hL16 : Real.log Z ≤ (Real.log Z) ^ 6 := le_self_pow₀ hlogZ1 (by decide)
    exact h1.trans (by
      calc 24 * (D₂ : ℝ) * Real.sqrt Z * Real.log Z
          = 24 * Real.log Z * ((D₂ : ℝ) * Real.sqrt Z) := by ring
        _ ≤ 24 * (Real.log Z) ^ 6 * Core := mul_le_mul
            (mul_le_mul_of_nonneg_left hL16 (by norm_num)) hD2_Core (by positivity)
            (by positivity))
  exact (hsum_split.trans (add_le_add (add_le_add hp0 hp1) hp2)).trans_eq (by ring)

end Chebyshev

