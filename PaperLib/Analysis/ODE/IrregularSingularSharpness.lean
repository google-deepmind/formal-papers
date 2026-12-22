module

public import PaperLib.Analysis.ODE.IrregularSingularExistence

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Boutroux Witnesses and Stokes Obstruction for Rank-One Irregular-Singular ODEs

Explicit nonlinear witnesses and global Stokes sharpness results complementing Wasow's sectorial
existence theorem (`PaperLib.Analysis.ODE.IrregularSingularExistence`) for rank-one
irregular-singular second-order complex ordinary differential equations at $z = \infty$.

## Main declarations

- `ODE.isSuperlinearIrregularRHS_boutroux_cubic`: admissibility of Boutroux-type cubic
  perturbations $c_3 w_0^3 + c_2 w_0^2 + c_1 u w_1 + c_0 u^2 w_0 + d_0 u^2$.
- `ODE.nonlinearIrregularWitnessCoeff`, `ODE.isFormalIrregularSol_nonlinearIrregularWitness`,
  `ODE.exists_holomorphic_nonlinearIrregularWitness`: explicit nonlinear witness for
  $w'' - w = -z^{-1} + w^2$.
- `ODE.eulerIrregularCoeff`, `ODE.isFormalIrregularSol_eulerIrregularCoeff`,
  `ODE.not_isFormalIrregularSol_zero_neg_fst`,
  `ODE.exists_holomorphic_sector_eulerIrregularCoeff`,
  `ODE.not_exists_holomorphic_exterior_eulerIrregularCoeff`: divergent factorial witness for
  $w'' - w = -z^{-1}$ and Stokes sharpness obstruction on punctured exteriors.

## References

* Joshua Holroyd, Nalini Joshi, *On the Perturbed Second Painlevé Equation*, arXiv:2209.01523
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Metric Set
open scoped Topology BigOperators Nat

namespace ODE

/-! ### 1. Boutroux and Nonlinear Quadratic Witnesses -/

/-- Admissibility of Boutroux-type cubic perturbations
$c_3 w_0^3 + c_2 w_0^2 + c_1 u w_1 + c_0 u^2 w_0 + d_0 u^2$. -/
theorem isSuperlinearIrregularRHS_boutroux_cubic (c₃ c₂ c₁ c₀ d₀ : ℂ) :
    IsSuperlinearIrregularRHS (fun p : ℂ × ℂ × ℂ ↦
      c₃ * p.2.1 ^ 3 + c₂ * p.2.1 ^ 2 + c₁ * p.1 * p.2.2 + c₀ * p.1 ^ 2 * p.2.1 +
        d₀ * p.1 ^ 2) := by
  have h1 := (isSuperlinearIrregularRHS_w0_pow (k := 3) (by omega)).const_mul c₃
  have h2 := (isSuperlinearIrregularRHS_w0_pow (k := 2) (by omega)).const_mul c₂
  have h3 : IsSuperlinearIrregularRHS (fun p : ℂ × ℂ × ℂ ↦ c₁ * p.1 * p.2.2) := by
    simpa only [pow_one, mul_assoc] using
      (isSuperlinearIrregularRHS_u_pow_mul_w1 (k := 1) (by omega)).const_mul c₁
  have h4 : IsSuperlinearIrregularRHS (fun p : ℂ × ℂ × ℂ ↦ c₀ * p.1 ^ 2 * p.2.1) := by
    simpa only [mul_assoc] using
      (isSuperlinearIrregularRHS_u_pow_mul_w0 (k := 2) (by omega)).const_mul c₀
  have h5 := (isSuperlinearIrregularRHS_u_pow (k := 2) (by omega)).const_mul d₀
  exact (((h1.add h2).add h3).add h4).add h5

/-- Recursive formal coefficients $(a_n)_{n \ge 0}$ solving $w'' - w = -z^{-1} + w^2$. -/
def nonlinearIrregularWitnessCoeff : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | m + 2 => (m : ℂ) * ((m : ℂ) + 1) * nonlinearIrregularWitnessCoeff m -
      ∑ j ∈ (Finset.Icc 1 (m + 1)).attach,
        nonlinearIrregularWitnessCoeff j.val * nonlinearIrregularWitnessCoeff (m + 2 - j.val)
termination_by n => n
decreasing_by
  · omega
  · have hj := Finset.mem_Icc.mp j.property
    omega
  · have hj := Finset.mem_Icc.mp j.property
    omega

/-- Initial value $a_0 = 0$ for `nonlinearIrregularWitnessCoeff`. -/
@[simp] theorem nonlinearIrregularWitnessCoeff_zero :
    nonlinearIrregularWitnessCoeff 0 = 0 := by
  rw [nonlinearIrregularWitnessCoeff]

/-- Initial value $a_1 = 1$ for `nonlinearIrregularWitnessCoeff`. -/
@[simp] theorem nonlinearIrregularWitnessCoeff_one :
    nonlinearIrregularWitnessCoeff 1 = 1 := by
  rw [nonlinearIrregularWitnessCoeff]

/-- Recurrence relation for `nonlinearIrregularWitnessCoeff (m + 2)`. -/
theorem nonlinearIrregularWitnessCoeff_succ_succ (m : ℕ) :
    nonlinearIrregularWitnessCoeff (m + 2) =
      (m : ℂ) * ((m : ℂ) + 1) * nonlinearIrregularWitnessCoeff m -
        ∑ j ∈ Finset.Icc 1 (m + 1),
          nonlinearIrregularWitnessCoeff j * nonlinearIrregularWitnessCoeff (m + 2 - j) := by
  rw [nonlinearIrregularWitnessCoeff]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (m + 1)) fun j ↦
    nonlinearIrregularWitnessCoeff j * nonlinearIrregularWitnessCoeff (m + 2 - j)

/-- Explicit value $a_2 = -1$ for `nonlinearIrregularWitnessCoeff`. -/
theorem nonlinearIrregularWitnessCoeff_two : nonlinearIrregularWitnessCoeff 2 = -1 := by
  simp [nonlinearIrregularWitnessCoeff_succ_succ]

/-- Explicit value $a_3 = 4$ for `nonlinearIrregularWitnessCoeff`. -/
theorem nonlinearIrregularWitnessCoeff_three : nonlinearIrregularWitnessCoeff 3 = 4 := by
  rw [nonlinearIrregularWitnessCoeff_succ_succ, Finset.sum_Icc_succ_top (by omega),
    Finset.Icc_self, Finset.sum_singleton]
  simp [nonlinearIrregularWitnessCoeff_two]
  ring

/-- The sequence `nonlinearIrregularWitnessCoeff` is a formal irregular-singular solution of
$w'' - w = -z^{-1} + w^2$. -/
theorem isFormalIrregularSol_nonlinearIrregularWitness :
    IsFormalIrregularSol 1 (fun p : ℂ × ℂ × ℂ ↦ -p.1 + p.2.1 ^ 2)
      nonlinearIrregularWitnessCoeff := by
  rw [isFormalIrregularSol_iff]
  refine ⟨nonlinearIrregularWitnessCoeff_zero, fun N hN ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · refine ⟨1, zero_lt_one, 1, zero_le_one, fun z hz ↦ ?_⟩
    simp only [irregularPartialSum_one, irregularPartialSumDeriv2_one, one_pow, mul_zero,
      sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_sub,
      neg_neg, norm_inv, pow_one, one_mul, le_refl]
  · let a := nonlinearIrregularWitnessCoeff
    let S_high := Finset.filter (fun p : ℕ × ℕ ↦ N ≤ p.1 + p.2)
      (Finset.Ico 1 N ×ˢ Finset.Ico 1 N)
    let K_sq : ℝ := ∑ p ∈ S_high, ‖a p.1 * a p.2‖
    let K_d2 : ℝ := ∑ n ∈ Finset.Ico (N - 2) N, (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ‖a n‖
    refine ⟨1, zero_lt_one, K_d2 + K_sq, by positivity, fun z hz ↦ ?_⟩
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz
    let u : ℂ := z⁻¹
    have hu_norm : ‖u‖ ≤ 1 := by
      dsimp only [u]; rw [norm_inv]; exact inv_le_one_of_one_le₀ hz
    have hu_pow : ∀ k : ℕ, N ≤ k → ‖u‖ ^ k ≤ (‖z‖ ^ N)⁻¹ := fun k hk ↦ by
      have h1 : ‖u‖ ^ k ≤ ‖u‖ ^ N := pow_le_pow_of_le_one (norm_nonneg _) hu_norm hk
      simpa only [u, norm_inv, inv_pow] using h1
    have hpow_u : ∀ k : ℕ, (z ^ k)⁻¹ = u ^ k := fun k ↦ by dsimp only [u]; rw [inv_pow]
    have hS_sq : irregularPartialSum a N z ^ 2 =
        (∑ m ∈ Finset.range (N - 2), (∑ j ∈ Finset.Icc 1 (m + 1), a j * a (m + 2 - j)) *
          u ^ (m + 2)) +
        ∑ p ∈ S_high, (a p.1 * a p.2) * u ^ (p.1 + p.2) := by
      rw [sq, irregularPartialSum_apply]
      have hprod : (∑ i ∈ Finset.Ico 1 N, a i * (z ^ i)⁻¹) *
          (∑ j ∈ Finset.Ico 1 N, a j * (z ^ j)⁻¹) =
          ∑ p ∈ Finset.Ico 1 N ×ˢ Finset.Ico 1 N, (a p.1 * a p.2) * u ^ (p.1 + p.2) := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
        dsimp only
        rw [hpow_u i, hpow_u j, pow_add]
        ring
      rw [hprod, ← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 N ×ˢ Finset.Ico 1 N)
        (fun p : ℕ × ℕ ↦ p.1 + p.2 < N)]
      have hhigh : Finset.filter (fun p : ℕ × ℕ ↦ ¬p.1 + p.2 < N)
          (Finset.Ico 1 N ×ˢ Finset.Ico 1 N) = S_high := by
        ext p; simp only [S_high, Finset.mem_filter, not_lt]
      rw [hhigh]
      congr 1
      let S_low := Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < N)
        (Finset.Ico 1 N ×ˢ Finset.Ico 1 N)
      have hmaps : ∀ p ∈ S_low, p.1 + p.2 ∈ Finset.Ico 2 N := fun p hp ↦ by
        simp only [S_low, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hIco : Finset.Ico 2 N = Finset.image (fun m ↦ m + 2) (Finset.range (N - 2)) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h2, hk⟩ ↦ ⟨k - 2, by omega, by omega⟩, fun ⟨m, hm, hk⟩ ↦ by omega⟩
      rw [hIco, Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
      refine sum_congr rfl fun m hm ↦ ?_
      have hmN : m + 2 < N := by simp only [Finset.mem_range] at hm; omega
      have hfib : (∑ p ∈ S_low with p.1 + p.2 = m + 2, (a p.1 * a p.2) * u ^ (p.1 + p.2)) =
          (∑ p ∈ S_low with p.1 + p.2 = m + 2, a p.1 * a p.2) * u ^ (m + 2) := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2]
      rw [hfib]
      congr 1
      symm
      refine Finset.sum_bij (fun j _ ↦ (j, m + 2 - j))
        (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ by injection h) (fun p hp ↦ ?_)
        (fun j _ ↦ rfl)
      · simp only [Finset.mem_Icc] at hj
        simp only [S_low, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩
      · simp only [S_low, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
        refine ⟨p.1, Finset.mem_Icc.mpr ⟨hp.1.1.1.1, by omega⟩, ?_⟩
        exact Prod.ext rfl (by dsimp only; omega)
    have hS2_split : irregularPartialSumDeriv2 a N z =
        (∑ m ∈ Finset.range (N - 2), (m : ℂ) * ((m : ℂ) + 1) * a m * u ^ (m + 2)) +
        ∑ n ∈ Finset.Ico (N - 2) N, (n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * u ^ (n + 2) := by
      rw [irregularPartialSumDeriv2_apply]
      have hadd0 : ∑ n ∈ Finset.Ico 1 N, (n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * (z ^ (n + 2))⁻¹ =
          ∑ n ∈ Finset.Ico 0 N, (n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * u ^ (n + 2) := by
        symm
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N), show (0 : ℕ) + 1 = 1 from rfl]
        have hhead : ((0 : ℕ) : ℂ) * ((0 + 1 : ℕ) : ℂ) * a 0 * u ^ (0 + 2) = 0 := by simp
        rw [hhead, zero_add]
        refine sum_congr rfl fun n _ ↦ by rw [hpow_u (n + 2)]
      rw [hadd0, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (N - 2)) (by omega : N - 2 ≤ N),
        Finset.range_eq_Ico]
      congr 1
      refine sum_congr rfl fun m _ ↦ by push_cast; ring
    have hS_split : irregularPartialSum a N z =
        u + ∑ m ∈ Finset.range (N - 2), a (m + 2) * u ^ (m + 2) := by
      rw [irregularPartialSum_apply, Finset.sum_eq_sum_Ico_succ_bot hN2,
        show (1 : ℕ) + 1 = 2 from rfl]
      have ha1 : a 1 * (z ^ 1)⁻¹ = u := by dsimp only [a, u]; simp
      rw [ha1]
      congr 1
      have hIco : Finset.Ico 2 N = Finset.image (fun m ↦ m + 2) (Finset.range (N - 2)) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h2, hk⟩ ↦ ⟨k - 2, by omega, by omega⟩, fun ⟨m, hm, hk⟩ ↦ by omega⟩
      rw [hIco, Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
      refine sum_congr rfl fun m _ ↦ by rw [hpow_u (m + 2)]
    have hres_eq : irregularPartialSumDeriv2 a N z - 1 ^ 2 * irregularPartialSum a N z -
        (-z⁻¹ + irregularPartialSum a N z ^ 2) =
        (∑ n ∈ Finset.Ico (N - 2) N, (n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * u ^ (n + 2)) -
        ∑ p ∈ S_high, (a p.1 * a p.2) * u ^ (p.1 + p.2) := by
      rw [hS_sq, hS2_split, hS_split, one_pow, one_mul]
      change _ - (u + ∑ m ∈ Finset.range (N - 2), a (m + 2) * u ^ (m + 2)) - (-u + _) = _
      have hcancel : (∑ m ∈ Finset.range (N - 2),
            (m : ℂ) * ((m : ℂ) + 1) * a m * u ^ (m + 2)) -
          (∑ m ∈ Finset.range (N - 2), a (m + 2) * u ^ (m + 2)) -
          (∑ m ∈ Finset.range (N - 2),
            (∑ j ∈ Finset.Icc 1 (m + 1), a j * a (m + 2 - j)) * u ^ (m + 2)) = 0 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hrec := nonlinearIrregularWitnessCoeff_succ_succ m
        change (m : ℂ) * ((m : ℂ) + 1) * a m * u ^ (m + 2) - a (m + 2) * u ^ (m + 2) -
          (∑ j ∈ Finset.Icc 1 (m + 1), a j * a (m + 2 - j)) * u ^ (m + 2) = 0
        rw [show a (m + 2) = (m : ℂ) * ((m : ℂ) + 1) * a m -
          ∑ j ∈ Finset.Icc 1 (m + 1), a j * a (m + 2 - j) from hrec]
        ring
      linear_combination hcancel
    rw [hres_eq]
    have hbd_d2 : ‖∑ n ∈ Finset.Ico (N - 2) N,
        (n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * u ^ (n + 2)‖ ≤ K_d2 * (‖z‖ ^ N)⁻¹ := by
      calc ‖∑ n ∈ Finset.Ico (N - 2) N, (n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * u ^ (n + 2)‖
          ≤ ∑ n ∈ Finset.Ico (N - 2) N,
              ‖(n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * u ^ (n + 2)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ico (N - 2) N,
              (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ‖a n‖ * ‖u‖ ^ (n + 2) :=
            sum_congr rfl fun n _ ↦ by
              simp only [norm_mul, Complex.norm_natCast, norm_pow]
        _ ≤ ∑ n ∈ Finset.Ico (N - 2) N,
              (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ‖a n‖ * (‖z‖ ^ N)⁻¹ := by
            refine sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hu_pow (n + 2) (by simp only [Finset.mem_Ico] at hn; omega)
        _ = K_d2 * (‖z‖ ^ N)⁻¹ := by rw [← sum_mul]
    have hbd_sq : ‖∑ p ∈ S_high, (a p.1 * a p.2) * u ^ (p.1 + p.2)‖ ≤ K_sq * (‖z‖ ^ N)⁻¹ := by
      calc ‖∑ p ∈ S_high, (a p.1 * a p.2) * u ^ (p.1 + p.2)‖
          ≤ ∑ p ∈ S_high, ‖(a p.1 * a p.2) * u ^ (p.1 + p.2)‖ := norm_sum_le _ _
        _ = ∑ p ∈ S_high, ‖a p.1 * a p.2‖ * ‖u‖ ^ (p.1 + p.2) :=
            sum_congr rfl fun p _ ↦ by rw [norm_mul, norm_pow]
        _ ≤ ∑ p ∈ S_high, ‖a p.1 * a p.2‖ * (‖z‖ ^ N)⁻¹ := by
            refine sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact hu_pow (p.1 + p.2) (Finset.mem_filter.mp hp).2
        _ = K_sq * (‖z‖ ^ N)⁻¹ := by rw [← sum_mul]
    calc ‖(∑ n ∈ Finset.Ico (N - 2) N, (n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * u ^ (n + 2)) -
            ∑ p ∈ S_high, (a p.1 * a p.2) * u ^ (p.1 + p.2)‖
        ≤ ‖∑ n ∈ Finset.Ico (N - 2) N, (n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * u ^ (n + 2)‖ +
            ‖∑ p ∈ S_high, (a p.1 * a p.2) * u ^ (p.1 + p.2)‖ := norm_sub_le _ _
      _ ≤ K_d2 * (‖z‖ ^ N)⁻¹ + K_sq * (‖z‖ ^ N)⁻¹ := add_le_add hbd_d2 hbd_sq
      _ = (K_d2 + K_sq) * (‖z‖ ^ N)⁻¹ := by ring

/-- Sectorial holomorphic realization of the formal solution `nonlinearIrregularWitnessCoeff`
of $w'' - w = -z^{-1} + w^2$ on every closed truncated sector of opening strictly less than $\pi$.
-/
theorem exists_holomorphic_nonlinearIrregularWitness (θ₀ : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < Real.pi / 2) :
    ∃ R > (0 : ℝ), ∃ U : Set ℂ, IsOpen U ∧ closedTruncatedSector θ₀ δ R ⊆ U ∧
      (∀ z ∈ U, z ≠ 0) ∧ ∃ w : ℂ → ℂ,
        DifferentiableOn ℂ w U ∧ DifferentiableOn ℂ (deriv w) U ∧
        (∀ z ∈ U, deriv (deriv w) z - w z = -z⁻¹ + w z ^ 2) ∧
        Asymptotics.HasAllOrdersPoincareExpansion
          (Asymptotics.closedSectorAtInfFilter θ₀ δ) (fun n z ↦ (z ^ n)⁻¹)
          w nonlinearIrregularWitnessCoeff ∧
        Asymptotics.HasAllOrdersPoincareExpansion
          (Asymptotics.closedSectorAtInfFilter θ₀ δ) (fun n z ↦ (z ^ n)⁻¹)
          (deriv w) (formalIrregularDerivCoeff nonlinearIrregularWitnessCoeff) := by
  have hF : IsSuperlinearIrregularRHS (fun p : ℂ × ℂ × ℂ ↦ -p.1 + p.2.1 ^ 2) := by
    simpa only [pow_one] using
      (isSuperlinearIrregularRHS_u_pow (k := 1) le_rfl).neg.add
        (isSuperlinearIrregularRHS_w0_pow (k := 2) le_rfl)
  simpa only [one_pow, one_mul] using
    exists_holomorphic_irregularSingularSector one_ne_zero hF
      isFormalIrregularSol_nonlinearIrregularWitness θ₀ hδ0 hδ

/-! ### 2. Divergent Factorial Witness and Stokes Obstruction on Punctured Exteriors -/

/-- Divergent factorial formal solution $(b_n)_{n \ge 0}$ with $b_{2k} = 0$ and
$b_{2k+1} = (2k)!$ for $w''(z) - w(z) = -z^{-1}$. -/
def eulerIrregularCoeff (n : ℕ) : ℂ :=
  if n % 2 = 0 then 0 else ((n - 1).factorial : ℂ)

/-- Explicit formula for `eulerIrregularCoeff`. -/
theorem eulerIrregularCoeff_def (n : ℕ) :
    eulerIrregularCoeff n = if n % 2 = 0 then 0 else ((n - 1).factorial : ℂ) := by rfl

/-- Even-index vanishing $b_{2k} = 0$ for `eulerIrregularCoeff`. -/
@[simp] theorem eulerIrregularCoeff_two_mul (k : ℕ) : eulerIrregularCoeff (2 * k) = 0 := by
  simp [eulerIrregularCoeff]

/-- Odd-index factorial formula $b_{2k + 1} = (2k)!$ for `eulerIrregularCoeff`. -/
@[simp] theorem eulerIrregularCoeff_two_mul_add_one (k : ℕ) :
    eulerIrregularCoeff (2 * k + 1) = ((2 * k).factorial : ℂ) := by
  simp [eulerIrregularCoeff, Nat.add_mod]

/-- Initial value $b_0 = 0$ for `eulerIrregularCoeff`. -/
@[simp] theorem eulerIrregularCoeff_zero : eulerIrregularCoeff 0 = 0 := by
  simpa using eulerIrregularCoeff_two_mul 0

/-- Leading coefficient $b_1 = 1$ for `eulerIrregularCoeff`. -/
@[simp] theorem eulerIrregularCoeff_one : eulerIrregularCoeff 1 = 1 := by
  simpa using eulerIrregularCoeff_two_mul_add_one 0

/-- Second coefficient $b_2 = 0$ for `eulerIrregularCoeff`. -/
@[simp] theorem eulerIrregularCoeff_two : eulerIrregularCoeff 2 = 0 := by
  simpa using eulerIrregularCoeff_two_mul 1

private lemma eulerIrregularCoeff_recurrence (n : ℕ) :
    (n : ℂ) * ((n + 1 : ℕ) : ℂ) * eulerIrregularCoeff n = eulerIrregularCoeff (n + 2) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, show 2 * k + 2 = 2 * (k + 1) by ring,
      eulerIrregularCoeff_two_mul, eulerIrregularCoeff_two_mul, mul_zero]
  · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, eulerIrregularCoeff_two_mul_add_one,
      eulerIrregularCoeff_two_mul_add_one]
    have hfact : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    push_cast [hfact]
    ring

/-- The factorial sequence `eulerIrregularCoeff` is a formal irregular-singular solution of
$w''(z) - w(z) = -z^{-1}$. -/
theorem isFormalIrregularSol_eulerIrregularCoeff :
    IsFormalIrregularSol 1 (fun p : ℂ × ℂ × ℂ ↦ -p.1) eulerIrregularCoeff := by
  rw [isFormalIrregularSol_iff]
  refine ⟨eulerIrregularCoeff_zero, fun N hN ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · refine ⟨1, zero_lt_one, 1, zero_le_one, fun z hz ↦ ?_⟩
    simp only [irregularPartialSum_one, irregularPartialSumDeriv2_one, one_pow, mul_zero,
      sub_zero, sub_neg_eq_add, zero_add, norm_inv, pow_one, one_mul, le_refl]
  · refine ⟨1, zero_lt_one,
      ‖eulerIrregularCoeff N‖ + ‖eulerIrregularCoeff (N + 1)‖, by positivity, fun z hz ↦ ?_⟩
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz
    let f : ℕ → ℂ := fun m ↦ eulerIrregularCoeff m * (z ^ m)⁻¹
    have hS2 : irregularPartialSumDeriv2 eulerIrregularCoeff N z =
        ∑ m ∈ Finset.Ico 3 (N + 2), f m := by
      rw [irregularPartialSumDeriv2_apply, ← Finset.sum_Ico_add' f 1 N 2]
      refine sum_congr rfl fun n _ ↦ ?_
      dsimp only [f]
      rw [← eulerIrregularCoeff_recurrence n]
    have hid : irregularPartialSumDeriv2 eulerIrregularCoeff N z -
        1 ^ 2 * irregularPartialSum eulerIrregularCoeff N z - (-z⁻¹) = f N + f (N + 1) := by
      rw [hS2, irregularPartialSum_apply, one_pow, one_mul]
      have h1 : (∑ m ∈ Finset.Ico 1 (N + 2), f m) =
          (∑ m ∈ Finset.Ico 1 3, f m) + ∑ m ∈ Finset.Ico 3 (N + 2), f m :=
        (Finset.sum_Ico_consecutive f (by omega : 1 ≤ 3) (by omega : 3 ≤ N + 2)).symm
      have h2 : (∑ m ∈ Finset.Ico 1 (N + 2), f m) =
          (∑ m ∈ Finset.Ico 1 N, f m) + ∑ m ∈ Finset.Ico N (N + 2), f m :=
        (Finset.sum_Ico_consecutive f (by omega : 1 ≤ N) (by omega : N ≤ N + 2)).symm
      have h13 : (∑ m ∈ Finset.Ico 1 3, f m) = z⁻¹ := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < 3), show (1 : ℕ) + 1 = 2 from rfl,
          Nat.Ico_succ_singleton]
        simp [f]
      have hN2_sum : (∑ m ∈ Finset.Ico N (N + 2), f m) = f N + f (N + 1) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : N < N + 2),
          show N + 2 = (N + 1) + 1 from rfl, Nat.Ico_succ_singleton]
        simp
      linear_combination h2 - h1 - h13 + hN2_sum
    rw [hid]
    have hfN : ‖f N‖ ≤ ‖eulerIrregularCoeff N‖ * (‖z‖ ^ N)⁻¹ := by
      dsimp only [f]; rw [norm_mul, norm_inv, norm_pow]
    have hfN1 : ‖f (N + 1)‖ ≤ ‖eulerIrregularCoeff (N + 1)‖ * (‖z‖ ^ N)⁻¹ := by
      dsimp only [f]
      rw [norm_mul, norm_inv, norm_pow]
      have hle : (‖z‖ ^ (N + 1))⁻¹ ≤ (‖z‖ ^ N)⁻¹ :=
        inv_anti₀ (pow_pos hz_pos N) (pow_le_pow_right₀ hz (Nat.le_succ N))
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    calc ‖f N + f (N + 1)‖ ≤ ‖f N‖ + ‖f (N + 1)‖ := norm_add_le _ _
      _ ≤ ‖eulerIrregularCoeff N‖ * (‖z‖ ^ N)⁻¹ +
            ‖eulerIrregularCoeff (N + 1)‖ * (‖z‖ ^ N)⁻¹ := add_le_add hfN hfN1
      _ = (‖eulerIrregularCoeff N‖ + ‖eulerIrregularCoeff (N + 1)‖) * (‖z‖ ^ N)⁻¹ := by ring

/-- The identically zero formal sequence is *not* a formal irregular-singular solution of
$w''(z) - w(z) = -z^{-1}$. -/
theorem not_isFormalIrregularSol_zero_neg_fst :
    ¬ IsFormalIrregularSol 1 (fun p : ℂ × ℂ × ℂ ↦ -p.1) 0 := by
  intro h
  obtain ⟨R, hR_pos, K, _, hres⟩ := (isFormalIrregularSol_iff.mp h).2 2 (by omega)
  let x : ℝ := max R (K + 1)
  have hx_pos : 0 < x := lt_of_lt_of_le hR_pos (le_max_left R (K + 1))
  have hnorm : R ≤ ‖(x : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    exact le_max_left R (K + 1)
  have hbd := hres (x : ℂ) hnorm
  have hsum0 : irregularPartialSum (0 : ℕ → ℂ) 2 (x : ℂ) = 0 := by
    simp [irregularPartialSum_apply]
  have hsum2 : irregularPartialSumDeriv2 (0 : ℕ → ℂ) 2 (x : ℂ) = 0 := by
    simp [irregularPartialSumDeriv2_apply]
  rw [hsum0, hsum2, Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at hbd
  simp only [mul_zero, sub_zero, sub_neg_eq_add, zero_add, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hx_pos.le] at hbd
  have hle : x ≤ K := by
    have hmul := mul_le_mul_of_nonneg_left hbd (pow_pos hx_pos 2).le
    have h1 : x ^ 2 * x⁻¹ = x := by field_simp [hx_pos.ne']
    have h2 : x ^ 2 * (K * (x ^ 2)⁻¹) = K := by field_simp [hx_pos.ne']
    linarith
  linarith [le_max_right R (K + 1)]

/-- On every closed truncated sector of opening strictly less than $\pi$, the divergent factorial
series `eulerIrregularCoeff` admits a genuine holomorphic realization solving $w'' - w = -z^{-1}$.
-/
theorem exists_holomorphic_sector_eulerIrregularCoeff (θ₀ : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < Real.pi / 2) :
    ∃ R > (0 : ℝ), ∃ U : Set ℂ, IsOpen U ∧ closedTruncatedSector θ₀ δ R ⊆ U ∧
      (∀ z ∈ U, z ≠ 0) ∧ ∃ w : ℂ → ℂ,
        DifferentiableOn ℂ w U ∧ DifferentiableOn ℂ (deriv w) U ∧
        (∀ z ∈ U, deriv (deriv w) z - w z = -z⁻¹) ∧
        Asymptotics.HasAllOrdersPoincareExpansion
          (Asymptotics.closedSectorAtInfFilter θ₀ δ) (fun n z ↦ (z ^ n)⁻¹)
          w eulerIrregularCoeff ∧
        Asymptotics.HasAllOrdersPoincareExpansion
          (Asymptotics.closedSectorAtInfFilter θ₀ δ) (fun n z ↦ (z ^ n)⁻¹)
          (deriv w) (formalIrregularDerivCoeff eulerIrregularCoeff) := by
  have hF : IsSuperlinearIrregularRHS (fun p : ℂ × ℂ × ℂ ↦ -p.1) := by
    simpa only [pow_one] using (isSuperlinearIrregularRHS_u_pow (k := 1) le_rfl).neg
  simpa only [one_pow, one_mul] using
    exists_holomorphic_irregularSingularSector one_ne_zero hF
      isFormalIrregularSol_eulerIrregularCoeff θ₀ hδ0 hδ

/-- Stokes sharpness: for every $R \in \mathbb{R}$, no function holomorphic on the punctured
exterior $\{z \in \mathbb{C} : |z| > R\}$ admits `eulerIrregularCoeff` as an all-orders
Poincaré asymptotic expansion as $|z| \to +\infty$. -/
theorem not_exists_holomorphic_exterior_eulerIrregularCoeff (R : ℝ) :
    ¬ ∃ w : ℂ → ℂ,
      DifferentiableOn ℂ w {z : ℂ | R < ‖z‖} ∧
      Asymptotics.HasAllOrdersPoincareExpansion
        (Filter.comap norm Filter.atTop)
        (fun n z ↦ (z ^ n)⁻¹) w eulerIrregularCoeff := by
  rintro ⟨w, hw_hol, hw_exp⟩
  let R₁ : ℝ := max R 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hR_le_R₁ : R ≤ R₁ := le_max_left R 1
  let g : ℂ → ℂ := fun u ↦ if u = 0 then 0 else w u⁻¹
  have hg_diff : ∀ᶠ u in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g u := by
    have hmem : Metric.ball (0 : ℂ) R₁⁻¹ \ {0} ∈ 𝓝[≠] (0 : ℂ) := by
      rw [Set.sdiff_eq, Set.inter_comm]
      exact inter_mem_nhdsWithin ({0}ᶜ : Set ℂ) (Metric.ball_mem_nhds 0 (inv_pos.mpr hR₁_pos))
    filter_upwards [hmem] with u hu
    obtain ⟨hu_ball, hu_ne⟩ := hu
    have hu_lt : ‖u‖ < R₁⁻¹ := by simpa only [Metric.mem_ball, dist_zero_right] using hu_ball
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hinv_gt : R < ‖u⁻¹‖ := by
      rw [norm_inv]
      exact hR_le_R₁.trans_lt ((lt_inv_comm₀ hR₁_pos hu_pos).mpr hu_lt)
    have hopen : IsOpen (Metric.ball (0 : ℂ) R₁⁻¹ \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hext_open : IsOpen {z : ℂ | R < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    have hw_at : DifferentiableAt ℂ w u⁻¹ :=
      hw_hol.differentiableAt (hext_open.mem_nhds hinv_gt)
    have hcomp_at : DifferentiableAt ℂ (fun v : ℂ ↦ w v⁻¹) u :=
      hw_at.comp u (differentiableAt_inv hu_ne)
    refine hcomp_at.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds ⟨hu_ball, hu_ne⟩) ?_)
    intro v hv
    simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hv
    dsimp only [g]
    simp only [hv.2, ↓reduceIte]
  have hg_cont : ContinuousAt g 0 := by
    have hbig := Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hw_exp 1
    obtain ⟨C, hC⟩ := hbig.bound
    rw [Filter.eventually_comap] at hC
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hC
    let M : ℝ := max M₀ R₁
    rw [Metric.continuousAt_iff]
    intro ε hε
    let δ₀ : ℝ := min M⁻¹ (ε / (|C| + 1))
    have hM_pos : 0 < M := hR₁_pos.trans_le (le_max_right M₀ R₁)
    have hδ₀_pos : 0 < δ₀ := lt_min (inv_pos.mpr hM_pos) (div_pos hε (by positivity))
    refine ⟨δ₀, hδ₀_pos, fun {u} hu ↦ ?_⟩
    rw [dist_zero_right] at hu
    dsimp only [g]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), dist_zero_right]
    by_cases hu0 : u = 0
    · simpa [hu0] using hε
    · simp only [hu0, ↓reduceIte]
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hM_le : M ≤ ‖u⁻¹‖ := by
        rw [norm_inv]
        exact (le_inv_comm₀ hM_pos hu_pos).mpr (hu.le.trans (min_le_left _ _))
      have hbd := hM₀ ‖u⁻¹‖ ((le_max_left M₀ R₁).trans hM_le) u⁻¹ rfl
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, inv_one,
        eulerIrregularCoeff_zero, smul_zero, sub_zero, pow_one, inv_inv] at hbd
      have hbd' : ‖w u⁻¹‖ ≤ |C| * ‖u‖ :=
        hbd.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg u))
      calc ‖w u⁻¹‖ ≤ |C| * ‖u‖ := hbd'
        _ < (|C| + 1) * δ₀ := by
            nlinarith [lt_of_lt_of_le hu (min_le_right M⁻¹ (ε / (|C| + 1))), abs_nonneg C]
        _ ≤ (|C| + 1) * (ε / (|C| + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  have hg_ana : AnalyticAt ℂ g 0 :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hg_diff hg_cont
  rcases hg_ana with ⟨p, r, hf_ball⟩
  obtain ⟨r', hr'_pos_en, hr'_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hf_ball.r_pos
  have hr'_pos : 0 < (r' : ℝ) := by exact_mod_cast hr'_pos_en
  have hr'_rad : (r' : ENNReal) < p.radius := lt_of_lt_of_le hr'_lt hf_ball.r_le
  obtain ⟨a, ha_Ioo, C₁, hC₁_pos, happrox⟩ := hf_ball.uniform_geometric_approx' hr'_lt
  obtain ⟨a₂, ha₂_Ioo, C₂, hC₂_pos, hcoeff_bd⟩ :=
    p.norm_mul_pow_le_mul_pow_of_lt_radius hr'_rad
  have hg_exp_atTop : Asymptotics.HasAllOrdersPoincareExpansion
      (Filter.atTop : Filter ℝ) (fun k (x : ℝ) ↦ (x ^ k)⁻¹) (fun x : ℝ ↦ w (x : ℂ)) p.coeff := by
    rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
    intro N
    rw [Asymptotics.hasPoincareExpansion_iff]
    refine Asymptotics.IsBigO.of_bound (C₁ * ((r' : ℝ)⁻¹) ^ N) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 / (r' : ℝ))] with x hx
    have hx_pos : 0 < x := (div_pos two_pos hr'_pos).trans_le hx
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hinv_ball : (x : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) r' := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hx_pos.le]
      have h1 : (r' : ℝ)⁻¹ < x := by
        have hlt : 1 / (r' : ℝ) < 2 / (r' : ℝ) := div_lt_div_of_pos_right (by norm_num) hr'_pos
        exact (one_div (r' : ℝ) ▸ hlt).trans_le hx
      exact (inv_lt_comm₀ hr'_pos hx_pos).mp h1
    have happ := happrox (x : ℂ)⁻¹ hinv_ball N
    rw [zero_add, FormalMultilinearSeries.partialSum] at happ
    have hg_eq : g (x : ℂ)⁻¹ = w (x : ℂ) := by
      dsimp only [g]
      simp only [inv_ne_zero hx_ne, ↓reduceIte, inv_inv]
    have hsum_eq : (∑ k ∈ Finset.range N, (p k fun _ ↦ (x : ℂ)⁻¹)) =
        ∑ k ∈ Finset.range N, (x ^ k)⁻¹ • p.coeff k := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, inv_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_inv, Complex.real_smul, smul_eq_mul]
    rw [hg_eq, hsum_eq] at happ
    have hbound : C₁ * (a * (‖(x : ℂ)⁻¹‖ / (r' : ℝ))) ^ N ≤
        C₁ * ((r' : ℝ)⁻¹) ^ N * ‖(x ^ N)⁻¹‖ := by
      have ha1 : a * (‖(x : ℂ)⁻¹‖ / (r' : ℝ)) ≤ (r' : ℝ)⁻¹ * x⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
        calc a * (x⁻¹ / (r' : ℝ)) = a * ((r' : ℝ)⁻¹ * x⁻¹) := by ring
          _ ≤ 1 * ((r' : ℝ)⁻¹ * x⁻¹) :=
              mul_le_mul_of_nonneg_right ha_Ioo.2.le (by positivity)
          _ = (r' : ℝ)⁻¹ * x⁻¹ := one_mul _
      have hpow : (a * (‖(x : ℂ)⁻¹‖ / (r' : ℝ))) ^ N ≤ ((r' : ℝ)⁻¹) ^ N * (x ^ N)⁻¹ := by
        calc (a * (‖(x : ℂ)⁻¹‖ / (r' : ℝ))) ^ N
            ≤ ((r' : ℝ)⁻¹ * x⁻¹) ^ N :=
              pow_le_pow_left₀ (mul_nonneg ha_Ioo.1.le (by positivity)) ha1 N
          _ = ((r' : ℝ)⁻¹) ^ N * (x ^ N)⁻¹ := by rw [mul_pow, ← inv_pow x N]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hx_pos.le N))]
      calc C₁ * (a * (‖(x : ℂ)⁻¹‖ / (r' : ℝ))) ^ N
          ≤ C₁ * (((r' : ℝ)⁻¹) ^ N * (x ^ N)⁻¹) := mul_le_mul_of_nonneg_left hpow hC₁_pos.le
        _ = C₁ * ((r' : ℝ)⁻¹) ^ N * (x ^ N)⁻¹ := by ring
    exact happ.trans hbound
  have hw_exp_atTop : Asymptotics.HasAllOrdersPoincareExpansion
      (Filter.atTop : Filter ℝ) (fun k (x : ℝ) ↦ (x ^ k)⁻¹) (fun x : ℝ ↦ w (x : ℂ))
      eulerIrregularCoeff := by
    rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
    intro N
    rw [Asymptotics.hasPoincareExpansion_iff]
    have htend : Tendsto (fun x : ℝ ↦ (x : ℂ)) Filter.atTop (Filter.comap norm Filter.atTop) := by
      rw [Filter.tendsto_comap_iff]
      refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0, fun x hx ↦ ?_⟩
      dsimp only [Function.comp_def]
      rw [Complex.norm_real, Real.norm_of_nonneg ((le_max_right b 0).trans hx)]
      exact (le_max_left b 0).trans hx
    have hbig := (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hw_exp N).comp_tendsto htend
    obtain ⟨C, hC⟩ := hbig.bound
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
    have hsum : ∑ k ∈ Finset.range N, (((x : ℂ) ^ k)⁻¹ • eulerIrregularCoeff k) =
        ∑ k ∈ Finset.range N, ((x ^ k)⁻¹ • eulerIrregularCoeff k) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.real_smul, smul_eq_mul]
    dsimp only [Function.comp_def] at hx
    rw [hsum] at hx
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hx0 N))] using hx
  have hcoeff_eq : p.coeff = eulerIrregularCoeff :=
    Asymptotics.HasAllOrdersPoincareExpansion.coeff_unique
      Asymptotics.isAsymptoticScale_inv_pow_atTop
      (fun k ↦ by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx; positivity)
      hg_exp_atTop hw_exp_atTop
  have htend_zero : Tendsto (fun k : ℕ ↦ ((r' : ℝ)⁻¹) ^ (2 * k) / ((2 * k).factorial : ℝ))
      Filter.atTop (𝓝 0) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (r' : ℝ)⁻¹).comp
      (Filter.tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun k hk ↦ by omega⟩)
  obtain ⟨k, hk⟩ := (htend_zero.eventually (Iio_mem_nhds
    (div_pos hr'_pos hC₂_pos : 0 < (r' : ℝ) / C₂))).exists
  have hbd := hcoeff_bd (2 * k + 1)
  rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, hcoeff_eq,
    eulerIrregularCoeff_two_mul_add_one, Complex.norm_natCast] at hbd
  have h1 : (((2 * k).factorial : ℝ)) * (r' : ℝ) ^ (2 * k + 1) ≤ C₂ :=
    hbd.trans (mul_le_of_le_one_right hC₂_pos.le (pow_le_one₀ ha₂_Ioo.1.le ha₂_Ioo.2.le))
  have hpow_pos : 0 < (r' : ℝ) ^ (2 * k) := pow_pos hr'_pos (2 * k)
  have hfact_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have hcontra : (r' : ℝ) / C₂ ≤ ((r' : ℝ)⁻¹) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    rw [inv_pow, ← one_div, div_div, div_le_div_iff₀ hC₂_pos (mul_pos hpow_pos hfact_pos)]
    calc (r' : ℝ) * ((r' : ℝ) ^ (2 * k) * ((2 * k).factorial : ℝ))
        = ((2 * k).factorial : ℝ) * (r' : ℝ) ^ (2 * k + 1) := by ring
      _ ≤ C₂ := h1
      _ = 1 * C₂ := (one_mul C₂).symm
  linarith

end ODE
