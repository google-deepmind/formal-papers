module

public import PaperLib.Statistics.OptimalDesign.KieferWolfowitz
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.PosDef

/-!
# Harman–Pronzato Support-Point Elimination Criterion for $D$-Optimal Designs

Formalizes the Harman–Pronzato (2007) support-point elimination theorem for locally $D$-optimal
experimental designs:

1. **Threshold function** `harmanPronzatoConst`:
   $h_p(\varepsilon) = p\bigl(1 + \varepsilon/2 - \sqrt{\varepsilon(4 + \varepsilon -
   4/p)}/2\bigr)$.
2. **Directional-variance excess** `dPricingViolationOn` and `dPricingViolation`:
   $\varepsilon(f, H) = \max_{x \in \mathcal{X}} \max\bigl(0,\, f(x)^{\top} H f(x) - |\iota|\bigr)$.
3. **Ellipsoid contact bound and support elimination**:
   For $M = M(\xi) \succ 0$ and $\varepsilon = \varepsilon(f, M^{-1})$, every vector $v$ with
   $v^{\top} M(\xi^*)^{-1} v = |\iota|$ satisfies $v^{\top} M^{-1} v \ge h_{|\iota|}(\varepsilon)$.
   Hence any $x$ with $f(x)^{\top} M^{-1} f(x) < h_{|\iota|}(\varepsilon)$ satisfies $\xi^*(x) = 0$
   for every locally $D$-optimal design $\xi^*$.

## References

* Selin Ahipasaoglu, Stefano Cipolla, Jacek Gondzio, *A column generation approach to exact
  experimental design*, arXiv:2507.03210 (2025) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix Real

namespace ProbabilityTheory

/-! ### 1. The Harman–Pronzato Threshold Constant -/

section Constant

/-- The Harman–Pronzato support-point elimination threshold
`h_p(ε) = p * (1 + ε / 2 - √(ε * (4 + ε - 4 / p)) / 2)` for dimension `p` and excess `ε`. -/
@[expose] noncomputable def harmanPronzatoConst (p : ℕ) (ε : ℝ) : ℝ :=
  (p : ℝ) * (1 + ε / 2 - Real.sqrt (ε * (4 + ε - 4 / (p : ℝ))) / 2)

theorem harmanPronzatoConst_def (p : ℕ) (ε : ℝ) :
    harmanPronzatoConst p ε =
      (p : ℝ) * (1 + ε / 2 - Real.sqrt (ε * (4 + ε - 4 / (p : ℝ))) / 2) := rfl

@[simp] theorem harmanPronzatoConst_zero (ε : ℝ) : harmanPronzatoConst 0 ε = 0 := by
  simp [harmanPronzatoConst]

theorem harmanPronzatoConst_one {ε : ℝ} (hε : 0 ≤ ε) : harmanPronzatoConst 1 ε = 1 := by
  have hrad : ε * (4 + ε - 4 / (1 : ℝ)) = ε ^ 2 := by ring
  rw [harmanPronzatoConst, Nat.cast_one, hrad, Real.sqrt_sq hε]; ring

@[simp] theorem harmanPronzatoConst_apply_zero (p : ℕ) : harmanPronzatoConst p 0 = p := by
  simp [harmanPronzatoConst]

theorem harmanPronzatoConst_pos {p : ℕ} [NeZero p] {ε : ℝ} (hε : 0 ≤ ε) :
    0 < harmanPronzatoConst p ε := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p))
  have h4p : 4 / (p : ℝ) ≤ 4 := by rw [div_le_iff₀ hp_pos]; linarith
  have hsq : (Real.sqrt (ε * (4 + ε - 4 / (p : ℝ))) / 2) ^ 2 < (1 + ε / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_nonneg hε (by linarith))]
    have : 0 < 1 + ε / (p : ℝ) := by positivity
    linarith [show (1 + ε / 2) ^ 2 - ε * (4 + ε - 4 / (p : ℝ)) / 2 ^ 2 = 1 + ε / (p : ℝ) by ring]
  have hlt : Real.sqrt (ε * (4 + ε - 4 / (p : ℝ))) / 2 < 1 + ε / 2 := by
    nlinarith [Real.sqrt_nonneg (ε * (4 + ε - 4 / (p : ℝ)))]
  exact mul_pos hp_pos (sub_pos.mpr hlt)

theorem harmanPronzatoConst_nonneg {p : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ harmanPronzatoConst p ε := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have : NeZero p := ⟨hp.ne'⟩; exact (harmanPronzatoConst_pos hε).le

theorem harmanPronzatoConst_lt_card {p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    harmanPronzatoConst p ε < p := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h4p : 4 / (p : ℝ) ≤ 2 := by rw [div_le_iff₀ hp_pos]; linarith
  have hsq : (ε / 2) ^ 2 < (Real.sqrt (ε * (4 + ε - 4 / (p : ℝ))) / 2) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (mul_nonneg hε.le (by linarith))]
    nlinarith [mul_pos hε (show 0 < 4 - 4 / (p : ℝ) by linarith)]
  have hlt : ε / 2 < Real.sqrt (ε * (4 + ε - 4 / (p : ℝ))) / 2 := by
    nlinarith [Real.sqrt_nonneg (ε * (4 + ε - 4 / (p : ℝ)))]
  rw [harmanPronzatoConst]; nlinarith

theorem harmanPronzatoConst_le_card {p : ℕ} [NeZero p] {ε : ℝ} (hε : 0 ≤ ε) :
    harmanPronzatoConst p ε ≤ p := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp
  · rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)) with hp1 | hp2
    · rw [← hp1, harmanPronzatoConst_one hε, Nat.cast_one]
    · exact (harmanPronzatoConst_lt_card hp2 hε_pos).le

theorem harmanPronzatoConst_anti {p : ℕ} (hp : 2 ≤ p) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁)
    (h : ε₁ ≤ ε₂) : harmanPronzatoConst p ε₂ ≤ harmanPronzatoConst p ε₁ := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set c : ℝ := 4 - 4 / (p : ℝ)
  have hc_pos : 0 < c := by
    have : 4 / (p : ℝ) ≤ 2 := by rw [div_le_iff₀ hp_pos]; linarith
    dsimp [c]; linarith
  set D₁ : ℝ := ε₁ * (4 + ε₁ - 4 / (p : ℝ))
  set D₂ : ℝ := ε₂ * (4 + ε₂ - 4 / (p : ℝ))
  have hD₁ : D₁ = ε₁ * (c + ε₁) := by dsimp [D₁, c]; ring
  have hD₂ : D₂ = ε₂ * (c + ε₂) := by dsimp [D₂, c]; ring
  have hD₁_nn : 0 ≤ D₁ := by rw [hD₁]; exact mul_nonneg hε₁ (add_nonneg hc_pos.le hε₁)
  have hD₂_nn : 0 ≤ D₂ := by
    rw [hD₂]; exact mul_nonneg (hε₁.trans h) (add_nonneg hc_pos.le (hε₁.trans h))
  have hsqrt₁ : Real.sqrt D₁ ≤ ε₁ + c / 2 := by
    have : Real.sqrt D₁ ^ 2 ≤ (ε₁ + c / 2) ^ 2 := by
      rw [Real.sq_sqrt hD₁_nn, hD₁]; nlinarith [sq_nonneg c]
    nlinarith [Real.sqrt_nonneg D₁]
  set δ : ℝ := ε₂ - ε₁
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr h
  have hstep_sq : (Real.sqrt D₁ + δ) ^ 2 ≤ Real.sqrt D₂ ^ 2 := by
    rw [Real.sq_sqrt hD₂_nn]
    have hid : D₂ - (D₁ + 2 * δ * (ε₁ + c / 2) + δ ^ 2) = 0 := by
      rw [hD₁, hD₂]; dsimp [δ]; ring
    have hmul := mul_le_mul_of_nonneg_left hsqrt₁ (mul_nonneg zero_le_two hδ_nn)
    nlinarith [Real.sq_sqrt hD₁_nn]
  have hstep : Real.sqrt D₁ + δ ≤ Real.sqrt D₂ := by
    nlinarith [Real.sqrt_nonneg D₁, Real.sqrt_nonneg D₂]
  rw [harmanPronzatoConst, harmanPronzatoConst]
  refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
  dsimp [δ] at hstep; linarith

end Constant

/-! ### 2. Maximum $D$-Optimality Directional-Variance Excess -/

section Violation

variable {X ι : Type*}

/-- Maximum positive excess `max_{x ∈ S} max(0, f(x)ᵀ H f(x) - |ι|)` over `S : Finset X`. -/
@[expose] def dPricingViolationOn [Fintype ι] (f : X → ι → ℝ) (S : Finset X)
    (H : Matrix ι ι ℝ) : ℝ :=
  S.fold max (0 : ℝ) (fun x ↦ f x ⬝ᵥ (H *ᵥ f x) - (Fintype.card ι : ℝ))

/-- Maximum positive excess `max_{x ∈ X} max(0, f(x)ᵀ H f(x) - |ι|)` over finite `X`. -/
@[expose] def dPricingViolation [Fintype X] [Fintype ι] (f : X → ι → ℝ)
    (H : Matrix ι ι ℝ) : ℝ :=
  dPricingViolationOn f Finset.univ H

theorem dPricingViolationOn_def [Fintype ι] (f : X → ι → ℝ) (S : Finset X) (H : Matrix ι ι ℝ) :
    dPricingViolationOn f S H =
      S.fold max (0 : ℝ) (fun x ↦ f x ⬝ᵥ (H *ᵥ f x) - (Fintype.card ι : ℝ)) := rfl

theorem dPricingViolation_def [Fintype X] [Fintype ι] (f : X → ι → ℝ) (H : Matrix ι ι ℝ) :
    dPricingViolation f H = dPricingViolationOn f Finset.univ H := rfl

@[simp] theorem dPricingViolationOn_empty [Fintype ι] (f : X → ι → ℝ) (H : Matrix ι ι ℝ) :
    dPricingViolationOn f ∅ H = 0 := Finset.fold_empty

theorem dPricingViolationOn_nonneg [Fintype ι] (f : X → ι → ℝ) (S : Finset X) (H : Matrix ι ι ℝ) :
    0 ≤ dPricingViolationOn f S H := (Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)

theorem dPricingViolation_nonneg [Fintype X] [Fintype ι] (f : X → ι → ℝ) (H : Matrix ι ι ℝ) :
    0 ≤ dPricingViolation f H := dPricingViolationOn_nonneg f Finset.univ H

theorem sub_le_dPricingViolationOn [Fintype ι] (f : X → ι → ℝ) {S : Finset X} (H : Matrix ι ι ℝ)
    {x : X} (hx : x ∈ S) :
    f x ⬝ᵥ (H *ᵥ f x) - (Fintype.card ι : ℝ) ≤ dPricingViolationOn f S H :=
  (Finset.le_fold_max (f x ⬝ᵥ (H *ᵥ f x) - (Fintype.card ι : ℝ))).mpr (Or.inr ⟨x, hx, le_rfl⟩)

theorem quadForm_le_card_add_dPricingViolationOn [Fintype ι] (f : X → ι → ℝ) {S : Finset X}
    (H : Matrix ι ι ℝ) {x : X} (hx : x ∈ S) :
    f x ⬝ᵥ (H *ᵥ f x) ≤ (Fintype.card ι : ℝ) + dPricingViolationOn f S H := by
  linarith [sub_le_dPricingViolationOn f H hx]

theorem dPricingViolationOn_le_iff [Fintype ι] (f : X → ι → ℝ) (S : Finset X) (H : Matrix ι ι ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    dPricingViolationOn f S H ≤ ε ↔
      ∀ x ∈ S, f x ⬝ᵥ (H *ᵥ f x) - (Fintype.card ι : ℝ) ≤ ε := by
  rw [dPricingViolationOn, Finset.fold_max_le]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hε, h⟩⟩

theorem dPricingViolation_le_iff [Fintype X] [Fintype ι] (f : X → ι → ℝ) (H : Matrix ι ι ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    dPricingViolation f H ≤ ε ↔
      ∀ x : X, f x ⬝ᵥ (H *ᵥ f x) - (Fintype.card ι : ℝ) ≤ ε := by
  rw [dPricingViolation, dPricingViolationOn_le_iff f Finset.univ H hε]; simp

theorem exists_eq_dPricingViolationOn_of_pos [Fintype ι] (f : X → ι → ℝ) (S : Finset X)
    (H : Matrix ι ι ℝ) (hpos : 0 < dPricingViolationOn f S H) :
    ∃ x ∈ S, f x ⬝ᵥ (H *ᵥ f x) - (Fintype.card ι : ℝ) = dPricingViolationOn f S H := by
  by_contra hall; push Not at hall
  have hlt : ∀ x ∈ S, f x ⬝ᵥ (H *ᵥ f x) - (Fintype.card ι : ℝ) < dPricingViolationOn f S H :=
    fun x hx ↦ lt_of_le_of_ne (sub_le_dPricingViolationOn f H hx) (hall x hx)
  exact lt_irrefl _ ((Finset.fold_max_lt (c := dPricingViolationOn f S H)).mpr ⟨hpos, hlt⟩)

theorem dPricingViolationOn_pos_iff [Fintype ι] (f : X → ι → ℝ) (S : Finset X) (H : Matrix ι ι ℝ) :
    0 < dPricingViolationOn f S H ↔ ∃ x ∈ S, (Fintype.card ι : ℝ) < f x ⬝ᵥ (H *ᵥ f x) := by
  refine ⟨fun hpos ↦ ?_, fun ⟨x, hx, hlt⟩ ↦ by linarith [sub_le_dPricingViolationOn f H hx]⟩
  obtain ⟨x, hx, heq⟩ := exists_eq_dPricingViolationOn_of_pos f S H hpos
  exact ⟨x, hx, by linarith⟩

theorem dPricingViolationOn_eq_zero_iff [Fintype ι] (f : X → ι → ℝ) (S : Finset X)
    (H : Matrix ι ι ℝ) :
    dPricingViolationOn f S H = 0 ↔ ∀ x ∈ S, f x ⬝ᵥ (H *ᵥ f x) ≤ (Fintype.card ι : ℝ) := by
  refine ⟨fun h0 x hx ↦ by linarith [sub_le_dPricingViolationOn f H hx], fun hle ↦ ?_⟩
  refine le_antisymm ((dPricingViolationOn_le_iff f S H le_rfl).mpr fun x hx ↦ ?_)
    (dPricingViolationOn_nonneg f S H)
  linarith [hle x hx]

/-- Every design `ξ` with `infoMatrix f ξ` positive definite has some `x ∈ ξ.support` with
`f(x)ᵀ M⁻¹ f(x) ≥ |ι|`. -/
theorem exists_quadForm_ge_card_of_inv_infoMatrix [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ : DiscreteDesign X) (hpos : (infoMatrix f ξ).PosDef) :
    ∃ x ∈ ξ.support, (Fintype.card ι : ℝ) ≤ f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x) := by
  by_contra hall; push Not at hall
  have hsum_lt := Finset.sum_lt_sum_of_nonempty ξ.support_nonempty fun x hx ↦
    mul_lt_mul_of_pos_left (hall x hx) (ξ.apply_pos_of_mem_support hx)
  rw [sum_quadForm_inv_infoMatrix_eq_card f ξ hpos, ← Finset.sum_mul, ξ.sum_support_eq_one,
    one_mul] at hsum_lt
  exact lt_irrefl _ hsum_lt

end Violation

/-! ### 3. Spectral Boundary Lower Bound and Support-Point Elimination -/

section Elimination

private lemma harman_pronzato_scalar_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {ε : ℝ} (hε : 0 ≤ ε) {lam : ι → ℝ} (hpos : ∀ i, 0 < lam i)
    (hsum : ∑ i, lam i ≤ (Fintype.card ι : ℝ) + ε)
    (hsum_inv : ∑ i, (lam i)⁻¹ ≤ (Fintype.card ι : ℝ)) (i₀ : ι) :
    harmanPronzatoConst (Fintype.card ι) ε ≤ (Fintype.card ι : ℝ) * lam i₀ := by
  classical
  set p : ℕ := Fintype.card ι
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := ι))) with hp1 | hp2
  · have hp1' : p = 1 := hp1.symm
    have huniq : ∀ i : ι, i = i₀ := fun i ↦ Fintype.card_le_one_iff.mp (by omega) i i₀
    have hsum1 : ∑ i : ι, (lam i)⁻¹ = (lam i₀)⁻¹ :=
      Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (huniq i) hi)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)
    rw [hsum1, hp1', Nat.cast_one] at hsum_inv
    rw [hp1', harmanPronzatoConst_one hε, Nat.cast_one, one_mul]
    exact (inv_le_one₀ (hpos i₀)).mp hsum_inv
  · have hp2_real : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp2
    set S' : Finset ι := Finset.univ.erase i₀
    have hS'_card : S'.card = p - 1 := Finset.card_erase_of_mem (Finset.mem_univ i₀)
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hS'_sum : ∑ i ∈ S', lam i ≤ (p : ℝ) + ε - lam i₀ := by
      have := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i₀); linarith
    have hS'_sum_inv : ∑ i ∈ S', (lam i)⁻¹ ≤ (p : ℝ) - (lam i₀)⁻¹ := by
      have := Finset.add_sum_erase Finset.univ (fun i ↦ (lam i)⁻¹) (Finset.mem_univ i₀); linarith
    have hS'_sum_pos : 0 < ∑ i ∈ S', lam i := Finset.sum_pos (fun i _ ↦ hpos i) hS'_ne
    have hS'_sum_inv_pos : 0 < ∑ i ∈ S', (lam i)⁻¹ :=
      Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hpos i)) hS'_ne
    have hcs : ((p - 1 : ℕ) : ℝ) ^ 2 ≤ (∑ i ∈ S', lam i) * (∑ i ∈ S', (lam i)⁻¹) := by
      have h1 : ((p - 1 : ℕ) : ℝ) = ∑ i ∈ S', Real.sqrt (lam i) * Real.sqrt (lam i)⁻¹ := by
        rw [← hS'_card, Finset.sum_congr rfl fun i _ ↦ ?_, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [← Real.sqrt_mul (hpos i).le, mul_inv_cancel₀ (hpos i).ne', Real.sqrt_one]
      rw [h1]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq S'
        (fun i ↦ Real.sqrt (lam i)) (fun i ↦ Real.sqrt (lam i)⁻¹)
      have hsq1 : ∑ i ∈ S', Real.sqrt (lam i) ^ 2 = ∑ i ∈ S', lam i :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hpos i).le
      have hsq2 : ∑ i ∈ S', Real.sqrt (lam i)⁻¹ ^ 2 = ∑ i ∈ S', (lam i)⁻¹ :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (inv_nonneg.mpr (hpos i).le)
      rwa [hsq1, hsq2] at h2
    set x : ℝ := lam i₀
    have hx_pos : 0 < x := hpos i₀
    have hquad_ineq : ((p : ℝ) - 1) ^ 2 ≤ ((p : ℝ) + ε - x) * ((p : ℝ) - x⁻¹) := by
      rw [← show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]]
      exact hcs.trans (mul_le_mul hS'_sum hS'_sum_inv hS'_sum_inv_pos.le (by linarith))
    have hmul_x : ((p : ℝ) - 1) ^ 2 * x ≤ ((p : ℝ) + ε - x) * ((p : ℝ) * x - 1) := by
      have hmul := mul_le_mul_of_nonneg_right hquad_ineq hx_pos.le
      have hrhs : ((p : ℝ) + ε - x) * ((p : ℝ) - x⁻¹) * x =
        ((p : ℝ) + ε - x) * ((p : ℝ) * x - 1) := by field_simp [hx_pos.ne']
      linarith
    have h4p : 4 / (p : ℝ) ≤ 2 := by rw [div_le_iff₀ hp_pos]; linarith
    set D : ℝ := ε * (4 + ε - 4 / (p : ℝ))
    have hD_nn : 0 ≤ D := mul_nonneg hε (by linarith)
    have hcomp_sq : (x - (1 + ε / 2)) ^ 2 ≤ (Real.sqrt D / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hD_nn]
      have hid : (p : ℝ) * (D / 2 ^ 2 - (x - (1 + ε / 2)) ^ 2) =
          ((p : ℝ) + ε - x) * ((p : ℝ) * x - 1) - ((p : ℝ) - 1) ^ 2 * x := by
        dsimp [D]; field_simp [hp_pos.ne']; ring
      have hpos_prod : 0 ≤ (p : ℝ) * (D / 2 ^ 2 - (x - (1 + ε / 2)) ^ 2) := by rw [hid]; linarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hpos_prod hp_pos)
    have habs : |x - (1 + ε / 2)| ≤ Real.sqrt D / 2 := by
      have h1 := sq_le_sq.mp hcomp_sq
      rwa [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg D) zero_le_two)] at h1
    rw [harmanPronzatoConst]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp habs).1]) hp_pos.le

private lemma mulVec_dotProduct_mulVec {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ)
    (hB : Bᵀ = B) (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    (B *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ ((B * M) *ᵥ y) := by
  calc
    (B *ᵥ x) ⬝ᵥ (M *ᵥ y) = (M *ᵥ y) ⬝ᵥ (B *ᵥ x) := dotProduct_comm _ _
    _ = ((M *ᵥ y) ᵥ* B) ⬝ᵥ x := Matrix.dotProduct_mulVec (M *ᵥ y) B x
    _ = (Bᵀ *ᵥ (M *ᵥ y)) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
    _ = x ⬝ᵥ ((B * M) *ᵥ y) := by rw [hB, Matrix.mulVec_mulVec, dotProduct_comm]

private lemma isHermitian_spectral_factors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      (∀ f g : ι → ℝ, (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ) =
        U * Matrix.diagonal (fun j ↦ f j * g j) * Uᵀ) ∧
      (∀ f : ι → ℝ, (∀ j, f j = 1) → U * Matrix.diagonal f * Uᵀ = 1) ∧
      M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
  let U : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUt : (star hM.eigenvectorUnitary : Matrix ι ι ℝ) = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU_Ut : U * Uᵀ = 1 := by rw [← hUt]; exact Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hUt_U : Uᵀ * U = 1 := by rw [← hUt]; exact Unitary.coe_star_mul_self hM.eigenvectorUnitary
  refine ⟨U, hU_Ut, hUt_U, fun f g ↦ ?_, fun f hf ↦ ?_, ?_⟩
  · calc
      (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ) =
          U * (Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal g) * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal f * Matrix.diagonal g) * Uᵀ := by rw [hUt_U, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun j ↦ f j * g j) * Uᵀ := by rw [Matrix.diagonal_mul_diagonal]
  · have hd1 : Matrix.diagonal f = (1 : Matrix ι ι ℝ) := by
      rw [← Matrix.diagonal_one]; congr 1; ext i; exact hf i
    rw [hd1, Matrix.mul_one, hU_Ut]
  · have hs := hM.spectral_theorem; rw [Unitary.conjStarAlgAut_apply, hUt] at hs
    simpa [Function.comp_def] using hs

private lemma quadForm_ge_of_forall_eigenvalues_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : ∀ j : ι, c ≤ hA.eigenvalues j)
    (w : ι → ℝ) : c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w) := by
  obtain ⟨U, hU_Ut, _, _, _, hspec⟩ := isHermitian_spectral_factors hA
  let y : ι → ℝ := Uᵀ *ᵥ w
  have hy_vec : w ᵥ* U = y := by dsimp [y]; rw [Matrix.mulVec_transpose]
  have hnorm : w ⬝ᵥ w = ∑ j : ι, y j ^ 2 := by
    have h1 : y ⬝ᵥ y = ∑ j : ι, y j ^ 2 := by simp [dotProduct, sq]
    rw [← h1]
    calc
      w ⬝ᵥ w = w ⬝ᵥ ((U * Uᵀ) *ᵥ w) := by rw [hU_Ut, Matrix.one_mulVec]
      _ = w ⬝ᵥ (U *ᵥ y) := by rw [← Matrix.mulVec_mulVec]
      _ = (w ᵥ* U) ⬝ᵥ y := Matrix.dotProduct_mulVec w U y
      _ = y ⬝ᵥ y := by rw [hy_vec]
  have hquad : w ⬝ᵥ (A *ᵥ w) = ∑ j : ι, hA.eigenvalues j * y j ^ 2 := by
    calc
      w ⬝ᵥ (A *ᵥ w) =
          w ⬝ᵥ (U *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y)) := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; rfl
      _ = (w ᵥ* U) ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y) :=
            Matrix.dotProduct_mulVec w U _
      _ = y ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y) := by rw [hy_vec]
      _ = ∑ j : ι, hA.eigenvalues j * y j ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnorm, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

private lemma posDef_symmetric_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ S Sinv : Matrix ι ι ℝ,
      Sᵀ = S ∧ Sinvᵀ = Sinv ∧ S * Sinv = 1 ∧ Sinv * S = 1 ∧ S * S = M ∧ Sinv * Sinv = M⁻¹ := by
  obtain ⟨U, _, _, hmul, hone, hspec⟩ := isHermitian_spectral_factors hM.1
  let d : ι → ℝ := fun j ↦ Real.sqrt (hM.1.eigenvalues j)
  let dinv : ι → ℝ := fun j ↦ (Real.sqrt (hM.1.eigenvalues j))⁻¹
  have hd_pos : ∀ j, 0 < d j := fun j ↦ Real.sqrt_pos.mpr (hM.eigenvalues_pos j)
  let S : Matrix ι ι ℝ := U * Matrix.diagonal d * Uᵀ
  let Sinv : Matrix ι ι ℝ := U * Matrix.diagonal dinv * Uᵀ
  have hS_Sinv : S * Sinv = 1 := by
    rw [hmul]; exact hone _ fun i ↦ mul_inv_cancel₀ (hd_pos i).ne'
  have hSinv_S : Sinv * S = 1 := by
    rw [hmul]; exact hone _ fun i ↦ inv_mul_cancel₀ (hd_pos i).ne'
  have hSS : S * S = M := by
    rw [hmul]
    have hdM : Matrix.diagonal (fun j ↦ d j * d j) = Matrix.diagonal hM.1.eigenvalues := by
      congr 1; ext i; exact Real.mul_self_sqrt (hM.eigenvalues_pos i).le
    rw [hdM, ← hspec]
  have hSinvSinv : Sinv * Sinv = M⁻¹ := by
    refine (Matrix.inv_eq_right_inv (A := M) (B := Sinv * Sinv) ?_).symm
    calc
      M * (Sinv * Sinv) = (S * S) * (Sinv * Sinv) := congrArg (· * (Sinv * Sinv)) hSS.symm
      _ = S * ((S * Sinv) * Sinv) := by simp [Matrix.mul_assoc]
      _ = S * Sinv := congrArg (S * ·) (by rw [hS_Sinv, Matrix.one_mul])
      _ = 1 := hS_Sinv
  exact ⟨S, Sinv, by simp [S, Matrix.transpose_mul, Matrix.mul_assoc],
    by simp [Sinv, Matrix.transpose_mul, Matrix.mul_assoc], hS_Sinv, hSinv_S, hSS, hSinvSinv⟩

private lemma hermitian_trace_inv_eq_sum_inv_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (A⁻¹).trace = ∑ j : ι, (hA.1.eigenvalues j)⁻¹ := by
  obtain ⟨U, _, hUt_U, hmul, hone, hspec⟩ := isHermitian_spectral_factors hA.1
  have hAinv : A⁻¹ = U * Matrix.diagonal (fun j ↦ (hA.1.eigenvalues j)⁻¹) * Uᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [congrArg (· * _) hspec, hmul]
    exact hone _ fun i ↦ mul_inv_cancel₀ (hA.eigenvalues_pos i).ne'
  rw [hAinv, Matrix.trace_mul_cycle U _ Uᵀ, hUt_U, Matrix.one_mul, Matrix.trace_diagonal]

private lemma posDef_inv_spectral_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H Mstar : Matrix ι ι ℝ} (hH : H.PosDef) (hMstar : Mstar.PosDef) {ε : ℝ} (hε : 0 ≤ ε)
    (htr1 : Matrix.trace (H * Mstar) ≤ (Fintype.card ι : ℝ) + ε)
    (htr2 : Matrix.trace (Mstar⁻¹ * H⁻¹) ≤ (Fintype.card ι : ℝ))
    {v : ι → ℝ} (hv : v ⬝ᵥ (Mstar⁻¹ *ᵥ v) = (Fintype.card ι : ℝ)) :
    harmanPronzatoConst (Fintype.card ι) ε ≤ v ⬝ᵥ (H *ᵥ v) := by
  obtain ⟨S, Sinv, hS_symm, hSinv_symm, hS_Sinv, hSinv_S, hSS, hSinvSinv⟩ :=
    posDef_symmetric_sqrt hMstar
  let A : Matrix ι ι ℝ := S * H * S
  have hH_symm : Hᵀ = H := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.1.eq
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [A, Matrix.transpose_mul, hS_symm, hH_symm, Matrix.mul_assoc]
  have hA_pos : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hA_herm, fun x hx ↦ ?_⟩
    have hSx_ne : S *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      have h1 := congrArg (Sinv *ᵥ ·) h0
      rwa [Matrix.mulVec_mulVec, hSinv_S, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have hquad : star x ⬝ᵥ (A *ᵥ x) = (S *ᵥ x) ⬝ᵥ (H *ᵥ (S *ᵥ x)) := by
      simp only [star_trivial, A]; rw [← Matrix.mulVec_mulVec]
      exact (mulVec_dotProduct_mulVec S hS_symm H x (S *ᵥ x)).symm
    rw [hquad]; simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hSx_ne
  have hA_inv : A⁻¹ = Sinv * H⁻¹ * Sinv := by
    apply Matrix.inv_eq_right_inv
    have hH_inv := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne')
    calc
      A * (Sinv * H⁻¹ * Sinv) = S * H * (S * Sinv) * H⁻¹ * Sinv := by simp [A, Matrix.mul_assoc]
      _ = S * (H * H⁻¹) * Sinv := by rw [hS_Sinv]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hH_inv, Matrix.mul_one, hS_Sinv]
  have htrA : ∑ j : ι, hA_herm.eigenvalues j ≤ (Fintype.card ι : ℝ) + ε := by
    have h1 : (∑ j : ι, hA_herm.eigenvalues j) = A.trace := by
      simpa using hA_herm.trace_eq_sum_eigenvalues.symm
    have h2 : A.trace = Matrix.trace (H * Mstar) := by
      dsimp [A]; rw [Matrix.trace_mul_cycle S H S, hSS, Matrix.trace_mul_comm]
    linarith
  have htrA_inv : ∑ j : ι, (hA_herm.eigenvalues j)⁻¹ ≤ (Fintype.card ι : ℝ) := by
    have h2 : (A⁻¹).trace = Matrix.trace (Mstar⁻¹ * H⁻¹) := by
      rw [hA_inv, Matrix.trace_mul_cycle Sinv H⁻¹ Sinv, hSinvSinv, Matrix.trace_mul_comm]
    linarith [hermitian_trace_inv_eq_sum_inv_eigenvalues hA_pos]
  let w : ι → ℝ := Sinv *ᵥ v
  have hw_norm : w ⬝ᵥ w = (Fintype.card ι : ℝ) := by
    have h1 : w ⬝ᵥ w = v ⬝ᵥ (Mstar⁻¹ *ᵥ v) := by
      calc
        w ⬝ᵥ w = (Sinv *ᵥ v) ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ (Sinv *ᵥ v)) := by rw [Matrix.one_mulVec]
        _ = v ⬝ᵥ ((Sinv * 1) *ᵥ (Sinv *ᵥ v)) :=
          mulVec_dotProduct_mulVec Sinv hSinv_symm 1 v (Sinv *ᵥ v)
        _ = v ⬝ᵥ (Mstar⁻¹ *ᵥ v) := by rw [Matrix.mul_one, Matrix.mulVec_mulVec, hSinvSinv]
    rw [h1, hv]
  have hv_quad : v ⬝ᵥ (H *ᵥ v) = w ⬝ᵥ (A *ᵥ w) := by
    have hv_eq : v = S *ᵥ w := by dsimp [w]; rw [Matrix.mulVec_mulVec, hS_Sinv, Matrix.one_mulVec]
    rw [hv_eq]
    calc
      (S *ᵥ w) ⬝ᵥ (H *ᵥ (S *ᵥ w)) = w ⬝ᵥ ((S * H) *ᵥ (S *ᵥ w)) :=
        mulVec_dotProduct_mulVec S hS_symm H w (S *ᵥ w)
      _ = w ⬝ᵥ (A *ᵥ w) := by rw [Matrix.mulVec_mulVec]
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_le : ∀ j : ι,
      harmanPronzatoConst (Fintype.card ι) ε / (Fintype.card ι : ℝ) ≤ hA_herm.eigenvalues j :=
    fun j ↦ (div_le_iff₀ hcard_pos).mpr
      (by linarith [harman_pronzato_scalar_bound hε hA_pos.eigenvalues_pos htrA htrA_inv j])
  have hray := quadForm_ge_of_forall_eigenvalues_ge hA_herm hc_le w
  rw [hw_norm, div_mul_cancel₀ _ hcard_pos.ne'] at hray
  rwa [hv_quad]

/-- **Harman–Pronzato Ellipsoid Contact Lower Bound**:
For `M = infoMatrix f ξ ≻ 0`, locally $D$-optimal `ξ_star`, and `v` with `vᵀ M(ξ_star)⁻¹ v = |ι|`,
`harmanPronzatoConst |ι| (dPricingViolation f M⁻¹) ≤ vᵀ M⁻¹ v`. -/
theorem quadForm_ge_harmanPronzatoConst_of_contact {X ι : Type*} [Fintype X] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (f : X → ι → ℝ) {ξ : DiscreteDesign X}
    (hM : (infoMatrix f ξ).PosDef) {ξ_star : DiscreteDesign X}
    (hopt : IsLocallyDOptimal f ξ_star) {v : ι → ℝ}
    (hv : v ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ v) = (Fintype.card ι : ℝ)) :
    harmanPronzatoConst (Fintype.card ι) (dPricingViolation f (infoMatrix f ξ)⁻¹) ≤
      v ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ v) := by
  set M := infoMatrix f ξ
  set Mstar := infoMatrix f ξ_star
  set H := M⁻¹
  have hH_inv : H⁻¹ = M :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'))
  have htr1 : Matrix.trace (H * Mstar) ≤ (Fintype.card ι : ℝ) + dPricingViolation f H := by
    rw [trace_mul_infoMatrix]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ ξ_star.support) ↦
      mul_le_mul_of_nonneg_left (quadForm_le_card_add_dPricingViolationOn f H (Finset.mem_univ x))
        (ξ_star.apply_nonneg x)
    rwa [← Finset.sum_mul, ξ_star.sum_support_eq_one, one_mul] at hsum
  have htr2 : Matrix.trace (Mstar⁻¹ * H⁻¹) ≤ (Fintype.card ι : ℝ) := by
    rw [hH_inv, trace_mul_infoMatrix]
    have hkw := (isLocallyDOptimal_iff_quadForm_le_card f hopt.1).mp hopt
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ ξ.support) ↦
      mul_le_mul_of_nonneg_left (hkw x) (ξ.apply_nonneg x)
    rwa [← Finset.sum_mul, ξ.sum_support_eq_one, one_mul] at hsum
  exact posDef_inv_spectral_decomp hM.inv hopt.1 (dPricingViolation_nonneg f H) htr1 htr2 hv

/-- Every support point `x ∈ ξ_star.support` of a locally $D$-optimal design `ξ_star` achieves
equality `f(x)ᵀ M(ξ_star)⁻¹ f(x) = |ι|` in the Kiefer–Wolfowitz upper bound. -/
theorem quadForm_eq_card_of_mem_support_isLocallyDOptimal {X ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : X → ι → ℝ} {ξ_star : DiscreteDesign X} (hopt : IsLocallyDOptimal f ξ_star)
    {x : X} (hx : x ∈ ξ_star.support) :
    f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x) = (Fintype.card ι : ℝ) := by
  have hkw := (isLocallyDOptimal_iff_quadForm_le_card f hopt.1).mp hopt
  have hsum_zero :
      ∑ y ∈ ξ_star.support,
        ξ_star y * ((Fintype.card ι : ℝ) - f y ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f y)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ξ_star.sum_support_eq_one,
      one_mul, sum_quadForm_inv_infoMatrix_eq_card f ξ_star hopt.1, sub_self]
  have hnonneg : ∀ y ∈ ξ_star.support,
      0 ≤ ξ_star y * ((Fintype.card ι : ℝ) - f y ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f y)) :=
    fun y _ ↦ mul_nonneg (ξ_star.apply_nonneg y) (sub_nonneg.mpr (hkw y))
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero x hx) with
    hξ0 | hdiff0
  · exact absurd hξ0 (ξ_star.apply_pos_of_mem_support hx).ne'
  · linarith

/-- **Harman–Pronzato (2007) Theorem 2 (Support-Point Elimination)**:
If `M = infoMatrix f ξ ≻ 0` and
`f(x)ᵀ M⁻¹ f(x) < harmanPronzatoConst |ι| (dPricingViolation f M⁻¹)`,
then `ξ_star x = 0` for every locally $D$-optimal design `ξ_star`. -/
theorem eq_zero_of_isLocallyDOptimal_of_lt_harmanPronzatoConst {X ι : Type*} [Fintype X]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (f : X → ι → ℝ) {ξ : DiscreteDesign X}
    (hM : (infoMatrix f ξ).PosDef) {ξ_star : DiscreteDesign X}
    (hopt : IsLocallyDOptimal f ξ_star) {x : X}
    (hlt : f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x) <
      harmanPronzatoConst (Fintype.card ι) (dPricingViolation f (infoMatrix f ξ)⁻¹)) :
    ξ_star x = 0 := by
  by_contra hx_ne
  have hv := quadForm_eq_card_of_mem_support_isLocallyDOptimal hopt
    ((ξ_star.mem_support_iff).mpr hx_ne)
  linarith [quadForm_ge_harmanPronzatoConst_of_contact f hM hopt hv]

/-- Corollary: any point strictly below the Harman–Pronzato threshold is not in `ξ_star.support`. -/
theorem notMem_support_of_isLocallyDOptimal_of_lt_harmanPronzatoConst {X ι : Type*} [Fintype X]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (f : X → ι → ℝ) {ξ : DiscreteDesign X}
    (hM : (infoMatrix f ξ).PosDef) {ξ_star : DiscreteDesign X}
    (hopt : IsLocallyDOptimal f ξ_star) {x : X}
    (hlt : f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x) <
      harmanPronzatoConst (Fintype.card ι) (dPricingViolation f (infoMatrix f ξ)⁻¹)) :
    x ∉ ξ_star.support := by
  rw [DiscreteDesign.mem_support_iff, not_not]
  exact eq_zero_of_isLocallyDOptimal_of_lt_harmanPronzatoConst f hM hopt hlt

/-- Monotonicity variant: any upper bound `ε' ≥ dPricingViolation f M⁻¹` yields a valid
conservative elimination threshold `harmanPronzatoConst |ι| ε'` when `2 ≤ |ι|`. -/
theorem eq_zero_of_isLocallyDOptimal_of_lt_harmanPronzatoConst_of_le {X ι : Type*} [Fintype X]
    [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι) (f : X → ι → ℝ)
    {ξ : DiscreteDesign X} (hM : (infoMatrix f ξ).PosDef) {ξ_star : DiscreteDesign X}
    (hopt : IsLocallyDOptimal f ξ_star) {ε' : ℝ}
    (hε : dPricingViolation f (infoMatrix f ξ)⁻¹ ≤ ε') {x : X}
    (hlt : f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x) < harmanPronzatoConst (Fintype.card ι) ε') :
    ξ_star x = 0 := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hanti := harmanPronzatoConst_anti hcard (dPricingViolation_nonneg f (infoMatrix f ξ)⁻¹) hε
  exact eq_zero_of_isLocallyDOptimal_of_lt_harmanPronzatoConst f hM hopt (hlt.trans_le hanti)

end Elimination

/-! ### 4. Concrete Positive and Sharpness Witness -/

section Witness

/-- Concrete 4-point witness in `ℝ²`: for `(1, 0), (0, 1), (1/2, 0), (0, 1/2)` and uniform `ξ`,
`h₂(6/5) = (16 - 4√6)/5 > 4/5` eliminates both interior points (`ξ_star 2 = 0`, `ξ_star 3 = 0`)
while retaining both optimal boundary points (`ξ_star 0 ≠ 0`, `ξ_star 1 ≠ 0`). -/
theorem exists_harmanPronzato_elimination_witness :
    ∃ (f : Fin 4 → Fin 2 → ℝ) (ξ ξ_star : DiscreteDesign (Fin 4)),
      (infoMatrix f ξ).PosDef ∧ IsLocallyDOptimal f ξ_star ∧
      f 2 ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f 2) <
        harmanPronzatoConst 2 (dPricingViolation f (infoMatrix f ξ)⁻¹) ∧
      f 3 ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f 3) <
        harmanPronzatoConst 2 (dPricingViolation f (infoMatrix f ξ)⁻¹) ∧
      ξ_star 2 = 0 ∧ ξ_star 3 = 0 ∧
      harmanPronzatoConst 2 (dPricingViolation f (infoMatrix f ξ)⁻¹) ≤
        f 0 ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f 0) ∧
      harmanPronzatoConst 2 (dPricingViolation f (infoMatrix f ξ)⁻¹) ≤
        f 1 ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f 1) ∧
      ξ_star 0 ≠ 0 ∧ ξ_star 1 ≠ 0 := by
  let f : Fin 4 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1], ![1 / 2, 0], ![0, 1 / 2] ]
  let ξ : DiscreteDesign (Fin 4) := DiscreteDesign.empiricalFin (by norm_num : 0 < 4) id
  let ξ_star : DiscreteDesign (Fin 4) :=
    DiscreteDesign.mix (DiscreteDesign.dirac (0 : Fin 4)) (DiscreteDesign.dirac (1 : Fin 4))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hM_ξ : infoMatrix f ξ = (5 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [infoMatrix_empiricalFin]; ext i j
    fin_cases i <;> fin_cases j <;> simp [f, Fin.sum_univ_four, elemInfoMatrix_apply] <;> norm_num
  have hM_pos : (infoMatrix f ξ).PosDef :=
    hM_ξ ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 5 / 16)
  have hH_ξ : (infoMatrix f ξ)⁻¹ = (16 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_ξ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hM_star : infoMatrix f ξ_star = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [infoMatrix_mix, infoMatrix_dirac, infoMatrix_dirac, show (1 : ℝ) - 1 / 2 =
      1 / 2 by norm_num]
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, elemInfoMatrix_apply]
  have hH_star : (infoMatrix f ξ_star)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_star, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hopt : IsLocallyDOptimal f ξ_star := by
    rw [isLocallyDOptimal_iff_quadForm_le_card f
      (hM_star ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2))]
    intro x; rw [hH_star]
    fin_cases x <;> simp [f, dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;> norm_num
  have hq0 : f 0 ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f 0) = 16 / 5 := by
    rw [hH_ξ]; simp [f, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hq1 : f 1 ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f 1) = 16 / 5 := by
    rw [hH_ξ]; simp [f, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hq2 : f 2 ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f 2) = 4 / 5 := by
    rw [hH_ξ]; simp [f, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  have hq3 : f 3 ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f 3) = 4 / 5 := by
    rw [hH_ξ]; simp [f, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  have hviol : dPricingViolation f (infoMatrix f ξ)⁻¹ = 6 / 5 := by
    refine le_antisymm ((dPricingViolation_le_iff f _ (by norm_num)).mpr fun x ↦ ?_) ?_
    · fin_cases x <;> simp [hq0, hq1, hq2, hq3] <;> norm_num
    · have hle := sub_le_dPricingViolationOn f (infoMatrix f ξ)⁻¹ (Finset.mem_univ (0 : Fin 4))
      rw [← dPricingViolation_def] at hle; simp [hq0] at hle; linarith
  have hconst_gt : (4 / 5 : ℝ) < harmanPronzatoConst 2 (dPricingViolation f (infoMatrix f ξ)⁻¹) :=
    by
    rw [hviol, harmanPronzatoConst]
    have hrad : (6 / 5 : ℝ) * (4 + 6 / 5 - 4 / (2 : ℕ)) = (4 / 5 * Real.sqrt 6) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsqrt6 : Real.sqrt 6 < 5 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hrad, Real.sqrt_sq (by positivity)]; norm_num at hsqrt6 ⊢; linarith
  have hconst_le : harmanPronzatoConst 2 (dPricingViolation f (infoMatrix f ξ)⁻¹) ≤ 16 / 5 := by
    have := harmanPronzatoConst_le_card (p := 2) (dPricingViolation_nonneg f (infoMatrix f ξ)⁻¹)
    norm_num at this ⊢; linarith
  have hlt2 : f 2 ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f 2) <
      harmanPronzatoConst 2 (dPricingViolation f (infoMatrix f ξ)⁻¹) := by linarith
  have hlt3 : f 3 ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f 3) <
      harmanPronzatoConst 2 (dPricingViolation f (infoMatrix f ξ)⁻¹) := by linarith
  have hξ0 : ξ_star 0 ≠ 0 := by
    simp [ξ_star, DiscreteDesign.mix_apply, DiscreteDesign.dirac_apply]; norm_num
  have hξ1 : ξ_star 1 ≠ 0 := by
    simp [ξ_star, DiscreteDesign.mix_apply, DiscreteDesign.dirac_apply]
  exact ⟨f, ξ, ξ_star, hM_pos, hopt, hlt2, hlt3,
    eq_zero_of_isLocallyDOptimal_of_lt_harmanPronzatoConst f hM_pos hopt (by simpa using hlt2),
    eq_zero_of_isLocallyDOptimal_of_lt_harmanPronzatoConst f hM_pos hopt (by simpa using hlt3),
    by linarith, by linarith, hξ0, hξ1⟩

end Witness

end ProbabilityTheory
