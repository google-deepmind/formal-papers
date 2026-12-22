module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite Arithmetic Progressions and Discrete Fourier Discrepancy on $\mathbb{Z}/p\mathbb{Z}$

This module develops finite arithmetic progressions in commutative additive monoids, standard
additive character orthogonality on $\mathbb{Z}/N\mathbb{Z}$, the prime-modulus discrete Fourier
$L^1$ bound for arithmetic-progression indicator sums, and two-dimensional progression discrepancy
estimates for subsets and bivariate polynomial zero loci over $\mathbb{Z}/p\mathbb{Z}$.

## Main declarations

- `ZMod.sum_stdAddChar_mul`, `ZMod.sum_stdAddChar_mul_right`: orthogonality of `ZMod.stdAddChar`
  on $\mathbb{Z}/N\mathbb{Z}$.
- `Finset.IsArithProgression`, `Finset.isArithProgression_iff`,
  `Finset.isArithProgression_iff_exists_image_range`, `Finset.IsArithProgression.image`,
  `Finset.isArithProgression_univ_zmod`: finite arithmetic progressions and closure properties.
- `ZMod.indicatorFourierSum`, `ZMod.sum_norm_indicatorFourierSum_le`: discrete Fourier transform of
  a subset indicator on $\mathbb{Z}/N\mathbb{Z}$ and its prime-modulus $L^1$ bound on progressions.
- `ZMod.abs_card_mem_prod_sub_le_nine_mul_sq_log`,
  `ZMod.abs_card_bivariate_zero_mem_prod_sub_le_nine_mul_sq_log`: two-dimensional Fourier
  discrepancy bounds on products of arithmetic progressions in $(\mathbb{Z}/p\mathbb{Z})^2$.

## References

* Diana Al Zareef, Ahmad El Hajj, Hassan Ibrahim, Antoine Zurek, *Convergence of a semi-explicit
  scheme for a one dimensional periodic nonlocal eikonal equation modeling dislocation
  dynamics*, arXiv:2501.18428 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace ZMod

section CharacterOrthogonality

variable {N : ℕ} [NeZero N]

/-- Orthogonality of the standard additive character on $\mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$):
$\sum_{x \in \mathbb{Z}/N\mathbb{Z}} e(a x / N)$ equals $N$ when $a = 0$ and $0$ otherwise. -/
@[simp]
theorem sum_stdAddChar_mul (a : ZMod N) :
    (∑ x : ZMod N, (ZMod.stdAddChar (a * x) : ℂ)) = if a = 0 then (N : ℂ) else 0 := by
  simp_rw [mul_comm a]
  have h := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar N)
  rw [ZMod.card] at h; exact h.trans (by split_ifs <;> simp)

grind_pattern sum_stdAddChar_mul => ZMod.stdAddChar (a * _)

/-- Right-multiplied orthogonality of the standard additive character on $\mathbb{Z}/N\mathbb{Z}$
($N \ne 0$): $\sum_{x \in \mathbb{Z}/N\mathbb{Z}} e(x a / N)$ equals $N$ when $a = 0$ and $0$
otherwise. -/
@[simp]
theorem sum_stdAddChar_mul_right (a : ZMod N) :
    (∑ x : ZMod N, (ZMod.stdAddChar (x * a) : ℂ)) = if a = 0 then (N : ℂ) else 0 := by
  simp_rw [mul_comm _ a]; exact sum_stdAddChar_mul a

grind_pattern sum_stdAddChar_mul_right => ZMod.stdAddChar (_ * a)

end CharacterOrthogonality

end ZMod

namespace Finset

section ArithProgression

/-- A finite subset $I$ of a commutative additive monoid $\alpha$ is a finite arithmetic
progression if there exist $a, d \in \alpha$ and $L \in \mathbb{N}$ such that
$I = \{a + k \cdot d : 0 \le k < L\}$. -/
def IsArithProgression {α : Type*} [AddCommMonoid α] (I : Finset α) : Prop :=
  ∃ (a d : α) (L : ℕ), ∀ x : α, x ∈ I ↔ ∃ k < L, x = a + k • d

/-- Definitional unfolding of `Finset.IsArithProgression`. -/
lemma isArithProgression_def {α : Type*} [AddCommMonoid α] (I : Finset α) :
    I.IsArithProgression = ∃ (a d : α) (L : ℕ), ∀ x : α, x ∈ I ↔ ∃ k < L, x = a + k • d := rfl

/-- Logical characterization of `Finset.IsArithProgression`. -/
@[grind =]
theorem isArithProgression_iff {α : Type*} [AddCommMonoid α] {I : Finset α} :
    I.IsArithProgression ↔ ∃ (a d : α) (L : ℕ), ∀ x : α, x ∈ I ↔ ∃ k < L, x = a + k • d :=
  Iff.rfl

/-- Under decidable equality, $I \subseteq \alpha$ is a finite arithmetic progression if and only
if $I$ is the image of `Finset.range L` under $k \mapsto a + k \cdot d$ for some $a, d \in \alpha$
and $L \in \mathbb{N}$. -/
theorem isArithProgression_iff_exists_image_range {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {I : Finset α} :
    I.IsArithProgression ↔ ∃ (a d : α) (L : ℕ), I = (range L).image (fun k ↦ a + k • d) := by
  rw [isArithProgression_iff]
  refine ⟨fun ⟨a, d, L, h⟩ ↦ ⟨a, d, L, ext fun x ↦ ?_⟩,
    fun ⟨a, d, L, h⟩ ↦ ⟨a, d, L, fun x ↦ ?_⟩⟩ <;> rw [h, mem_image]
  · exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k, mem_range.mpr hk, hxk.symm⟩,
      fun ⟨k, hk, hxk⟩ ↦ ⟨k, mem_range.mp hk, hxk.symm⟩⟩
  · exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k, mem_range.mp hk, hxk.symm⟩,
      fun ⟨k, hk, hxk⟩ ↦ ⟨k, mem_range.mpr hk, hxk.symm⟩⟩

/-- The empty finset is a finite arithmetic progression. -/
@[simp]
theorem isArithProgression_empty {α : Type*} [AddCommMonoid α] :
    (∅ : Finset α).IsArithProgression :=
  ⟨0, 0, 0, fun _ ↦ by simp⟩

/-- Every singleton finset is a finite arithmetic progression. -/
@[simp]
theorem isArithProgression_singleton {α : Type*} [AddCommMonoid α] (a : α) :
    ({a} : Finset α).IsArithProgression :=
  ⟨a, 0, 1, fun _ ↦ ⟨fun hx ↦ ⟨0, Nat.zero_lt_one, by simp [mem_singleton.mp hx]⟩,
    fun ⟨_, _, hxk⟩ ↦ by simp [hxk]⟩⟩

/-- The image of `Finset.range L` under $k \mapsto a + k \cdot d$ is an arithmetic progression. -/
theorem isArithProgression_image_range {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (a d : α) (L : ℕ) :
    ((range L).image (fun k ↦ a + k • d)).IsArithProgression :=
  isArithProgression_iff_exists_image_range.mpr ⟨a, d, L, rfl⟩

/-- For non-zero $N \in \mathbb{N}$, $\mathbb{Z}/N\mathbb{Z}$ is a finite arithmetic progression. -/
@[simp]
theorem isArithProgression_univ_zmod (N : ℕ) [NeZero N] :
    (Finset.univ : Finset (ZMod N)).IsArithProgression :=
  ⟨0, 1, N, fun x ↦ ⟨fun _ ↦ ⟨x.val, x.val_lt, by simp⟩, fun _ ↦ mem_univ x⟩⟩

/-- Additive monoid homomorphisms preserve finite arithmetic progressions under `Finset.image`. -/
theorem IsArithProgression.image {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [DecidableEq β] {F : Type*} [FunLike F α β] [AddMonoidHomClass F α β] (f : F)
    {I : Finset α} (hI : I.IsArithProgression) :
    (I.image f).IsArithProgression := by
  rcases hI with ⟨a, d, L, h⟩
  refine ⟨f a, f d, L, fun y ↦ ?_⟩
  rw [mem_image]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun ⟨k, hk, hy⟩ ↦ ⟨a + k • d, (h _).mpr ⟨k, hk, rfl⟩, ?_⟩⟩
  · rcases (h x).mp hx with ⟨k, hk, rfl⟩
    exact ⟨k, hk, by rw [← hy, map_add, map_nsmul]⟩
  · rw [hy, map_add, map_nsmul]

/-- Nontrivial positive witness for `Finset.IsArithProgression` on $\mathbb{Z}$. -/
theorem exists_nontrivial_isArithProgression :
    ∃ (α : Type) (_ : AddCommGroup α) (_ : Nontrivial α) (I : Finset α),
      I.card = 3 ∧ I.IsArithProgression := by
  refine ⟨ℤ, inferInstance, inferInstance, {0, 1, 2}, by decide, 0, 1, 3, fun x ↦ ?_⟩
  simp only [mem_insert, mem_singleton, zero_add, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun ⟨k, hk, hxk⟩ ↦ by subst hxk; omega⟩
  rintro (rfl | rfl | rfl) <;> [exact ⟨0, by omega, by simp⟩; exact ⟨1, by omega, by simp⟩;
    exact ⟨2, by omega, by simp⟩]

/-- Nontrivial negative witness for `Finset.IsArithProgression` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isArithProgression :
    ∃ (α : Type) (_ : AddCommGroup α) (_ : Nontrivial α) (I : Finset α),
      ¬ I.IsArithProgression := by
  refine ⟨ℤ, inferInstance, inferInstance, {0, 1, 3}, ?_⟩
  rintro ⟨a, d, L, h⟩
  rcases (h 0).mp (by simp) with ⟨k₀, hk₀, h0⟩; rcases (h 1).mp (by simp) with ⟨k₁, hk₁, h1⟩
  rcases (h 3).mp (by simp) with ⟨k₃, hk₃, h3⟩
  simp only [nsmul_eq_mul, mul_comm _ d] at h0 h1 h3
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨k₁ - k₀, by linarith⟩) with rfl | rfl
  · have h2 := (h 2).mpr ⟨k₀ + 2, by omega, by simp; linarith⟩; simp at h2
  · have h2 := (h 2).mpr ⟨k₃ + 1, by omega, by simp; linarith⟩; simp at h2

end ArithProgression

end Finset

namespace ZMod

section IndicatorFourier

/-- The unnormalized discrete Fourier sum $\sum_{x \in I} e(\xi x / N)$ of the indicator function
of $I \subseteq \mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$) at frequency $\xi$. -/
noncomputable def indicatorFourierSum {N : ℕ} [NeZero N] (I : Finset (ZMod N)) (ξ : ZMod N) : ℂ :=
  ∑ x ∈ I, ZMod.stdAddChar (ξ * x)

/-- Definitional unfolding of `ZMod.indicatorFourierSum`. -/
lemma indicatorFourierSum_def {N : ℕ} [NeZero N] (I : Finset (ZMod N)) (ξ : ZMod N) :
    indicatorFourierSum I ξ = ∑ x ∈ I, ZMod.stdAddChar (ξ * x) := rfl

/-- At zero frequency, `ZMod.indicatorFourierSum` evaluates to `I.card`. -/
@[simp, grind =]
theorem indicatorFourierSum_zero {N : ℕ} [NeZero N] (I : Finset (ZMod N)) :
    indicatorFourierSum I 0 = (I.card : ℂ) := by simp [indicatorFourierSum_def]

/-- The indicator Fourier sum of the empty subset vanishes identically. -/
@[simp, grind =]
theorem indicatorFourierSum_empty {N : ℕ} [NeZero N] (ξ : ZMod N) :
    indicatorFourierSum (∅ : Finset (ZMod N)) ξ = 0 := by simp [indicatorFourierSum_def]

/-- Character orthogonality evaluation of `ZMod.indicatorFourierSum` on `Finset.univ`. -/
@[simp, grind =]
theorem indicatorFourierSum_univ {N : ℕ} [NeZero N] (ξ : ZMod N) :
    indicatorFourierSum (Finset.univ : Finset (ZMod N)) ξ = if ξ = 0 then (N : ℂ) else 0 :=
  sum_stdAddChar_mul ξ

/-- Pointwise evaluation of `ZMod.indicatorFourierSum` on a singleton `{a}`. -/
@[simp, grind =]
theorem indicatorFourierSum_singleton {N : ℕ} [NeZero N] (a ξ : ZMod N) :
    indicatorFourierSum ({a} : Finset (ZMod N)) ξ = ZMod.stdAddChar (ξ * a) := by
  simp [indicatorFourierSum_def]

private lemma inv_le_log_add_half_sub_log_sub_half {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ)⁻¹ ≤ Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := fun t ⟨ht0, ht1⟩ ↦ by
    have h1p : 1 + t ≠ 0 := by linarith
    have h1m : 1 - t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using (((hasDerivAt_id t).const_add 1).log h1p)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa [neg_div] using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m)
    have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    have hprod : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p, h1m, hprod]; ring
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (Set.Ioo_subset_Icc_self
        (by rwa [interior_Icc] at ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rcases Set.Ioo_subset_Icc_self (by rwa [interior_Icc] at ht) with ⟨ht0, ht1⟩
        rw [(hg_deriv t ⟨ht0, ht1⟩).deriv]
        exact div_nonneg (by positivity) (by nlinarith)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  set t : ℝ := (2 * (a : ℝ))⁻¹
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by positivity, by dsimp [t]; rw [inv_eq_one_div]; gcongr; linarith⟩
  have hg0 : g 0 ≤ g t := hg_mono ⟨le_rfl, by norm_num⟩ ht_mem ht_mem.1
  have hg0_val : g 0 = 0 := by simp [g]
  have hgt_eq : g t = Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1) - (a : ℝ)⁻¹ := by
    dsimp [g, t]
    have h2a_pos : (0 : ℝ) < 2 * a := by positivity
    rw [show 1 + (2 * (a : ℝ))⁻¹ = (2 * (a : ℝ) + 1) / (2 * (a : ℝ)) by field_simp,
      show 1 - (2 * (a : ℝ))⁻¹ = (2 * (a : ℝ) - 1) / (2 * (a : ℝ)) by field_simp,
      Real.log_div (by linarith) h2a_pos.ne', Real.log_div (by linarith) h2a_pos.ne']
    field_simp [ha_pos.ne']; ring
  linarith

private lemma sum_Icc_inv_sin_le_mul_log {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∑ a ∈ Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹ ≤ p * Real.log p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hodd : 2 * (p / 2) + 1 = p := by rcases hp.eq_two_or_odd with rfl | hmod <;> omega
  have htele : ∀ K : ℕ,
      ∑ a ∈ Icc 1 K, (Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1)) =
        Real.log (2 * (K : ℝ) + 1) := fun K ↦ by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Nat.cast_add, Nat.cast_one]; ring_nf
  have hlog_sum : ∑ a ∈ Icc 1 (p / 2), (a : ℝ)⁻¹ ≤ Real.log p :=
    (Finset.sum_le_sum fun a ha ↦ inv_le_log_add_half_sub_log_sub_half (mem_Icc.mp ha).1).trans_eq
      ((htele (p / 2)).trans (by exact_mod_cast congr_arg Real.log (by exact_mod_cast hodd)))
  have hsp : Icc 1 (p - 1) = Icc 1 (p / 2) ∪ Icc (p / 2 + 1) (p - 1) := by
    ext a; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 (p / 2)) (Icc (p / 2 + 1) (p - 1)) :=
    Finset.disjoint_left.mpr fun a h1 h2 ↦ by simp only [mem_Icc] at h1 h2; omega
  have hup : ∑ a ∈ Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * a / p))⁻¹ ≤
      ∑ b ∈ Icc 1 (p / 2), (Real.sin (Real.pi * b / p))⁻¹ := by
    rw [show ∑ a ∈ Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * a / p))⁻¹ =
        ∑ b ∈ Icc 1 (p - 1 - p / 2), (Real.sin (Real.pi * b / p))⁻¹ from
      Finset.sum_nbij (p - ·) (fun a ha ↦ by simp only [mem_Icc] at ha ⊢; omega)
        (fun a₁ h₁ a₂ h₂ h ↦ by simp only [mem_coe, mem_Icc] at h₁ h₂; dsimp at h; omega)
        (fun b hb ↦ ⟨p - b, by simp only [mem_coe, mem_Icc] at hb ⊢; omega, by
          simp only [mem_coe, mem_Icc] at hb; dsimp; omega⟩)
        fun a ha ↦ by
          simp only [mem_Icc] at ha
          rw [show Real.pi * ((p - a : ℕ) : ℝ) / p = Real.pi - Real.pi * a / p by
            rw [Nat.cast_sub (by omega)]; field_simp, Real.sin_pi_sub]]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb ↦ by simp only [mem_Icc] at hb ⊢; omega) fun b hb _ ↦ ?_
    simp only [mem_Icc] at hb
    have hbp : (b : ℝ) ≤ p := Nat.cast_le.mpr (by omega)
    exact inv_nonneg.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos])))
  have hjord : ∑ a ∈ Icc 1 (p / 2), (Real.sin (Real.pi * a / p))⁻¹ ≤
      ∑ a ∈ Icc 1 (p / 2), (p : ℝ) / (2 * a) := Finset.sum_le_sum fun a ha ↦ by
    simp only [mem_Icc] at ha
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha.1
    have h2ap : 2 * (a : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * a ≤ p)
    have hx2 : Real.pi * a / p ≤ Real.pi / 2 :=
      (div_le_div_iff₀ hp_pos two_pos).mpr (by nlinarith [Real.pi_pos])
    have hs : 2 * (a : ℝ) / p ≤ Real.sin (Real.pi * a / p) := by
      linarith [Real.mul_le_sin (by positivity) hx2,
        show 2 / Real.pi * (Real.pi * a / p) = 2 * (a : ℝ) / p by field_simp [Real.pi_ne_zero]]
    simpa only [inv_div] using inv_anti₀ (by positivity) hs
  calc ∑ a ∈ Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹
      = (∑ a ∈ Icc 1 (p / 2), _) + ∑ a ∈ Icc (p / 2 + 1) (p - 1), _ := by
        rw [hsp, Finset.sum_union hdisj]
    _ ≤ 2 * ∑ a ∈ Icc 1 (p / 2), (p : ℝ) / (2 * a) := by linarith
    _ = (p : ℝ) * ∑ a ∈ Icc 1 (p / 2), (a : ℝ)⁻¹ := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (p : ℝ) * Real.log p := mul_le_mul_of_nonneg_left hlog_sum hp_pos.le

private lemma norm_sum_range_stdAddChar_le_inv_sin {p a : ℕ} [NeZero p] (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 1) (L : ℕ) :
    ‖∑ k ∈ range L, ZMod.stdAddChar ((k : ZMod p) * (a : ZMod p))‖ ≤
      (Real.sin (Real.pi * a / p))⁻¹ := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hap : (a : ℝ) < p := by exact_mod_cast (by omega : a < p)
  have hsin_pos : 0 < Real.sin (Real.pi * a / p) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos]))
  have hpow : ∑ k ∈ range L, ZMod.stdAddChar ((k : ZMod p) * (a : ZMod p)) =
      ∑ k ∈ range L, (ZMod.stdAddChar (a : ZMod p)) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hea_ne : ZMod.stdAddChar (a : ZMod p) ≠ 1 := fun h1 ↦ by
    rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
    have := Nat.le_of_dvd ha1 ((ZMod.natCast_eq_zero_iff a p).mp (ZMod.injective_stdAddChar h1))
    omega
  have hdenom : ‖ZMod.stdAddChar (a : ZMod p) - 1‖ = 2 * Real.sin (Real.pi * a / p) := by
    have hexp : ZMod.stdAddChar (a : ZMod p) =
        Complex.exp (Complex.I * ((2 * (Real.pi * a / p) : ℝ) : ℂ)) := by
      rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * (Real.pi * ↑a / ↑p) / 2 = Real.pi * ↑a / ↑p by ring,
      Real.norm_of_nonneg (mul_pos zero_lt_two hsin_pos).le]
  have hnorm1 : ‖ZMod.stdAddChar (a : ZMod p)‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [hpow, geom_sum_eq hea_ne, norm_div, hdenom]
  have hnum : ‖(ZMod.stdAddChar (a : ZMod p)) ^ L - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_pow, hnorm1, one_pow, norm_one]; norm_num)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hsin_pos.ne'])

private lemma injOn_arithProgression_zmod {p L : ℕ} [Fact p.Prime] (a : ZMod p) {d : ZMod p}
    (hd0 : d ≠ 0) (hLp : L < p) :
    Set.InjOn (fun k : ℕ ↦ a + (k : ZMod p) * d) (Finset.range L) := by
  intro k₁ hk₁ k₂ hk₂ heq
  simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  have hmul : ((k₁ : ZMod p) - (k₂ : ZMod p)) * d = 0 := by linear_combination heq
  have hk_eq : (k₁ : ZMod p) = (k₂ : ZMod p) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd0)
  rw [← ZMod.val_natCast_of_lt (lt_trans hk₁ hLp), ← ZMod.val_natCast_of_lt (lt_trans hk₂ hLp),
    hk_eq]

private lemma isArithProgression_zmod_cases {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)}
    (hI : I.IsArithProgression) :
    I = ∅ ∨ I = Finset.univ ∨ (∃ a : ZMod p, I = {a}) ∨
      ∃ a d : ZMod p, d ≠ 0 ∧ 2 ≤ I.card ∧ I.card < p ∧
        I = (Finset.range I.card).image (fun k : ℕ ↦ a + (k : ZMod p) * d) := by
  rcases hI with ⟨a, d, L, h⟩
  have hI_eq : I = (Finset.range L).image (fun k : ℕ ↦ a + (k : ZMod p) * d) := by
    ext x; rw [h, Finset.mem_image]; simp only [Finset.mem_range, nsmul_eq_mul]
    exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk, hxk.symm⟩, fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk, hxk.symm⟩⟩
  rcases eq_or_ne L 0 with rfl | hL0
  · left; simp [hI_eq]
  rcases eq_or_ne d 0 with rfl | hd0
  · right; right; left; refine ⟨a, ext fun x ↦ ?_⟩
    rw [hI_eq, Finset.mem_image, Finset.mem_singleton]
    simp only [Finset.mem_range, mul_zero, add_zero]
    exact ⟨fun ⟨_, _, hxk⟩ ↦ hxk.symm, fun hxa ↦ ⟨0, Nat.pos_of_ne_zero hL0, hxa.symm⟩⟩
  rcases le_or_gt p L with hpL | hLp
  · right; left; ext x
    simp only [Finset.mem_univ, iff_true, hI_eq, Finset.mem_image, Finset.mem_range]
    let m : ZMod p := (x - a) * d⁻¹
    refine ⟨m.val, lt_of_lt_of_le m.val_lt hpL, ?_⟩
    rw [ZMod.natCast_zmod_val m, mul_assoc, inv_mul_cancel₀ hd0, mul_one, add_sub_cancel]
  · have hcard : I.card = L := by
      rw [hI_eq, Finset.card_image_of_injOn (injOn_arithProgression_zmod a hd0 hLp),
        Finset.card_range]
    rcases eq_or_ne L 1 with rfl | hL1
    · right; right; left; exact ⟨a, by simp [hI_eq]⟩
    · right; right; right; exact ⟨a, d, hd0, by omega, hcard ▸ hLp, hcard ▸ hI_eq⟩

/-- **Discrete Fourier $L^1$ Bound for Arithmetic Progressions on $\mathbb{Z}/p\mathbb{Z}$**: for
every prime $p$ and every finite arithmetic progression $I \subseteq \mathbb{Z}/p\mathbb{Z}$,
$\sum_{\xi \in \mathbb{Z}/p\mathbb{Z}} \bigl\|\sum_{x \in I} e(\xi x / p)\bigr\| \le 3 p \log p$. -/
theorem sum_norm_indicatorFourierSum_le {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)}
    (hI : I.IsArithProgression) :
    ∑ ξ : ZMod p, ‖indicatorFourierSum I ξ‖ ≤ 3 * (p : ℝ) * Real.log p := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlog3 : 1 ≤ 3 * Real.log p := by
    have h1 : 1 ≤ Real.log ((2 : ℝ) ^ (3 : ℕ)) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith [Real.log_le_log two_pos (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p)]
  have hnorm1 : ∀ x : ZMod p, ‖ZMod.stdAddChar x‖ = 1 := fun x ↦ by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rcases isArithProgression_zmod_cases hI with rfl | rfl | ⟨a, rfl⟩ | ⟨a, d, hd0, _, hcp, hI_eq⟩
  · simp only [indicatorFourierSum_empty, norm_zero, Finset.sum_const_zero]; nlinarith
  · simp only [indicatorFourierSum_univ]
    rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [hb]) (by simp)]; simp; nlinarith
  · simp only [indicatorFourierSum_singleton, hnorm1, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]; nlinarith
  · have hp3 : 3 ≤ p := by omega
    have hlog1 : 1 ≤ Real.log p := by
      have h3p : (3 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp3
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
    have hinj := injOn_arithProgression_zmod a hd0 hcp
    have h0_term : ‖indicatorFourierSum I 0‖ ≤ (p : ℝ) * Real.log p := by
      rw [indicatorFourierSum_zero, Complex.norm_natCast]
      have hc_le : (I.card : ℝ) ≤ p := Nat.cast_le.mpr hcp.le
      nlinarith
    have hne0_pt : ∀ ξ : ZMod p, ξ ≠ 0 →
        ‖indicatorFourierSum I ξ‖ ≤ (Real.sin (Real.pi * (ξ * d).val / p))⁻¹ := fun ξ hξ ↦ by
      nth_rw 1 [hI_eq]
      rw [indicatorFourierSum_def, Finset.sum_image hinj]
      have hfact : ∑ k ∈ range I.card, ZMod.stdAddChar (ξ * (a + (k : ZMod p) * d)) =
          ZMod.stdAddChar (ξ * a) *
            ∑ k ∈ range I.card, ZMod.stdAddChar ((k : ZMod p) * ((ξ * d).val : ZMod p)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ZMod.natCast_zmod_val, ← AddChar.map_add_eq_mul]; congr 1; ring
      rw [hfact, norm_mul, hnorm1, one_mul]
      have hval_pos : 1 ≤ (ξ * d).val :=
        Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero (ξ * d)).mpr (mul_ne_zero hξ hd0))
      exact norm_sum_range_stdAddChar_le_inv_sin hval_pos (by have := (ξ * d).val_lt; omega) I.card
    have hne0_sum : ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I ξ‖ ≤
        (p : ℝ) * Real.log p := by
      calc ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I ξ‖
          ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), (Real.sin (Real.pi * (ξ * d).val / p))⁻¹ :=
            Finset.sum_le_sum fun ξ hξ ↦ hne0_pt ξ (Finset.ne_of_mem_erase hξ)
        _ = ∑ m ∈ Icc 1 (p - 1), (Real.sin (Real.pi * m / p))⁻¹ :=
            Finset.sum_nbij (fun ξ ↦ (ξ * d).val)
              (fun ξ hξ ↦ mem_Icc.mpr
                ⟨ZMod.val_pos.mpr (mul_ne_zero (Finset.ne_of_mem_erase hξ) hd0),
                  by have := (ξ * d).val_lt; omega⟩)
              (fun _ _ _ _ heq ↦ mul_right_cancel₀ hd0 (ZMod.val_injective p heq))
              (fun m hm ↦ by
                simp only [mem_coe, mem_Icc] at hm
                refine ⟨(m : ZMod p) * d⁻¹,
                  Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, mem_univ _⟩), ?_⟩
                · have hm0 := (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hd0)
                  have := ZMod.val_natCast_of_lt (by omega : m < p)
                  rw [hm0, ZMod.val_zero] at this; omega
                · dsimp; rw [mul_assoc, inv_mul_cancel₀ hd0, mul_one]
                  exact ZMod.val_natCast_of_lt (by omega))
              (fun _ _ ↦ rfl)
        _ ≤ (p : ℝ) * Real.log p := sum_Icc_inv_sin_le_mul_log hp hp3
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    nlinarith

end IndicatorFourier

section ProgressionDiscrepancy

private lemma card_filter_mem_prod_eq_fourier {p : ℕ} [NeZero p]
    (S : Finset (ZMod p × ZMod p)) (I₁ I₂ : Finset (ZMod p)) :
    ((S.filter (fun z ↦ z.1 ∈ I₁ ∧ z.2 ∈ I₂)).card : ℂ) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ r : ZMod p × ZMod p,
        indicatorFourierSum I₁ (-r.1) * indicatorFourierSum I₂ (-r.2) *
          ∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h1d (I : Finset (ZMod p)) (x : ZMod p) :
      (∑ ξ : ZMod p, indicatorFourierSum I (-ξ) * ZMod.stdAddChar (ξ * x)) =
        if x ∈ I then (p : ℂ) else 0 := by
    simp_rw [indicatorFourierSum_def, Finset.sum_mul]; rw [Finset.sum_comm]
    have hinner : ∀ u ∈ I, (∑ ξ : ZMod p, ZMod.stdAddChar (-ξ * u) * ZMod.stdAddChar (ξ * x)) =
        if u = x then (p : ℂ) else 0 := fun u _ ↦ by
      have hchar : ∀ ξ : ZMod p, ZMod.stdAddChar (-ξ * u) * ZMod.stdAddChar (ξ * x) =
          ZMod.stdAddChar (ξ * (x - u)) := fun ξ ↦ by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      simp_rw [hchar, sum_stdAddChar_mul_right, sub_eq_zero, eq_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  have hsum : (∑ r : ZMod p × ZMod p, indicatorFourierSum I₁ (-r.1) *
        indicatorFourierSum I₂ (-r.2) * ∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)) =
      (p : ℂ) ^ 2 * ((S.filter (fun z ↦ z.1 ∈ I₁ ∧ z.2 ∈ I₂)).card : ℂ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hterm : ∀ z ∈ S, (∑ r : ZMod p × ZMod p, indicatorFourierSum I₁ (-r.1) *
          indicatorFourierSum I₂ (-r.2) * ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)) =
        if z.1 ∈ I₁ ∧ z.2 ∈ I₂ then (p : ℂ) ^ 2 else 0 := fun z _ ↦ by
      rw [Fintype.sum_prod_type]
      have hprod (r₁ r₂ : ZMod p) :
          indicatorFourierSum I₁ (-r₁) * indicatorFourierSum I₂ (-r₂) *
            ZMod.stdAddChar (r₁ * z.1 + r₂ * z.2) =
          (indicatorFourierSum I₁ (-r₁) * ZMod.stdAddChar (r₁ * z.1)) *
            (indicatorFourierSum I₂ (-r₂) * ZMod.stdAddChar (r₂ * z.2)) := by
        rw [AddChar.map_add_eq_mul]; ring
      simp_rw [hprod, ← Finset.mul_sum, ← Finset.sum_mul, h1d]
      by_cases h1 : z.1 ∈ I₁ <;> by_cases h2 : z.2 ∈ I₂ <;> simp [h1, h2, sq]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum, inv_mul_cancel_left₀ (pow_ne_zero 2 hp0)]

/-- **Two-Dimensional Arithmetic-Progression Fourier Discrepancy Bound**: for any prime $p$,
subset $S \subseteq (\mathbb{Z}/p\mathbb{Z})^2$, finite arithmetic progressions
$I_1, I_2 \subseteq \mathbb{Z}/p\mathbb{Z}$, and uniform bound $B$ on all non-zero-frequency
linear exponential sums $\bigl\|\sum_{(x, y) \in S} e((r_1 x + r_2 y) / p)\bigr\| \le B$
($(r_1, r_2) \ne (0, 0)$),
$\bigl||S \cap (I_1 \times I_2)| - \frac{|I_1||I_2|}{p^2} |S|\bigr| \le 9 B (\log p)^2$. -/
theorem abs_card_mem_prod_sub_le_nine_mul_sq_log {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p × ZMod p)) {I₁ I₂ : Finset (ZMod p)}
    (hI₁ : I₁.IsArithProgression) (hI₂ : I₂.IsArithProgression) {B : ℝ}
    (hB : ∀ r : ZMod p × ZMod p, r ≠ (0, 0) →
      ‖∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)‖ ≤ B) :
    |((S.filter (fun z ↦ z.1 ∈ I₁ ∧ z.2 ∈ I₂)).card : ℝ) -
        ((I₁.card : ℝ) * (I₂.card : ℝ) / (p : ℝ) ^ 2) * (S.card : ℝ)| ≤
      9 * B * (Real.log p) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hB_nn : 0 ≤ B :=
    (norm_nonneg _).trans (hB (1, 0) fun h ↦ one_ne_zero (Prod.mk.inj h).1)
  set Δ : ℝ := ((S.filter (fun z ↦ z.1 ∈ I₁ ∧ z.2 ∈ I₂)).card : ℝ) -
    ((I₁.card : ℝ) * (I₂.card : ℝ) / (p : ℝ) ^ 2) * (S.card : ℝ)
  have hdiff_c : (Δ : ℂ) = ((p : ℂ) ^ 2)⁻¹ * ∑ r ∈ Finset.univ.erase (0, 0),
      indicatorFourierSum I₁ (-r.1) * indicatorFourierSum I₂ (-r.2) *
        ∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2) := by
    dsimp only [Δ]; push_cast
    rw [card_filter_mem_prod_eq_fourier S I₁ I₂,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : ZMod p × ZMod p))]
    simp only [neg_zero, indicatorFourierSum_zero, zero_mul, add_zero, AddChar.map_zero_eq_one,
      Finset.sum_const, nsmul_eq_mul, mul_one]; ring
  have hl1 (I : Finset (ZMod p)) (hI : I.IsArithProgression) :
      ∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖ ≤ 3 * (p : ℝ) * Real.log p :=
    (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun ξ ↦ ‖indicatorFourierSum I ξ‖)).trans_le
      (sum_norm_indicatorFourierSum_le hI)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_c, norm_mul, norm_inv, norm_pow,
    Complex.norm_natCast]
  have hsum_le : ‖∑ r ∈ Finset.univ.erase (0, 0),
        indicatorFourierSum I₁ (-r.1) * indicatorFourierSum I₂ (-r.2) *
          ∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)‖ ≤
      B * (3 * (p : ℝ) * Real.log p) * (3 * (p : ℝ) * Real.log p) := by
    calc ‖∑ r ∈ Finset.univ.erase (0, 0),
          indicatorFourierSum I₁ (-r.1) * indicatorFourierSum I₂ (-r.2) *
            ∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)‖
        ≤ ∑ r ∈ Finset.univ.erase (0, 0),
            ‖indicatorFourierSum I₁ (-r.1)‖ * ‖indicatorFourierSum I₂ (-r.2)‖ * B :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ by
            rw [norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_left (hB r (Finset.ne_of_mem_erase hr)) (by positivity))
      _ ≤ ∑ r : ZMod p × ZMod p,
            ‖indicatorFourierSum I₁ (-r.1)‖ * ‖indicatorFourierSum I₂ (-r.2)‖ * B :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
      _ = B * (∑ r₁ : ZMod p, ‖indicatorFourierSum I₁ (-r₁)‖) *
            (∑ r₂ : ZMod p, ‖indicatorFourierSum I₂ (-r₂)‖) := by
          rw [Fintype.sum_prod_type]; simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ B * (3 * (p : ℝ) * Real.log p) * (3 * (p : ℝ) * Real.log p) := by
          have h1_nn : 0 ≤ ∑ r₁ : ZMod p, ‖indicatorFourierSum I₁ (-r₁)‖ :=
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          have h2_nn : 0 ≤ ∑ r₂ : ZMod p, ‖indicatorFourierSum I₂ (-r₂)‖ :=
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hl1 I₁ hI₁) hB_nn) (hl1 I₂ hI₂) h2_nn
            (mul_nonneg hB_nn (h1_nn.trans (hl1 I₁ hI₁)))
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
    (by field_simp [hp_pos.ne']; ring)

/-- **Bivariate Polynomial Zero-Locus Progression Discrepancy Bound**: for any prime $p$,
$f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$, finite arithmetic progressions
$I_1, I_2 \subseteq \mathbb{Z}/p\mathbb{Z}$, and $B \in \mathbb{R}$ such that either
$\deg(f) = 0$ with $B \ge 0$ or every non-zero frequency $r \in (\mathbb{Z}/p\mathbb{Z})^2$
satisfies $\bigl\|\sum_{f(x, y) = 0} e((r_1 x + r_2 y) / p)\bigr\| \le B$, the number of zeros of
$f$ in $I_1 \times I_2$ deviates from $\frac{|I_1||I_2|}{p^2} |V_{\mathbb{Z}/p\mathbb{Z}}(f)|$ by
at most $9 B (\log p)^2$. -/
theorem abs_card_bivariate_zero_mem_prod_sub_le_nine_mul_sq_log {p : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 2) (ZMod p)) {I₁ I₂ : Finset (ZMod p)}
    (hI₁ : I₁.IsArithProgression) (hI₂ : I₂.IsArithProgression) {B : ℝ}
    (hB : (f.totalDegree = 0 ∧ 0 ≤ B) ∨
      ∀ r : ZMod p × ZMod p, r ≠ (0, 0) →
        ‖∑ z ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun z ↦ MvPolynomial.eval ![z.1, z.2] f = 0),
          ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)‖ ≤ B) :
    |((((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun z ↦ MvPolynomial.eval ![z.1, z.2] f = 0)).filter
        (fun z ↦ z.1 ∈ I₁ ∧ z.2 ∈ I₂)).card : ℝ) -
      ((I₁.card : ℝ) * (I₂.card : ℝ) / (p : ℝ) ^ 2) *
        (((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun z ↦ MvPolynomial.eval ![z.1, z.2] f = 0)).card : ℝ)| ≤
      9 * B * (Real.log p) ^ 2 := by
  rcases hB with ⟨hf0, hB_nn⟩ | hB_exp
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hf0]
    set c := f.coeff 0
    by_cases hc : c = 0
    · have hfilt : (Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun z ↦ MvPolynomial.eval ![z.1, z.2] (MvPolynomial.C c) = 0) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ ↦ by simp [hc]
      have hprod : (Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun z ↦ z.1 ∈ I₁ ∧ z.2 ∈ I₂) = I₁ ×ˢ I₂ := by ext ⟨x, y⟩; simp
      rw [hfilt, hprod, Finset.card_product, Finset.card_univ, Fintype.card_prod, ZMod.card]
      have hz : ((I₁.card * I₂.card : ℕ) : ℝ) -
          (I₁.card : ℝ) * (I₂.card : ℝ) / (p : ℝ) ^ 2 * ((p * p : ℕ) : ℝ) = 0 := by
        push_cast; field_simp [hp_pos.ne']; ring
      rw [hz, abs_zero]; positivity
    · have hfilt : (Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun z ↦ MvPolynomial.eval ![z.1, z.2] (MvPolynomial.C c) = 0) = ∅ :=
        Finset.filter_false_of_mem fun _ _ ↦ by simp [hc]
      rw [hfilt]
      simp only [Finset.filter_empty, Finset.card_empty, CharP.cast_eq_zero, mul_zero, sub_zero,
        abs_zero]
      positivity
  · exact abs_card_mem_prod_sub_le_nine_mul_sq_log _ hI₁ hI₂ hB_exp

end ProgressionDiscrepancy

end ZMod
