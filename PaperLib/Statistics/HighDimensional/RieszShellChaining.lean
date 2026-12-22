module

public import PaperLib.Statistics.HighDimensional.RieszMaureyCovering

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Single-Shell Multi-Bucket Chaining for Bounded Riesz Systems

Dyadic shell decomposition of $u \mapsto u^2$ and the single-shell multi-bucket $L^2(\varepsilon)$
chaining bound used in the deterministic-sample Rademacher chaining estimate for bounded Riesz
systems (Brugiapaglia, Dirksen, Jung, and Rauhut, *Appl. Comput. Harmon. Anal.* **53** (2021),
231–269, Theorem 2.13; Bourgain, *GAFA* LNM 2116 (2014), 65–70).

## Main declarations

- `PaperLib.phiZero`, `PaperLib.phiShell`: Lipschitz dyadic quadratic shell components.
- `PaperLib.exists_shell_chaining_bound`: single-shell multi-$q$ $L^2(\varepsilon)$ chaining bound
  with no $\log m$ oversampling.
-/

open scoped BigOperators NNReal
open Finset

public section

namespace PaperLib

section DyadicChaining

/-- Smooth-truncated quadratic component on `[-1, 1]`. -/
def phiZero (u : ℝ) : ℝ := (min |u| 1) ^ 2

/-- Dyadic quadratic shell component on `[t, 2 * t]`. -/
def phiShell (t u : ℝ) : ℝ := (min |u| (2 * t)) ^ 2 - (min |u| t) ^ 2

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;>
    constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]

private lemma abs_max_sub_max_le (a b c : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;>
    constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]

lemma phiZero_zero : phiZero 0 = 0 := by simp [phiZero]

lemma phiZero_lipschitz (u v : ℝ) : |phiZero u - phiZero v| ≤ 2 * |u - v| := by
  dsimp only [phiZero]
  rw [show (min |u| 1) ^ 2 - (min |v| 1) ^ 2 =
      (min |u| 1 + min |v| 1) * (min |u| 1 - min |v| 1) by ring, abs_mul]
  have h1 : |min |u| 1 + min |v| 1| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (le_min (abs_nonneg u) zero_le_one)
      (le_min (abs_nonneg v) zero_le_one))]
    linarith [min_le_right |u| 1, min_le_right |v| 1]
  have h2 : |min |u| 1 - min |v| 1| ≤ |u - v| :=
    (abs_min_sub_min_le |u| |v| 1).trans (abs_abs_sub_abs_le_abs_sub u v)
  exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)

lemma phiShell_eq_clamp {t u : ℝ} (ht : 0 ≤ t) :
    phiShell t u = (max t (min |u| (2 * t))) ^ 2 - t ^ 2 := by
  dsimp only [phiShell]
  rcases le_total |u| t with h1 | h1
  · have h2 : |u| ≤ 2 * t := by linarith
    rw [min_eq_left h2, min_eq_left h1, max_eq_left h1]
    ring
  · rw [min_eq_right h1]
    have hle : t ≤ min |u| (2 * t) := le_min h1 (by linarith)
    rw [max_eq_right hle]

lemma phiShell_eq_zero_of_abs_le {t u : ℝ} (ht : 0 ≤ t) (hu : |u| ≤ t) :
    phiShell t u = 0 := by
  dsimp only [phiShell]
  rw [min_eq_left (by linarith : |u| ≤ 2 * t), min_eq_left hu, sub_self]

lemma phiShell_nonneg {t u : ℝ} (ht : 0 ≤ t) : 0 ≤ phiShell t u := by
  rw [phiShell_eq_clamp ht]
  have h1 : t ≤ max t (min |u| (2 * t)) := le_max_left _ _
  nlinarith

lemma phiShell_le {t u : ℝ} (ht : 0 ≤ t) : phiShell t u ≤ 3 * t ^ 2 := by
  rw [phiShell_eq_clamp ht]
  have h1 : 0 ≤ max t (min |u| (2 * t)) := ht.trans (le_max_left _ _)
  have h2 : max t (min |u| (2 * t)) ≤ 2 * t := max_le (by linarith) (min_le_right _ _)
  nlinarith

lemma phiShell_lipschitz {t u v : ℝ} (ht : 0 ≤ t) :
    |phiShell t u - phiShell t v| ≤ 4 * t * |u - v| := by
  rw [phiShell_eq_clamp ht, phiShell_eq_clamp ht]
  set a : ℝ := max t (min |u| (2 * t))
  set b : ℝ := max t (min |v| (2 * t))
  rw [show (a ^ 2 - t ^ 2) - (b ^ 2 - t ^ 2) = (a + b) * (a - b) by ring, abs_mul]
  have ha0 : 0 ≤ a := ht.trans (le_max_left _ _)
  have hb0 : 0 ≤ b := ht.trans (le_max_left _ _)
  have ha2 : a ≤ 2 * t := max_le (by linarith) (min_le_right _ _)
  have hb2 : b ≤ 2 * t := max_le (by linarith) (min_le_right _ _)
  have hsum : |a + b| ≤ 4 * t := by rw [abs_of_nonneg (add_nonneg ha0 hb0)]; linarith
  have hdiff : |a - b| ≤ |u - v| :=
    ((abs_max_sub_max_le (min |u| (2 * t)) (min |v| (2 * t)) t).trans
      (abs_min_sub_min_le |u| |v| (2 * t))).trans (abs_abs_sub_abs_le_abs_sub u v)
  exact mul_le_mul hsum hdiff (abs_nonneg _) (by linarith)

lemma min_sq_eq_phiZero_add_sum_phiShell (L : ℕ) (u : ℝ) :
    (min |u| ((2 : ℝ) ^ L)) ^ 2 =
      phiZero u + ∑ r : Fin L, phiShell ((2 : ℝ) ^ (r : ℕ)) u := by
  induction L with
  | zero => simp [phiZero]
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← add_assoc, ← ih]
    dsimp only [phiShell]
    rw [show 2 * (2 : ℝ) ^ L = (2 : ℝ) ^ (L + 1) by ring]
    ring

lemma sq_eq_phiZero_add_sum_phiShell (L : ℕ) {u : ℝ} (hu : |u| ≤ (2 : ℝ) ^ L) :
    u ^ 2 = phiZero u + ∑ r : Fin L, phiShell ((2 : ℝ) ^ (r : ℕ)) u := by
  rw [← min_sq_eq_phiZero_add_sum_phiShell L u, min_eq_left hu, sq_abs]

lemma sum_shell_energy_single (L : ℕ) (x : ℝ) :
    ∑ r : Fin L, (if (2 : ℝ) ^ (r : ℕ) < |x| then ((2 : ℝ) ^ (r : ℕ)) ^ 2 else 0) ≤
      (4 / 3 : ℝ) * x ^ 2 := by
  let S : Finset (Fin L) := Finset.univ.filter (fun r : Fin L ↦ (2 : ℝ) ^ (r : ℕ) < |x|)
  rw [← Finset.sum_filter]
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [show Finset.univ.filter (fun r : Fin L ↦ (2 : ℝ) ^ (r : ℕ) < |x|) = ∅ from hS,
      Finset.sum_empty]
    positivity
  · let rmax : Fin L := S.max' hS
    have hrmax_mem : rmax ∈ S := Finset.max'_mem S hS
    have hrmax_lt : (2 : ℝ) ^ (rmax : ℕ) < |x| := (Finset.mem_filter.mp hrmax_mem).2
    have hsub : S.image (fun r : Fin L ↦ (r : ℕ)) ⊆ Finset.range ((rmax : ℕ) + 1) := by
      intro n hn
      obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S r hrS))
    have hsum_img : ∑ r ∈ S, ((2 : ℝ) ^ (r : ℕ)) ^ 2 =
        ∑ n ∈ S.image (fun r : Fin L ↦ (r : ℕ)), (4 : ℝ) ^ n := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hgeom : ∑ n ∈ Finset.range ((rmax : ℕ) + 1), (4 : ℝ) ^ n =
        ((4 : ℝ) ^ ((rmax : ℕ) + 1) - 1) / 3 := by
      have h := geom_sum_eq (show (4 : ℝ) ≠ 1 by norm_num) ((rmax : ℕ) + 1)
      linarith
    calc ∑ r ∈ S, ((2 : ℝ) ^ (r : ℕ)) ^ 2
        = ∑ n ∈ S.image (fun r : Fin L ↦ (r : ℕ)), (4 : ℝ) ^ n := hsum_img
      _ ≤ ∑ n ∈ Finset.range ((rmax : ℕ) + 1), (4 : ℝ) ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ((4 : ℝ) ^ ((rmax : ℕ) + 1) - 1) / 3 := hgeom
      _ ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ (rmax : ℕ)) ^ 2 := by
          have hpow : (4 : ℝ) ^ ((rmax : ℕ) + 1) = 4 * ((2 : ℝ) ^ (rmax : ℕ)) ^ 2 := by
            rw [pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
            ring
          linarith
      _ ≤ (4 / 3 : ℝ) * x ^ 2 := by
          have hsq : ((2 : ℝ) ^ (rmax : ℕ)) ^ 2 ≤ x ^ 2 := by
            rw [← sq_abs x]; exact pow_le_pow_left₀ (by positivity) hrmax_lt.le 2
          nlinarith

lemma sum_shell_energy_le {m : ℕ} (L : ℕ) (u : Fin m → ℝ) :
    ∑ r : Fin L, ((2 : ℝ) ^ (r : ℕ)) ^ 2 *
      ((Finset.univ.filter (fun i : Fin m ↦ (2 : ℝ) ^ (r : ℕ) < |u i|)).card : ℝ) ≤
      (4 / 3 : ℝ) * ∑ i : Fin m, u i ^ 2 := by
  have hlhs : ∑ r : Fin L, ((2 : ℝ) ^ (r : ℕ)) ^ 2 *
      ((Finset.univ.filter (fun i : Fin m ↦ (2 : ℝ) ^ (r : ℕ) < |u i|)).card : ℝ) =
      ∑ i : Fin m, ∑ r : Fin L,
        (if (2 : ℝ) ^ (r : ℕ) < |u i| then ((2 : ℝ) ^ (r : ℕ)) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hlhs, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ sum_shell_energy_single L (u i)

/-- Cauchy–Schwarz for uniform finite expectation: `(𝔼 x, f x) ^ 2 ≤ 𝔼 x, (f x) ^ 2`. -/
lemma sq_expect_le_expect_sq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (𝔼 x : α, f x) ^ 2 ≤ 𝔼 x : α, (f x) ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ,
    div_pow, div_le_div_iff₀ (sq_pos_of_pos hc) hc]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : α ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  nlinarith

/-- Minkowski triangle inequality for the $L^2$ norm under uniform finite expectation. -/
lemma sqrt_expect_add_sq_le {α : Type*} [Fintype α] (f g : α → ℝ) :
    Real.sqrt (𝔼 x : α, (f x + g x) ^ 2) ≤
      Real.sqrt (𝔼 x : α, f x ^ 2) + Real.sqrt (𝔼 x : α, g x ^ 2) := by
  have hnn : 0 ≤ Real.sqrt (𝔼 x : α, f x ^ 2) + Real.sqrt (𝔼 x : α, g x ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hnn, ?_⟩
  have hf_nn : 0 ≤ 𝔼 x : α, f x ^ 2 :=
    Finset.expect_nonneg fun x _ ↦ sq_nonneg (f x)
  have hg_nn : 0 ≤ 𝔼 x : α, g x ^ 2 :=
    Finset.expect_nonneg fun x _ ↦ sq_nonneg (g x)
  have hcs : (𝔼 x : α, f x * g x) ≤
      Real.sqrt (𝔼 x : α, f x ^ 2) * Real.sqrt (𝔼 x : α, g x ^ 2) := by
    have hsq : (𝔼 x : α, f x * g x) ^ 2 ≤
        (Real.sqrt (𝔼 x : α, f x ^ 2) * Real.sqrt (𝔼 x : α, g x ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn,
        Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
        Finset.expect_eq_sum_div_card, Finset.card_univ, div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g) (sq_nonneg _)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (𝔼 x : α, f x ^ 2))
      (Real.sqrt_nonneg (𝔼 x : α, g x ^ 2))]
  have hexp : (𝔼 x : α, (f x + g x) ^ 2) =
      (𝔼 x : α, f x ^ 2) + 2 * (𝔼 x : α, f x * g x) + (𝔼 x : α, g x ^ 2) := by
    simp_rw [add_sq]
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib]
    congr 1; congr 1
    simp_rw [mul_assoc]
    exact Finset.mul_expect Finset.univ (fun x ↦ f x * g x) 2 |>.symm
  rw [hexp, add_sq, Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]
  linarith

/-- Finite-sum Minkowski inequality under uniform expectation. -/
lemma sqrt_expect_sum_sq_le {α ι : Type*} [Fintype α]
    (s : Finset ι) (f : ι → α → ℝ) :
    Real.sqrt (𝔼 x : α, (∑ j ∈ s, f j x) ^ 2) ≤
      ∑ j ∈ s, Real.sqrt (𝔼 x : α, (f j x) ^ 2) := by
  let _ := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfn : ∀ x : α, (∑ j ∈ insert a s, f j x) ^ 2 =
        (f a x + ∑ j ∈ s, f j x) ^ 2 := fun x ↦ by rw [Finset.sum_insert ha]
    simp_rw [hfn]
    rw [Finset.sum_insert ha]
    linarith [sqrt_expect_add_sq_le (f a) (fun x ↦ ∑ j ∈ s, f j x), ih]

/-- Elementary bound `1 / 2 < Real.log 2`. -/
lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < (4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rw [Real.log_exp, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h2
  push_cast at h2
  linarith

/-- Elementary bound `Real.log (2 * N + 1) ≤ 2 * Real.log (Real.exp 1 * N)` for `1 ≤ N`. -/
lemma log_two_mul_add_one_le {N : ℕ} (hN : 1 ≤ N) :
    Real.log (2 * (N : ℝ) + 1) ≤ 2 * Real.log (Real.exp 1 * (N : ℝ)) := by
  have hNr : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have he2 : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
  have hle : 2 * (N : ℝ) + 1 ≤ (Real.exp 1 * (N : ℝ)) ^ 2 := by
    rw [mul_pow]; nlinarith
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
  exact hlog

/-- Deterministic Lipschitz bound for shell Rademacher sums on a support-controlled pair. -/
private lemma shell_Z_diff_det {I : Type*} [Fintype I] {m sStar : ℕ} (hm : 0 < m)
    (hs_pos : 0 < sStar) (hs_le : sStar ≤ m) {X : Fin m → I → ℝ}
    {t Rtilde : ℝ} (ht_pos : 0 < t) {q : ℕ}
    (hs_upper : (sStar : ℝ) ≤ ((2 : ℝ) ^ q)⁻¹ * (4 * (m : ℝ) * Rtilde ^ 2 / t ^ 2))
    {w w' : I → ℝ}
    (hcard_union : ((Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|)) ∪
      (Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w' j * X i j|))).card ≤ sStar)
    (ε : Fin m → ℤˣ) :
    |((m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiShell t (∑ j : I, w j * X i j)) -
      ((m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiShell t (∑ j : I, w' j * X i j))| ≤
      ((2 : ℝ) ^ q)⁻¹ * (16 * Rtilde ^ 2 / t) *
        topSSeminorm X sStar hs_pos hs_le (w - w') := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let S1 := Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|)
  let S2 := Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w' j * X i j|)
  let S := S1 ∪ S2
  have hdiff_eq :
      ((m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiShell t (∑ j : I, w j * X i j)) -
        ((m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiShell t (∑ j : I, w' j * X i j)) =
      (m : ℝ)⁻¹ * ∑ i ∈ S, ((ε i : ℤ) : ℝ) *
        (phiShell t (∑ j : I, w j * X i j) - phiShell t (∑ j : I, w' j * X i j)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have hterm : ∀ i : Fin m,
        ((ε i : ℤ) : ℝ) * phiShell t (∑ j : I, w j * X i j) -
          ((ε i : ℤ) : ℝ) * phiShell t (∑ j : I, w' j * X i j) =
        ((ε i : ℤ) : ℝ) *
          (phiShell t (∑ j : I, w j * X i j) - phiShell t (∑ j : I, w' j * X i j)) :=
      fun i ↦ by ring
    simp_rw [hterm]
    exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by
      have hi1 : ¬ t < |∑ j : I, w j * X i j| := fun h ↦
        hiS (Finset.mem_union_left S2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      have hi2 : ¬ t < |∑ j : I, w' j * X i j| := fun h ↦
        hiS (Finset.mem_union_right S1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      push Not at hi1 hi2
      rw [phiShell_eq_zero_of_abs_le ht_pos.le hi1,
        phiShell_eq_zero_of_abs_le ht_pos.le hi2, sub_self, mul_zero]).symm
  rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  have hsum_le : |∑ i ∈ S, ((ε i : ℤ) : ℝ) *
      (phiShell t (∑ j : I, w j * X i j) - phiShell t (∑ j : I, w' j * X i j))| ≤
      4 * t * ∑ i ∈ S, |∑ j : I, (w - w') j * X i j| := by
    calc |∑ i ∈ S, ((ε i : ℤ) : ℝ) *
          (phiShell t (∑ j : I, w j * X i j) - phiShell t (∑ j : I, w' j * X i j))|
        ≤ ∑ i ∈ S, |((ε i : ℤ) : ℝ) *
          (phiShell t (∑ j : I, w j * X i j) - phiShell t (∑ j : I, w' j * X i j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, 4 * t * |∑ j : I, (w - w') j * X i j| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          have hε1 : |((ε i : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
          rw [hε1, one_mul]
          have hsub : (∑ j : I, w j * X i j) - (∑ j : I, w' j * X i j) =
              ∑ j : I, (w - w') j * X i j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Pi.sub_apply, sub_mul]
          rw [← hsub]
          exact phiShell_lipschitz ht_pos.le
      _ = 4 * t * ∑ i ∈ S, |∑ j : I, (w - w') j * X i j| := (Finset.mul_sum _ _ _).symm
  have hcs : ∑ i ∈ S, |∑ j : I, (w - w') j * X i j| ≤
      (sStar : ℝ) * topSSeminorm X sStar hs_pos hs_le (w - w') := by
    have hsq : (∑ i ∈ S, |∑ j : I, (w - w') j * X i j|) ^ 2 ≤
        ((sStar : ℝ) * topSSeminorm X sStar hs_pos hs_le (w - w')) ^ 2 := by
      have hcs' := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
        (fun i ↦ |∑ j : I, (w - w') j * X i j|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs'
      have hS_le : (S.card : ℝ) ≤ sStar := Nat.cast_le.mpr hcard_union
      have htop := sum_sq_le_mul_topSSeminorm_sq X sStar hs_pos hs_le hcard_union (w - w')
      calc (∑ i ∈ S, |∑ j : I, (w - w') j * X i j|) ^ 2
          ≤ (S.card : ℝ) * ∑ i ∈ S, (∑ j : I, (w - w') j * X i j) ^ 2 := hcs'
        _ ≤ (sStar : ℝ) * ((sStar : ℝ) * topSSeminorm X sStar hs_pos hs_le (w - w') ^ 2) :=
            mul_le_mul hS_le htop (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Nat.cast_nonneg _)
        _ = ((sStar : ℝ) * topSSeminorm X sStar hs_pos hs_le (w - w')) ^ 2 := by ring
    have hnn : 0 ≤ (sStar : ℝ) * topSSeminorm X sStar hs_pos hs_le (w - w') :=
      mul_nonneg (Nat.cast_nonneg _) (topSSeminorm_nonneg _ _ _ _ _)
    nlinarith [Finset.sum_nonneg (s := S) fun i _ ↦ abs_nonneg (∑ j : I, (w - w') j * X i j)]
  have hcoeff : (m : ℝ)⁻¹ * (4 * t * (sStar : ℝ)) ≤
      ((2 : ℝ) ^ q)⁻¹ * (16 * Rtilde ^ 2 / t) := by
    calc (m : ℝ)⁻¹ * (4 * t * (sStar : ℝ))
        ≤ (m : ℝ)⁻¹ * (4 * t * (((2 : ℝ) ^ q)⁻¹ * (4 * (m : ℝ) * Rtilde ^ 2 / t ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_upper (by positivity))
            (by positivity)
      _ = ((2 : ℝ) ^ q)⁻¹ * (16 * Rtilde ^ 2 / t) := by
          field_simp [hm_pos.ne', ht_pos.ne']
          ring
  calc (m : ℝ)⁻¹ * |∑ i ∈ S, ((ε i : ℤ) : ℝ) *
        (phiShell t (∑ j : I, w j * X i j) - phiShell t (∑ j : I, w' j * X i j))|
      ≤ (m : ℝ)⁻¹ * (4 * t * ∑ i ∈ S, |∑ j : I, (w - w') j * X i j|) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)
    _ ≤ (m : ℝ)⁻¹ * (4 * t * ((sStar : ℝ) * topSSeminorm X sStar hs_pos hs_le (w - w'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity))
          (inv_nonneg.mpr hm_pos.le)
    _ = ((m : ℝ)⁻¹ * (4 * t * (sStar : ℝ))) *
          topSSeminorm X sStar hs_pos hs_le (w - w') := by ring
    _ ≤ (((2 : ℝ) ^ q)⁻¹ * (16 * Rtilde ^ 2 / t)) *
          topSSeminorm X sStar hs_pos hs_le (w - w') :=
        mul_le_mul_of_nonneg_right hcoeff (topSSeminorm_nonneg _ _ _ _ _)

/-- Single-vector shell variance bound on an energy bucket. -/
private lemma shell_var_single {I : Type*} [Fintype I] {m : ℕ} (hm : 0 < m)
    {X : Fin m → I → ℝ} {t Rtilde : ℝ} (ht_pos : 0 < t) {q : ℕ} {w : I → ℝ}
    (henergy : t ^ 2 * ((Finset.univ.filter (fun i : Fin m ↦
      t < |∑ j : I, w j * X i j|)).card : ℝ) / (m : ℝ) ≤
      ((2 : ℝ) ^ q)⁻¹ * (2 * Rtilde ^ 2)) :
    ∑ i : Fin m, ((m : ℝ)⁻¹ * phiShell t (∑ j : I, w j * X i j)) ^ 2 ≤
      ((2 : ℝ) ^ q)⁻¹ * (18 * t ^ 2 * Rtilde ^ 2 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let S := Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|)
  have hsum_eq : ∑ i : Fin m, ((m : ℝ)⁻¹ * phiShell t (∑ j : I, w j * X i j)) ^ 2 =
      ∑ i ∈ S, ((m : ℝ)⁻¹ * phiShell t (∑ j : I, w j * X i j)) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
    have hle : |∑ j : I, w j * X i j| ≤ t := by
      by_contra hlt; push Not at hlt
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    rw [phiShell_eq_zero_of_abs_le ht_pos.le hle, mul_zero, zero_pow two_ne_zero]
  rw [hsum_eq]
  have hterm : ∀ i ∈ S,
      ((m : ℝ)⁻¹ * phiShell t (∑ j : I, w j * X i j)) ^ 2 ≤ ((m : ℝ)⁻¹ * (3 * t ^ 2)) ^ 2 :=
    fun i _ ↦ pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hm_pos.le) (phiShell_nonneg ht_pos.le))
      (mul_le_mul_of_nonneg_left (phiShell_le ht_pos.le) (inv_nonneg.mpr hm_pos.le)) 2
  calc ∑ i ∈ S, ((m : ℝ)⁻¹ * phiShell t (∑ j : I, w j * X i j)) ^ 2
      ≤ ∑ _i ∈ S, ((m : ℝ)⁻¹ * (3 * t ^ 2)) ^ 2 := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * ((m : ℝ)⁻¹ * (3 * t ^ 2)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (t ^ 2 * (S.card : ℝ) / (m : ℝ)) * (9 * t ^ 2 / (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
    _ ≤ (((2 : ℝ) ^ q)⁻¹ * (2 * Rtilde ^ 2)) * (9 * t ^ 2 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right henergy (by positivity)
    _ = ((2 : ℝ) ^ q)⁻¹ * (18 * t ^ 2 * Rtilde ^ 2 / (m : ℝ)) := by ring

/-- Difference-vector shell variance bound on a support-controlled pair. -/
private lemma shell_var_diff {I : Type*} [Fintype I] {m sStar : ℕ} (hm : 0 < m)
    (hs_pos : 0 < sStar) (hs_le : sStar ≤ m) {X : Fin m → I → ℝ}
    {t Rtilde : ℝ} (ht_pos : 0 < t) {q : ℕ}
    (hs_upper : (sStar : ℝ) ≤ ((2 : ℝ) ^ q)⁻¹ * (4 * (m : ℝ) * Rtilde ^ 2 / t ^ 2))
    {w w' : I → ℝ}
    (hcard_union : ((Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|)) ∪
      (Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w' j * X i j|))).card ≤ sStar) :
    ∑ i : Fin m, ((m : ℝ)⁻¹ * (phiShell t (∑ j : I, w j * X i j) -
      phiShell t (∑ j : I, w' j * X i j))) ^ 2 ≤
      ((2 : ℝ) ^ q)⁻¹ * (64 * Rtilde ^ 2 / (m : ℝ)) *
        topSSeminorm X sStar hs_pos hs_le (w - w') ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let S1 := Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|)
  let S2 := Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w' j * X i j|)
  let S := S1 ∪ S2
  have hsum_eq : ∑ i : Fin m, ((m : ℝ)⁻¹ * (phiShell t (∑ j : I, w j * X i j) -
        phiShell t (∑ j : I, w' j * X i j))) ^ 2 =
      ∑ i ∈ S, ((m : ℝ)⁻¹ * (phiShell t (∑ j : I, w j * X i j) -
        phiShell t (∑ j : I, w' j * X i j))) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
    have hi1 : |∑ j : I, w j * X i j| ≤ t := by
      have : i ∉ S1 := fun h ↦ hi (Finset.mem_union_left S2 h)
      simpa [S1] using this
    have hi2 : |∑ j : I, w' j * X i j| ≤ t := by
      have : i ∉ S2 := fun h ↦ hi (Finset.mem_union_right S1 h)
      simpa [S2] using this
    rw [phiShell_eq_zero_of_abs_le ht_pos.le hi1, phiShell_eq_zero_of_abs_le ht_pos.le hi2,
      sub_self, mul_zero, zero_pow two_ne_zero]
  rw [hsum_eq]
  have hlin_sub : ∀ i : Fin m,
      (∑ j : I, w j * X i j) - (∑ j : I, w' j * X i j) = ∑ j : I, (w - w') j * X i j := by
    intro i; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.sub_apply]; ring
  have hterm : ∀ i ∈ S, ((m : ℝ)⁻¹ * (phiShell t (∑ j : I, w j * X i j) -
        phiShell t (∑ j : I, w' j * X i j))) ^ 2 ≤
      ((m : ℝ)⁻¹) ^ 2 * (16 * t ^ 2) * (∑ j : I, (w - w') j * X i j) ^ 2 := by
    intro i _
    have hlip := phiShell_lipschitz (u := ∑ j : I, w j * X i j)
      (v := ∑ j : I, w' j * X i j) ht_pos.le
    rw [hlin_sub i] at hlip
    have hsq : (phiShell t (∑ j : I, w j * X i j) -
        phiShell t (∑ j : I, w' j * X i j)) ^ 2 ≤
        (4 * t * |∑ j : I, (w - w') j * X i j|) ^ 2 := by
      rw [← sq_abs (phiShell t _ - phiShell t _)]
      exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [mul_pow, mul_pow, sq_abs] at hsq
    rw [mul_pow]
    have h1 : ((m : ℝ)⁻¹) ^ 2 * (phiShell t (∑ j : I, w j * X i j) -
        phiShell t (∑ j : I, w' j * X i j)) ^ 2 ≤
        ((m : ℝ)⁻¹) ^ 2 * (4 ^ 2 * t ^ 2 * (∑ j : I, (w - w') j * X i j) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    linarith
  calc ∑ i ∈ S, ((m : ℝ)⁻¹ * (phiShell t (∑ j : I, w j * X i j) -
          phiShell t (∑ j : I, w' j * X i j))) ^ 2
      ≤ ∑ i ∈ S, ((m : ℝ)⁻¹) ^ 2 * (16 * t ^ 2) * (∑ j : I, (w - w') j * X i j) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = ((m : ℝ)⁻¹) ^ 2 * (16 * t ^ 2) * ∑ i ∈ S, (∑ j : I, (w - w') j * X i j) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((m : ℝ)⁻¹) ^ 2 * (16 * t ^ 2) * ((sStar : ℝ) *
          topSSeminorm X sStar hs_pos hs_le (w - w') ^ 2) :=
        mul_le_mul_of_nonneg_left
          (sum_sq_le_mul_topSSeminorm_sq X sStar hs_pos hs_le hcard_union (w - w')) (by positivity)
    _ = (((m : ℝ)⁻¹) ^ 2 * (16 * t ^ 2) * (sStar : ℝ)) *
          topSSeminorm X sStar hs_pos hs_le (w - w') ^ 2 := by ring
    _ ≤ (((2 : ℝ) ^ q)⁻¹ * (64 * Rtilde ^ 2 / (m : ℝ))) *
          topSSeminorm X sStar hs_pos hs_le (w - w') ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left hs_upper
          (by positivity : (0 : ℝ) ≤ ((m : ℝ)⁻¹) ^ 2 * (16 * t ^ 2))
        refine hmul.trans_eq ?_
        field_simp [hm_pos.ne', ht_pos.ne']
        ring

/-- Basic positivity and logarithmic lower bounds shared by the shell chaining lemmas. -/
private lemma shell_log_bounds {I : Type*} [Fintype I] [Nonempty I] {m : ℕ} (hm : 0 < m)
    {k δ t : ℝ} (hk : 1 ≤ k) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (ht_ge : 1 ≤ t) :
    (0 : ℝ) < m ∧ 0 < t ∧ 0 < k ∧ 1 ≤ Real.log (Real.exp 1 * (Fintype.card I : ℝ)) ∧
      2 ≤ k / δ ∧ 0 < Real.log (k / δ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hlogN_ge : 1 ≤ Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by
    have hcard : (1 : ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos
    have hle : Real.exp 1 ≤ Real.exp 1 * (Fintype.card I : ℝ) := by nlinarith [Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hle
  have hkδ_ge : 2 ≤ k / δ := by rw [le_div_iff₀ hδ_pos]; linarith
  have hlogkδ_pos : 0 < Real.log (k / δ) :=
    half_lt_log_two.trans_le (Real.log_le_log two_pos hkδ_ge) |> fun h ↦ by linarith
  exact ⟨hm_pos, ht_pos, hk_pos, hlogN_ge, hkδ_ge, hlogkδ_pos⟩

/-- Level-`j` increment $L^2(\varepsilon)$ bound across all buckets `q : Fin qmax`. -/
private lemma shell_inc_L2_bound {I : Type*} [Fintype I] [Nonempty I] {m qmax : ℕ}
    (hm : 0 < m) (hqmax_pos : 0 < qmax) {X : Fin m → I → ℝ}
    {k δ t Rtilde : ℝ} (hk : 1 ≤ k) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (ht_ge : 1 ≤ t) (ht_le : t ≤ Real.sqrt k) (hR_ge : 1 ≤ Rtilde)
    (hqmax_card : Real.log (3 * (qmax : ℝ)) ≤ 7 * Real.log (k / δ))
    (Fq : Fin qmax → Finset (I → ℝ))
    (hFq_energy : ∀ q, ∀ w ∈ Fq q,
      t ^ 2 * ((Finset.univ.filter (fun i : Fin m ↦
        t < |∑ j : I, w j * X i j|)).card : ℝ) / (m : ℝ) ≤
        ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * Rtilde ^ 2))
    (active : Fin qmax → Prop) [DecidablePred active]
    (hactive_ne : ∀ q, active q → (Fq q).Nonempty)
    (sStar : Fin qmax → ℕ)
    (hsStar_pos : ∀ q, active q → 0 < sStar q)
    (hsStar_le_m : ∀ q, sStar q ≤ m)
    (hsStar_le_two : ∀ q, (sStar q : ℝ) ≤
      ((2 : ℝ) ^ (q : ℕ))⁻¹ * (4 * (m : ℝ) * Rtilde ^ 2 / t ^ 2))
    (hcard_union : ∀ (q : Fin qmax), active q → ∀ w ∈ Fq q, ∀ w' ∈ Fq q,
      ((Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|)) ∪
        (Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w' j * X i j|))).card ≤ sStar q)
    (hlog_ratio : ∀ q, active q → Real.log (3 * (m : ℝ) / (sStar q : ℝ)) ≤ 9 * Real.log (k / δ))
    (eps : ℕ → ℝ) (heps_def : ∀ j, eps j = t / (2 : ℝ) ^ (j - 1))
    (net : (q : Fin qmax) → active q → ℕ → Finset (I → ℝ))
    (proj : (q : Fin qmax) → active q → ℕ → (I → ℝ) → (I → ℝ))
    (hnet_spec : ∀ (q : Fin qmax) (hq : active q) (j : ℕ),
      (net q hq j).Nonempty ∧ net q hq j ⊆ Fq q ∧
      (j = 0 → (net q hq j).card = 1) ∧
      (0 < j →
        (net q hq j).card ≤ (2 * Fintype.card I + 1) ^
          max 1 (Nat.ceil (4 * k / (eps j / 2) ^ 2 *
            Real.log (3 * (m : ℝ) / (sStar q : ℝ)))) ∧
        ∀ w ∈ Fq q, topSSeminorm X (sStar q) (hsStar_pos q hq) (hsStar_le_m q)
          (w - proj q hq j w) ≤ eps j) ∧
      (∀ w ∈ Fq q, proj q hq j w ∈ net q hq j))
    (j : ℕ)
    (hqmax_ne : (Finset.univ : Finset (Fin qmax)).Nonempty)
    (D : (Fin m → ℤˣ) → ℝ)
    (hD_eq : ∀ ε : Fin m → ℤˣ, D ε =
      (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne fun q ↦
        if hq : active q then
          Real.sqrt ((2 : ℝ) ^ (q : ℕ)) *
            ((Fq q).sup' (hactive_ne q hq) fun w ↦
              |((m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
                  phiShell t (∑ l : I, proj q hq (j + 1) w l * X i l)) -
                ((m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
                  phiShell t (∑ l : I, proj q hq j w l * X i l))|)
        else 0) :
    Real.sqrt (𝔼 ε : Fin m → ℤˣ, (D ε) ^ 2) ≤
      1200 * (Rtilde * Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
        Real.log (k / δ) / (m : ℝ))) := by
  let _ := Classical.decEq (I → ℝ)
  let Z : (I → ℝ) → (Fin m → ℤˣ) → ℝ := fun w ε ↦
    (m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiShell t (∑ l : I, w l * X i l)
  obtain ⟨hm_pos, ht_pos, hk_pos, hlogN_ge, hkδ_ge, hlogkδ_pos⟩ :=
    shell_log_bounds (I := I) hm hk hδ_pos hδ_half ht_ge
  have heps_pos : ∀ n, 0 < eps n := fun n ↦ by rw [heps_def]; positivity
  have heps_le_t : ∀ n, eps n ≤ t := fun n ↦ by
    rw [heps_def]; exact div_le_self ht_pos.le (one_le_pow₀ one_le_two)
  have heps_ratio : eps j ≤ 2 * eps (j + 1) := by
    cases j with
    | zero => rw [heps_def 0, heps_def 1]; simp; linarith
    | succ j =>
      rw [heps_def (j + 1), heps_def (j + 2), show j + 2 - 1 = j + 1 by omega,
        show j + 1 - 1 = j by omega, pow_succ]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      exact le_of_eq (by field_simp [hpos.ne'])
  set S_base : ℝ := Rtilde *
    Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
      Real.log (k / δ) / (m : ℝ))
  have hS_base_nn : 0 ≤ S_base := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  let pairsOfQ : Fin qmax → Finset (Option (Fin qmax × (I → ℝ) × (I → ℝ))) := fun q ↦
    if hq : active q then
      ((net q hq j) ×ˢ (net q hq (j + 1))).image (fun p ↦ some (q, p.1, p.2))
    else ∅
  let Pj : Finset (Option (Fin qmax × (I → ℝ) × (I → ℝ))) :=
    insert none (Finset.univ.biUnion pairsOfQ)
  let cP : Option (Fin qmax × (I → ℝ) × (I → ℝ)) → Fin m → ℝ
    | none => 0
    | some (q, a, b) => fun i ↦
        Real.sqrt ((2 : ℝ) ^ (q : ℕ)) *
          ((m : ℝ)⁻¹ * (phiShell t (∑ l : I, b l * X i l) -
            phiShell t (∑ l : I, a l * X i l)))
  let pairsUsed : Fin qmax → Finset (Option (Fin qmax × (I → ℝ) × (I → ℝ))) := fun q ↦
    if hq : active q then
      (Fq q).image (fun w ↦ some (q, proj q hq j w, proj q hq (j + 1) w))
    else ∅
  let Pj' : Finset (Option (Fin qmax × (I → ℝ) × (I → ℝ))) :=
    insert none (Finset.univ.biUnion pairsUsed)
  have hPj'_ne : Pj'.Nonempty := Finset.insert_nonempty none _
  have hD_le_sup' : ∀ ε : Fin m → ℤˣ, (D ε) ^ 2 ≤
      Pj'.sup' hPj'_ne fun x ↦ (∑ i : Fin m, ((ε i : ℤ) : ℝ) * cP x i) ^ 2 := by
    intro ε
    rw [hD_eq ε]
    let incTerm : Fin qmax → ℝ := fun q ↦
      if hq : active q then
        Real.sqrt ((2 : ℝ) ^ (q : ℕ)) *
          ((Fq q).sup' (hactive_ne q hq) fun w ↦
            |Z (proj q hq (j + 1) w) ε - Z (proj q hq j w) ε|)
      else 0
    obtain ⟨q0, _, hq0_eq⟩ := Finset.exists_mem_eq_sup' hqmax_ne incTerm
    change ((Finset.univ : Finset (Fin qmax)).sup' hqmax_ne incTerm) ^ 2 ≤ _
    rw [hq0_eq]
    dsimp only [incTerm]
    split_ifs with hq0
    · obtain ⟨w0, hw0, hw0_eq⟩ := Finset.exists_mem_eq_sup' (hactive_ne q0 hq0)
        (fun w ↦ |Z (proj q0 hq0 (j + 1) w) ε - Z (proj q0 hq0 j w) ε|)
      rw [hw0_eq]
      let a := proj q0 hq0 j w0
      let b := proj q0 hq0 (j + 1) w0
      have hmem : some (q0, a, b) ∈ Pj' := by
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q0, Finset.mem_univ q0, ?_⟩)
        simp only [pairsUsed, hq0, ↓reduceDIte]
        exact Finset.mem_image_of_mem _ hw0
      have heq_sq : (Real.sqrt ((2 : ℝ) ^ (q0 : ℕ)) * |Z b ε - Z a ε|) ^ 2 =
          (∑ i : Fin m, ((ε i : ℤ) : ℝ) * cP (some (q0, a, b)) i) ^ 2 := by
        rw [mul_pow, sq_abs, ← mul_pow]
        congr 1
        dsimp only [Z, cP]
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq_sq]
      exact Finset.le_sup' (f := fun x ↦ (∑ i : Fin m, ((ε i : ℤ) : ℝ) * cP x i) ^ 2) hmem
    · rw [zero_pow two_ne_zero]
      have hmem : (none : Option (Fin qmax × (I → ℝ) × (I → ℝ))) ∈ Pj' :=
        Finset.mem_insert_self none _
      have h0 : (∑ i : Fin m, ((ε i : ℤ) : ℝ) * cP none i) ^ 2 = 0 := by simp [cP]
      rw [← h0]
      exact Finset.le_sup' (f := fun x ↦ (∑ i : Fin m, ((ε i : ℤ) : ℝ) * cP x i) ^ 2) hmem
  have hPj'_sub : Pj' ⊆ Pj := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_insert_self none _
    · obtain ⟨q, _, hxq⟩ := Finset.mem_biUnion.mp hx'
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, ?_⟩)
      dsimp only [pairsUsed] at hxq
      split_ifs at hxq with hq
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hxq
        simp only [pairsOfQ, hq, ↓reduceDIte]
        have hpair : (proj q hq j w, proj q hq (j + 1) w) ∈ (net q hq j) ×ˢ (net q hq (j + 1)) :=
          Finset.mem_product.mpr
            ⟨(hnet_spec q hq j).2.2.2.2 w hw, (hnet_spec q hq (j + 1)).2.2.2.2 w hw⟩
        exact Finset.mem_image_of_mem (fun p : (I → ℝ) × (I → ℝ) ↦ some (q, p.1, p.2)) hpair
      · exact absurd hxq (Finset.notMem_empty x)
  have hσP : 0 < 144 * Rtilde ^ 2 / (m : ℝ) * (eps j) ^ 2 := by
    have := heps_pos j; positivity
  have hvarP : ∀ x ∈ Pj', ∑ i : Fin m, cP x i ^ 2 ≤
      144 * Rtilde ^ 2 / (m : ℝ) * (eps j) ^ 2 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp only [cP, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      exact hσP.le
    · obtain ⟨q, _, hxq⟩ := Finset.mem_biUnion.mp hx'
      dsimp only [pairsUsed] at hxq
      split_ifs at hxq with hq
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hxq
        let a := proj q hq j w
        let b := proj q hq (j + 1) w
        have ha_mem : a ∈ Fq q := (hnet_spec q hq j).2.1 ((hnet_spec q hq j).2.2.2.2 w hw)
        have hb_mem : b ∈ Fq q :=
          (hnet_spec q hq (j + 1)).2.1 ((hnet_spec q hq (j + 1)).2.2.2.2 w hw)
        have hpull : ∑ i : Fin m, cP (some (q, a, b)) i ^ 2 =
            (2 : ℝ) ^ (q : ℕ) * ∑ i : Fin m,
              ((m : ℝ)⁻¹ * (phiShell t (∑ l : I, b l * X i l) -
                phiShell t (∑ l : I, a l * X i l))) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [cP]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [hpull]
        rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
        · have h2sq : ∑ i : Fin m, ((m : ℝ)⁻¹ * (phiShell t (∑ l : I, b l * X i l) -
              phiShell t (∑ l : I, a l * X i l))) ^ 2 ≤
              2 * (∑ i : Fin m, ((m : ℝ)⁻¹ * phiShell t (∑ l : I, b l * X i l)) ^ 2) +
              2 * (∑ i : Fin m, ((m : ℝ)⁻¹ * phiShell t (∑ l : I, a l * X i l)) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have : ∀ u v : ℝ, (u - v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v ↦ by
              nlinarith [sq_nonneg (u + v)]
            simpa [mul_sub] using this ((m : ℝ)⁻¹ * phiShell t (∑ l : I, b l * X i l))
              ((m : ℝ)⁻¹ * phiShell t (∑ l : I, a l * X i l))
          have hvb := shell_var_single hm ht_pos (hFq_energy q b hb_mem)
          have hva := shell_var_single hm ht_pos (hFq_energy q a ha_mem)
          have heps0 : eps j = t := by rw [heps_def, hj0]; simp
          rw [heps0]
          calc (2 : ℝ) ^ (q : ℕ) * ∑ i : Fin m,
                  ((m : ℝ)⁻¹ * (phiShell t (∑ l : I, b l * X i l) -
                    phiShell t (∑ l : I, a l * X i l))) ^ 2
              ≤ (2 : ℝ) ^ (q : ℕ) * (2 * (((2 : ℝ) ^ (q : ℕ))⁻¹ *
                  (18 * t ^ 2 * Rtilde ^ 2 / (m : ℝ))) +
                  2 * (((2 : ℝ) ^ (q : ℕ))⁻¹ * (18 * t ^ 2 * Rtilde ^ 2 / (m : ℝ)))) :=
                mul_le_mul_of_nonneg_left (h2sq.trans (by linarith)) (by positivity)
            _ = 72 * Rtilde ^ 2 / (m : ℝ) * t ^ 2 := by
                have h2q : ((2 : ℝ) ^ (q : ℕ)) ≠ 0 := by positivity
                field_simp [h2q]; ring
            _ ≤ 144 * Rtilde ^ 2 / (m : ℝ) * t ^ 2 := by gcongr; norm_num
        · have hv := shell_var_diff hm (hsStar_pos q hq) (hsStar_le_m q) ht_pos
            (hsStar_le_two q) (hcard_union q hq b hb_mem a ha_mem)
          have hdist_a : topSSeminorm X (sStar q) (hsStar_pos q hq) (hsStar_le_m q)
              (w - a) ≤ eps j :=
            ((hnet_spec q hq j).2.2.2.1 hj_pos).2 w hw
          have hdist_b : topSSeminorm X (sStar q) (hsStar_pos q hq) (hsStar_le_m q)
              (w - b) ≤ eps (j + 1) :=
            ((hnet_spec q hq (j + 1)).2.2.2.1 (Nat.succ_pos _)).2 w hw
          have hstep_eps : eps (j + 1) ≤ eps j / 2 := by
            rw [heps_def (j + 1), heps_def j]
            have hj1 : j = (j - 1) + 1 := by omega
            conv_lhs => rw [Nat.add_sub_cancel, hj1, pow_succ]
            have hpos : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
            exact le_of_eq (by field_simp [hpos.ne'])
          have hdist_ba : topSSeminorm X (sStar q) (hsStar_pos q hq) (hsStar_le_m q)
              (b - a) ≤ (3 / 2 : ℝ) * eps j := by
            rw [show b - a = (b - w) + (w - a) by abel]
            have h1 := topSSeminorm_add_le X (sStar q) (hsStar_pos q hq) (hsStar_le_m q)
              (b - w) (w - a)
            rw [topSSeminorm_sub_comm X (sStar q) (hsStar_pos q hq) (hsStar_le_m q) b w] at h1
            linarith
          have hsq_ba : topSSeminorm X (sStar q) (hsStar_pos q hq) (hsStar_le_m q) (b - a) ^ 2 ≤
              ((3 / 2 : ℝ) * eps j) ^ 2 :=
            pow_le_pow_left₀ (topSSeminorm_nonneg ..) hdist_ba 2
          calc (2 : ℝ) ^ (q : ℕ) * ∑ i : Fin m,
                  ((m : ℝ)⁻¹ * (phiShell t (∑ l : I, b l * X i l) -
                    phiShell t (∑ l : I, a l * X i l))) ^ 2
              ≤ (2 : ℝ) ^ (q : ℕ) * (((2 : ℝ) ^ (q : ℕ))⁻¹ * (64 * Rtilde ^ 2 / (m : ℝ)) *
                  topSSeminorm X (sStar q) (hsStar_pos q hq) (hsStar_le_m q) (b - a) ^ 2) :=
                mul_le_mul_of_nonneg_left hv (by positivity)
            _ = (64 * Rtilde ^ 2 / (m : ℝ)) *
                  topSSeminorm X (sStar q) (hsStar_pos q hq) (hsStar_le_m q) (b - a) ^ 2 := by
                have h2q : ((2 : ℝ) ^ (q : ℕ)) ≠ 0 := by positivity
                field_simp [h2q]
            _ ≤ (64 * Rtilde ^ 2 / (m : ℝ)) * ((3 / 2 : ℝ) * eps j) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_ba (by positivity)
            _ = 144 * Rtilde ^ 2 / (m : ℝ) * (eps j) ^ 2 := by ring
      · exact absurd hxq (Finset.notMem_empty x)
  let Lmax : ℕ := max 1 (Nat.ceil (4 * k / (eps (j + 1) / 2) ^ 2 * (9 * Real.log (k / δ))))
  have heps_sq : (eps (j + 1)) ^ 2 ≤ k := by
    have h1 := pow_le_pow_left₀ (heps_pos (j + 1)).le ((heps_le_t (j + 1)).trans ht_le) 2
    rwa [Real.sq_sqrt hk_pos.le] at h1
  have hLmax_le : (Lmax : ℝ) ≤ 153 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) := by
    have he1 : 0 < eps (j + 1) := heps_pos (j + 1)
    have harg_ge : 1 ≤ 4 * k / (eps (j + 1) / 2) ^ 2 * (9 * Real.log (k / δ)) := by
      have h1 : 16 ≤ 4 * k / (eps (j + 1) / 2) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [heps_sq]
      have h2 : 1 / 2 < Real.log (k / δ) :=
        half_lt_log_two.trans_le (Real.log_le_log two_pos hkδ_ge)
      nlinarith
    have hceil_ge :
        1 ≤ Nat.ceil (4 * k / (eps (j + 1) / 2) ^ 2 * (9 * Real.log (k / δ))) :=
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by linarith [Nat.ceil_eq_zero.mp h0]
    have hLmax_eq : Lmax = Nat.ceil (4 * k / (eps (j + 1) / 2) ^ 2 * (9 * Real.log (k / δ))) :=
      max_eq_right hceil_ge
    rw [hLmax_eq]
    have hlt := Nat.ceil_lt_add_one (by positivity :
      0 ≤ 4 * k / (eps (j + 1) / 2) ^ 2 * (9 * Real.log (k / δ)))
    have h16 : 4 * k / (eps (j + 1) / 2) ^ 2 * (9 * Real.log (k / δ)) =
        144 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) := by
      field_simp [he1.ne']; ring
    have h1_le : 1 ≤ 9 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) := by
      have h1 : 1 ≤ k / (eps (j + 1)) ^ 2 := (one_le_div (sq_pos_of_pos he1)).mpr heps_sq
      have h2 : 1 / 2 < Real.log (k / δ) :=
        half_lt_log_two.trans_le (Real.log_le_log two_pos hkδ_ge)
      have h3 : 9 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) =
          9 * (k / (eps (j + 1)) ^ 2) * Real.log (k / δ) := by ring
      rw [h3]; nlinarith
    have hsum : 144 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) +
        9 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) =
        153 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) := by ring
    linarith
  have hpairs_card : ∀ q : Fin qmax, (pairsOfQ q).card ≤
      (2 * Fintype.card I + 1) ^ (2 * Lmax) := by
    intro q
    dsimp only [pairsOfQ]
    split_ifs with hq
    · have hcard2 : (net q hq (j + 1)).card ≤ (2 * Fintype.card I + 1) ^ Lmax := by
        have h1 := ((hnet_spec q hq (j + 1)).2.2.2.1 (Nat.succ_pos _)).1
        refine h1.trans (Nat.pow_le_pow_right (by omega) ?_)
        refine max_le (le_max_left _ _) ((Nat.ceil_mono ?_).trans (le_max_right _ _))
        exact mul_le_mul_of_nonneg_left (hlog_ratio q hq) (by positivity)
      have hcard1 : (net q hq j).card ≤ (2 * Fintype.card I + 1) ^ Lmax := by
        rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
        · rw [(hnet_spec q hq j).2.2.1 hj0]
          exact Nat.one_le_pow _ _ (by omega)
        · have h1 := ((hnet_spec q hq j).2.2.2.1 hj_pos).1
          refine h1.trans (Nat.pow_le_pow_right (by omega) ?_)
          refine max_le (le_max_left _ _) ((Nat.ceil_mono ?_).trans (le_max_right _ _))
          have he0 : 0 < eps j := heps_pos j
          have he1 : 0 < eps (j + 1) := heps_pos (j + 1)
          have heps_mono : eps (j + 1) ≤ eps j := by
            rw [heps_def (j + 1), heps_def j]
            refine div_le_div_of_nonneg_left ht_pos.le (by positivity)
              (pow_le_pow_right₀ one_le_two (by omega))
          have hdiv_mono : 4 * k / (eps j / 2) ^ 2 ≤ 4 * k / (eps (j + 1) / 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          exact mul_le_mul hdiv_mono (hlog_ratio q hq) (Real.log_nonneg (by
            have hsm : (sStar q : ℝ) ≤ m := Nat.cast_le.mpr (hsStar_le_m q)
            have hs_pos : (0 : ℝ) < sStar q := Nat.cast_pos.mpr (hsStar_pos q hq)
            rw [one_le_div hs_pos]; linarith)) (by positivity)
      calc (((net q hq j) ×ˢ (net q hq (j + 1))).image _).card
          ≤ ((net q hq j) ×ˢ (net q hq (j + 1))).card := Finset.card_image_le
        _ = (net q hq j).card * (net q hq (j + 1)).card := Finset.card_product _ _
        _ ≤ (2 * Fintype.card I + 1) ^ Lmax * (2 * Fintype.card I + 1) ^ Lmax :=
            Nat.mul_le_mul hcard1 hcard2
        _ = (2 * Fintype.card I + 1) ^ (2 * Lmax) := by rw [← pow_add, ← two_mul]
    · simp only [Finset.card_empty]; exact Nat.zero_le _
  have hPj'_card :
      (Pj'.card : ℝ) ≤ 2 * (qmax : ℝ) * ((2 * (Fintype.card I : ℝ) + 1) ^ (2 * Lmax)) := by
    have h1 : Pj'.card ≤ Pj.card := Finset.card_le_card hPj'_sub
    have h2 : Pj.card ≤ 1 + (Finset.univ.biUnion pairsOfQ).card :=
      (Finset.card_insert_le _ _).trans_eq (add_comm _ _)
    have h3 : (Finset.univ.biUnion pairsOfQ).card ≤ ∑ q : Fin qmax, (pairsOfQ q).card :=
      Finset.card_biUnion_le
    have h4 :
        ∑ q : Fin qmax, (pairsOfQ q).card ≤ qmax * (2 * Fintype.card I + 1) ^ (2 * Lmax) := by
      calc ∑ q : Fin qmax, (pairsOfQ q).card
          ≤ ∑ _q : Fin qmax, (2 * Fintype.card I + 1) ^ (2 * Lmax) :=
            Finset.sum_le_sum fun q _ ↦ hpairs_card q
        _ = qmax * (2 * Fintype.card I + 1) ^ (2 * Lmax) := by simp
    have h5 : 1 ≤ qmax * (2 * Fintype.card I + 1) ^ (2 * Lmax) :=
      Nat.mul_pos hqmax_pos (Nat.pow_pos (by omega))
    have hnat : Pj'.card ≤ 2 * (qmax * (2 * Fintype.card I + 1) ^ (2 * Lmax)) := by omega
    rw [← mul_assoc] at hnat
    exact_mod_cast hnat
  have hradP := rademacher_expect_sup'_sq_le hPj'_ne cP hσP hvarP
  have hexp_le : (𝔼 ε : Fin m → ℤˣ, (D ε) ^ 2) ≤
      4 * (144 * Rtilde ^ 2 / (m : ℝ) * (eps j) ^ 2) * Real.log (3 * (Pj'.card : ℝ)) :=
    (Finset.expect_le_expect fun ε _ ↦ hD_le_sup' ε).trans hradP
  have hlogPj' : Real.log (3 * (Pj'.card : ℝ)) ≤
      625 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) *
        Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by
    have hPj_pos : (0 : ℝ) < Pj'.card := Nat.cast_pos.mpr hPj'_ne.card_pos
    have hle_mul : 3 * (Pj'.card : ℝ) ≤
        (6 * (qmax : ℝ)) * ((2 * (Fintype.card I : ℝ) + 1) ^ (2 * Lmax)) := by linarith
    have hlog1 : Real.log (3 * (Pj'.card : ℝ)) ≤
        Real.log (6 * (qmax : ℝ)) +
          ((2 * Lmax : ℕ) : ℝ) * Real.log (2 * (Fintype.card I : ℝ) + 1) := by
      calc Real.log (3 * (Pj'.card : ℝ))
          ≤ Real.log ((6 * (qmax : ℝ)) * ((2 * (Fintype.card I : ℝ) + 1) ^ (2 * Lmax))) :=
            Real.log_le_log (by positivity) hle_mul
        _ = Real.log (6 * (qmax : ℝ)) +
              Real.log ((2 * (Fintype.card I : ℝ) + 1) ^ (2 * Lmax)) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (6 * (qmax : ℝ)) +
              ((2 * Lmax : ℕ) : ℝ) * Real.log (2 * (Fintype.card I : ℝ) + 1) := by
            rw [Real.log_pow]
    have hlog6q : Real.log (6 * (qmax : ℝ)) ≤ 9 * Real.log (k / δ) := by
      rw [show 6 * (qmax : ℝ) = 2 * (3 * (qmax : ℝ)) by ring,
        Real.log_mul two_ne_zero (by positivity)]
      have h2 : Real.log 2 ≤ Real.log (k / δ) := Real.log_le_log two_pos hkδ_ge
      linarith [hqmax_card]
    have hlogN2 := log_two_mul_add_one_le (Fintype.card_pos (α := I))
    have hterm2 : ((2 * Lmax : ℕ) : ℝ) * Real.log (2 * (Fintype.card I : ℝ) + 1) ≤
        612 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) *
          Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by
      push_cast
      calc 2 * (Lmax : ℝ) * Real.log (2 * (Fintype.card I : ℝ) + 1)
          ≤ 2 * (153 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ)) *
              (2 * Real.log (Real.exp 1 * (Fintype.card I : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hLmax_le zero_le_two) hlogN2
              (Real.log_nonneg (by
                have : (1 : ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos
                linarith)) (by positivity)
        _ = 612 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) *
              Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by ring
    have hk_div : 1 ≤ k / (eps (j + 1)) ^ 2 :=
      (one_le_div (sq_pos_of_pos (heps_pos _))).mpr heps_sq
    have hterm1 : 9 * Real.log (k / δ) ≤
        13 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) *
          Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by
      have hprod : 1 ≤ (k / (eps (j + 1)) ^ 2) * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) :=
        one_le_mul_of_one_le_of_one_le hk_div hlogN_ge
      calc 9 * Real.log (k / δ) ≤ 13 * Real.log (k / δ) := by linarith
        _ = (13 * Real.log (k / δ)) * 1 := (mul_one _).symm
        _ ≤ (13 * Real.log (k / δ)) *
              ((k / (eps (j + 1)) ^ 2) * Real.log (Real.exp 1 * (Fintype.card I : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 13 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) *
              Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by ring
    have hsum : 13 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) *
          Real.log (Real.exp 1 * (Fintype.card I : ℝ)) +
        612 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) *
          Real.log (Real.exp 1 * (Fintype.card I : ℝ)) =
        625 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) *
          Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by ring
    linarith
  rw [← Real.sqrt_sq (mul_nonneg (by norm_num) hS_base_nn)]
  refine Real.sqrt_le_sqrt (hexp_le.trans ?_)
  have hS2 : (1200 * S_base) ^ 2 =
      1440000 * Rtilde ^ 2 * (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
        Real.log (k / δ) / (m : ℝ)) := by
    dsimp only [S_base]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hS2]
  have hratio_sq : (eps j) ^ 2 / (eps (j + 1)) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos (heps_pos _))]
    have h := pow_le_pow_left₀ (heps_pos _).le heps_ratio 2
    linarith
  calc 4 * (144 * Rtilde ^ 2 / (m : ℝ) * (eps j) ^ 2) * Real.log (3 * (Pj'.card : ℝ))
      ≤ 4 * (144 * Rtilde ^ 2 / (m : ℝ) * (eps j) ^ 2) *
          (625 * k / (eps (j + 1)) ^ 2 * Real.log (k / δ) *
            Real.log (Real.exp 1 * (Fintype.card I : ℝ))) :=
        mul_le_mul_of_nonneg_left hlogPj' (by positivity)
    _ = 360000 * ((eps j) ^ 2 / (eps (j + 1)) ^ 2) *
          (Rtilde ^ 2 * (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
            Real.log (k / δ) / (m : ℝ))) := by ring
    _ ≤ 360000 * 4 * (Rtilde ^ 2 * (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
          Real.log (k / δ) / (m : ℝ))) := by
        gcongr
    _ = 1440000 * Rtilde ^ 2 * (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
          Real.log (k / δ) / (m : ℝ)) := by ring

/-- Basepoint $L^2(\varepsilon)$ bound across all buckets `q : Fin qmax`. -/
private lemma shell_base_L2_bound {I : Type*} [Fintype I] [Nonempty I] {m qmax : ℕ}
    (hm : 0 < m) {X : Fin m → I → ℝ}
    {k δ t Rtilde : ℝ} (hk : 1 ≤ k) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (ht_ge : 1 ≤ t) (ht_le : t ≤ Real.sqrt k) (hR_ge : 1 ≤ Rtilde)
    (hqmax_card : Real.log (3 * (qmax : ℝ)) ≤ 7 * Real.log (k / δ))
    (active : Fin qmax → Prop) [DecidablePred active]
    (w0 : (q : Fin qmax) → active q → (I → ℝ))
    (hw0_energy : ∀ (q : Fin qmax) (hq : active q),
      t ^ 2 * ((Finset.univ.filter (fun i : Fin m ↦
        t < |∑ j : I, w0 q hq j * X i j|)).card : ℝ) / (m : ℝ) ≤
        ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * Rtilde ^ 2))
    (hqmax_ne : (Finset.univ : Finset (Fin qmax)).Nonempty)
    (B : (Fin m → ℤˣ) → ℝ)
    (hB_eq : ∀ ε : Fin m → ℤˣ, B ε =
      (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne fun q ↦
        if hq : active q then
          Real.sqrt ((2 : ℝ) ^ (q : ℕ)) *
            |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
              phiShell t (∑ j : I, w0 q hq j * X i j)|
        else 0) :
    Real.sqrt (𝔼 ε : Fin m → ℤˣ, (B ε) ^ 2) ≤
      25 * (Rtilde * Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
        Real.log (k / δ) / (m : ℝ))) := by
  obtain ⟨hm_pos, ht_pos, hk_pos, hlogN_ge, hkδ_ge, hlogkδ_pos⟩ :=
    shell_log_bounds (I := I) hm hk hδ_pos hδ_half ht_ge
  set S_base : ℝ := Rtilde *
    Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
      Real.log (k / δ) / (m : ℝ))
  have hS_base_nn : 0 ≤ S_base := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  let baseTerm : Fin qmax → (Fin m → ℤˣ) → ℝ := fun q ε ↦
    if hq : active q then
      Real.sqrt ((2 : ℝ) ^ (q : ℕ)) *
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
          phiShell t (∑ j : I, w0 q hq j * X i j)|
    else 0
  have hbaseTerm_nn : ∀ q ε, 0 ≤ baseTerm q ε := fun q ε ↦ by
    dsimp only [baseTerm]; split_ifs <;> positivity
  let cB : Fin qmax → Fin m → ℝ := fun q i ↦
    if hq : active q then
      Real.sqrt ((2 : ℝ) ^ (q : ℕ)) *
        ((m : ℝ)⁻¹ * phiShell t (∑ j : I, w0 q hq j * X i j))
    else 0
  have hB_sq_eq : ∀ ε : Fin m → ℤˣ, (B ε) ^ 2 =
      (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne fun q ↦
        (∑ i : Fin m, ((ε i : ℤ) : ℝ) * cB q i) ^ 2 := by
    intro ε
    rw [hB_eq ε]
    have hterm : ∀ q : Fin qmax, (baseTerm q ε) ^ 2 =
        (∑ i : Fin m, ((ε i : ℤ) : ℝ) * cB q i) ^ 2 := fun q ↦ by
      dsimp only [baseTerm, cB]
      split_ifs with hq
      · rw [mul_pow, sq_abs, ← mul_pow]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      · simp
    obtain ⟨q0, hq0, hmax⟩ := Finset.exists_mem_eq_sup' hqmax_ne (fun q ↦ baseTerm q ε)
    refine le_antisymm ?_ ?_
    · change ((Finset.univ : Finset (Fin qmax)).sup' hqmax_ne (fun q ↦ baseTerm q ε)) ^ 2 ≤ _
      rw [hmax, hterm q0]
      exact Finset.le_sup' (f := fun q ↦ (∑ i : Fin m, ((ε i : ℤ) : ℝ) * cB q i) ^ 2) hq0
    · refine Finset.sup'_le hqmax_ne _ fun q _ ↦ ?_
      rw [← hterm q]
      exact pow_le_pow_left₀ (hbaseTerm_nn q ε)
        (Finset.le_sup' (f := fun q' ↦ baseTerm q' ε) (Finset.mem_univ q)) 2
  simp_rw [hB_sq_eq]
  have hσB : 0 < 18 * k * Rtilde ^ 2 / (m : ℝ) := by positivity
  have hvarB : ∀ q ∈ (Finset.univ : Finset (Fin qmax)),
      ∑ i : Fin m, cB q i ^ 2 ≤ 18 * k * Rtilde ^ 2 / (m : ℝ) := by
    intro q _
    dsimp only [cB]
    split_ifs with hq
    · have hv := shell_var_single hm ht_pos (hw0_energy q hq)
      have hpull : ∑ i : Fin m, (Real.sqrt ((2 : ℝ) ^ (q : ℕ)) *
          ((m : ℝ)⁻¹ * phiShell t (∑ j : I, w0 q hq j * X i j))) ^ 2 =
          (2 : ℝ) ^ (q : ℕ) * ∑ i : Fin m,
            ((m : ℝ)⁻¹ * phiShell t (∑ j : I, w0 q hq j * X i j)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hpull]
      have ht2 : t ^ 2 ≤ k := by
        have := pow_le_pow_left₀ ht_pos.le ht_le 2
        rwa [Real.sq_sqrt hk_pos.le] at this
      calc (2 : ℝ) ^ (q : ℕ) * ∑ i : Fin m,
              ((m : ℝ)⁻¹ * phiShell t (∑ j : I, w0 q hq j * X i j)) ^ 2
          ≤ (2 : ℝ) ^ (q : ℕ) *
              (((2 : ℝ) ^ (q : ℕ))⁻¹ * (18 * t ^ 2 * Rtilde ^ 2 / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hv (by positivity)
        _ = 18 * t ^ 2 * Rtilde ^ 2 / (m : ℝ) := by
            rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ 18 * k * Rtilde ^ 2 / (m : ℝ) := by gcongr
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
  have hradB := rademacher_expect_sup'_sq_le hqmax_ne cB hσB hvarB
  rw [Finset.card_univ, Fintype.card_fin] at hradB
  rw [← Real.sqrt_sq (mul_nonneg (by norm_num) hS_base_nn)]
  refine Real.sqrt_le_sqrt (hradB.trans ?_)
  have hS2 : (25 * S_base) ^ 2 =
      625 * Rtilde ^ 2 * (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
        Real.log (k / δ) / (m : ℝ)) := by
    dsimp only [S_base]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hS2]
  have h1 : 4 * (18 * k * Rtilde ^ 2 / (m : ℝ)) * Real.log (3 * (qmax : ℝ)) ≤
      4 * (18 * k * Rtilde ^ 2 / (m : ℝ)) *
        (7 * Real.log (k / δ) * Real.log (Real.exp 1 * (Fintype.card I : ℝ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc Real.log (3 * (qmax : ℝ)) ≤ 7 * Real.log (k / δ) := hqmax_card
      _ = (7 * Real.log (k / δ)) * 1 := (mul_one _).symm
      _ ≤ (7 * Real.log (k / δ)) * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogN_ge (by positivity)
  refine h1.trans ?_
  have heq : 4 * (18 * k * Rtilde ^ 2 / (m : ℝ)) *
      (7 * Real.log (k / δ) * Real.log (Real.exp 1 * (Fintype.card I : ℝ))) =
      504 * Rtilde ^ 2 * (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
        Real.log (k / δ) / (m : ℝ)) := by ring
  rw [heq]
  have hfac_nn : 0 ≤ Rtilde ^ 2 * (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
      Real.log (k / δ) / (m : ℝ)) := by positivity
  nlinarith

/-- Single-shell multi-$q$ $L^2(\varepsilon)$ chaining bound for a fixed dyadic level
`t ∈ [1, √k]`. Produces for each `q : Fin qmax` a random bound `Mtilde q : (Fin m → ℤˣ) → ℝ`
satisfying:
1. Tail bound on the energy bucket `F_q`: `|Z_t w| ≤ 2^{-q} * δ * Rtilde^2 + Mtilde q ε`;
2. Maximal $L^2(\varepsilon)$ bound across `q : Fin qmax`:
   `√(𝔼 ε, max_q (2^q * (Mtilde q ε)^2)) ≤ 17000 * Rtilde * √(k * log(e|I|) * log(k/δ) / m) *
   log(1/δ)`. -/
theorem exists_shell_chaining_bound {I : Type*} [Fintype I] [Nonempty I] {m : ℕ} (hm : 0 < m)
    {X : Fin m → I → ℝ} (hX : ∀ i j, |X i j| ≤ 1)
    {k δ t Rtilde : ℝ} (hk : 1 ≤ k) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (ht_ge : 1 ≤ t) (ht_le : t ≤ Real.sqrt k) (hR_ge : 1 ≤ Rtilde)
    {F : Finset (I → ℝ)} (hF_l1 : ∀ z ∈ F, (∑ j : I, |z j|) ≤ Real.sqrt k)
    {qmax : ℕ} (hqmax_pos : 0 < qmax)
    (hqmax_log : Real.log (3 * (2 : ℝ) ^ qmax * k) ≤ 9 * Real.log (k / δ))
    (hqmax_card : Real.log (3 * (qmax : ℝ)) ≤ 7 * Real.log (k / δ)) :
    let Fq : Fin qmax → Finset (I → ℝ) := fun q ↦ F.filter fun z ↦
      t ^ 2 * ((Finset.univ.filter (fun i : Fin m ↦
        t < |∑ j : I, z j * X i j|)).card : ℝ) / (m : ℝ) ≤
        ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * Rtilde ^ 2)
    ∃ Mtilde : Fin qmax → (Fin m → ℤˣ) → ℝ,
      (∀ q ε, 0 ≤ Mtilde q ε) ∧
      (∀ q, ∀ w ∈ Fq q, ∀ ε : Fin m → ℤˣ,
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiShell t (∑ j : I, w j * X i j)| ≤
          ((2 : ℝ) ^ (q : ℕ))⁻¹ * δ * Rtilde ^ 2 + Mtilde q ε) ∧
      Real.sqrt (𝔼 ε : Fin m → ℤˣ,
        (Finset.univ : Finset (Fin qmax)).sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hqmax_pos⟩⟩)
          (fun q ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde q ε) ^ 2)) ≤
        17000 * Rtilde *
          Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
            Real.log (k / δ) / (m : ℝ)) * Real.log (1 / δ) := by
  let _ := Classical.decEq (I → ℝ)
  intro Fq
  obtain ⟨hm_pos, ht_pos, hk_pos, hlogN_ge, hkδ_ge, hlogkδ_pos⟩ :=
    shell_log_bounds (I := I) hm hk hδ_pos hδ_half ht_ge
  have h1δ_ge : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
  have hlog1δ_ge_half : (1 / 2 : ℝ) < Real.log (1 / δ) :=
    half_lt_log_two.trans_le (Real.log_le_log two_pos h1δ_ge)
  have hlog1δ_pos : 0 < Real.log (1 / δ) := by linarith
  let Z : (I → ℝ) → (Fin m → ℤˣ) → ℝ := fun w ε ↦
    (m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiShell t (∑ j : I, w j * X i j)
  have hexJ_props : ∃ J : ℕ, (1 ≤ J ∧ 16 / δ ≤ (2 : ℝ) ^ (J - 1)) ∧ 2 ≤ J ∧
      (J : ℝ) ≤ 14 * Real.log (1 / δ) := by
    have hexJ : ∃ J : ℕ, 1 ≤ J ∧ 16 / δ ≤ (2 : ℝ) ^ (J - 1) := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (16 / δ) one_lt_two
      exact ⟨n + 1, Nat.succ_pos n, by simpa using hn.le⟩
    let J : ℕ := Nat.find hexJ
    have hJ_spec : 1 ≤ J ∧ 16 / δ ≤ (2 : ℝ) ^ (J - 1) := Nat.find_spec hexJ
    have hJ_ge2 : 2 ≤ J := by
      by_contra hlt
      have hJ1 : J = 1 := by omega
      have h := hJ_spec.2
      rw [hJ1] at h; norm_num at h
      have : (32 : ℝ) ≤ 16 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
      linarith
    have hJ_upper : (J : ℝ) ≤ 14 * Real.log (1 / δ) := by
      have hmin : ¬ (1 ≤ J - 1 ∧ 16 / δ ≤ (2 : ℝ) ^ (J - 1 - 1)) :=
        Nat.find_min hexJ (by omega)
      have hlt : (2 : ℝ) ^ (J - 2) < 16 / δ := by
        by_contra hge
        push Not at hge
        exact hmin ⟨by omega, hge⟩
      have hpowJ : (2 : ℝ) ^ J < (1 / δ) ^ 7 := by
        have h1 : (2 : ℝ) ^ J = 4 * (2 : ℝ) ^ (J - 2) := by
          have : J = (J - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]; norm_num
          ring
        have h2 : (64 : ℝ) ≤ (1 / δ) ^ 6 :=
          le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two h1δ_ge 6)
        have h3 : 4 * (16 / δ) = 64 * (1 / δ) := by ring
        have h4 : (1 / δ) ^ 7 = (1 / δ) ^ 6 * (1 / δ) := by ring
        nlinarith [div_pos one_pos hδ_pos]
      have hlog := Real.log_lt_log (by positivity) hpowJ
      rw [Real.log_pow, Real.log_pow] at hlog
      nlinarith [half_lt_log_two]
    exact ⟨J, hJ_spec, hJ_ge2, hJ_upper⟩
  obtain ⟨J, hJ_spec, hJ_ge2, hJ_upper⟩ := hexJ_props
  -- Scale schedule `ε j = t / 2 ^ (j - 1)`.
  let eps : ℕ → ℝ := fun j ↦ t / (2 : ℝ) ^ (j - 1)
  have heps_pos : ∀ j, 0 < eps j := fun j ↦ by dsimp only [eps]; positivity
  have heps_J : eps J ≤ δ * t / 16 := by
    dsimp only [eps]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h := hJ_spec.2
    rw [div_le_iff₀ hδ_pos] at h
    nlinarith
  -- Energy bucket size `sqNat q` and active predicate `active q`.
  let sqNat : Fin qmax → ℕ := fun q ↦
    Nat.floor (((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * (m : ℝ) * Rtilde ^ 2 / t ^ 2))
  let active : Fin qmax → Prop := fun q ↦ (Fq q).Nonempty ∧ 0 < sqNat q
  let _ := Classical.decPred active
  let sStar : Fin qmax → ℕ := fun q ↦ min m (2 * sqNat q)
  have hsStar_pos : ∀ q, active q → 0 < sStar q := fun q hq ↦
    lt_min hm (by omega : 0 < 2 * sqNat q)
  have hsStar_le_m : ∀ q, sStar q ≤ m := fun q ↦ min_le_left _ _
  have hsStar_le_two : ∀ q, (sStar q : ℝ) ≤
      ((2 : ℝ) ^ (q : ℕ))⁻¹ * (4 * (m : ℝ) * Rtilde ^ 2 / t ^ 2) := by
    intro q
    have h1 : (sStar q : ℝ) ≤ 2 * (sqNat q : ℝ) := by
      exact_mod_cast (min_le_right m (2 * sqNat q))
    have h2 : (sqNat q : ℝ) ≤ ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * (m : ℝ) * Rtilde ^ 2 / t ^ 2) :=
      Nat.floor_le (by positivity)
    have h3 : 2 * (((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * (m : ℝ) * Rtilde ^ 2 / t ^ 2)) =
        ((2 : ℝ) ^ (q : ℕ))⁻¹ * (4 * (m : ℝ) * Rtilde ^ 2 / t ^ 2) := by ring
    linarith
  have hlog_ratio : ∀ q, active q →
      Real.log (3 * (m : ℝ) / (sStar q : ℝ)) ≤ 9 * Real.log (k / δ) := by
    intro q hq
    have hss_pos : (0 : ℝ) < sStar q := Nat.cast_pos.mpr (hsStar_pos q hq)
    refine (Real.log_le_log (by positivity) ?_).trans hqmax_log
    have hq_lt : (q : ℕ) < qmax := q.isLt
    have hpow_le : (2 : ℝ) ^ (q : ℕ) ≤ (2 : ℝ) ^ qmax :=
      pow_le_pow_right₀ one_le_two hq_lt.le
    rcases min_cases m (2 * sqNat q) with ⟨heq, _⟩ | ⟨heq, _⟩
    · dsimp only [sStar]; rw [heq]
      have h3 : 3 * (m : ℝ) / (m : ℝ) = 3 := by field_simp [hm_pos.ne']
      rw [h3]
      have h2q : (1 : ℝ) ≤ (2 : ℝ) ^ qmax := one_le_pow₀ one_le_two
      nlinarith
    · dsimp only [sStar]; rw [heq]
      have hsq_pos : 1 ≤ sqNat q := hq.2
      have hgt : ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * (m : ℝ) * Rtilde ^ 2 / t ^ 2) <
          (2 * sqNat q : ℝ) := by
        have hfl := Nat.lt_floor_add_one
          (((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * (m : ℝ) * Rtilde ^ 2 / t ^ 2))
        have h1 : (sqNat q : ℝ) + 1 ≤ 2 * (sqNat q : ℝ) := by
          have : (1 : ℝ) ≤ sqNat q := Nat.one_le_cast.mpr hsq_pos
          linarith
        linarith
      have hs_pos : (0 : ℝ) < (2 * sqNat q : ℕ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hs_pos]
      have ht2 : t ^ 2 ≤ k := by
        have := pow_le_pow_left₀ ht_pos.le ht_le 2
        rwa [Real.sq_sqrt hk_pos.le] at this
      have hstep : 3 * (m : ℝ) ≤
          (3 * (2 : ℝ) ^ qmax * k) *
            (((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * (m : ℝ) * Rtilde ^ 2 / t ^ 2)) := by
        have hR2 : 1 ≤ Rtilde ^ 2 := by nlinarith
        have hdiv : 1 ≤ k / t ^ 2 := (one_le_div (sq_pos_of_pos ht_pos)).mpr ht2
        have hpow_div : 1 ≤ (2 : ℝ) ^ qmax * ((2 : ℝ) ^ (q : ℕ))⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact hpow_le
        have hmul : 1 ≤ ((2 : ℝ) ^ qmax * ((2 : ℝ) ^ (q : ℕ))⁻¹) *
            (k / t ^ 2) * (2 * Rtilde ^ 2) := by
          have h12 : 1 ≤ ((2 : ℝ) ^ qmax * ((2 : ℝ) ^ (q : ℕ))⁻¹) * (k / t ^ 2) := by nlinarith
          nlinarith
        calc 3 * (m : ℝ) = (3 * (m : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (3 * (m : ℝ)) * (((2 : ℝ) ^ qmax * ((2 : ℝ) ^ (q : ℕ))⁻¹) *
                (k / t ^ 2) * (2 * Rtilde ^ 2)) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = (3 * (2 : ℝ) ^ qmax * k) *
                (((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * (m : ℝ) * Rtilde ^ 2 / t ^ 2)) := by ring
      have hgt' : ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * (m : ℝ) * Rtilde ^ 2 / t ^ 2) ≤
          ((2 * sqNat q : ℕ) : ℝ) := by push_cast; linarith
      exact hstep.trans (mul_le_mul_of_nonneg_left hgt' (by positivity))
  -- Build the chain of nets `(net q j, proj q j)` for active `q` and `j : ℕ`.
  have hnet_exists : ∀ (q : Fin qmax) (hq : active q) (j : ℕ),
      ∃ (N : Finset (I → ℝ)) (π : (I → ℝ) → (I → ℝ)),
        N.Nonempty ∧ N ⊆ Fq q ∧
        (j = 0 → N.card = 1) ∧
        (0 < j →
          N.card ≤ (2 * Fintype.card I + 1) ^
            max 1 (Nat.ceil (4 * k / (eps j / 2) ^ 2 *
              Real.log (3 * (m : ℝ) / (sStar q : ℝ)))) ∧
          ∀ w ∈ Fq q, topSSeminorm X (sStar q) (hsStar_pos q hq) (hsStar_le_m q)
            (w - π w) ≤ eps j) ∧
        (∀ w ∈ Fq q, π w ∈ N) := by
    intro q hq j
    cases j with
    | zero =>
      let w0 := hq.1.choose
      have hw0 : w0 ∈ Fq q := hq.1.choose_spec
      refine ⟨{w0}, fun _ ↦ w0, Finset.singleton_nonempty w0,
        Finset.singleton_subset_iff.mpr hw0, fun _ ↦ Finset.card_singleton w0,
        fun h ↦ absurd h (Nat.lt_irrefl 0), fun _ _ ↦ Finset.mem_singleton_self w0⟩
    | succ j =>
      obtain ⟨N, π, hN_ne, hN_sub, hN_card, hπ⟩ := exists_subset_net_topSSeminorm
        (hsStar_pos q hq) (hsStar_le_m q) hX hk_pos (heps_pos (j + 1)) hq.1
        (fun z hz ↦ hF_l1 z (Finset.mem_filter.mp hz).1)
      refine ⟨N, π, hN_ne, hN_sub, fun h ↦ absurd h (Nat.succ_ne_zero j),
        fun _ ↦ ⟨hN_card, fun w hw ↦ (hπ w hw).2⟩, fun w hw ↦ (hπ w hw).1⟩
  have hnet_skolem : ∃ (net : (q : Fin qmax) → active q → ℕ → Finset (I → ℝ))
      (proj : (q : Fin qmax) → active q → ℕ → (I → ℝ) → (I → ℝ)),
      ∀ (q : Fin qmax) (hq : active q) (j : ℕ),
        (net q hq j).Nonempty ∧ net q hq j ⊆ Fq q ∧
        (j = 0 → (net q hq j).card = 1) ∧
        (0 < j →
          (net q hq j).card ≤ (2 * Fintype.card I + 1) ^
            max 1 (Nat.ceil (4 * k / (eps j / 2) ^ 2 *
              Real.log (3 * (m : ℝ) / (sStar q : ℝ)))) ∧
          ∀ w ∈ Fq q, topSSeminorm X (sStar q) (hsStar_pos q hq) (hsStar_le_m q)
            (w - proj q hq j w) ≤ eps j) ∧
        (∀ w ∈ Fq q, proj q hq j w ∈ net q hq j) :=
    ⟨fun q hq j ↦ Classical.choose (hnet_exists q hq j),
     fun q hq j ↦ Classical.choose (Classical.choose_spec (hnet_exists q hq j)),
     fun q hq j ↦ Classical.choose_spec (Classical.choose_spec (hnet_exists q hq j))⟩
  obtain ⟨net, proj, hnet_spec⟩ := hnet_skolem
  -- Define `Mtilde q ε`.
  let Mtilde : Fin qmax → (Fin m → ℤˣ) → ℝ := fun q ε ↦
    if hq : active q then (Fq q).sup' hq.1 fun w ↦ |Z (proj q hq J w) ε| else 0
  have hMtilde_nn : ∀ q ε, 0 ≤ Mtilde q ε := fun q ε ↦ by
    dsimp only [Mtilde]
    split_ifs with hq
    · obtain ⟨w0, hw0⟩ := hq.1
      exact (abs_nonneg _).trans
        (Finset.le_sup' (f := fun w ↦ |Z (proj q hq J w) ε|) hw0)
    · exact le_refl 0
  have hsupp_card : ∀ (q : Fin qmax), ∀ w ∈ Fq q,
      (Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|)).card ≤ sqNat q := by
    intro q w hw
    have hmem := (Finset.mem_filter.mp hw).2
    refine Nat.le_floor ?_
    have h1 : ((Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|)).card : ℝ) *
        (t ^ 2 / (m : ℝ)) ≤ ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * Rtilde ^ 2) := by
      convert hmem using 1; ring
    have ht2m : 0 < t ^ 2 / (m : ℝ) := div_pos (sq_pos_of_pos ht_pos) hm_pos
    rw [← le_div_iff₀ ht2m] at h1
    exact h1.trans_eq (by field_simp)
  have hcard_union : ∀ (q : Fin qmax), active q → ∀ w ∈ Fq q, ∀ w' ∈ Fq q,
      ((Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|)) ∪
        (Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w' j * X i j|))).card ≤ sStar q := by
    intro q _ w hw w' hw'
    refine le_min ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)) ?_
    calc ((Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|)) ∪
            (Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w' j * X i j|))).card
        ≤ (Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|)).card +
            (Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w' j * X i j|)).card :=
          Finset.card_union_le _ _
      _ ≤ sqNat q + sqNat q := add_le_add (hsupp_card q w hw) (hsupp_card q w' hw')
      _ = 2 * sqNat q := by ring
  -- Property 1: tail bound on `Fq q`.
  have htail_prop : ∀ q, ∀ w ∈ Fq q, ∀ ε : Fin m → ℤˣ,
      |Z w ε| ≤ ((2 : ℝ) ^ (q : ℕ))⁻¹ * δ * Rtilde ^ 2 + Mtilde q ε := by
    intro q w hw ε
    by_cases hq : active q
    · have hproj_mem : proj q hq J w ∈ Fq q :=
        (hnet_spec q hq J).2.1 ((hnet_spec q hq J).2.2.2.2 w hw)
      have hproj_dist : topSSeminorm X (sStar q) (hsStar_pos q hq) (hsStar_le_m q)
          (w - proj q hq J w) ≤ eps J :=
        (hnet_spec q hq J).2.2.2.1 (by omega) |>.2 w hw
      have hdiff := shell_Z_diff_det hm (hsStar_pos q hq) (hsStar_le_m q) ht_pos
        (hsStar_le_two q) (hcard_union q hq w hw _ hproj_mem) ε
      have hdiff_le : |Z w ε - Z (proj q hq J w) ε| ≤
          ((2 : ℝ) ^ (q : ℕ))⁻¹ * δ * Rtilde ^ 2 := by
        calc |Z w ε - Z (proj q hq J w) ε|
            ≤ ((2 : ℝ) ^ (q : ℕ))⁻¹ * (16 * Rtilde ^ 2 / t) * eps J :=
              hdiff.trans (mul_le_mul_of_nonneg_left hproj_dist (by positivity))
          _ ≤ ((2 : ℝ) ^ (q : ℕ))⁻¹ * (16 * Rtilde ^ 2 / t) * (δ * t / 16) :=
              mul_le_mul_of_nonneg_left heps_J (by positivity)
          _ = ((2 : ℝ) ^ (q : ℕ))⁻¹ * δ * Rtilde ^ 2 := by field_simp [ht_pos.ne']
      have hM : |Z (proj q hq J w) ε| ≤ Mtilde q ε := by
        simp only [Mtilde, hq, ↓reduceDIte]
        exact Finset.le_sup' (f := fun u ↦ |Z (proj q hq J u) ε|) hw
      have htri : |Z w ε| ≤ |Z w ε - Z (proj q hq J w) ε| + |Z (proj q hq J w) ε| := by
        simpa [sub_add_cancel] using abs_add_le (Z w ε - Z (proj q hq J w) ε) (Z (proj q hq J w) ε)
      linarith
    · have hsq0 : sqNat q = 0 := by
        have hne : (Fq q).Nonempty := ⟨w, hw⟩
        by_contra hne0
        exact hq ⟨hne, Nat.pos_of_ne_zero hne0⟩
      have hcard0 : (Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|)).card = 0 :=
        Nat.eq_zero_of_le_zero (hsq0 ▸ hsupp_card q w hw)
      have hZ0 : Z w ε = 0 := by
        dsimp only [Z]
        have hsum0 : ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiShell t (∑ j : I, w j * X i j) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hi : |∑ j : I, w j * X i j| ≤ t := by
            have hemp := Finset.card_eq_zero.mp hcard0
            have hnot : i ∉ Finset.univ.filter (fun i : Fin m ↦ t < |∑ j : I, w j * X i j|) := by
              rw [hemp]; simp
            simpa using hnot
          rw [phiShell_eq_zero_of_abs_le ht_pos.le hi, mul_zero]
        rw [hsum0, mul_zero]
      rw [hZ0, abs_zero]
      exact add_nonneg (by positivity) (hMtilde_nn q ε)
  -- Property 2: `L^2(ε)` chaining bound.
  refine ⟨Mtilde, hMtilde_nn, htail_prop, ?_⟩
  have hqmax_ne : (Finset.univ : Finset (Fin qmax)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hqmax_pos⟩⟩
  let baseTerm : Fin qmax → (Fin m → ℤˣ) → ℝ := fun q ε ↦
    if hq : active q then Real.sqrt ((2 : ℝ) ^ (q : ℕ)) * |Z (proj q hq 0 hq.1.choose) ε| else 0
  let B : (Fin m → ℤˣ) → ℝ := fun ε ↦
    (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne (fun q ↦ baseTerm q ε)
  let incTerm : Fin J → Fin qmax → (Fin m → ℤˣ) → ℝ := fun j q ε ↦
    if hq : active q then
      Real.sqrt ((2 : ℝ) ^ (q : ℕ)) *
        ((Fq q).sup' hq.1 fun w ↦ |Z (proj q hq (j.val + 1) w) ε - Z (proj q hq j.val w) ε|)
    else 0
  let D : Fin J → (Fin m → ℤˣ) → ℝ := fun j ε ↦
    (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne (fun q ↦ incTerm j q ε)
  have hbaseTerm_nn : ∀ q ε, 0 ≤ baseTerm q ε := fun q ε ↦ by
    dsimp only [baseTerm]; split_ifs <;> positivity
  have hincTerm_nn : ∀ j q ε, 0 ≤ incTerm j q ε := fun j q ε ↦ by
    dsimp only [incTerm]
    split_ifs with hq
    · obtain ⟨w0, hw0⟩ := hq.1
      exact mul_nonneg (Real.sqrt_nonneg _)
        ((abs_nonneg _).trans (Finset.le_sup' (f := fun w ↦
          |Z (proj q hq (j.val + 1) w) ε - Z (proj q hq j.val w) ε|) hw0))
    · exact le_refl 0
  have hB_nn : ∀ ε, 0 ≤ B ε := fun ε ↦
    (hbaseTerm_nn ⟨0, hqmax_pos⟩ ε).trans
      (Finset.le_sup' (f := fun q ↦ baseTerm q ε) (Finset.mem_univ _))
  have hD_nn : ∀ j ε, 0 ≤ D j ε := fun j ε ↦
    (hincTerm_nn j ⟨0, hqmax_pos⟩ ε).trans
      (Finset.le_sup' (f := fun q ↦ incTerm j q ε) (Finset.mem_univ _))
  have hchain_pt : ∀ ε : Fin m → ℤˣ,
      (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
        (fun q ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde q ε) ^ 2) ≤
        (B ε + ∑ j : Fin J, D j ε) ^ 2 := by
    intro ε
    refine Finset.sup'_le hqmax_ne _ fun q _ ↦ ?_
    have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (q : ℕ)) * Mtilde q ε ≤
        B ε + ∑ j : Fin J, D j ε := by
      by_cases hq : active q
      · have hM_le : Real.sqrt ((2 : ℝ) ^ (q : ℕ)) * Mtilde q ε ≤
            baseTerm q ε + ∑ j : Fin J, incTerm j q ε := by
          simp only [Mtilde, hq, ↓reduceDIte]
          rw [Finset.mul₀_sup' (Real.sqrt_nonneg _)]
          refine Finset.sup'_le hq.1 _ fun w hw ↦ ?_
          have htelesc : Z (proj q hq J w) ε =
              Z (proj q hq 0 w) ε +
                ∑ j : Fin J, (Z (proj q hq (j.val + 1) w) ε - Z (proj q hq j.val w) ε) := by
            have htel : ∀ n : ℕ, Z (proj q hq n w) ε =
                Z (proj q hq 0 w) ε +
                  ∑ j : Fin n, (Z (proj q hq (j.val + 1) w) ε - Z (proj q hq j.val w) ε) := by
              intro n
              induction n with
              | zero => simp
              | succ n ih =>
                rw [Fin.sum_univ_castSucc]
                simp only [Fin.val_castSucc, Fin.val_last]
                linarith
            exact htel J
          have h0_eq : proj q hq 0 w = proj q hq 0 hq.1.choose := by
            have hcard1 := (hnet_spec q hq 0).2.2.1 rfl
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
            have h1 : proj q hq 0 w ∈ ({a} : Finset (I → ℝ)) :=
              ha ▸ (hnet_spec q hq 0).2.2.2.2 w hw
            have h2 : proj q hq 0 hq.1.choose ∈ ({a} : Finset (I → ℝ)) :=
              ha ▸ (hnet_spec q hq 0).2.2.2.2 hq.1.choose hq.1.choose_spec
            rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
          have habs_le : |Z (proj q hq J w) ε| ≤
              |Z (proj q hq 0 hq.1.choose) ε| +
                ∑ j : Fin J, |Z (proj q hq (j.val + 1) w) ε - Z (proj q hq j.val w) ε| := by
            rw [htelesc, h0_eq]
            exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
          calc Real.sqrt ((2 : ℝ) ^ (q : ℕ)) * |Z (proj q hq J w) ε|
              ≤ Real.sqrt ((2 : ℝ) ^ (q : ℕ)) * (|Z (proj q hq 0 hq.1.choose) ε| +
                  ∑ j : Fin J, |Z (proj q hq (j.val + 1) w) ε - Z (proj q hq j.val w) ε|) :=
                mul_le_mul_of_nonneg_left habs_le (Real.sqrt_nonneg _)
            _ = baseTerm q ε + ∑ j : Fin J, Real.sqrt ((2 : ℝ) ^ (q : ℕ)) *
                  |Z (proj q hq (j.val + 1) w) ε - Z (proj q hq j.val w) ε| := by
                simp only [baseTerm, hq, ↓reduceDIte, mul_add, Finset.mul_sum]
            _ ≤ baseTerm q ε + ∑ j : Fin J, incTerm j q ε := by
                refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
                simp only [incTerm, hq, ↓reduceDIte]
                exact mul_le_mul_of_nonneg_left
                  (Finset.le_sup' (f := fun u ↦
                    |Z (proj q hq (j.val + 1) u) ε - Z (proj q hq j.val u) ε|) hw)
                  (Real.sqrt_nonneg _)
        refine hM_le.trans (add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ ?_))
        · exact Finset.le_sup' (f := fun q' ↦ baseTerm q' ε) (Finset.mem_univ q)
        · exact Finset.le_sup' (f := fun q' ↦ incTerm j q' ε) (Finset.mem_univ q)
      · simp only [Mtilde, hq, ↓reduceDIte, mul_zero]
        exact add_nonneg (hB_nn ε) (Finset.sum_nonneg fun j _ ↦ hD_nn j ε)
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (hMtilde_nn q ε)) hsqrt_le 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hmink : Real.sqrt (𝔼 ε : Fin m → ℤˣ,
      (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
        (fun q ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde q ε) ^ 2)) ≤
      Real.sqrt (𝔼 ε : Fin m → ℤˣ, (B ε) ^ 2) +
        ∑ j : Fin J, Real.sqrt (𝔼 ε : Fin m → ℤˣ, (D j ε) ^ 2) := by
    have h1 : Real.sqrt (𝔼 ε : Fin m → ℤˣ,
        (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
          (fun q ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde q ε) ^ 2)) ≤
        Real.sqrt (𝔼 ε : Fin m → ℤˣ, (B ε + ∑ j : Fin J, D j ε) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.expect_le_expect fun ε _ ↦ hchain_pt ε)
    exact h1.trans ((sqrt_expect_add_sq_le B (fun ε ↦ ∑ j : Fin J, D j ε)).trans
      (add_le_add le_rfl (sqrt_expect_sum_sq_le Finset.univ D)))
  set S_base : ℝ := Rtilde *
    Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
      Real.log (k / δ) / (m : ℝ))
  have hS_base_nn : 0 ≤ S_base := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  -- Step A: apply `shell_base_L2_bound`.
  have hB_bound : Real.sqrt (𝔼 ε : Fin m → ℤˣ, (B ε) ^ 2) ≤ 25 * S_base :=
    shell_base_L2_bound hm hk hδ_pos hδ_half ht_ge ht_le hR_ge hqmax_card
      active (fun q hq ↦ proj q hq 0 hq.1.choose)
      (fun q hq ↦ (Finset.mem_filter.mp
        ((hnet_spec q hq 0).2.1 ((hnet_spec q hq 0).2.2.2.2 hq.1.choose hq.1.choose_spec))).2)
      hqmax_ne B (fun _ ↦ rfl)
  -- Step B: apply `shell_inc_L2_bound` to each `j : Fin J`.
  have hD_bound : ∀ j : Fin J, Real.sqrt (𝔼 ε : Fin m → ℤˣ, (D j ε) ^ 2) ≤ 1200 * S_base :=
    fun j ↦ shell_inc_L2_bound hm hqmax_pos hk hδ_pos hδ_half ht_ge ht_le hR_ge hqmax_card
      Fq (fun q w hw ↦ (Finset.mem_filter.mp hw).2) active (fun _ hq ↦ hq.1)
      sStar hsStar_pos hsStar_le_m hsStar_le_two hcard_union hlog_ratio
      eps (fun _ ↦ rfl) net proj hnet_spec j.val hqmax_ne (D j) (fun _ ↦ rfl)
  calc Real.sqrt (𝔼 ε : Fin m → ℤˣ,
          (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
            (fun q ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde q ε) ^ 2))
      ≤ Real.sqrt (𝔼 ε : Fin m → ℤˣ, (B ε) ^ 2) +
          ∑ j : Fin J, Real.sqrt (𝔼 ε : Fin m → ℤˣ, (D j ε) ^ 2) := hmink
    _ ≤ 25 * S_base + ∑ _j : Fin J, (1200 * S_base) :=
        add_le_add hB_bound (Finset.sum_le_sum fun j _ ↦ hD_bound j)
    _ = (25 + 1200 * (J : ℝ)) * S_base := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (25 * (2 * Real.log (1 / δ)) + 1200 * (14 * Real.log (1 / δ))) * S_base := by
        refine mul_le_mul_of_nonneg_right ?_ hS_base_nn
        nlinarith [hlog1δ_ge_half, hJ_upper]
    _ = 16850 * S_base * Real.log (1 / δ) := by ring
    _ ≤ 17000 * S_base * Real.log (1 / δ) := by
        have : 0 ≤ S_base * Real.log (1 / δ) := mul_nonneg hS_base_nn hlog1δ_pos.le
        linarith
    _ = 17000 * Rtilde *
          Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
            Real.log (k / δ) / (m : ℝ)) * Real.log (1 / δ) := by
        dsimp only [S_base]; ring

end DyadicChaining

end PaperLib
