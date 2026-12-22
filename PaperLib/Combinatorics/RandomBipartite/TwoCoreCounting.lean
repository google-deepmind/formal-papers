module

public import PaperLib.Combinatorics.RandomBipartite.Basic
public import PaperLib.Combinatorics.RandomBipartite.Threshold
public import PaperLib.Combinatorics.RandomBipartite.TwoCoreRate
public import PaperLib.Combinatorics.RandomBipartite.TwoCoreStructure
public import PaperLib.Combinatorics.RandomBipartite.TwoCoreSwitching
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Sum

/-!
# First-Moment Counting Bounds for 2-Core Minimal Hall Violators

Establishes the conditional exponential upper bound on the fraction of simple $k$-left-regular
bipartite 2-core configurations on `Fin e ⊕ Fin v` ($k \ge 3$) that contain a large minimal Hall
violator, proved entirely by elementary combinatorics and the rate-function and switching bounds
from `TwoCoreRate` and `TwoCoreSwitching` under standard Lean axioms.

## Main declarations

- `SimpleGraph.nat_choose_le_exp_binEntropy`,
  `SimpleGraph.exp_binEntropy_div_le_nat_choose`: elementary upper and lower bounds on binomial
  coefficients in terms of `Real.binEntropy`.
- `SimpleGraph.card_fun_ge_two_sum_le`, `SimpleGraph.card_fun_ge_two_le`: elementary exponential
  generating-function upper bounds on maps with minimum fiber size `2` on a designated target part.
- `SimpleGraph.card_twoCore_large_violator_le`: first-moment numerator upper bound on full 2-core
  configurations admitting a large minimal Hall violator.
- `SimpleGraph.exists_twoCore_large_violator_ratio_le`: main conditional exponential upper bound on
  the ratio of full 2-core configurations containing a large minimal Hall violator.

## References

* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

open PaperLib.Combinatorics.RandomBipartite

/-! ### 1. Elementary binomial entropy bounds -/

section BinomialEntropy

private lemma exp_neg_mul_binEntropy {n r : ℕ} (hr0 : 0 < r) (hrn : r < n) :
    Real.exp (-((n : ℝ) * Real.binEntropy ((r : ℝ) / (n : ℝ)))) =
      ((r : ℝ) / (n : ℝ)) ^ r * (1 - (r : ℝ) / (n : ℝ)) ^ (n - r) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hr0 hrn)
  have hr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
  have hnr : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hrn)
  set p : ℝ := (r : ℝ) / (n : ℝ)
  have hp : 0 < p := div_pos hr hn
  have h1p_eq : 1 - p = ((n - r : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub hrn.le]; field_simp [hn.ne']
  have h1p : 0 < 1 - p := h1p_eq ▸ div_pos hnr hn
  have hnp : (n : ℝ) * p = (r : ℝ) := by dsimp only [p]; field_simp [hn.ne']
  have hn1p : (n : ℝ) * (1 - p) = ((n - r : ℕ) : ℝ) := by rw [h1p_eq]; field_simp [hn.ne']
  have hexp : -((n : ℝ) * Real.binEntropy p) =
      (r : ℝ) * Real.log p + ((n - r : ℕ) : ℝ) * Real.log (1 - p) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    linear_combination Real.log p * hnp + Real.log (1 - p) * hn1p
  rw [hexp, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hp,
      Real.exp_log h1p]

private lemma binom_sum_eq_one (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ) = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h; exact h.symm

/-- Elementary binary-entropy upper bound on binomial coefficients: for `1 ≤ n` and `r ≤ n`,
`(n.choose r : ℝ) ≤ Real.exp (n * Real.binEntropy (r / n))`. -/
theorem nat_choose_le_exp_binEntropy {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (n.choose r : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy ((r : ℝ) / (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp [Real.binEntropy_zero]
  rcases eq_or_lt_of_le hr with rfl | hrn
  · have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hr_ne, Real.binEntropy_one]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (r : ℝ) / (n : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have h1p0 : 0 ≤ 1 - p := by
    dsimp only [p]; rw [sub_nonneg, div_le_one hn_pos]; exact Nat.cast_le.mpr hr
  have hterm_le : p ^ r * (1 - p) ^ (n - r) * (n.choose r : ℝ) ≤ 1 :=
    (Finset.single_le_sum (f := fun j ↦ p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).trans_eq
      (binom_sum_eq_one n p)
  rw [← exp_neg_mul_binEntropy hr0 hrn] at hterm_le
  have hmul := mul_le_mul_of_nonneg_left hterm_le (Real.exp_pos ((n : ℝ) * Real.binEntropy p)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul

/-- Elementary binary-entropy lower bound on binomial coefficients: for `1 ≤ n` and `r ≤ n`,
`Real.exp (n * Real.binEntropy (r / n)) / (n + 1) ≤ (n.choose r : ℝ)`. -/
theorem exp_binEntropy_div_le_nat_choose {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    Real.exp ((n : ℝ) * Real.binEntropy ((r : ℝ) / (n : ℝ))) / ((n + 1 : ℕ) : ℝ) ≤
      (n.choose r : ℝ) := by
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp only [Nat.cast_zero, zero_div, Real.binEntropy_zero, mul_zero, Real.exp_zero,
      Nat.choose_zero_right, Nat.cast_one]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) hn1_pos.le
  rcases eq_or_lt_of_le hr with rfl | hrn
  · have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [div_self hr_ne, Real.binEntropy_one, mul_zero, Real.exp_zero, Nat.choose_self,
      Nat.cast_one]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos r) hn1_pos.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (r : ℝ) / (n : ℝ)
  let term : ℕ → ℝ := fun j ↦ p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ)
  have h1p_eq : 1 - p = ((n - r : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub hr]; field_simp [hn_pos.ne']
  have hstep : ∀ j < n,
      ((j + 1 : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) * term (j + 1) =
        ((n - j : ℕ) : ℝ) * (r : ℝ) * term j := fun j hj ↦ by
    have hch : ((n.choose (j + 1) : ℝ)) * ((j + 1 : ℕ) : ℝ) =
        (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    have hpr : ((n - r : ℕ) : ℝ) * p = (r : ℝ) * (1 - p) := by
      rw [h1p_eq]; dsimp only [p]; field_simp [hn_pos.ne']
    have hpow1 : (1 - p) ^ (n - j) = (1 - p) ^ (n - (j + 1)) * (1 - p) := by
      conv_lhs => rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]
    dsimp only [term]; rw [pow_succ, hpow1]
    calc
      _ = (((n.choose (j + 1) : ℝ)) * ((j + 1 : ℕ) : ℝ)) * (((n - r : ℕ) : ℝ) * p) *
            (p ^ j * (1 - p) ^ (n - (j + 1))) := by ring
      _ = ((n.choose j : ℝ) * ((n - j : ℕ) : ℝ)) * ((r : ℝ) * (1 - p)) *
            (p ^ j * (1 - p) ^ (n - (j + 1))) := by rw [hch, hpr]
      _ = _ := by ring
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hrn)
  have hterm_nonneg : ∀ j, 0 ≤ term j := fun j ↦ by
    have hp0 : 0 ≤ p := by positivity
    have h1p0 : 0 ≤ 1 - p := h1p_eq ▸ by positivity
    dsimp only [term]; positivity
  have hinc : ∀ j < r, term j ≤ term (j + 1) := fun j hj ↦ by
    have hjn : j < n := lt_trans hj hrn
    have hcoef : ((j + 1 : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) ≤ ((n - j : ℕ) : ℝ) * (r : ℝ) := by
      have h1 : (j + 1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hj
      rw [Nat.cast_sub hr, Nat.cast_sub hjn.le, Nat.cast_add, Nat.cast_one]; nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (hterm_nonneg j)
    rw [← hstep j hjn] at hmul; exact le_of_mul_le_mul_left hmul (by positivity)
  have hdec : ∀ j, r ≤ j → j < n → term (j + 1) ≤ term j := fun j hrj hjn ↦ by
    have hcoef : ((n - j : ℕ) : ℝ) * (r : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) := by
      have h1 : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hrj
      have h2 : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr
      rw [Nat.cast_sub hr, Nat.cast_sub hjn.le, Nat.cast_add, Nat.cast_one]; nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (hterm_nonneg j)
    rw [← hstep j hjn] at hmul; exact le_of_mul_le_mul_left hmul (by positivity)
  have hmax : ∀ j ≤ n, term j ≤ term r := fun j hjn ↦ by
    rcases le_total j r with hjr | hrj
    · have hup : ∀ d i : ℕ, i + d = r → term i ≤ term r := fun d ↦ by
        induction d with
        | zero => intro i hi; rw [add_zero] at hi; rw [hi]
        | succ d ih => intro i hi; exact (hinc i (by omega)).trans (ih (i + 1) (by omega))
      exact hup (r - j) j (by omega)
    · have hdn : ∀ d : ℕ, r + d ≤ n → term (r + d) ≤ term r := fun d ↦ by
        induction d with
        | zero => intro _; simp
        | succ d ih => intro hd; exact (hdec (r + d) (by omega) (by omega)).trans (ih (by omega))
      simpa [Nat.add_sub_of_le hrj] using hdn (j - r) (by omega)
  have h1_le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * term r := by
    calc
      (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), term j := (binom_sum_eq_one n p).symm
      _ ≤ ∑ _j ∈ Finset.range (n + 1), term r :=
          Finset.sum_le_sum fun j hj ↦ hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((n + 1 : ℕ) : ℝ) * term r := by simp
  dsimp only [term] at h1_le
  rw [← exp_neg_mul_binEntropy hr0 hrn] at h1_le
  rw [div_le_iff₀ hn1_pos]
  have hmul := mul_le_mul_of_nonneg_left h1_le (Real.exp_pos ((n : ℝ) * Real.binEntropy p)).le
  have he : Real.exp ((n : ℝ) * Real.binEntropy p) *
      Real.exp (-((n : ℝ) * Real.binEntropy p)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcancel : Real.exp ((n : ℝ) * Real.binEntropy p) *
      (((n + 1 : ℕ) : ℝ) * (Real.exp (-((n : ℝ) * Real.binEntropy p)) * (n.choose r : ℝ))) =
      ((n + 1 : ℕ) : ℝ) * (n.choose r : ℝ) := by
    linear_combination ((n + 1 : ℕ) : ℝ) * (n.choose r : ℝ) * he
  linarith

end BinomialEntropy

/-! ### 2. Elementary exponential generating-function coefficient bounds -/

section GeneratingFunction

private lemma card_equiv_of_card_eq {α β : Type*} [Fintype α] [Fintype β] [Fintype (α ≃ β)]
    (h : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = (Fintype.card α).factorial := by
  classical
  let e := Fintype.equivOfCardEq h
  have hcongr : (α ≃ β) ≃ Equiv.Perm α :=
    ⟨fun g ↦ g.trans e.symm, fun g ↦ g.trans e,
      fun g ↦ Equiv.ext fun x ↦ by simp, fun g ↦ Equiv.ext fun x ↦ by simp⟩
  rw [Fintype.card_congr hcongr, Fintype.card_perm]

private lemma card_fiber_profile_mul_factorial_le {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} {d : α → ℕ} (hsum : ∑ x : α, d x = M) :
    (Finset.univ.filter fun φ : Fin M → α ↦
      ∀ x : α, (Finset.univ.filter fun m : Fin M ↦ φ m = x).card = d x).card *
      (∏ x : α, (d x).factorial) ≤ M.factorial := by
  classical
  set F := Finset.univ.filter fun φ : Fin M → α ↦
    ∀ x : α, (Finset.univ.filter fun m : Fin M ↦ φ m = x).card = d x
  let Dom := Σ φ : F, ∀ x : α, {m : Fin M // φ.val m = x} ≃ Fin (d x)
  let Cod := Fin M ≃ Σ x : α, Fin (d x)
  let Ψ : Dom → Cod := fun ⟨φ, e⟩ ↦
    { toFun := fun m ↦ ⟨φ.val m, e (φ.val m) ⟨m, rfl⟩⟩
      invFun := fun p ↦ ((e p.1).symm p.2).val
      left_inv := fun m ↦ congrArg Subtype.val ((e (φ.val m)).symm_apply_apply ⟨m, rfl⟩)
      right_inv := fun ⟨x, t⟩ ↦ by
        generalize hy : (e x).symm t = y
        rcases y with ⟨m, hm⟩
        subst hm
        dsimp only
        rw [hy]
        dsimp only
        congr 1
        exact (e (φ.val m)).eq_symm_apply.mp hy.symm }
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨⟨φ₁, hφ₁⟩, e₁⟩ ⟨⟨φ₂, hφ₂⟩, e₂⟩ heq
    have hφ : φ₁ = φ₂ := funext fun m ↦ congrArg Sigma.fst (Equiv.congr_fun heq m)
    subst hφ
    refine Sigma.ext rfl (heq_of_eq (funext fun x ↦ Equiv.ext fun ⟨m, hm⟩ ↦ ?_))
    subst hm; exact eq_of_heq (Sigma.mk.inj (Equiv.congr_fun heq m)).2
  have hle := Fintype.card_le_of_injective Ψ hΨ_inj
  have hcard_dom : Fintype.card Dom = F.card * ∏ x : α, (d x).factorial := by
    rw [Fintype.card_sigma]
    have hinner : ∀ φ : F, Fintype.card (∀ x : α, {m : Fin M // φ.val m = x} ≃ Fin (d x)) =
        ∏ x : α, (d x).factorial := fun φ ↦ by
      rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hc : Fintype.card {m : Fin M // φ.val m = x} = Fintype.card (Fin (d x)) := by
        rw [Fintype.card_subtype, Fintype.card_fin]; exact (Finset.mem_filter.mp φ.property).2 x
      rw [card_equiv_of_card_eq hc, hc, Fintype.card_fin]
    simp [hinner]
  have hcard_cod : Fintype.card Cod = M.factorial := by
    have hc : Fintype.card (Fin M) = Fintype.card (Σ x : α, Fin (d x)) := by
      rw [Fintype.card_fin, Fintype.card_sigma]; simp [hsum]
    rw [card_equiv_of_card_eq hc, Fintype.card_fin]
  rwa [hcard_dom, hcard_cod] at hle

/-- Exponential generating-function upper bound on maps `Fin M → Fin a ⊕ Fin b` whose fibers over
`Fin a` all have cardinality at least `2`: for every `z > 0`,
`(#{φ | ∀ i : Fin a, 2 ≤ |φ⁻¹(inl i)|}) * z^M / M! ≤ (e^z - 1 - z)^a * (e^z)^b`. -/
theorem card_fun_ge_two_sum_le (a b M : ℕ) {z : ℝ} (hz : 0 < z) :
    ((Finset.univ.filter fun φ : Fin M → Fin a ⊕ Fin b ↦
      ∀ i : Fin a, 2 ≤ (Finset.univ.filter fun m : Fin M ↦ φ m = Sum.inl i).card).card : ℝ) *
      z ^ M / (M.factorial : ℝ) ≤
      (Real.exp z - 1 - z) ^ a * (Real.exp z) ^ b := by
  classical
  set S := Finset.univ.filter fun φ : Fin M → Fin a ⊕ Fin b ↦
    ∀ i : Fin a, 2 ≤ (Finset.univ.filter fun m : Fin M ↦ φ m = Sum.inl i).card
  let deg : (Fin M → Fin a ⊕ Fin b) → (Fin a ⊕ Fin b → Fin (M + 1)) := fun φ x ↦
    ⟨(Finset.univ.filter fun m : Fin M ↦ φ m = x).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
  let allowed : Fin a ⊕ Fin b → Finset (Fin (M + 1)) := fun x ↦
    match x with
    | Sum.inl _ => Finset.univ.filter fun c : Fin (M + 1) ↦ 2 ≤ (c : ℕ)
    | Sum.inr _ => Finset.univ
  set Q : Finset (Fin a ⊕ Fin b → Fin (M + 1)) := Fintype.piFinset allowed
  set P : Finset (Fin a ⊕ Fin b → Fin (M + 1)) :=
    Q.filter fun d ↦ ∑ x : Fin a ⊕ Fin b, (d x : ℕ) = M
  have hdeg_mem : ∀ φ ∈ S, deg φ ∈ P := fun φ hφ ↦ by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x ↦ ?_, ?_⟩
    · cases x with
      | inl i => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2 i⟩
      | inr _ => exact Finset.mem_univ _
    · have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin M)))
        (t := (Finset.univ : Finset (Fin a ⊕ Fin b))) (f := φ) (fun _ _ ↦ Finset.mem_univ _)
      simpa [deg] using hpart.symm
  have hcard_S : S.card = ∑ d ∈ P, (S.filter fun φ ↦ deg φ = d).card :=
    Finset.card_eq_sum_card_fiberwise hdeg_mem
  have hfiber : ∀ d ∈ P,
      ((S.filter fun φ ↦ deg φ = d).card : ℝ) * z ^ M / (M.factorial : ℝ) ≤
        ∏ x : Fin a ⊕ Fin b, z ^ (d x : ℕ) / (((d x : ℕ).factorial : ℝ)) := fun d hd ↦ by
    have hsum_d : ∑ x : Fin a ⊕ Fin b, (d x : ℕ) = M := (Finset.mem_filter.mp hd).2
    have hsub : (S.filter fun φ ↦ deg φ = d) ⊆
        Finset.univ.filter fun φ : Fin M → Fin a ⊕ Fin b ↦
          ∀ x : Fin a ⊕ Fin b, (Finset.univ.filter fun m : Fin M ↦ φ m = x).card = (d x : ℕ) :=
      fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x ↦
        congrArg Fin.val (congrFun (Finset.mem_filter.mp hφ).2 x)⟩
    have hreal : ((S.filter fun φ ↦ deg φ = d).card : ℝ) *
        (∏ x : Fin a ⊕ Fin b, ((d x : ℕ).factorial : ℝ)) ≤ (M.factorial : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
        (card_fiber_profile_mul_factorial_le hsum_d)
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum_d,
      div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos M))
        (Finset.prod_pos fun x _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))]
    have hmul := mul_le_mul_of_nonneg_right hreal (pow_nonneg hz.le M)
    linarith
  have hsum_P : (S.card : ℝ) * z ^ M / (M.factorial : ℝ) ≤
      ∑ d ∈ Q, ∏ x : Fin a ⊕ Fin b, z ^ (d x : ℕ) / (((d x : ℕ).factorial : ℝ)) := by
    rw [hcard_S, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
    exact (Finset.sum_le_sum hfiber).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ Q) fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hprod_Q : ∑ d ∈ Q, ∏ x : Fin a ⊕ Fin b, z ^ (d x : ℕ) / (((d x : ℕ).factorial : ℝ)) =
      ∏ x : Fin a ⊕ Fin b, ∑ c ∈ allowed x, z ^ (c : ℕ) / (((c : ℕ).factorial : ℝ)) :=
    (Finset.prod_univ_sum (t := allowed)
      (f := fun _ (c : Fin (M + 1)) ↦ z ^ (c : ℕ) / (((c : ℕ).factorial : ℝ)))).symm
  have hge2 : ∑ c ∈ (Finset.univ.filter fun c : Fin (M + 1) ↦ 2 ≤ (c : ℕ)),
      z ^ (c : ℕ) / (((c : ℕ).factorial : ℝ)) ≤ Real.exp z - 1 - z := by
    have hbij : ∑ c ∈ (Finset.univ.filter fun c : Fin (M + 1) ↦ 2 ≤ (c : ℕ)),
        z ^ (c : ℕ) / (((c : ℕ).factorial : ℝ)) =
        ∑ d ∈ Finset.Icc 2 M, z ^ d / (d.factorial : ℝ) :=
      Finset.sum_bij (fun c _ ↦ (c : ℕ))
        (fun c hc ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hc).2, Nat.lt_succ_iff.mp c.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun d hd ↦ ⟨⟨d, Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hd).1⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    by_cases hM : 2 ≤ M
    · simpa [twoCoreTruncPoly_def] using twoCoreTruncPoly_le_exp_sub_one_sub hM hz.le
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact (exp_sub_one_sub_pos hz).le
  have hall : ∑ c : Fin (M + 1), z ^ (c : ℕ) / (((c : ℕ).factorial : ℝ)) ≤ Real.exp z := by
    rw [Fin.sum_univ_eq_sum_range (fun d ↦ z ^ d / (d.factorial : ℝ)) (M + 1)]
    exact Real.sum_le_exp_of_nonneg hz.le (M + 1)
  calc
    (S.card : ℝ) * z ^ M / (M.factorial : ℝ)
        ≤ ∏ x : Fin a ⊕ Fin b, ∑ c ∈ allowed x, z ^ (c : ℕ) / (((c : ℕ).factorial : ℝ)) :=
          hsum_P.trans_eq hprod_Q
    _ = (∏ i : Fin a, ∑ c ∈ allowed (Sum.inl i), z ^ (c : ℕ) / (((c : ℕ).factorial : ℝ))) *
          (∏ j : Fin b, ∑ c ∈ allowed (Sum.inr j), z ^ (c : ℕ) / (((c : ℕ).factorial : ℝ))) :=
        Fintype.prod_sum_type _
    _ ≤ (∏ _i : Fin a, (Real.exp z - 1 - z)) * (∏ _j : Fin b, Real.exp z) := by
        refine mul_le_mul ?_ ?_
          (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
          (Finset.prod_nonneg fun _ _ ↦ (exp_sub_one_sub_pos hz).le)
        · gcongr
        · gcongr
    _ = (Real.exp z - 1 - z) ^ a * (Real.exp z) ^ b := by simp

/-- Exponential generating-function upper bound on maps `Fin M → Fin a` whose fibers all have
cardinality at least `2`: for every `z > 0`,
`(#{φ : Fin M → Fin a | ∀ i, 2 ≤ |φ⁻¹(i)|}) ≤ M! * (e^z - 1 - z)^a / z^M`. -/
theorem card_fun_ge_two_le (a M : ℕ) {z : ℝ} (hz : 0 < z) :
    ((Finset.univ.filter fun φ : Fin M → Fin a ↦
      ∀ i : Fin a, 2 ≤ (Finset.univ.filter fun m : Fin M ↦ φ m = i).card).card : ℝ) ≤
      (M.factorial : ℝ) * (Real.exp z - 1 - z) ^ a / z ^ M := by
  classical
  have hbij : (Finset.univ.filter fun φ : Fin M → Fin a ↦
      ∀ i : Fin a, 2 ≤ (Finset.univ.filter fun m : Fin M ↦ φ m = i).card).card =
      (Finset.univ.filter fun φ : Fin M → Fin a ⊕ Fin 0 ↦
        ∀ i : Fin a, 2 ≤ (Finset.univ.filter fun m : Fin M ↦ φ m = Sum.inl i).card).card := by
    refine Finset.card_bij (fun φ _ m ↦ Sum.inl (φ m))
      (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by
        simpa [Sum.inl.injEq] using (Finset.mem_filter.mp hφ).2 i⟩)
      (fun _ _ _ _ h ↦ funext fun m ↦ Sum.inl.inj (congrFun h m)) fun ψ hψ ↦
      ⟨fun m ↦ match ψ m with | Sum.inl i => i | Sum.inr j => j.elim0,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by
          have hfilt : (Finset.univ.filter fun m : Fin M ↦
              (match ψ m with | Sum.inl i' => i' | Sum.inr j => j.elim0) = i) =
              Finset.univ.filter fun m : Fin M ↦ ψ m = Sum.inl i := by
            ext m; cases h : ψ m with | inl _ => simp [h] | inr j => exact j.elim0
          rw [hfilt]; exact (Finset.mem_filter.mp hψ).2 i⟩,
        funext fun m ↦ by cases h : ψ m with | inl _ => simp [h] | inr j => exact j.elim0⟩
  have hmain := card_fun_ge_two_sum_le a 0 M hz
  simp only [pow_zero, mul_one] at hmain
  rw [hbij, le_div_iff₀ (pow_pos hz M)]
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos M))] at hmain
  linarith

end GeneratingFunction

/-! ### 3. First-moment numerator bound for large minimal Hall violators -/

section NumeratorBound

private lemma card_goodTuples_fixed_ST_le {e v k s : ℕ} (hk : 3 ≤ k)
    {S : Finset (Fin e)} {T : Finset (Fin v)} (hS : S.card = s) (hT : T.card = s - 1)
    {z : ℝ} (hz : 0 < z) :
    ((Finset.univ.filter fun g : Fin e → Fin k → Fin v ↦
      (∀ u ∈ S, ∀ r : Fin k, g u r ∈ T) ∧
      (∀ j ∈ T, 2 ≤ ((S ×ˢ Finset.univ).filter fun p : Fin e × Fin k ↦ g p.1 p.2 = j).card) ∧
      (∀ j ∈ Finset.univ \ T,
        2 ≤ (((Finset.univ \ S) ×ˢ Finset.univ).filter
          fun p : Fin e × Fin k ↦ g p.1 p.2 = j).card)).card : ℝ) ≤
      ((k * s).factorial : ℝ) * (Real.exp (cuckooRoot k) - 1 - cuckooRoot k) ^ (s - 1) /
        (cuckooRoot k) ^ (k * s) *
      (((k * (e - s)).factorial : ℝ) * (Real.exp z - 1 - z) ^ (v - (s - 1)) *
        (Real.exp z) ^ (s - 1) / z ^ (k * (e - s))) := by
  classical
  set G := Finset.univ.filter fun g : Fin e → Fin k → Fin v ↦
    (∀ u ∈ S, ∀ r : Fin k, g u r ∈ T) ∧
    (∀ j ∈ T, 2 ≤ ((S ×ˢ Finset.univ).filter fun p : Fin e × Fin k ↦ g p.1 p.2 = j).card) ∧
    (∀ j ∈ Finset.univ \ T,
      2 ≤ (((Finset.univ \ S) ×ˢ Finset.univ).filter
        fun p : Fin e × Fin k ↦ g p.1 p.2 = j).card)
  set A₁ := Finset.univ.filter fun φ : Fin (k * s) → Fin (s - 1) ↦
    ∀ i : Fin (s - 1), 2 ≤ (Finset.univ.filter fun m : Fin (k * s) ↦ φ m = i).card
  set A₂ := Finset.univ.filter fun φ : Fin (k * (e - s)) → Fin (v - (s - 1)) ⊕ Fin (s - 1) ↦
    ∀ i : Fin (v - (s - 1)),
      2 ≤ (Finset.univ.filter fun m : Fin (k * (e - s)) ↦ φ m = Sum.inl i).card
  have hcS : Fintype.card (S × Fin k) = k * s := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hS, mul_comm]
  have hcSc : Fintype.card ((Finset.univ \ S : Finset (Fin e)) × Fin k) = k * (e - s) := by
    rw [Fintype.card_prod, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hS, mul_comm]
  have hcT : Fintype.card T = s - 1 := by rw [Fintype.card_coe, hT]
  have hcTc : Fintype.card (Finset.univ \ T : Finset (Fin v)) = v - (s - 1) := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hT]
  let eS : Fin (k * s) ≃ S × Fin k := (Fintype.equivFinOfCardEq hcS).symm
  let eSc : Fin (k * (e - s)) ≃ (Finset.univ \ S : Finset (Fin e)) × Fin k :=
    (Fintype.equivFinOfCardEq hcSc).symm
  let eT : T ≃ Fin (s - 1) := Fintype.equivFinOfCardEq hcT
  let eTc : (Finset.univ \ T : Finset (Fin v)) ≃ Fin (v - (s - 1)) := Fintype.equivFinOfCardEq hcTc
  let eV : Fin v → Fin (v - (s - 1)) ⊕ Fin (s - 1) := fun j ↦
    if hj : j ∈ T then Sum.inr (eT ⟨j, hj⟩)
    else Sum.inl (eTc ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  have heV_inj : Function.Injective eV := fun j₁ j₂ h ↦ by
    dsimp only [eV] at h
    by_cases h₁ : j₁ ∈ T <;> by_cases h₂ : j₂ ∈ T <;> simp only [h₁, h₂, ↓reduceDIte] at h
    · exact congrArg Subtype.val (eT.injective (Sum.inr.inj h))
    · cases h
    · cases h
    · exact congrArg Subtype.val (eTc.injective (Sum.inl.inj h))
  let Φ : {g : Fin e → Fin k → Fin v // g ∈ G} →
      (Fin (k * s) → Fin (s - 1)) × (Fin (k * (e - s)) → Fin (v - (s - 1)) ⊕ Fin (s - 1)) :=
    fun ⟨g, hg⟩ ↦
      (fun m ↦ eT ⟨g (eS m).1.val (eS m).2, (Finset.mem_filter.mp hg).2.1 _ (eS m).1.property _⟩,
       fun m ↦ eV (g (eSc m).1.val (eSc m).2))
  have hΦ_mem : ∀ x : {g : Fin e → Fin k → Fin v // g ∈ G}, Φ x ∈ A₁ ×ˢ A₂ := by
    rintro ⟨g, hg⟩
    obtain ⟨hsub, hdegT, hdegTc⟩ := (Finset.mem_filter.mp hg).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩⟩
    · set j := (eT.symm i).val
      have hcard_eq : (Finset.univ.filter fun m : Fin (k * s) ↦ (Φ ⟨g, hg⟩).1 m = i).card =
          ((S ×ˢ Finset.univ).filter fun p : Fin e × Fin k ↦ g p.1 p.2 = j).card := by
        refine Finset.card_bij (fun m _ ↦ ((eS m).1.val, (eS m).2))
          (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(eS m).1.property,
              Finset.mem_univ _⟩,
            congrArg Subtype.val (eT.injective
              (((Finset.mem_filter.mp hm).2).trans (eT.apply_symm_apply i).symm))⟩)
          (fun _ _ _ _ h ↦ eS.injective (Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1)
            (Prod.ext_iff.mp h).2)) fun ⟨u, r⟩ hp ↦ ?_
        have huS : u ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        refine ⟨eS.symm (⟨u, huS⟩, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        dsimp only [Φ]; simp only [Equiv.apply_symm_apply]
        have hsub_eq : (⟨g u r, hsub u huS r⟩ : T) = eT.symm i :=
          Subtype.ext (Finset.mem_filter.mp hp).2
        rw [hsub_eq, Equiv.apply_symm_apply]
      rw [hcard_eq]; exact hdegT j (eT.symm i).property
    · set j := (eTc.symm i).val
      have hj_not : j ∉ T := (Finset.mem_sdiff.mp (eTc.symm i).property).2
      have heVj : eV j = Sum.inl i := by
        simp only [eV, hj_not, ↓reduceDIte]
        have : (⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not⟩⟩ :
            (Finset.univ \ T : Finset (Fin v))) = eTc.symm i := Subtype.ext rfl
        rw [this, Equiv.apply_symm_apply]
      have hcard_eq :
          (Finset.univ.filter fun m : Fin (k * (e - s)) ↦ (Φ ⟨g, hg⟩).2 m = Sum.inl i).card =
          (((Finset.univ \ S) ×ˢ Finset.univ).filter fun p : Fin e × Fin k ↦ g p.1 p.2 =
            j).card := by
        refine Finset.card_bij (fun m _ ↦ ((eSc m).1.val, (eSc m).2))
          (fun m hm ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨(eSc m).1.property, Finset.mem_univ _⟩,
              heV_inj ((Finset.mem_filter.mp hm).2.trans heVj.symm)⟩)
          (fun _ _ _ _ h ↦ eSc.injective (Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1)
            (Prod.ext_iff.mp h).2)) fun ⟨u, r⟩ hp ↦ ?_
        have huSc : u ∈ Finset.univ \ S := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        refine ⟨eSc.symm (⟨u, huSc⟩, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        dsimp only [Φ]; simp only [Equiv.apply_symm_apply, (Finset.mem_filter.mp hp).2, heVj]
      rw [hcard_eq]; exact hdegTc j (eTc.symm i).property
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
    apply Subtype.ext; funext u r
    by_cases hu : u ∈ S
    · have h1 := congrFun (congrArg Prod.fst heq) (eS.symm (⟨u, hu⟩, r))
      dsimp only [Φ] at h1; simp only [Equiv.apply_symm_apply] at h1
      exact congrArg Subtype.val (eT.injective h1)
    · have huSc : u ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      have h2 := congrFun (congrArg Prod.snd heq) (eSc.symm (⟨u, huSc⟩, r))
      dsimp only [Φ] at h2; simp only [Equiv.apply_symm_apply] at h2
      exact heV_inj h2
  have hcard_real : (G.card : ℝ) ≤ (A₁.card : ℝ) * (A₂.card : ℝ) := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ) Φ (fun x _ ↦ hΦ_mem x)
      (fun _ _ _ _ h ↦ hΦ_inj h)
    have hnat : G.card ≤ A₁.card * A₂.card := by simpa [Finset.card_product] using h
    exact_mod_cast hnat
  have hA₁ := card_fun_ge_two_le (s - 1) (k * s) (cuckooRoot_pos hk)
  have hA₂ : (A₂.card : ℝ) ≤
      ((k * (e - s)).factorial : ℝ) * (Real.exp z - 1 - z) ^ (v - (s - 1)) *
        (Real.exp z) ^ (s - 1) / z ^ (k * (e - s)) := by
    have h2 := card_fun_ge_two_sum_le (v - (s - 1)) (s - 1) (k * (e - s)) hz
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))] at h2
    rw [le_div_iff₀ (pow_pos hz _)]; linarith
  exact hcard_real.trans (mul_le_mul hA₁ hA₂ (Nat.cast_nonneg _) (by
    have hξ : 0 < cuckooRoot k := cuckooRoot_pos hk
    have hpsi : 0 < Real.exp (cuckooRoot k) - 1 - cuckooRoot k := exp_sub_one_sub_pos hξ
    positivity))

private lemma card_fixed_s_term_le {k v e s : ℕ} (hk : 3 ≤ k)
    {βMin ε₀ x_min : ℝ} (hβMin : 2 / (k : ℝ) < βMin) (hε₀ : 0 < ε₀)
    (hx_min_pos : 0 < x_min) (hx_min_lt : x_min < 1)
    (hv : 1 ≤ v) (he : 1 ≤ e) (hev : e < v)
    (he_lo : βMin * (v : ℝ) ≤ (e : ℝ)) (he_hi : (e : ℝ) ≤ (1 - ε₀) * (v : ℝ))
    (hs1 : 1 ≤ s) (hse : s < e) (hs_lo : x_min * (v : ℝ) ≤ (s : ℝ))
    (hrem_nat : 2 * (v - (s - 1)) ≤ k * (e - s)) :
    ∃ z : ℝ, 0 < z ∧
      (e.choose s : ℝ) * (v.choose (s - 1) : ℝ) *
        (((k * s).factorial : ℝ) * (Real.exp (cuckooRoot k) - 1 - cuckooRoot k) ^ (s - 1) /
          (cuckooRoot k) ^ (k * s) *
        (((k * (e - s)).factorial : ℝ) * (Real.exp z - 1 - z) ^ (v - (s - 1)) *
          (Real.exp z) ^ (s - 1) / z ^ (k * (e - s)))) ≤
      Real.exp (-twoCorePsi (cuckooRoot k)) * (v : ℝ) * ((k * e + 1 : ℕ) : ℝ) *
        ((k * e).factorial : ℝ) *
        Real.exp ((v : ℝ) *
          (twoCorePsi (twoCoreLambda ((k : ℝ) * ((e : ℝ) / (v : ℝ)))) -
            (k : ℝ) * ((e : ℝ) / (v : ℝ)) *
              Real.log (twoCoreLambda ((k : ℝ) * ((e : ℝ) / (v : ℝ)))) -
            ε₀ * Real.log (1 / (1 - x_min)))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsv : s < v := lt_trans hse hev
  set β : ℝ := (e : ℝ) / (v : ℝ)
  set x : ℝ := (s : ℝ) / (v : ℝ)
  have hβ_lo : 2 / (k : ℝ) < β := lt_of_lt_of_le hβMin ((le_div_iff₀ hv_pos).mpr he_lo)
  have hβ_hi : β < 1 := lt_of_le_of_lt ((div_le_iff₀ hv_pos).mpr he_hi) (by linarith)
  have hx_lo : x_min ≤ x := (le_div_iff₀ hv_pos).mpr hs_lo
  have hx_hi : x < β := div_lt_div_of_pos_right (Nat.cast_lt.mpr hse) hv_pos
  have hrem_real : 2 * (1 - x) < (k : ℝ) * (β - x) := by
    have hcast : (2 : ℝ) * (((v - (s - 1) : ℕ) : ℝ)) ≤ (k : ℝ) * (((e - s : ℕ) : ℝ)) := by
      exact_mod_cast hrem_nat
    rw [Nat.cast_sub (by omega : s - 1 ≤ v), Nat.cast_sub hs1, Nat.cast_sub hse.le] at hcast
    have hdiv := div_le_div_of_nonneg_right hcast hv_pos.le
    have hlhs : (2 : ℝ) * ((v : ℝ) - ((s : ℝ) - (1 : ℕ))) / (v : ℝ) =
        2 * (1 - x) + 2 / (v : ℝ) := by
      dsimp only [x]; push_cast; field_simp [hv_pos.ne']; ring
    have hrhs : (k : ℝ) * ((e : ℝ) - (s : ℝ)) / (v : ℝ) = (k : ℝ) * (β - x) := by
      dsimp only [β, x]; field_simp [hv_pos.ne']
    rw [hlhs, hrhs] at hdiv; linarith [div_pos (show (0 : ℝ) < 2 by norm_num) hv_pos]
  obtain ⟨z, hz, hrate⟩ := exists_z_twoCoreRate_le hk hβ_lo hβ_hi hx_min_pos hx_lo hx_hi hrem_real
  refine ⟨z, hz, ?_⟩
  have hlog_pos : 0 < Real.log (1 / (1 - x_min)) :=
    Real.log_pos ((one_lt_div (sub_pos.mpr hx_min_lt)).mpr (by linarith))
  have hrate' : twoCoreRate k β x z ≤ -ε₀ * Real.log (1 / (1 - x_min)) := by
    have hβ_le : β ≤ 1 - ε₀ := (div_le_iff₀ hv_pos).mpr he_hi
    nlinarith
  have hchoose_shift : (v.choose (s - 1) : ℝ) ≤ (v : ℝ) * (v.choose s : ℝ) := by
    have hid := Nat.choose_succ_right_eq v (s - 1)
    rw [Nat.sub_add_cancel hs1] at hid
    exact_mod_cast (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ v - (s - 1))).trans
      (hid.symm.trans_le (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hsv.le))
  have hfact_id : ((k * s).factorial : ℝ) * ((k * (e - s)).factorial : ℝ) =
      ((k * e).factorial : ℝ) / (((k * e).choose (k * s) : ℕ) : ℝ) := by
    have hch_pos : (0 : ℝ) < (((k * e).choose (k * s) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.mul_le_mul_left k hse.le))
    rw [Nat.mul_sub_left_distrib, eq_div_iff hch_pos.ne']
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left k hse.le)
    exact_mod_cast (by linarith : (k * s).factorial * (k * e - k * s).factorial *
      (k * e).choose (k * s) = (k * e).factorial)
  have hch_e : (e.choose s : ℝ) ≤ Real.exp ((v : ℝ) * (β * Real.binEntropy (x / β))) := by
    have h1 := nat_choose_le_exp_binEntropy he hse.le
    have harg : (s : ℝ) / (e : ℝ) = x / β := by
      dsimp only [x, β]; field_simp [hv_pos.ne', he_pos.ne']
    have hmul : (e : ℝ) = (v : ℝ) * β := by dsimp only [β]; field_simp [hv_pos.ne']
    rwa [harg, hmul, mul_assoc] at h1
  have hch_v : (v.choose s : ℝ) ≤ Real.exp ((v : ℝ) * Real.binEntropy x) :=
    nat_choose_le_exp_binEntropy hv hsv.le
  have hch_ke_inv : ((((k * e).choose (k * s) : ℕ) : ℝ))⁻¹ ≤
      ((k * e + 1 : ℕ) : ℝ) *
        Real.exp (-((v : ℝ) * ((k : ℝ) * β * Real.binEntropy (x / β)))) := by
    have h1 := exp_binEntropy_div_le_nat_choose (Nat.mul_pos (by omega) he)
      (Nat.mul_le_mul_left k hse.le)
    have harg : ((k * s : ℕ) : ℝ) / ((k * e : ℕ) : ℝ) = x / β := by
      dsimp only [x, β]; push_cast; field_simp [hk_pos.ne', hv_pos.ne', he_pos.ne']
    have hmul : ((k * e : ℕ) : ℝ) = (v : ℝ) * ((k : ℝ) * β) := by
      dsimp only [β]; push_cast; field_simp [hv_pos.ne']
    rw [harg, hmul, mul_assoc] at h1
    have hinv := inv_anti₀ (div_pos (Real.exp_pos _) (by positivity : (0 : ℝ) < ((k * e +
      1 : ℕ) : ℝ))) h1
    rwa [inv_div, div_eq_mul_inv, ← Real.exp_neg] at hinv
  set ξ := cuckooRoot k
  have hξ_pos : 0 < ξ := cuckooRoot_pos hk
  have hξ_psi : 0 < Real.exp ξ - 1 - ξ := exp_sub_one_sub_pos hξ_pos
  have hz_psi : 0 < Real.exp z - 1 - z := exp_sub_one_sub_pos hz
  have hxv : (v : ℝ) * x = (s : ℝ) := by dsimp only [x]; field_simp [hv_pos.ne']
  have hβv : (v : ℝ) * β = (e : ℝ) := by dsimp only [β]; field_simp [hv_pos.ne']
  have hpart1_eq : (Real.exp ξ - 1 - ξ) ^ (s - 1) / ξ ^ (k * s) =
      Real.exp (-twoCorePsi ξ) *
        Real.exp ((v : ℝ) * (x * (twoCorePsi ξ - (k : ℝ) * Real.log ξ))) := by
    have h1 : (Real.exp ξ - 1 - ξ) ^ (s - 1) = Real.exp (((s - 1 : ℕ) : ℝ) * twoCorePsi ξ) := by
      rw [twoCorePsi_def, Real.exp_natCast_mul, Real.exp_log hξ_psi]
    have h2 : ξ ^ (k * s) = Real.exp (((k * s : ℕ) : ℝ) * Real.log ξ) := by
      rw [Real.exp_natCast_mul, Real.exp_log hξ_pos]
    rw [h1, h2, ← Real.exp_sub, ← Real.exp_add]; congr 1
    rw [Nat.cast_sub hs1, Nat.cast_one, Nat.cast_mul]
    linear_combination (twoCorePsi ξ - (k : ℝ) * Real.log ξ) * hxv.symm
  have hpart2_le : (Real.exp z - 1 - z) ^ (v - (s - 1)) * (Real.exp z) ^ (s - 1) /
      z ^ (k * (e - s)) ≤
      Real.exp ((v : ℝ) * ((1 - x) * twoCorePsi z + x * z - (k : ℝ) * (β - x) * Real.log z)) := by
    have hshift : (Real.exp z - 1 - z) ^ (v - (s - 1)) * (Real.exp z) ^ (s - 1) ≤
        (Real.exp z - 1 - z) ^ (v - s) * (Real.exp z) ^ s := by
      rw [show v - (s - 1) = (v - s) + 1 by omega, pow_succ, mul_assoc]
      conv_rhs => arg 2; rw [show s = (s - 1) + 1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith : Real.exp z - 1 - z ≤ Real.exp z) (pow_nonneg (Real.exp_nonneg z) _))
        (pow_nonneg hz_psi.le _)
    have hpow_eq : (Real.exp z - 1 - z) ^ (v - s) * (Real.exp z) ^ s / z ^ (k * (e - s)) =
        Real.exp ((v : ℝ) * ((1 - x) * twoCorePsi z + x * z - (k : ℝ) * (β - x) * Real.log z)) := by
      have h1 : (Real.exp z - 1 - z) ^ (v - s) = Real.exp (((v - s : ℕ) : ℝ) * twoCorePsi z) := by
        rw [twoCorePsi_def, Real.exp_natCast_mul, Real.exp_log hz_psi]
      have h2 : (Real.exp z) ^ s = Real.exp ((s : ℝ) * z) := by rw [← Real.exp_natCast_mul]
      have h3 : z ^ (k * (e - s)) = Real.exp (((k * (e - s) : ℕ) : ℝ) * Real.log z) := by
        rw [Real.exp_natCast_mul, Real.exp_log hz]
      rw [h1, h2, h3, ← Real.exp_add, ← Real.exp_sub]; congr 1
      rw [Nat.cast_sub hsv.le, Nat.cast_mul, Nat.cast_sub hse.le]
      linear_combination (z - twoCorePsi z + (k : ℝ) * Real.log z) * hxv.symm -
        (k : ℝ) * Real.log z * hβv.symm
    exact (div_le_div_of_nonneg_right hshift (by positivity)).trans_eq hpow_eq
  have hprod_rearr :
      (e.choose s : ℝ) * (v.choose (s - 1) : ℝ) *
        (((k * s).factorial : ℝ) * (Real.exp ξ - 1 - ξ) ^ (s - 1) / ξ ^ (k * s) *
        (((k * (e - s)).factorial : ℝ) * (Real.exp z - 1 - z) ^ (v - (s - 1)) *
          (Real.exp z) ^ (s - 1) / z ^ (k * (e - s)))) =
      (e.choose s : ℝ) * (v.choose (s - 1) : ℝ) *
        (((k * e).factorial : ℝ) * ((((k * e).choose (k * s) : ℕ) : ℝ))⁻¹) *
        ((Real.exp ξ - 1 - ξ) ^ (s - 1) / ξ ^ (k * s)) *
        ((Real.exp z - 1 - z) ^ (v - (s - 1)) * (Real.exp z) ^ (s - 1) / z ^ (k * (e - s))) := by
    rw [← div_eq_mul_inv, ← hfact_id]; ring
  rw [hprod_rearr]
  have hstep1 :
      (e.choose s : ℝ) * (v.choose (s - 1) : ℝ) *
        (((k * e).factorial : ℝ) * ((((k * e).choose (k * s) : ℕ) : ℝ))⁻¹) *
        ((Real.exp ξ - 1 - ξ) ^ (s - 1) / ξ ^ (k * s)) *
        ((Real.exp z - 1 - z) ^ (v - (s - 1)) * (Real.exp z) ^ (s - 1) / z ^ (k * (e - s))) ≤
      Real.exp ((v : ℝ) * (β * Real.binEntropy (x / β))) *
        ((v : ℝ) * Real.exp ((v : ℝ) * Real.binEntropy x)) *
        (((k * e).factorial : ℝ) *
          (((k * e + 1 : ℕ) : ℝ) *
            Real.exp (-((v : ℝ) * ((k : ℝ) * β * Real.binEntropy (x / β)))))) *
        (Real.exp (-twoCorePsi ξ) *
          Real.exp ((v : ℝ) * (x * (twoCorePsi ξ - (k : ℝ) * Real.log ξ)))) *
        Real.exp ((v : ℝ) * ((1 - x) * twoCorePsi z + x * z - (k : ℝ) * (β - x) * Real.log z)) := by
    have hcv_all := hchoose_shift.trans (mul_le_mul_of_nonneg_left hch_v hv_pos.le)
    rw [hpart1_eq]; gcongr
  refine hstep1.trans ?_
  have hmul_exp :
      Real.exp ((v : ℝ) * (β * Real.binEntropy (x / β))) *
        Real.exp ((v : ℝ) * Real.binEntropy x) *
        Real.exp (-((v : ℝ) * ((k : ℝ) * β * Real.binEntropy (x / β)))) *
        Real.exp ((v : ℝ) * (x * (twoCorePsi ξ - (k : ℝ) * Real.log ξ))) *
        Real.exp ((v : ℝ) * ((1 - x) * twoCorePsi z + x * z - (k : ℝ) * (β - x) * Real.log z)) =
      Real.exp ((v : ℝ) * (twoCoreRate k β x z +
        (twoCorePsi (twoCoreLambda ((k : ℝ) * β)) -
          (k : ℝ) * β * Real.log (twoCoreLambda ((k : ℝ) * β))))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; rw [twoCoreRate_def]; dsimp only [ξ]; ring
  calc
    _ = Real.exp (-twoCorePsi ξ) * (v : ℝ) * ((k * e + 1 : ℕ) : ℝ) * ((k * e).factorial : ℝ) *
          (Real.exp ((v : ℝ) * (β * Real.binEntropy (x / β))) *
            Real.exp ((v : ℝ) * Real.binEntropy x) *
            Real.exp (-((v : ℝ) * ((k : ℝ) * β * Real.binEntropy (x / β)))) *
            Real.exp ((v : ℝ) * (x * (twoCorePsi ξ - (k : ℝ) * Real.log ξ))) *
            Real.exp ((v : ℝ) * ((1 - x) * twoCorePsi z + x * z -
              (k : ℝ) * (β - x) * Real.log z))) := by ring
    _ = Real.exp (-twoCorePsi ξ) * (v : ℝ) * ((k * e + 1 : ℕ) : ℝ) * ((k * e).factorial : ℝ) *
          Real.exp ((v : ℝ) * (twoCoreRate k β x z +
            (twoCorePsi (twoCoreLambda ((k : ℝ) * β)) -
              (k : ℝ) * β * Real.log (twoCoreLambda ((k : ℝ) * β))))) := by rw [hmul_exp]
    _ ≤ _ := by gcongr; linarith

/-- First-moment numerator bound on simple `k`-left-regular full 2-core configurations admitting a
minimal Hall violator of size at least `s_min`. -/
theorem card_twoCore_large_violator_le
    {k v e s_min : ℕ} (hk : 3 ≤ k) {βMin ε₀ x_min : ℝ}
    (hβMin : 2 / (k : ℝ) < βMin) (hε₀ : 0 < ε₀) (hx_min_pos : 0 < x_min)
    (hx_min_lt : x_min < 1)
    (hv : 1 ≤ v) (he : 1 ≤ e) (hev : e < v)
    (he_lo : βMin * (v : ℝ) ≤ (e : ℝ)) (he_hi : (e : ℝ) ≤ (1 - ε₀) * (v : ℝ))
    (hs_min : x_min * (v : ℝ) ≤ (s_min : ℝ)) :
    ((Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
      IsFullTwoCore f ∧ HasLargeMinHallViolator s_min f).card : ℝ) *
      ((k.factorial : ℝ) ^ e) ≤
      Real.exp (-twoCorePsi (cuckooRoot k)) * ((k + 1 : ℕ) : ℝ) * (v : ℝ) ^ 3 *
        ((k * e).factorial : ℝ) *
        Real.exp ((v : ℝ) *
          (twoCorePsi (twoCoreLambda ((k : ℝ) * ((e : ℝ) / (v : ℝ)))) -
            (k : ℝ) * ((e : ℝ) / (v : ℝ)) *
              Real.log (twoCoreLambda ((k : ℝ) * ((e : ℝ) / (v : ℝ)))) -
            ε₀ * Real.log (1 / (1 - x_min)))) := by
  classical
  set Bad := Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
    IsFullTwoCore f ∧ HasLargeMinHallViolator s_min f
  set ValidS : Finset ℕ := (Finset.Icc s_min e).filter fun s ↦
    1 ≤ s ∧ s < e ∧ 2 * (v - (s - 1)) ≤ k * (e - s)
  let GoodST : Finset (Fin e) → Finset (Fin v) → Finset (Fin e → Fin k → Fin v) := fun S T ↦
    Finset.univ.filter fun g : Fin e → Fin k → Fin v ↦
      (∀ u ∈ S, ∀ r : Fin k, g u r ∈ T) ∧
      (∀ j ∈ T, 2 ≤ ((S ×ˢ Finset.univ).filter fun p : Fin e × Fin k ↦ g p.1 p.2 = j).card) ∧
      (∀ j ∈ Finset.univ \ T,
        2 ≤ (((Finset.univ \ S) ×ˢ Finset.univ).filter
          fun p : Fin e × Fin k ↦ g p.1 p.2 = j).card)
  set BadTuples : Finset (Fin e → Fin k → Fin v) :=
    ValidS.biUnion fun s ↦
      (Finset.powersetCard s (Finset.univ : Finset (Fin e))).biUnion fun S ↦
        (Finset.powersetCard (s - 1) (Finset.univ : Finset (Fin v))).biUnion fun T ↦ GoodST S T
  let embK : ∀ (f : KLeftRegularConfig e v k) (u : Fin e), Fin k ≃ (f u).val := fun f u ↦
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, (f u).card_eq])).symm
  let lift : Bad × (Fin e → Equiv.Perm (Fin k)) → (Fin e → Fin k → Fin v) :=
    fun ⟨f, π⟩ u r ↦ (embK f.val u (π u r)).val
  have hlift_img : ∀ (f : Bad) (π : Fin e → Equiv.Perm (Fin k)) (u : Fin e),
      Finset.univ.image (lift (f, π) u) = (f.val u).val := fun f π u ↦ by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, lift]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (embK f.val u (π u r)).property,
      fun hj ↦ ⟨(π u).symm ((embK f.val u).symm ⟨j, hj⟩), by simp⟩⟩
  have hlift_inj : Function.Injective lift := by
    rintro ⟨⟨f₁, hf₁⟩, π₁⟩ ⟨⟨f₂, hf₂⟩, π₂⟩ heq
    have hf : f₁ = f₂ := funext fun u ↦ KSubset.ext <| by
      rw [← hlift_img ⟨f₁, hf₁⟩ π₁ u, ← hlift_img ⟨f₂, hf₂⟩ π₂ u, congrFun heq u]
    subst hf
    exact Prod.ext rfl (funext fun u ↦ Equiv.ext fun r ↦
      (embK f₁ u).injective (Subtype.ext (congrFun (congrFun heq u) r)))
  have hlift_mem : ∀ x : Bad × (Fin e → Equiv.Perm (Fin k)), lift x ∈ BadTuples := by
    rintro ⟨⟨f, hf⟩, π⟩
    obtain ⟨S, hs_min_le, hTcard, hdegT, hdegRem⟩ :=
      (hasLargeMinHallViolator_iff s_min f).mp (Finset.mem_filter.mp hf).2.2
    set T := S.biUnion fun u ↦ (f u).val
    set s := S.card
    set g := lift (⟨f, hf⟩, π)
    have hmem_deg : ∀ (A : Finset (Fin e)) (j : Fin v),
        (A.filter fun u ↦ j ∈ (f u).val).card ≤
          ((A ×ˢ Finset.univ).filter fun p : Fin e × Fin k ↦ g p.1 p.2 = j).card := fun A j ↦ by
      refine Finset.card_le_card_of_injOn
        (fun u ↦ (u, if h : ∃ r : Fin k, g u r = j then h.choose else ⟨0, by omega⟩))
        (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hlift_img ⟨f, hf⟩ π u ▸ (Finset.mem_filter.mp hu).2)
      have hex : ∃ r : Fin k, g u r = j := ⟨r, hr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu).1,
        Finset.mem_univ _⟩, by simp [hex, hex.choose_spec]⟩
    have hg_good : g ∈ GoodST S T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun u hu r ↦ Finset.mem_biUnion.mpr ⟨u, hu, (embK f u (π u r)).property⟩,
      fun j hj ↦ (hdegT j hj).trans (hmem_deg S j),
      fun j hj ↦ (hdegRem j hj).trans (hmem_deg (Finset.univ \ S) j)⟩
    have hrem_nat : 2 * (v - (s - 1)) ≤ k * (e - s) := by
      have h1 : 2 * (Finset.univ \ T).card ≤ ∑ j ∈ Finset.univ \ T,
          (((Finset.univ \ S) ×ˢ Finset.univ).filter fun p : Fin e × Fin k ↦ g p.1 p.2 =
            j).card := by
        rw [show 2 * (Finset.univ \ T).card = ∑ _j ∈ Finset.univ \ T, 2 by simp [mul_comm]]
        exact Finset.sum_le_sum fun j hj ↦ (hdegRem j hj).trans (hmem_deg (Finset.univ \ S) j)
      have h2 : ∑ j ∈ Finset.univ \ T,
          (((Finset.univ \ S) ×ˢ Finset.univ).filter fun p : Fin e × Fin k ↦ g p.1 p.2 = j).card ≤
          ((Finset.univ \ S) ×ˢ (Finset.univ : Finset (Fin k))).card := by
        rw [← Finset.card_biUnion]
        · exact Finset.card_le_card fun p hp ↦
            (Finset.mem_filter.mp (Finset.mem_biUnion.mp hp).choose_spec.2).1
        · intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hne (((Finset.mem_filter.mp hp₁).2).symm.trans (Finset.mem_filter.mp hp₂).2)
      have hcTc : (Finset.univ \ T).card = v - (s - 1) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
      have hcSc : ((Finset.univ \ S) ×ˢ (Finset.univ : Finset (Fin k))).card = k * (e - s) := by
        rw [Finset.card_product, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fin, mul_comm]
      linarith [h1.trans h2]
    have hs_le_e : s ≤ e := (Finset.card_le_univ S).trans (by simp)
    have hs_lt_e : s < e := by
      have : 0 < e - s := Nat.pos_of_mul_pos_left (by omega : 0 < k * (e - s)); omega
    exact Finset.mem_biUnion.mpr ⟨s,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_min_le, hs_le_e⟩, by omega, hs_lt_e, hrem_nat⟩,
      Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩,
          hg_good⟩⟩⟩
  have hlift_real : (Bad.card : ℝ) * ((k.factorial : ℝ) ^ e) ≤ (BadTuples.card : ℝ) := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ) lift (fun x _ ↦ hlift_mem x)
      (fun _ _ _ _ h ↦ hlift_inj h)
    have hnat : Bad.card * (k.factorial) ^ e ≤ BadTuples.card := by
      simpa [Fintype.card_pi, Fintype.card_perm] using h
    exact_mod_cast hnat
  have hBadTuples_le : (BadTuples.card : ℝ) ≤
      ∑ s ∈ ValidS, Real.exp (-twoCorePsi (cuckooRoot k)) * (v : ℝ) * ((k * e + 1 : ℕ) : ℝ) *
        ((k * e).factorial : ℝ) *
        Real.exp ((v : ℝ) *
          (twoCorePsi (twoCoreLambda ((k : ℝ) * ((e : ℝ) / (v : ℝ)))) -
            (k : ℝ) * ((e : ℝ) / (v : ℝ)) *
              Real.log (twoCoreLambda ((k : ℝ) * ((e : ℝ) / (v : ℝ)))) -
            ε₀ * Real.log (1 / (1 - x_min)))) := by
    have hreal_sum : (BadTuples.card : ℝ) ≤ ∑ s ∈ ValidS,
        ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin e)),
          ∑ T ∈ Finset.powersetCard (s - 1) (Finset.univ : Finset (Fin v)),
            ((GoodST S T).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ ↦
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S _ ↦ Finset.card_biUnion_le))
    refine hreal_sum.trans (Finset.sum_le_sum fun s hs ↦ ?_)
    have hs_mem := Finset.mem_filter.mp hs
    obtain ⟨z, hz, hterm⟩ := card_fixed_s_term_le hk hβMin hε₀ hx_min_pos hx_min_lt hv he hev
      he_lo he_hi hs_mem.2.1 hs_mem.2.2.1
      (hs_min.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hs_mem.1).1)) hs_mem.2.2.2
    refine (Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun T hT ↦
      card_goodTuples_fixed_ST_le hk (Finset.mem_powersetCard.mp hS).2
        (Finset.mem_powersetCard.mp hT).2 hz).trans ?_
    simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc]; exact hterm
  have hValidS_card : (ValidS.card : ℝ) ≤ (v : ℝ) := by
    have hsub : ValidS ⊆ Finset.range v := fun s hs ↦
      Finset.mem_range.mpr (lt_trans (Finset.mem_filter.mp hs).2.2.1 hev)
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hke1_le : ((k * e + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (v : ℝ) := by
    have : k * e ≤ k * v := Nat.mul_le_mul_left k hev.le
    exact_mod_cast (by nlinarith : k * e + 1 ≤ (k + 1) * v)
  refine hlift_real.trans (hBadTuples_le.trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ (v : ℝ) *
        (Real.exp (-twoCorePsi (cuckooRoot k)) * (v : ℝ) * (((k + 1 : ℕ) : ℝ) * (v : ℝ)) *
          ((k * e).factorial : ℝ) *
          Real.exp ((v : ℝ) *
            (twoCorePsi (twoCoreLambda ((k : ℝ) * ((e : ℝ) / (v : ℝ)))) -
              (k : ℝ) * ((e : ℝ) / (v : ℝ)) *
                Real.log (twoCoreLambda ((k : ℝ) * ((e : ℝ) / (v : ℝ)))) -
              ε₀ * Real.log (1 / (1 - x_min))))) := by gcongr
    _ = _ := by ring

end NumeratorBound

/-! ### 4. Conditional exponential ratio bound -/

section MainRatioBound

private lemma pow_mul_exp_neg_le (m : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ m * Real.exp (-(2 * c) * x) ≤ ((m.factorial : ℝ) / c ^ m) * Real.exp (-c * x) := by
  have h1 : (c * x) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * x) :=
    (Finset.single_le_sum (f := fun j ↦ (c * x) ^ j / (j.factorial : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hx) (m + 1))
  have h2 : c ^ m * x ^ m ≤ (m.factorial : ℝ) * Real.exp (c * x) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)), mul_pow] at h1; linarith
  have h3 : x ^ m * Real.exp (-c * x) ≤ (m.factorial : ℝ) / c ^ m := by
    rw [le_div_iff₀ (pow_pos hc m)]
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-c * x)).le
    have he : Real.exp (c * x) * Real.exp (-c * x) = 1 := by
      rw [← Real.exp_add, show c * x + -c * x = 0 by ring, Real.exp_zero]
    linarith [show (m.factorial : ℝ) * Real.exp (c * x) * Real.exp (-c * x) =
      (m.factorial : ℝ) by rw [mul_assoc, he, mul_one],
      show c ^ m * x ^ m * Real.exp (-c * x) = x ^ m * Real.exp (-c * x) * c ^ m by ring]
  have hsplit : Real.exp (-(2 * c) * x) = Real.exp (-c * x) * Real.exp (-c * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-c * x)).le

/-- Main conditional exponential upper bound on large minimal Hall violators in a uniform simple
`k`-left-regular 2-core: for `k ≥ 3`, `2 / k < βMin`, `0 < ε₀`, and `0 < x_min < 1`, there exist
constants `C_cnt > 0`, `c_exp > 0`, and `V₀ : ℕ` such that for all `v ≥ V₀`,
`βMin * v ≤ e ≤ (1 - ε₀) * v`, and `x_min * v ≤ s_min`, the fraction of full 2-core configurations
on `Fin e ⊕ Fin v` admitting a minimal Hall violator of size at least `s_min` is at most
`C_cnt * Real.exp (-c_exp * v)`. -/
theorem exists_twoCore_large_violator_ratio_le
    {k : ℕ} (hk : 3 ≤ k) {βMin ε₀ x_min : ℝ}
    (hβMin : 2 / (k : ℝ) < βMin) (hε₀ : 0 < ε₀)
    (hx_min_pos : 0 < x_min) (hx_min_lt : x_min < 1) :
    ∃ (C_cnt c_exp : ℝ) (V₀ : ℕ), 0 < C_cnt ∧ 0 < c_exp ∧
      ∀ {v e s_min : ℕ}, V₀ ≤ v →
        βMin * (v : ℝ) ≤ (e : ℝ) → (e : ℝ) ≤ (1 - ε₀) * (v : ℝ) →
        x_min * (v : ℝ) ≤ (s_min : ℝ) →
        ((Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
            IsFullTwoCore f ∧ HasLargeMinHallViolator s_min f).card : ℝ) ≤
          C_cnt * Real.exp (-c_exp * (v : ℝ)) *
            ((Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
              IsFullTwoCore f).card : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < βMin := lt_trans (by positivity) hβMin
  have hlog_pos : 0 < Real.log (1 / (1 - x_min)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  set γ_gap : ℝ := ε₀ * Real.log (1 / (1 - x_min))
  have hγ_pos : 0 < γ_gap := mul_pos hε₀ hlog_pos
  obtain ⟨D, C_den, V₁, hC_den, hden⟩ :=
    exists_simpleTwoCoreConfigs_lower_bound hk hβMin hε₀ (half_pos hγ_pos)
  set c_exp : ℝ := γ_gap / 4
  have hc_exp : 0 < c_exp := by positivity
  set C_num : ℝ := Real.exp (-twoCorePsi (cuckooRoot k)) * ((k + 1 : ℕ) : ℝ)
  set C_cnt : ℝ := (C_num * C_den⁻¹) * (((D + 3).factorial : ℝ) / c_exp ^ (D + 3))
  set V₀ : ℕ := max V₁ (max 1 (Nat.ceil (1 / βMin)))
  refine ⟨C_cnt, c_exp, V₀, by positivity, hc_exp, fun {v e s_min} hv_ge he_lo he_hi hs_min ↦ ?_⟩
  have hv1 : 1 ≤ v := (le_max_left _ _).trans ((le_max_right _ _).trans hv_ge)
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv1
  have he1 : 1 ≤ e := by
    have hceil : ((Nat.ceil (1 / βMin) : ℕ) : ℝ) ≤ (v : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hv_ge)
    have h1 : 1 ≤ βMin * (v : ℝ) := by
      linarith [(div_le_iff₀ hβ_pos).mp ((Nat.le_ceil _).trans hceil)]
    exact_mod_cast (h1.trans he_lo)
  have hev : e < v := by
    exact_mod_cast (lt_of_le_of_lt he_hi (by nlinarith : (1 - ε₀) * (v : ℝ) < (v : ℝ)))
  have hnum := card_twoCore_large_violator_le hk hβMin hε₀ hx_min_pos hx_min_lt hv1 he1 hev
    he_lo he_hi hs_min
  have hden_v := hden ((le_max_left _ _).trans hv_ge) he_lo he_hi
  set Bad := Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
    IsFullTwoCore f ∧ HasLargeMinHallViolator s_min f
  set Good := Finset.univ.filter fun f : KLeftRegularConfig e v k ↦ IsFullTwoCore f
  have hGood_eq : Good = Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
      ∀ j : Fin v, 2 ≤ (Finset.univ.filter fun u : Fin e ↦ j ∈ (f u).val).card := by
    ext f; simp [Good, isFullTwoCore_iff]
  rw [← hGood_eq] at hden_v
  set L : ℝ := twoCorePsi (twoCoreLambda ((k : ℝ) * ((e : ℝ) / (v : ℝ)))) -
    (k : ℝ) * ((e : ℝ) / (v : ℝ)) * Real.log (twoCoreLambda ((k : ℝ) * ((e : ℝ) / (v : ℝ))))
  have hden_rew : ((k * e).factorial : ℝ) * Real.exp ((v : ℝ) * (L - γ_gap / 2)) ≤
      C_den⁻¹ * (v : ℝ) ^ D * ((Good.card : ℝ) * ((k.factorial : ℝ) ^ e)) := by
    have hmul := mul_le_mul_of_nonneg_left hden_v
      (mul_nonneg (inv_nonneg.mpr hC_den.le) (pow_nonneg hv_pos.le D))
    have hcanc : C_den⁻¹ * (v : ℝ) ^ D * (C_den * ((v : ℝ) ^ D)⁻¹ * ((k * e).factorial : ℝ) *
        Real.exp ((v : ℝ) * (L - γ_gap / 2))) =
        ((k * e).factorial : ℝ) * Real.exp ((v : ℝ) * (L - γ_gap / 2)) := by
      field_simp [hC_den.ne', (pow_pos hv_pos D).ne']
    linarith
  have hexp_split : Real.exp ((v : ℝ) * (L - γ_gap)) =
      Real.exp (-(2 * c_exp) * (v : ℝ)) * Real.exp ((v : ℝ) * (L - γ_gap / 2)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c_exp]; ring
  have hstep : (Bad.card : ℝ) * ((k.factorial : ℝ) ^ e) ≤
      C_cnt * Real.exp (-c_exp * (v : ℝ)) * ((Good.card : ℝ) * ((k.factorial : ℝ) ^ e)) := by
    calc
      (Bad.card : ℝ) * ((k.factorial : ℝ) ^ e)
          ≤ C_num * (v : ℝ) ^ 3 * ((k * e).factorial : ℝ) * Real.exp ((v : ℝ) * (L - γ_gap)) := hnum
      _ = C_num * (v : ℝ) ^ 3 * Real.exp (-(2 * c_exp) * (v : ℝ)) *
            (((k * e).factorial : ℝ) * Real.exp ((v : ℝ) * (L - γ_gap / 2))) := by
          rw [hexp_split]; ring
      _ ≤ C_num * (v : ℝ) ^ 3 * Real.exp (-(2 * c_exp) * (v : ℝ)) *
            (C_den⁻¹ * (v : ℝ) ^ D * ((Good.card : ℝ) * ((k.factorial : ℝ) ^ e))) := by gcongr
      _ = (C_num * C_den⁻¹) * ((v : ℝ) ^ (D + 3) * Real.exp (-(2 * c_exp) * (v : ℝ))) *
            ((Good.card : ℝ) * ((k.factorial : ℝ) ^ e)) := by rw [pow_add]; ring
      _ ≤ (C_num * C_den⁻¹) *
            ((((D + 3).factorial : ℝ) / c_exp ^ (D + 3)) * Real.exp (-c_exp * (v : ℝ))) *
            ((Good.card : ℝ) * ((k.factorial : ℝ) ^ e)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_mul_exp_neg_le (D + 3) hc_exp hv_pos.le) (by positivity)) (by positivity)
      _ = C_cnt * Real.exp (-c_exp * (v : ℝ)) * ((Good.card : ℝ) * ((k.factorial : ℝ) ^ e)) := by
          dsimp only [C_cnt]; ring
  rw [← mul_assoc] at hstep
  exact le_of_mul_le_mul_right hstep (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) e)

end MainRatioBound

end SimpleGraph
