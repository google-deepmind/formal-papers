module

public import PaperLib.Analysis.Approximation.WeightedChebyshev.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# De la Vallée-Poussin Bounds and Borel Equioscillation

This submodule establishes the classical real-variable theory of weighted Chebyshev polynomials on
compact sets and intervals `[a, b]`:
* De la Vallée-Poussin lower bounds and uniqueness (`Polynomial.le_weightedSupNorm_of_alternating`,
  `Polynomial.le_weightedChebyshevNorm_of_alternating`,
  `Polynomial.isWeightedChebyshev_of_alternating`,
  `Polynomial.eq_of_isWeightedChebyshev_of_alternating`).
* Borel–Chebyshev equioscillation characterization on `[a, b]`
  (`Polynomial.exists_alternating_of_isWeightedChebyshev`,
  `Polynomial.isWeightedChebyshev_iff_alternating`) and strict interior root location and
  simplicity (`Polynomial.roots_of_alternating_Ioo`,
  `Polynomial.exists_roots_weightedChebyshev_Ioo`,
  `Polynomial.weightedChebyshev_eval_ne_zero_outside_Ioo`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Polynomial

namespace Polynomial

/-! ### 1. Sign Alternation and De la Vallée-Poussin Lower Bounds -/

section DeLaValleePoussin

private lemma exists_cont_root_Ioo_of_mul_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hmul : f a * f b < 0) :
    ∃ c ∈ Set.Ioo a b, f c = 0 := by
  rcases lt_trichotomy (f a) 0 with ha_neg | ha0 | ha_pos
  · have hb_pos : 0 < f b := by nlinarith
    obtain ⟨c, ⟨hca, hcb⟩, hfc⟩ := intermediate_value_Icc hab.le hf ⟨ha_neg.le, hb_pos.le⟩
    exact ⟨c, ⟨lt_of_le_of_ne hca (fun h ↦ by subst h; linarith),
      lt_of_le_of_ne hcb (fun h ↦ by subst h; linarith)⟩, hfc⟩
  · simp [ha0] at hmul
  · have hb_neg : f b < 0 := by nlinarith
    obtain ⟨c, ⟨hca, hcb⟩, hfc⟩ := intermediate_value_Icc' hab.le hf ⟨hb_neg.le, ha_pos.le⟩
    exact ⟨c, ⟨lt_of_le_of_ne hca (fun h ↦ by subst h; linarith),
      lt_of_le_of_ne hcb (fun h ↦ by subst h; linarith)⟩, hfc⟩

private lemma exists_poly_root_Ioo_of_mul_neg {r : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hmul : r.eval a * r.eval b < 0) : ∃ c ∈ Set.Ioo a b, r.eval c = 0 :=
  exists_cont_root_Ioo_of_mul_neg hab (Polynomial.continuous r).continuousOn hmul

/-- For distinct monic polynomials `p, q` of the same positive degree `n`, `(p - q).natDegree < n`.
-/
lemma natDegree_sub_lt_of_monic_eq {𝕜 : Type*} [Ring 𝕜] {p q : 𝕜[X]} {n : ℕ}
    (hn : 0 < n) (hp : p.Monic) (hpdeg : p.natDegree = n)
    (hq : q.Monic) (hqdeg : q.natDegree = n) : (p - q).natDegree < n := by
  rcases eq_or_ne (p - q) 0 with h0 | hne
  · rw [h0, natDegree_zero]; exact hn
  · refine (natDegree_lt_iff_degree_lt hne).mpr ?_
    have hdeg_le : (p - q).degree ≤ n := (degree_sub_le p q).trans
      (max_le (hpdeg ▸ degree_le_natDegree) (hqdeg ▸ degree_le_natDegree))
    refine lt_of_le_of_ne hdeg_le fun heq ↦ ?_
    have hcoeff : (p - q).coeff n = 0 := by
      have hp1 : p.coeff n = 1 := hpdeg ▸ hp.coeff_natDegree
      have hq1 : q.coeff n = 1 := hqdeg ▸ hq.coeff_natDegree
      rw [coeff_sub, hp1, hq1, sub_self]
    have hlc : (p - q).leadingCoeff = 0 := by
      rw [leadingCoeff, natDegree_eq_of_degree_eq_some heq, hcoeff]
    exact hne (leadingCoeff_eq_zero.mp hlc)

private lemma eq_zero_of_natDegree_lt_of_inj_roots {r : ℝ[X]} {n : ℕ}
    (hdeg : r.natDegree < n) {z : Fin n → ℝ} (hz_inj : Function.Injective z)
    (hz_root : ∀ k : Fin n, r.eval (z k) = 0) : r = 0 := by
  by_contra hr0
  have hsub : Finset.image z Finset.univ ⊆ r.roots.toFinset := fun a ha ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact Multiset.mem_toFinset.mpr ((mem_roots hr0).mpr (hz_root k))
  have hcard : n ≤ r.roots.card := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ = (Finset.image z Finset.univ).card := (Finset.card_image_of_injective _ hz_inj).symm
      _ ≤ r.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ r.roots.card := Multiset.toFinset_card_le r.roots
  exact Nat.not_lt_of_le (hcard.trans (card_roots' r)) hdeg

/-- If `r : ℝ[X]` satisfies `r.natDegree < n` and has non-strict alternating signs
`0 ≤ s * (-1 : ℝ) ^ (j : ℕ) * r.eval (x j)` at `n + 1` strictly increasing nodes
`x 0 < x 1 < ... < x n` with `s ≠ 0`, then `r = 0`. -/
theorem eq_zero_of_alternating_nonneg {n : ℕ} {r : ℝ[X]} (hdeg : r.natDegree < n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {s : ℝ} (hs : s ≠ 0)
    (halt : ∀ j : Fin (n + 1), 0 ≤ s * (-1 : ℝ) ^ (j : ℕ) * r.eval (x j)) : r = 0 := by
  induction n generalizing r s with
  | zero => exact False.elim (Nat.not_lt_zero _ hdeg)
  | succ m ih =>
      by_cases hroot : ∃ j₀ : Fin (m + 2), r.eval (x j₀) = 0
      · obtain ⟨j₀, hj₀⟩ := hroot
        obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hj₀
        rcases eq_or_ne q 0 with rfl | hq
        · rw [mul_zero]
        · have hdeg_eq : ((X - C (x j₀)) * q).natDegree = q.natDegree + 1 := by
            rw [mul_comm, natDegree_mul hq (X_sub_C_ne_zero _), natDegree_X_sub_C]
          have hq_deg : q.natDegree < m := by omega
          let x' : Fin (m + 1) → ℝ := x ∘ j₀.succAbove
          have hx' : StrictMono x' := hx.comp (Fin.strictMono_succAbove j₀)
          have hq0 : q = 0 := ih hq_deg hx' (neg_ne_zero.mpr hs) fun k ↦ ?_
          · rw [hq0, mul_zero]
          · have hk_alt := halt (j₀.succAbove k)
            simp only [eval_mul, eval_sub, eval_X, eval_C] at hk_alt
            by_cases hkj : (k : ℕ) < (j₀ : ℕ)
            · have hsucc : j₀.succAbove k = k.castSucc :=
                Fin.succAbove_of_castSucc_lt j₀ k hkj
              have hx_lt : x' k < x j₀ := hx (Fin.lt_def.mpr (by rw [hsucc]; exact hkj))
              have hpos : 0 < x j₀ - x' k := sub_pos.mpr hx_lt
              have hpow : (-1 : ℝ) ^ ((j₀.succAbove k : ℕ)) = (-1 : ℝ) ^ (k : ℕ) := by
                rw [hsucc]; rfl
              have hmul : 0 ≤ (-s * (-1 : ℝ) ^ (k : ℕ) * q.eval (x' k)) * (x j₀ - x' k) := by
                calc 0 ≤ s * (-1 : ℝ) ^ ((j₀.succAbove k : ℕ)) *
                      ((x (j₀.succAbove k) - x j₀) * q.eval (x (j₀.succAbove k))) := hk_alt
                  _ = (-s * (-1 : ℝ) ^ (k : ℕ) * q.eval (x' k)) * (x j₀ - x' k) := by
                      simp only [x', Function.comp_apply, hpow]; ring
              exact nonneg_of_mul_nonneg_left hmul hpos
            · have hjk : (j₀ : ℕ) ≤ (k : ℕ) := not_lt.mp hkj
              have hsucc : j₀.succAbove k = k.succ := Fin.succAbove_of_le_castSucc j₀ k hjk
              have hx_gt : x j₀ < x' k :=
                hx (Fin.lt_def.mpr (by rw [hsucc]; exact Nat.lt_succ_of_le hjk))
              have hpos : 0 < x' k - x j₀ := sub_pos.mpr hx_gt
              have hpow : (-1 : ℝ) ^ ((j₀.succAbove k : ℕ)) = - (-1 : ℝ) ^ (k : ℕ) := by
                rw [hsucc, Fin.val_succ, pow_succ]; ring
              have hmul : 0 ≤ (-s * (-1 : ℝ) ^ (k : ℕ) * q.eval (x' k)) * (x' k - x j₀) := by
                calc 0 ≤ s * (-1 : ℝ) ^ ((j₀.succAbove k : ℕ)) *
                      ((x (j₀.succAbove k) - x j₀) * q.eval (x (j₀.succAbove k))) := hk_alt
                  _ = (-s * (-1 : ℝ) ^ (k : ℕ) * q.eval (x' k)) * (x' k - x j₀) := by
                      simp only [x', Function.comp_apply, hpow]; ring
              exact nonneg_of_mul_nonneg_left hmul hpos
      · push Not at hroot
        have hstep : ∀ k : Fin (m + 1),
            ∃ z_k ∈ Set.Ioo (x k.castSucc) (x k.succ), r.eval z_k = 0 := by
          intro k
          have h1 : 0 < s * (-1 : ℝ) ^ (k : ℕ) * r.eval (x k.castSucc) :=
            lt_of_le_of_ne (halt k.castSucc)
              (Ne.symm (mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ (by norm_num)))
                (hroot k.castSucc)))
          have h2 : 0 < s * (-1 : ℝ) ^ ((k.succ : ℕ)) * r.eval (x k.succ) :=
            lt_of_le_of_ne (halt k.succ)
              (Ne.symm (mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ (by norm_num)))
                (hroot k.succ)))
          have hprod : 0 < (s * (-1 : ℝ) ^ (k : ℕ) * r.eval (x k.castSucc)) *
              (s * (-1 : ℝ) ^ ((k.succ : ℕ)) * r.eval (x k.succ)) := mul_pos h1 h2
          have hneg : r.eval (x k.castSucc) * r.eval (x k.succ) < 0 := by
            have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
            have hpow2 : ((-1 : ℝ) ^ (k : ℕ)) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            have heq : (s * (-1 : ℝ) ^ (k : ℕ) * r.eval (x k.castSucc)) *
                (s * (-1 : ℝ) ^ ((k.succ : ℕ)) * r.eval (x k.succ)) =
                - (s ^ 2 * (r.eval (x k.castSucc) * r.eval (x k.succ)) *
                  ((-1 : ℝ) ^ (k : ℕ)) ^ 2) := by
              simp only [Fin.val_succ, pow_succ]; ring
            rw [heq, hpow2, mul_one] at hprod
            nlinarith
          exact exists_poly_root_Ioo_of_mul_neg (hx (Fin.lt_def.mpr (Nat.lt_succ_self k.val))) hneg
        let z : Fin (m + 1) → ℝ := fun k ↦ (hstep k).choose
        have hz_mem : ∀ k : Fin (m + 1), z k ∈ Set.Ioo (x k.castSucc) (x k.succ) :=
          fun k ↦ (hstep k).choose_spec.1
        have hz_root : ∀ k : Fin (m + 1), r.eval (z k) = 0 :=
          fun k ↦ (hstep k).choose_spec.2
        have hz_mono : StrictMono z := fun a b hab ↦
          lt_of_lt_of_le (hz_mem a).2
            (le_trans (hx.monotone (Fin.succ_le_castSucc_iff.mpr hab)) (hz_mem b).1.le)
        exact eq_zero_of_natDegree_lt_of_inj_roots hdeg hz_mono.injective hz_root

/-- **De la Vallée-Poussin lower bound for weighted supremum norm**:
if a monic polynomial `p` of degree `n` satisfies `m ≤ s * (-1)^j * (w (x j) * p (x j))` at
`n + 1` strictly increasing nodes `x j ∈ K` where `w (x j) ≥ 0` and `s ∈ {-1, 1}`, then every
monic polynomial `q` of degree `n` has `m ≤ weightedSupNorm w K q`. -/
theorem le_weightedSupNorm_of_alternating {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hpdeg : p.natDegree = n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (hxK : ∀ j, x j ∈ K)
    (hw_nonneg : ∀ j, 0 ≤ w (x j)) {s m : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    (halt : ∀ j : Fin (n + 1), m ≤ s * (-1 : ℝ) ^ (j : ℕ) * (w (x j) * p.eval (x j)))
    {q : ℝ[X]} (hq : q.Monic) (hqdeg : q.natDegree = n) :
    m ≤ weightedSupNorm w K q := by
  by_contra hlt; rw [not_le] at hlt
  set M_q : ℝ := weightedSupNorm w K q
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rcases eq_or_ne n 0 with rfl | hn_ne
  · rw [eq_one_of_monic_natDegree_zero hp hpdeg] at halt
    have h1 : |w (x 0) * q.eval (x 0)| ≤ M_q :=
      le_weightedSupNorm_of_continuousOn hK hw q (hxK 0)
    rw [eq_one_of_monic_natDegree_zero hq hqdeg] at h1
    have hle : |s * (-1 : ℝ) ^ ((0 : Fin 1) : ℕ) * (w (x 0) * (1 : ℝ[X]).eval (x 0))| ≤ M_q := by
      rw [abs_mul, abs_mul, hs_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul]
      exact h1
    linarith [halt 0,
      le_abs_self (s * (-1 : ℝ) ^ ((0 : Fin 1) : ℕ) * (w (x 0) * (1 : ℝ[X]).eval (x 0)))]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
    let r : ℝ[X] := p - q
    have hr_deg : r.natDegree < n := natDegree_sub_lt_of_monic_eq hn_pos hp hpdeg hq hqdeg
    have hpos : ∀ j : Fin (n + 1),
        0 < (s * (-1 : ℝ) ^ (j : ℕ) * r.eval (x j)) * w (x j) := by
      intro j
      have hq_le : |w (x j) * q.eval (x j)| ≤ M_q :=
        le_weightedSupNorm_of_continuousOn hK hw q (hxK j)
      have hsq : |s * (-1 : ℝ) ^ (j : ℕ) * (w (x j) * q.eval (x j))| ≤ M_q := by
        rw [abs_mul, abs_mul, hs_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul]
        exact hq_le
      have heq : (s * (-1 : ℝ) ^ (j : ℕ) * r.eval (x j)) * w (x j) =
          s * (-1 : ℝ) ^ (j : ℕ) * (w (x j) * p.eval (x j)) -
            s * (-1 : ℝ) ^ (j : ℕ) * (w (x j) * q.eval (x j)) := by
        simp [r, eval_sub]; ring
      have h1 := halt j
      have h2 := le_abs_self (s * (-1 : ℝ) ^ (j : ℕ) * (w (x j) * q.eval (x j)))
      linarith
    have hw_pos : ∀ j : Fin (n + 1), 0 < w (x j) := fun j ↦
      lt_of_le_of_ne (hw_nonneg j) fun h0 ↦ by have := hpos j; rw [← h0, mul_zero] at this; linarith
    have hr_nonneg : ∀ j : Fin (n + 1), 0 ≤ s * (-1 : ℝ) ^ (j : ℕ) * r.eval (x j) :=
      fun j ↦ nonneg_of_mul_nonneg_left (hpos j).le (hw_pos j)
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hr0 : r = 0 := eq_zero_of_alternating_nonneg hr_deg hx hs_ne hr_nonneg
    have h0 := hpos 0; rw [hr0, eval_zero, mul_zero, zero_mul] at h0; linarith

/-- **De la Vallée-Poussin lower bound for weighted Chebyshev constants** on compact `K`. -/
theorem le_weightedChebyshevNorm_of_alternating {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hpdeg : p.natDegree = n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (hxK : ∀ j, x j ∈ K)
    (hw_nonneg : ∀ j, 0 ≤ w (x j)) {s m : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    (halt : ∀ j : Fin (n + 1), m ≤ s * (-1 : ℝ) ^ (j : ℕ) * (w (x j) * p.eval (x j))) :
    m ≤ weightedChebyshevNorm w K n :=
  le_weightedChebyshevNorm fun _ hq hqdeg ↦
    le_weightedSupNorm_of_alternating hK hw hp hpdeg hx hxK hw_nonneg hs halt hq hqdeg

/-- **Sufficiency of equioscillation** for a polynomial to be weighted Chebyshev on compact `K`. -/
theorem isWeightedChebyshev_of_alternating {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hpdeg : p.natDegree = n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (hxK : ∀ j, x j ∈ K)
    (hw_nonneg : ∀ j, 0 ≤ w (x j)) {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    (halt : ∀ j : Fin (n + 1),
      w (x j) * p.eval (x j) = s * (-1 : ℝ) ^ (j : ℕ) * weightedSupNorm w K p) :
    IsWeightedChebyshev w K n p := by
  refine isWeightedChebyshev_iff_forall_le.mpr ⟨hp, hpdeg, fun q hq hqdeg ↦ ?_⟩
  refine le_weightedSupNorm_of_alternating hK hw hp hpdeg hx hxK hw_nonneg hs (fun j ↦ ?_) hq hqdeg
  rw [halt j]
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hp2 : ((-1 : ℝ) ^ (j : ℕ)) * ((-1 : ℝ) ^ (j : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have heq : weightedSupNorm w K p =
      s * (-1 : ℝ) ^ (j : ℕ) * (s * (-1 : ℝ) ^ (j : ℕ) * weightedSupNorm w K p) := by
    calc weightedSupNorm w K p
        = (s * s) * (((-1 : ℝ) ^ (j : ℕ)) * ((-1 : ℝ) ^ (j : ℕ))) * weightedSupNorm w K p := by
            rw [hs2, hp2, one_mul, one_mul]
      _ = s * (-1 : ℝ) ^ (j : ℕ) * (s * (-1 : ℝ) ^ (j : ℕ) * weightedSupNorm w K p) := by ring
  exact heq.le

/-- **Uniqueness from positive-amplitude equioscillation** on compact `K`. -/
theorem eq_of_isWeightedChebyshev_of_alternating {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hpdeg : p.natDegree = n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (hxK : ∀ j, x j ∈ K)
    (hw_nonneg : ∀ j, 0 ≤ w (x j)) {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    (hpos : 0 < weightedSupNorm w K p)
    (halt : ∀ j : Fin (n + 1),
      w (x j) * p.eval (x j) = s * (-1 : ℝ) ^ (j : ℕ) * weightedSupNorm w K p)
    {q : ℝ[X]} (hq : IsWeightedChebyshev w K n q) : q = p := by
  have hp_cheb := isWeightedChebyshev_of_alternating hK hw hp hpdeg hx hxK hw_nonneg hs halt
  have hw_ne : ∀ j : Fin (n + 1), w (x j) ≠ 0 := fun j h0 ↦ by
    have hj := halt j; rw [h0, zero_mul] at hj
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hpow : (-1 : ℝ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact hpos.ne' ((mul_eq_zero.mp hj.symm).resolve_left (mul_ne_zero hs0 hpow))
  exact eq_of_isWeightedChebyshev hK hw
    ⟨fun j : Fin n ↦ x j.castSucc, hx.injective.comp (Fin.castSucc_injective n),
      fun j ↦ ⟨hxK j.castSucc, hw_ne j.castSucc⟩⟩ hq hp_cheb

end DeLaValleePoussin

/-! ### 2. Borel–Chebyshev Equioscillation Theorem and Root Location on `[a, b]` -/

section BorelEquioscillation

/-- Strictly alternating polynomials with positive weight on `n + 1` nodes in `[a, b]` have all
`n` roots real, simple, and strictly in `(a, b)`, and factor completely over `ℝ`. -/
theorem roots_of_alternating_Ioo {a b : ℝ} {w : ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc a b, 0 ≤ w x) {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hpdeg : p.natDegree = n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Icc a b)
    {s M : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (hM : 0 < M)
    (halt : ∀ j : Fin (n + 1), w (x j) * p.eval (x j) = s * (-1 : ℝ) ^ (j : ℕ) * M) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ k, r k ∈ Set.Ioo a b) ∧ (∀ k, p.eval (r k) = 0) ∧
      (p = ∏ k : Fin n, (X - C (r k))) ∧ (∀ k, p.rootMultiplicity (r k) = 1) := by
  have hstep : ∀ k : Fin n, ∃ r_k ∈ Set.Ioo (x k.castSucc) (x k.succ), p.eval r_k = 0 := by
    intro k
    have hw1 : 0 ≤ w (x k.castSucc) := hw _ (hx_mem k.castSucc)
    have hw2 : 0 ≤ w (x k.succ) := hw _ (hx_mem k.succ)
    have hmul_wp : (w (x k.castSucc) * p.eval (x k.castSucc)) *
        (w (x k.succ) * p.eval (x k.succ)) < 0 := by
      rw [halt k.castSucc, halt k.succ]
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have heq : (s * (-1 : ℝ) ^ ((k.castSucc : ℕ)) * M) *
          (s * (-1 : ℝ) ^ ((k.succ : ℕ)) * M) = - (s ^ 2 * M ^ 2 * ((-1 : ℝ) ^ (k : ℕ)) ^ 2) := by
        rw [Fin.val_castSucc, Fin.val_succ, pow_succ]; ring
      have hpow2 : ((-1 : ℝ) ^ (k : ℕ)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [heq, hs2, hpow2, one_mul, mul_one, neg_lt_zero]
      exact sq_pos_of_pos hM
    have hmul_p : p.eval (x k.castSucc) * p.eval (x k.succ) < 0 := by
      have hw12_pos : 0 < w (x k.castSucc) * w (x k.succ) := by
        by_contra hle; rw [not_lt] at hle
        have h0 : w (x k.castSucc) * w (x k.succ) = 0 := le_antisymm hle (mul_nonneg hw1 hw2)
        have heq : (w (x k.castSucc) * p.eval (x k.castSucc)) *
            (w (x k.succ) * p.eval (x k.succ)) =
            (w (x k.castSucc) * w (x k.succ)) * (p.eval (x k.castSucc) * p.eval (x k.succ)) := by
          ring
        rw [heq, h0, zero_mul] at hmul_wp; linarith
      nlinarith
    exact exists_poly_root_Ioo_of_mul_neg (hx (Fin.lt_def.mpr (Nat.lt_succ_self k.val))) hmul_p
  let r : Fin n → ℝ := fun k ↦ (hstep k).choose
  have hr_sub : ∀ k : Fin n, r k ∈ Set.Ioo (x k.castSucc) (x k.succ) :=
    fun k ↦ (hstep k).choose_spec.1
  have hr_root : ∀ k : Fin n, p.eval (r k) = 0 := fun k ↦ (hstep k).choose_spec.2
  have hr_mono : StrictMono r := fun i j hij ↦
    lt_of_lt_of_le (hr_sub i).2
      (le_trans (hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)) (hr_sub j).1.le)
  have hr_Ioo : ∀ k : Fin n, r k ∈ Set.Ioo a b := fun k ↦
    ⟨lt_of_le_of_lt (hx_mem k.castSucc).1 (hr_sub k).1,
      lt_of_lt_of_le (hr_sub k).2 (hx_mem k.succ).2⟩
  let P : ℝ[X] := ∏ k : Fin n, (X - C (r k))
  have hP_mon : P.Monic := monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (r k)
  have hP_deg : P.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (r k)]
    simp
  have hP_root : ∀ k : Fin n, P.eval (r k) = 0 := fun k ↦ by
    rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  have hp_eq : p = P := by
    by_cases hn0 : n = 0
    · subst hn0
      exact (eq_one_of_monic_natDegree_zero hp hpdeg).trans
        (eq_one_of_monic_natDegree_zero hP_mon hP_deg).symm
    · exact sub_eq_zero.mp (eq_zero_of_natDegree_lt_of_inj_roots
        (natDegree_sub_lt_of_monic_eq (Nat.pos_of_ne_zero hn0) hp hpdeg hP_mon hP_deg)
        hr_mono.injective fun k ↦ by rw [eval_sub, hr_root k, hP_root k, sub_self])
  refine ⟨r, hr_mono, hr_Ioo, hr_root, hp_eq, fun k ↦ ?_⟩
  rw [hp_eq]
  have hsplit : P = (X - C (r k)) * ∏ j ∈ Finset.univ.erase k, (X - C (r j)) := by
    simp only [P, ← Finset.mul_prod_erase Finset.univ (fun j : Fin n ↦ X - C (r j))
      (Finset.mem_univ k)]
  rw [hsplit]
  have hrem_mon : (∏ j ∈ Finset.univ.erase k, (X - C (r j))).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (r j)
  have hrem_ne : (∏ j ∈ Finset.univ.erase k, (X - C (r j))) ≠ 0 := hrem_mon.ne_zero
  have hite1 : (if r k = r k then (1 : ℕ) else 0) = 1 := by simp
  rw [rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hrem_ne),
    rootMultiplicity_X_sub_C, hite1]
  have hnot : ¬ IsRoot (∏ j ∈ Finset.univ.erase k, (X - C (r j))) (r k) := by
    rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff]
    rintro ⟨j, hj, hev⟩
    have hkj : j ≠ k := Finset.ne_of_mem_erase hj
    exact hkj (hr_mono.injective (sub_eq_zero.mp (by simpa using hev)).symm)
  rw [rootMultiplicity_eq_zero hnot, add_zero]

private noncomputable def nextAltNode (f : ℝ → ℝ) (b u : ℝ) : ℝ := by
  classical
  exact if ∃ x ∈ Set.Icc u b, f x = -f u then
    sInf { x : ℝ | x ∈ Set.Icc u b ∧ f x = -f u }
  else u

private lemma nextAltNode_spec {f : ℝ → ℝ} {a b u : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hu : u ∈ Set.Icc a b) (hfu : f u ≠ 0) (hex : ∃ x ∈ Set.Icc u b, f x = -f u) :
    let v := nextAltNode f b u
    u < v ∧ v ∈ Set.Icc a b ∧ f v = -f u ∧ ∀ x ∈ Set.Icc u b, x < v → f x ≠ -f u := by
  classical
  let S : Set ℝ := { x : ℝ | x ∈ Set.Icc u b ∧ f x = -f u }
  have hv_eq : nextAltNode f b u = sInf S := by
    dsimp only [nextAltNode]; split_ifs; rfl
  have hS_closed : IsClosed S :=
    (hf.mono (Icc_subset_Icc_left hu.1)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have hS_bdd : BddBelow S := bddBelow_Icc.mono (sep_subset _ _)
  have hv_mem : sInf S ∈ S := hS_closed.csInf_mem hex hS_bdd
  dsimp only
  rw [hv_eq]
  have huv_ne : sInf S ≠ u := fun h ↦ by
    have h1 := hv_mem.2; rw [h] at h1; exact hfu (by linarith)
  exact ⟨lt_of_le_of_ne hv_mem.1.1 huv_ne.symm, ⟨hu.1.trans hv_mem.1.1, hv_mem.1.2⟩,
    hv_mem.2, fun x hx hlt hx_eq ↦ (notMem_of_lt_csInf hlt hS_bdd) ⟨hx, hx_eq⟩⟩

private noncomputable def altChainSeq (f : ℝ → ℝ) (b t₀ : ℝ) : ℕ → ℝ
  | 0 => t₀
  | k + 1 => nextAltNode f b (altChainSeq f b t₀ k)

private lemma exists_max_alt_chain_of_not_len_succ {f : ℝ → ℝ} {a b M s : ℝ} {n : ℕ}
    (hf : ContinuousOn f (Set.Icc a b)) (hM : 0 < M) (hs : s ∈ ({-1, 1} : Set ℝ))
    (ht₀_mem : sInf { x : ℝ | x ∈ Set.Icc a b ∧ |f x| = M } ∈
      { x : ℝ | x ∈ Set.Icc a b ∧ |f x| = M })
    (ht₀_eq : f (sInf { x : ℝ | x ∈ Set.Icc a b ∧ |f x| = M }) = s * M)
    (hno : ¬ ∃ (x : Fin (n + 1) → ℝ) (s' : ℝ), StrictMono x ∧ (∀ j, x j ∈ Set.Icc a b) ∧
      s' ∈ ({-1, 1} : Set ℝ) ∧ ∀ j, f (x j) = s' * (-1 : ℝ) ^ (j : ℕ) * M) :
    ∃ (m : ℕ) (t : Fin m → ℝ) (hm : 0 < m), m ≤ n ∧ StrictMono t ∧
      (∀ j, t j ∈ Set.Icc a b) ∧
      (∀ j : Fin m, f (t j) = s * (-1 : ℝ) ^ (j : ℕ) * M) ∧
      (∀ x ∈ Set.Icc a (t ⟨0, hm⟩), f x ≠ -(s * M)) ∧
      (∀ (j : Fin m) (hj : (j : ℕ) + 1 < m), ∀ x ∈ Set.Icc (t j) (t ⟨j.val + 1, hj⟩),
        x < t ⟨j.val + 1, hj⟩ → f x ≠ -(f (t j))) ∧
      (∀ x ∈ Set.Icc (t ⟨m - 1, Nat.sub_lt hm one_pos⟩) b,
        f x ≠ -(f (t ⟨m - 1, Nat.sub_lt hm one_pos⟩))) := by
  classical
  let S₀ : Set ℝ := { x : ℝ | x ∈ Set.Icc a b ∧ |f x| = M }
  let t₀ : ℝ := sInf S₀
  let seq : ℕ → ℝ := altChainSeq f b t₀
  let P : ℕ → Prop := fun k ↦ ¬ ∃ x ∈ Set.Icc (seq k) b, f x = -f (seq k)
  have hprefix : ∀ K : ℕ, (∀ k < K, ¬ P k) →
      (∀ j ≤ K, seq j ∈ Set.Icc a b ∧ f (seq j) = s * (-1 : ℝ) ^ j * M) ∧
      (∀ j < K, seq j < seq (j + 1) ∧
        ∀ x ∈ Set.Icc (seq j) b, x < seq (j + 1) → f x ≠ -f (seq j)) := by
    intro K hK
    have hmem_val : ∀ j ≤ K, seq j ∈ Set.Icc a b ∧ f (seq j) = s * (-1 : ℝ) ^ j * M := by
      intro j hj
      induction j with
      | zero =>
          refine ⟨ht₀_mem.1, ?_⟩
          simp only [seq, altChainSeq, pow_zero, mul_one, t₀, S₀]
          exact ht₀_eq
      | succ k ihk =>
          obtain ⟨hk_mem, hk_val⟩ := ihk (Nat.le_of_succ_le hj)
          have hk_ne : f (seq k) ≠ 0 := by
            rw [hk_val]
            refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))) hM.ne'
            rcases hs with rfl | rfl <;> norm_num
          have hex : ∃ x ∈ Set.Icc (seq k) b, f x = -f (seq k) := not_not.mp (hK k hj)
          have hsp := nextAltNode_spec hf hk_mem hk_ne hex
          refine ⟨hsp.2.1, ?_⟩
          change f (nextAltNode f b (seq k)) = s * (-1 : ℝ) ^ (k + 1) * M
          rw [hsp.2.2.1, hk_val, pow_succ]; ring
    refine ⟨hmem_val, fun j hj ↦ ?_⟩
    obtain ⟨hj_mem, hj_val⟩ := hmem_val j hj.le
    have hj_ne : f (seq j) ≠ 0 := by
      rw [hj_val]
      refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))) hM.ne'
      rcases hs with rfl | rfl <;> norm_num
    have hex : ∃ x ∈ Set.Icc (seq j) b, f x = -f (seq j) := not_not.mp (hK j hj)
    have hsp := nextAltNode_spec hf hj_mem hj_ne hex
    exact ⟨hsp.1, hsp.2.2.2⟩
  have hex_P : ∃ k < n, P k := by
    by_contra hall
    push Not at hall
    obtain ⟨hmem_val, hstep⟩ := hprefix n hall
    refine hno ⟨fun j : Fin (n + 1) ↦ seq j.val, s, ?_,
      fun j ↦ (hmem_val j.val (Nat.lt_succ_iff.mp j.isLt)).1, hs,
      fun j ↦ (hmem_val j.val (Nat.lt_succ_iff.mp j.isLt)).2⟩
    refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ (hstep j.val j.isLt).1
  let k_last : ℕ := Nat.find hex_P
  have hk_spec : k_last < n ∧ P k_last := Nat.find_spec hex_P
  have hk_min : ∀ j < k_last, ¬ P j := fun j hj ↦ by
    by_contra hPj
    exact Nat.find_min hex_P hj ⟨hj.trans hk_spec.1, hPj⟩
  obtain ⟨hmem_val, hstep⟩ := hprefix k_last hk_min
  let m : ℕ := k_last + 1
  have hm_pos : 0 < m := Nat.succ_pos k_last
  let t : Fin m → ℝ := fun j ↦ seq j.val
  have ht_mono : StrictMono t := by
    rcases eq_or_ne k_last 0 with hk0 | hk0
    · intro i j hij
      have hi0 : i.val = 0 := by omega
      have hj0 : j.val = 0 := by omega
      exact False.elim (lt_irrefl i (Fin.ext (hi0.trans hj0.symm) ▸ hij))
    · refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
      exact (hstep j.val (Nat.lt_of_lt_of_le j.isLt (by omega))).1
  have hS₀_bdd : BddBelow S₀ := bddBelow_Icc.mono (sep_subset _ _)
  have ht₀_no_opp : ∀ x ∈ Set.Icc a (t ⟨0, hm_pos⟩), f x ≠ -(s * M) := by
    intro x hx
    change x ∈ Set.Icc a t₀ at hx
    rcases eq_or_lt_of_le hx.2 with hxt₀ | hlt
    · have h1 : f x = s * M := by simpa [t₀, S₀, hxt₀] using ht₀_eq
      intro h2
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      exact (mul_ne_zero hs0 hM.ne') (by linarith)
    · have hx_not : x ∉ S₀ := notMem_of_lt_csInf hlt hS₀_bdd
      have hx_le_b : x ≤ b := hx.2.trans ht₀_mem.1.2
      intro hfx
      refine hx_not ⟨⟨hx.1, hx_le_b⟩, ?_⟩
      rw [hfx, abs_neg, abs_mul]
      rcases hs with rfl | rfl <;> simp [abs_of_pos hM]
  have hmid_no_opp : ∀ (j : Fin m) (hj : (j : ℕ) + 1 < m),
      ∀ x ∈ Set.Icc (t j) (t ⟨j.val + 1, hj⟩), x < t ⟨j.val + 1, hj⟩ → f x ≠ -(f (t j)) := by
    intro j hj x hx hlt
    exact (hstep j.val (by omega)).2 x ⟨hx.1, hx.2.trans (hmem_val (j.val + 1) (by omega)).1.2⟩ hlt
  have hlast_no_opp : ∀ x ∈ Set.Icc (t ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩) b,
      f x ≠ -(f (t ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩)) := by
    intro x hx hfx
    exact hk_spec.2 ⟨x, by simpa [t, m] using hx, by simpa [t, m] using hfx⟩
  refine ⟨m, t, hm_pos, hk_spec.1, ht_mono, fun j ↦ (hmem_val j.val (Nat.lt_succ_iff.mp j.isLt)).1,
    fun j ↦ (hmem_val j.val (Nat.lt_succ_iff.mp j.isLt)).2, ht₀_no_opp, hmid_no_opp, ?_⟩
  exact hlast_no_opp

private lemma prod_sub_sign_on_subinterval {m : ℕ} (hm : 0 < m) (j : Fin m)
    {r : Fin (m - 1) → ℝ} (hr : Monotone r) {x : ℝ}
    (hlo : ∀ h : 0 < (j : ℕ), r ⟨j.val - 1, by omega⟩ ≤ x)
    (hhi : ∀ h : (j : ℕ) + 1 < m, x ≤ r ⟨j.val, by omega⟩) {s : ℝ} (hs : s * s = 1) :
    0 ≤ s * (-1 : ℝ) ^ (j : ℕ) *
        (C (s * (-1 : ℝ) ^ (m - 1)) * ∏ k : Fin (m - 1), (X - C (r k))).eval x ∧
      ((∀ k : Fin (m - 1), x ≠ r k) →
        0 < s * (-1 : ℝ) ^ (j : ℕ) *
          (C (s * (-1 : ℝ) ^ (m - 1)) * ∏ k : Fin (m - 1), (X - C (r k))).eval x) := by
  let fac : Fin (m - 1) → ℝ := fun k ↦ if (j : ℕ) ≤ (k : ℕ) then r k - x else x - r k
  have hfac_nn : ∀ k : Fin (m - 1), 0 ≤ fac k := by
    intro k
    dsimp [fac]
    split_ifs with hjk
    · have hjm : (j : ℕ) + 1 < m := by omega
      have hle : r ⟨j.val, by omega⟩ ≤ r k := hr (Fin.le_def.mpr hjk)
      linarith [hhi hjm]
    · have hj0 : 0 < (j : ℕ) := by omega
      have hjk' : (k : ℕ) ≤ j.val - 1 := by omega
      have hle : r k ≤ r ⟨j.val - 1, by omega⟩ := hr (Fin.le_def.mpr hjk')
      linarith [hlo hj0]
  have hfac_pos : (∀ k : Fin (m - 1), x ≠ r k) → ∀ k : Fin (m - 1), 0 < fac k := by
    intro hne k
    refine lt_of_le_of_ne (hfac_nn k) ?_
    dsimp [fac]
    split_ifs <;> exact Ne.symm (sub_ne_zero.mpr (by intro h; exact hne k (by linarith)))
  have hdecomp : ∀ k : Fin (m - 1),
      x - r k = (if (j : ℕ) ≤ (k : ℕ) then (-1 : ℝ) else 1) * fac k := by
    intro k; dsimp [fac]; split_ifs <;> ring
  have hprod_eq : ∏ k : Fin (m - 1), (x - r k) =
      (∏ k : Fin (m - 1), (if (j : ℕ) ≤ (k : ℕ) then (-1 : ℝ) else 1)) *
        ∏ k : Fin (m - 1), fac k := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ hdecomp k
  have hsign : (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (m - 1) *
      (∏ k : Fin (m - 1), (if (j : ℕ) ≤ (k : ℕ) then (-1 : ℝ) else 1)) = 1 := by
    by_cases hj_top : (j : ℕ) = m - 1
    · have h1 : ∏ k : Fin (m - 1), (if (j : ℕ) ≤ (k : ℕ) then (-1 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun k _ ↦ ite_eq_right (fun h ↦ False.elim (by have := k.isLt; omega))
      rw [h1, mul_one, hj_top, ← pow_add, ← two_mul, pow_mul]; norm_num
    · have hj_lt : (j : ℕ) < m - 1 := by omega
      let j' : Fin (m - 1) := ⟨j.val, hj_lt⟩
      have hite : ∀ k : Fin (m - 1),
          (if (j : ℕ) ≤ (k : ℕ) then (-1 : ℝ) else 1) =
            if k ∈ Finset.Ici j' then (-1 : ℝ) else 1 := fun k ↦ by
        simp [j', Finset.mem_Ici, Fin.le_def]
      rw [Finset.prod_congr rfl (fun k _ ↦ hite k), Finset.prod_ite, Finset.prod_const_one,
        mul_one, Finset.prod_const]
      have hcard : (Finset.univ.filter (· ∈ Finset.Ici j')).card = m - 1 - j.val := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Fin.card_Ici]
      rw [hcard, ← pow_add, ← pow_add]
      have hexp : j.val + (m - 1) + (m - 1 - j.val) = 2 * (m - 1) := by omega
      rw [hexp, pow_mul]; norm_num
  have hval : s * (-1 : ℝ) ^ (j : ℕ) *
      (C (s * (-1 : ℝ) ^ (m - 1)) * ∏ k : Fin (m - 1), (X - C (r k))).eval x =
      ∏ k : Fin (m - 1), fac k := by
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [hprod_eq]
    calc s * (-1 : ℝ) ^ (j : ℕ) * (s * (-1 : ℝ) ^ (m - 1) *
          ((∏ k : Fin (m - 1), if (j : ℕ) ≤ (k : ℕ) then (-1 : ℝ) else 1) *
            ∏ k : Fin (m - 1), fac k))
        = (s * s) * ((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (m - 1) *
            (∏ k : Fin (m - 1), if (j : ℕ) ≤ (k : ℕ) then (-1 : ℝ) else 1)) *
            ∏ k : Fin (m - 1), fac k := by ring
      _ = ∏ k : Fin (m - 1), fac k := by rw [hs, hsign, one_mul, one_mul]
  rw [hval]
  exact ⟨Finset.prod_nonneg fun k _ ↦ hfac_nn k,
    fun hne ↦ Finset.prod_pos fun k _ ↦ hfac_pos hne k⟩

/-- **Borel–Chebyshev alternation theorem (necessity)**:
if `w` is continuous and non-negative on `[a, b]` (`a < b`) and nonzero at least at `n + 1`
points of `[a, b]`, then any weighted Chebyshev polynomial `p` of degree `n` has an alternating
set of `n + 1` nodes `a ≤ x 0 < x 1 < ... < x n ≤ b` with
`w (x j) * p.eval (x j) = s * (-1)^j * weightedSupNorm w (Set.Icc a b) p` for some `s ∈ {-1, 1}`. -/
theorem exists_alternating_of_isWeightedChebyshev {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) (hw_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w x) {n : ℕ}
    (hz : ∃ z : Fin (n + 1) → ℝ, Function.Injective z ∧ ∀ j, z j ∈ Set.Icc a b ∧ w (z j) ≠ 0)
    {p : ℝ[X]} (hp_cheb : IsWeightedChebyshev w (Set.Icc a b) n p) :
    ∃ (x : Fin (n + 1) → ℝ) (s : ℝ), StrictMono x ∧ (∀ j, x j ∈ Set.Icc a b) ∧
      s ∈ ({-1, 1} : Set ℝ) ∧
      ∀ j : Fin (n + 1), w (x j) * p.eval (x j) =
        s * (-1 : ℝ) ^ (j : ℕ) * weightedSupNorm w (Set.Icc a b) p := by
  classical
  obtain ⟨hp, hpdeg, hmin⟩ := hp_cheb
  rcases eq_or_ne n 0 with rfl | hn_ne
  · have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hp hpdeg
    obtain ⟨x₀, hx₀, hmax⟩ := exists_mem_weightedSupNorm_eq isCompact_Icc (nonempty_Icc.mpr hab.le)
      hw p
    have hw_nn : 0 ≤ w x₀ * p.eval x₀ := by simpa [hp1] using hw_nonneg x₀ hx₀
    refine ⟨fun _ ↦ x₀, 1,
      fun i j hij ↦ False.elim (by
        have := i.isLt; have := j.isLt; have : (i : ℕ) < (j : ℕ) := hij; omega),
      fun _ ↦ hx₀, Or.inr rfl, fun j ↦ ?_⟩
    simp only [Fin.val_eq_zero, pow_zero, mul_one, one_mul, hmax, abs_of_nonneg hw_nn]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
    by_contra hno
    let f : ℝ → ℝ := fun x ↦ w x * p.eval x
    set M : ℝ := weightedSupNorm w (Set.Icc a b) p
    have hf_cont : ContinuousOn f (Set.Icc a b) :=
      hw.mul p.continuousOn
    obtain ⟨z, hz_inj, hz_spec⟩ := hz
    have hM_pos : 0 < M := weightedSupNorm_pos_of_inj isCompact_Icc hw hp.ne_zero hpdeg.le hz_inj
      (fun j ↦ (hz_spec j).1) (fun j ↦ (hz_spec j).2)
    have hf_le : ∀ x ∈ Set.Icc a b, |f x| ≤ M :=
      fun x hx ↦ le_weightedSupNorm_of_continuousOn isCompact_Icc hw p hx
    obtain ⟨x_init, hx_init, hmax_init⟩ :=
      exists_mem_weightedSupNorm_eq isCompact_Icc (nonempty_Icc.mpr hab.le) hw p
    let S₀ : Set ℝ := { x : ℝ | x ∈ Set.Icc a b ∧ |f x| = M }
    have hS₀_closed : IsClosed S₀ :=
      hf_cont.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hS₀_bdd : BddBelow S₀ := bddBelow_Icc.mono (sep_subset _ _)
    have ht₀_mem : sInf S₀ ∈ S₀ := hS₀_closed.csInf_mem ⟨x_init, hx_init, hmax_init.symm⟩ hS₀_bdd
    let s : ℝ := if f (sInf S₀) = M then 1 else -1
    have hs_mem : s ∈ ({-1, 1} : Set ℝ) := by dsimp [s]; split_ifs <;> simp
    have hs_sq : s * s = 1 := by simp only [s]; split_ifs <;> norm_num
    have hs_abs : |s| = 1 := by simp only [s]; split_ifs <;> norm_num
    have hs_ne : s ≠ 0 := by simp only [s]; split_ifs <;> norm_num
    have ht₀_eq : f (sInf S₀) = s * M := by
      dsimp [s]
      split_ifs with h
      · simp [h]
      · rcases abs_eq hM_pos.le |>.mp ht₀_mem.2 with h1 | hm1
        · exact False.elim (h h1)
        · simp [hm1]
    obtain ⟨m, t, hm_pos, hm_le, ht_mono, ht_mem, ht_val, ht₀_no_opp, hmid_no_opp,
      hlast_no_opp⟩ := exists_max_alt_chain_of_not_len_succ hf_cont hM_pos hs_mem ht₀_mem ht₀_eq hno
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hm_sub : m' + 1 - 1 = m' := Nat.succ_sub_one m'
    have hroot_step : ∀ k : Fin m',
        ∃ t' r : ℝ, t k.castSucc ≤ t' ∧ t' < r ∧ r < t k.succ ∧
          f r = 0 ∧ ∀ x ∈ Set.Icc t' (t k.succ), t' < x → f x ≠ f (t k.castSucc) := by
      intro k
      let idx0 : Fin (m' + 1) := k.castSucc
      let idx1 : Fin (m' + 1) := k.succ
      have ht01 : t idx0 ≤ t idx1 := ht_mono.monotone (Fin.castSucc_le_succ k)
      let U : Set ℝ := { x : ℝ | x ∈ Set.Icc (t idx0) (t idx1) ∧ f x = f (t idx0) }
      have hU_ne : U.Nonempty := ⟨t idx0, ⟨le_rfl, ht01⟩, rfl⟩
      have hU_closed : IsClosed U := by
        have hg := hf_cont.mono (Icc_subset_Icc (ht_mem idx0).1 (ht_mem idx1).2)
        exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hU_bdd : BddAbove U := bddAbove_Icc.mono (sep_subset _ _)
      let t' : ℝ := sSup U
      have ht'_mem : t' ∈ U := hU_closed.csSup_mem hU_ne hU_bdd
      have ht1_val : f (t idx1) = -f (t idx0) := by
        have hidx0 : (idx0 : ℕ) = k.val := rfl
        have hidx1 : (idx1 : ℕ) = k.val + 1 := rfl
        rw [ht_val idx1, ht_val idx0, hidx1, hidx0, pow_succ]; ring
      have hft0_ne : f (t idx0) ≠ 0 := by
        rw [ht_val idx0]
        exact mul_ne_zero (mul_ne_zero hs_ne (pow_ne_zero _ (by norm_num))) hM_pos.ne'
      have ht'_lt : t' < t idx1 := lt_of_le_of_ne ht'_mem.1.2 fun h ↦ by
        have h1 := ht'_mem.2; rw [h, ht1_val] at h1; exact hft0_ne (by linarith)
      have hmul_neg : f t' * f (t idx1) < 0 := by
        rw [ht'_mem.2, ht1_val]
        nlinarith [sq_pos_of_ne_zero hft0_ne]
      have hsub_Icc : Set.Icc t' (t idx1) ⊆ Set.Icc a b :=
        Icc_subset_Icc ((ht_mem idx0).1.trans ht'_mem.1.1) (ht_mem idx1).2
      obtain ⟨r, hr_mem, hr_eq⟩ := exists_cont_root_Ioo_of_mul_neg ht'_lt (hf_cont.mono hsub_Icc)
        hmul_neg
      refine ⟨t', r, ht'_mem.1.1, hr_mem.1, hr_mem.2, hr_eq, fun x hx hlt hfx ↦ ?_⟩
      exact (notMem_of_csSup_lt hlt hU_bdd) ⟨⟨ht'_mem.1.1.trans hx.1, hx.2⟩, hfx⟩
    let t' : Fin m' → ℝ := fun k ↦ (hroot_step k).choose
    let r : Fin m' → ℝ := fun k ↦ (hroot_step k).choose_spec.choose
    have hr_spec : ∀ k : Fin m',
        t k.castSucc ≤ t' k ∧ t' k < r k ∧ r k < t k.succ ∧
          f (r k) = 0 ∧ ∀ x ∈ Set.Icc (t' k) (t k.succ), t' k < x → f x ≠ f (t k.castSucc) :=
      fun k ↦ (hroot_step k).choose_spec.choose_spec
    have hr_mono : StrictMono r := fun i j hij ↦
      lt_of_lt_of_le (hr_spec i).2.2.1
        (le_trans (ht_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))
          (le_trans (hr_spec j).1 (hr_spec j).2.1.le))
    let lo : Fin (m' + 1) → ℝ := fun j ↦ if h : 0 < (j : ℕ) then r ⟨j.val - 1, by omega⟩ else a
    let hi : Fin (m' + 1) → ℝ := fun j ↦ if h : (j : ℕ) < m' then r ⟨j.val, h⟩ else b
    have hlo_pos : ∀ j : Fin (m' + 1), ∀ h : 0 < (j : ℕ), lo j = r ⟨j.val - 1, by omega⟩ :=
      fun j h ↦ by dsimp only [lo]; simp [h]
    have hlo_zero : ∀ j : Fin (m' + 1), ¬ 0 < (j : ℕ) → lo j = a :=
      fun j h ↦ by dsimp only [lo]; simp [h]
    have hhi_lt : ∀ j : Fin (m' + 1), ∀ h : (j : ℕ) < m', hi j = r ⟨j.val, h⟩ :=
      fun j h ↦ by dsimp only [hi]; simp [h]
    have hhi_top : ∀ j : Fin (m' + 1), ¬ (j : ℕ) < m' → hi j = b :=
      fun j h ↦ by dsimp only [hi]; simp [h]
    have hlo_le_hi : ∀ j : Fin (m' + 1), lo j ≤ hi j := fun j ↦ by
      by_cases h1 : 0 < (j : ℕ) <;> by_cases h2 : (j : ℕ) < m'
      · rw [hlo_pos j h1, hhi_lt j h2]
        exact hr_mono.monotone (Fin.le_def.mpr (Nat.sub_le j.val 1))
      · rw [hlo_pos j h1, hhi_top j h2]
        exact (hr_spec ⟨j.val - 1, by omega⟩).2.2.1.le.trans (ht_mem _).2
      · rw [hlo_zero j h1, hhi_lt j h2]
        exact (ht_mem ⟨j.val, by omega⟩).1.trans
          ((hr_spec ⟨j.val, h2⟩).1.trans (hr_spec ⟨j.val, h2⟩).2.1.le)
      · rw [hlo_zero j h1, hhi_top j h2]
        exact hab.le
    have hJ_sub : ∀ j : Fin (m' + 1), Set.Icc (lo j) (hi j) ⊆ Set.Icc a b := fun j ↦ by
      refine Icc_subset_Icc ?_ ?_
      · by_cases h1 : 0 < (j : ℕ)
        · rw [hlo_pos j h1]
          exact (ht_mem ⟨j.val - 1, by omega⟩).1.trans
            ((hr_spec ⟨j.val - 1, by omega⟩).1.trans (hr_spec ⟨j.val - 1, by omega⟩).2.1.le)
        · rw [hlo_zero j h1]
      · by_cases h2 : (j : ℕ) < m'
        · rw [hhi_lt j h2]
          exact (hr_spec ⟨j.val, h2⟩).2.2.1.le.trans (ht_mem _).2
        · rw [hhi_top j h2]
    have hcover : ∀ x ∈ Set.Icc a b, ∃ j : Fin (m' + 1), x ∈ Set.Icc (lo j) (hi j) := by
      intro x hx
      let Sx : Finset (Fin (m' + 1)) := Finset.univ.filter fun j : Fin (m' + 1) ↦ lo j ≤ x
      have h0_le : lo 0 ≤ x := (hlo_zero 0 (Nat.not_lt_zero 0)) ▸ hx.1
      have h0_mem : (0 : Fin (m' + 1)) ∈ Sx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_le⟩
      let j : Fin (m' + 1) := Sx.max' ⟨0, h0_mem⟩
      have hj_lo : lo j ≤ x := (Finset.mem_filter.mp (Sx.max'_mem _)).2
      refine ⟨j, hj_lo, ?_⟩
      by_cases hjm : (j : ℕ) < m'
      · let j' : Fin (m' + 1) := ⟨j.val + 1, by omega⟩
        have hj_lt : j < j' := Fin.lt_def.mpr (Nat.lt_succ_self _)
        have hj'_not : j' ∉ Sx := fun hmem ↦ (Sx.le_max' j' hmem).not_gt hj_lt
        have hx_lt : x < lo j' := not_le.mp fun hle ↦
          hj'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        have hlo' : lo j' = r ⟨j.val, hjm⟩ := hlo_pos j' (by simp [j'])
        have hhi' : hi j = r ⟨j.val, hjm⟩ := hhi_lt j hjm
        exact (hlo'.trans hhi'.symm ▸ hx_lt).le
      · exact (hhi_top j hjm) ▸ hx.2
    have hno_opp_J : ∀ (j : Fin (m' + 1)) (x : ℝ), x ∈ Set.Icc (lo j) (hi j) →
        f x ≠ -(s * (-1 : ℝ) ^ (j : ℕ) * M) := by
      intro j x hx
      rw [← ht_val j]
      rcases le_or_gt x (t j) with hxle | hxgt
      · by_cases hj0 : (j : ℕ) = 0
        · obtain rfl : j = 0 := Fin.ext hj0
          rw [ht_val 0]
          simpa using ht₀_no_opp x ⟨(hJ_sub 0 hx).1, hxle⟩
        · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
          let k : Fin m' := ⟨j.val - 1, by omega⟩
          have hk_succ : k.succ = j := Fin.ext (by simp [k]; omega)
          have hk_cast : (k.castSucc : Fin (m' + 1)).val = j.val - 1 := rfl
          have hlo_eq : lo j = r k := hlo_pos j hj_pos
          have ht'_lt : t' k < x := lt_of_lt_of_le (hr_spec k).2.1 (hlo_eq ▸ hx.1)
          have hfx_ne : f x ≠ f (t k.castSucc) :=
            (hr_spec k).2.2.2.2 x ⟨ht'_lt.le, hk_succ ▸ hxle⟩ ht'_lt
          have heq : f (t k.castSucc) = -(f (t j)) := by
            rw [ht_val k.castSucc, ht_val j]
            change s * (-1 : ℝ) ^ k.val * M = -(s * (-1 : ℝ) ^ (j : ℕ) * M)
            rw [show (j : ℕ) = k.val + 1 by simp [k]; omega, pow_succ]; ring
          exact heq ▸ hfx_ne
      · by_cases hjm : (j : ℕ) < m'
        · let k : Fin m' := ⟨j.val, hjm⟩
          have hk_cast : k.castSucc = j := Fin.ext rfl
          have hk_succ_lt : (j : ℕ) + 1 < m' + 1 := by omega
          have hhi_eq : hi j = r k := hhi_lt j hjm
          have hx_lt : x < t k.succ := lt_of_le_of_lt (hhi_eq ▸ hx.2) (hr_spec k).2.2.1
          exact hmid_no_opp j hk_succ_lt x ⟨hxgt.le, hx_lt.le⟩ hx_lt
        · have hj_eq : j = ⟨m', Nat.lt_succ_self m'⟩ :=
            Fin.ext (le_antisymm (Nat.lt_succ_iff.mp j.isLt) (not_lt.mp hjm))
          obtain rfl : j = ⟨m', Nat.lt_succ_self m'⟩ := hj_eq
          have hhi_eq : hi ⟨m', Nat.lt_succ_self m'⟩ = b := hhi_top _ (lt_irrefl m')
          have hm_last : (⟨m'.succ - 1, Nat.sub_lt hm_pos one_pos⟩ : Fin m'.succ) =
              ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext rfl
          exact (hm_last ▸ hlast_no_opp) x ⟨hxgt.le, hhi_eq ▸ hx.2⟩
    let q : ℝ[X] := C (s * (-1 : ℝ) ^ m') * ∏ k : Fin m', (X - C (r k))
    have hq_deg : q.natDegree < n := by
      have hc_ne : s * (-1 : ℝ) ^ m' ≠ 0 := mul_ne_zero hs_ne (pow_ne_zero _ (by norm_num))
      have hprod_mon : (∏ k : Fin m', (X - C (r k))).Monic :=
        monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (r k)
      have hprod_deg : (∏ k : Fin m', (X - C (r k))).natDegree = m' := by
        rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (r k)]
        simp
      rw [natDegree_mul (C_ne_zero.mpr hc_ne) hprod_mon.ne_zero, natDegree_C, zero_add, hprod_deg]
      omega
    let M_q : ℝ := weightedSupNorm w (Set.Icc a b) q
    have hmargin : ∀ j : Fin (m' + 1), ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
        ∀ x ∈ Set.Icc (lo j) (hi j),
          -M + δ ≤ s * (-1 : ℝ) ^ (j : ℕ) * f x ∧
          0 ≤ s * (-1 : ℝ) ^ (j : ℕ) * (w x * q.eval x) ∧
          (s * (-1 : ℝ) ^ (j : ℕ) * (w x * q.eval x) ≤ 0 →
            s * (-1 : ℝ) ^ (j : ℕ) * f x ≤ M - η) := by
      intro j
      let J : Set ℝ := Set.Icc (lo j) (hi j)
      have hJ_comp : IsCompact J := isCompact_Icc
      have hJ_ne : J.Nonempty := nonempty_Icc.mpr (hlo_le_hi j)
      let g : ℝ → ℝ := fun x ↦ s * (-1 : ℝ) ^ (j : ℕ) * f x
      let h : ℝ → ℝ := fun x ↦ s * (-1 : ℝ) ^ (j : ℕ) * (w x * q.eval x)
      have hg_cont : ContinuousOn g J :=
        continuousOn_const.mul (hf_cont.mono (hJ_sub j))
      have hh_cont : ContinuousOn h J :=
        continuousOn_const.mul ((hw.mono (hJ_sub j)).mul q.continuousOn)
      obtain ⟨x_min, hx_min, hxg_min⟩ := hJ_comp.exists_isMinOn hJ_ne hg_cont
      have hg_abs_le : ∀ x ∈ J, |g x| ≤ M := fun x hx ↦ by
        rw [abs_mul, abs_mul, hs_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul]
        exact hf_le x (hJ_sub j hx)
      have hmin_ge : -M ≤ g x_min := neg_le_of_abs_le (hg_abs_le x_min hx_min)
      have hmin_ne : g x_min ≠ -M := fun heq ↦ by
        refine hno_opp_J j x_min hx_min ?_
        calc f x_min = (s * s) * (((-1 : ℝ) ^ (j : ℕ)) * ((-1 : ℝ) ^ (j : ℕ))) * f x_min := by
                rw [hs_sq, ← pow_add, ← two_mul, pow_mul]; norm_num
          _ = s * (-1 : ℝ) ^ (j : ℕ) * g x_min := by dsimp [g]; ring
          _ = -(s * (-1 : ℝ) ^ (j : ℕ) * M) := by rw [heq]; ring
      let δ : ℝ := g x_min + M
      have hδ_pos : 0 < δ := lt_of_le_of_ne (by linarith) (fun h ↦ hmin_ne (by linarith))
      have hsign_q : ∀ x ∈ J, 0 ≤ s * (-1 : ℝ) ^ (j : ℕ) * q.eval x ∧
          ((∀ k : Fin m', x ≠ r k) → 0 < s * (-1 : ℝ) ^ (j : ℕ) * q.eval x) := fun x hx ↦ by
        refine prod_sub_sign_on_subinterval hm_pos j hr_mono.monotone (fun h1 ↦ ?_)
          (fun h2 ↦ ?_) hs_sq
        · exact (hlo_pos j h1) ▸ hx.1
        · exact (hhi_lt j (Nat.lt_of_succ_lt_succ h2)) ▸ hx.2
      have hh_nn : ∀ x ∈ J, 0 ≤ h x := fun x hx ↦ by
        have hmul : h x = w x * (s * (-1 : ℝ) ^ (j : ℕ) * q.eval x) := by dsimp [h]; ring
        rw [hmul]
        exact mul_nonneg (hw_nonneg x (hJ_sub j hx)) (hsign_q x hx).1
      have hh_pos_of_M : ∀ x ∈ J, g x = M → 0 < h x := fun x hx hgx ↦ by
        have hfx_eq : f x = s * (-1 : ℝ) ^ (j : ℕ) * M := by
          calc f x = (s * s) * (((-1 : ℝ) ^ (j : ℕ)) * ((-1 : ℝ) ^ (j : ℕ))) * f x := by
                  rw [hs_sq, ← pow_add, ← two_mul, pow_mul]; norm_num
            _ = s * (-1 : ℝ) ^ (j : ℕ) * g x := by dsimp [g]; ring
            _ = s * (-1 : ℝ) ^ (j : ℕ) * M := by rw [hgx]
        have hfx_ne : f x ≠ 0 := by
          rw [hfx_eq]
          exact mul_ne_zero (mul_ne_zero hs_ne (pow_ne_zero _ (by norm_num))) hM_pos.ne'
        have hw_pos : 0 < w x := lt_of_le_of_ne (hw_nonneg x (hJ_sub j hx)) fun hw0 ↦
          hfx_ne (by dsimp [f]; rw [← hw0, zero_mul])
        have hne_r : ∀ k : Fin m', x ≠ r k := fun k heq ↦
          hfx_ne (heq ▸ (hr_spec k).2.2.2.1)
        have hmul : h x = w x * (s * (-1 : ℝ) ^ (j : ℕ) * q.eval x) := by dsimp [h]; ring
        rw [hmul]
        exact mul_pos hw_pos ((hsign_q x hx).2 hne_r)
      let K₀ : Set ℝ := { x : ℝ | x ∈ J ∧ h x ≤ 0 }
      obtain ⟨η, hη_pos, hmarg⟩ : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ J, h x ≤ 0 → g x ≤ M - η := by
        by_cases hK₀_ne : K₀.Nonempty
        · have hK₀_closed : IsClosed K₀ :=
            hh_cont.preimage_isClosed_of_isClosed hJ_comp.isClosed isClosed_Iic
          have hK₀_comp : IsCompact K₀ := hJ_comp.of_isClosed_subset hK₀_closed (sep_subset _ _)
          obtain ⟨x₀, hx₀_K, hx₀_max⟩ :=
            hK₀_comp.exists_isMaxOn hK₀_ne (hg_cont.mono (sep_subset _ _))
          have hgx₀_lt : g x₀ < M := lt_of_le_of_ne
            ((le_abs_self (g x₀)).trans (hg_abs_le x₀ hx₀_K.1))
            fun heq ↦ hx₀_K.2.not_gt (hh_pos_of_M x₀ hx₀_K.1 heq)
          refine ⟨M - g x₀, sub_pos.mpr hgx₀_lt, fun x hx hhx ↦ ?_⟩
          have hx_K : x ∈ K₀ := ⟨hx, hhx⟩
          have hgx_le : g x ≤ g x₀ := hx₀_max hx_K
          linarith
        · rw [Set.not_nonempty_iff_eq_empty] at hK₀_ne
          refine ⟨1, one_pos, fun x hx hhx ↦ False.elim ?_⟩
          have hx_K : x ∈ K₀ := ⟨hx, hhx⟩
          rw [hK₀_ne] at hx_K
          exact hx_K
      refine ⟨η, δ, hη_pos, hδ_pos, fun x hx ↦ ?_⟩
      have hgx_min : s * (-1 : ℝ) ^ (j : ℕ) * f x_min ≤ s * (-1 : ℝ) ^ (j : ℕ) * f x :=
        hxg_min hx
      exact ⟨by dsimp [δ]; linarith, hh_nn x hx, hmarg x hx⟩
    choose η δ hη_pos hδ_pos hspec_j using hmargin
    let ε_j : Fin (m' + 1) → ℝ := fun j ↦ min (η j / 2) (δ j / (2 * (M_q + 1)))
    have hε_j_pos : ∀ j : Fin (m' + 1), 0 < ε_j j := fun j ↦
      lt_min (half_pos (hη_pos j))
        (div_pos (hδ_pos j) (by linarith [weightedSupNorm_nonneg w (Set.Icc a b) q]))
    have huniv_ne : (Finset.univ : Finset (Fin (m' + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    let ε : ℝ := Finset.univ.inf' huniv_ne ε_j
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff huniv_ne).mpr fun j _ ↦ hε_j_pos j
    let p' : ℝ[X] := p - C ε * q
    have hp_deg_eq : p.degree = n := hpdeg ▸ degree_eq_natDegree hp.ne_zero
    have hdeg_lt : (C ε * q).degree < p.degree := by
      rcases eq_or_ne (C ε * q) 0 with h0 | hne
      · rw [h0, degree_zero, hp_deg_eq]; exact WithBot.bot_lt_coe _
      · rw [hp_deg_eq, degree_eq_natDegree hne, Nat.cast_lt]
        exact (natDegree_C_mul_le ε q).trans_lt hq_deg
    have hp'_mon : p'.Monic := hp.sub_of_left hdeg_lt
    have hq_nat_lt : (C ε * q).natDegree < p.natDegree := by
      rw [hpdeg]; exact (natDegree_C_mul_le ε q).trans_lt hq_deg
    have hp'_deg : p'.natDegree = n := by
      refine le_antisymm ?_ ?_
      · refine natDegree_le_of_degree_le ((degree_sub_le p (C ε * q)).trans ?_)
        exact max_le (hp_deg_eq ▸ le_rfl) (hp_deg_eq ▸ hdeg_lt.le)
      · have hle : p.natDegree ≤ max p'.natDegree (C ε * q).natDegree := by
          simpa [p'] using natDegree_add_le (p - C ε * q) (C ε * q)
        omega
    obtain ⟨x_star, hx_star, hmax_star⟩ :=
      exists_mem_weightedSupNorm_eq isCompact_Icc (nonempty_Icc.mpr hab.le) hw p'
    obtain ⟨j, hj⟩ := hcover x_star hx_star
    obtain ⟨hlo_g, hh_nn, hmarg_g⟩ := hspec_j j x_star hj
    have hε_le_η : ε ≤ η j / 2 := (Finset.inf'_le ε_j (Finset.mem_univ j)).trans (min_le_left _ _)
    have hε_le_δ : ε ≤ δ j / (2 * (M_q + 1)) :=
      (Finset.inf'_le ε_j (Finset.mem_univ j)).trans (min_le_right _ _)
    let g_val : ℝ := s * (-1 : ℝ) ^ (j : ℕ) * f x_star
    let h_val : ℝ := s * (-1 : ℝ) ^ (j : ℕ) * (w x_star * q.eval x_star)
    have hh_le_Mq : h_val ≤ M_q := by
      calc h_val ≤ |h_val| := le_abs_self _
        _ = |w x_star * q.eval x_star| := by
            rw [abs_mul, abs_mul, hs_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul]
        _ ≤ M_q := le_weightedSupNorm_of_continuousOn isCompact_Icc hw q hx_star
    have hu_eq : s * (-1 : ℝ) ^ (j : ℕ) * (w x_star * p'.eval x_star) = g_val - ε * h_val := by
      simp only [p', eval_sub, eval_mul, eval_C, g_val, h_val, f]; ring
    have hu_lower : -M < g_val - ε * h_val := by
      have hMq1 : 0 < M_q + 1 := by linarith [weightedSupNorm_nonneg w (Set.Icc a b) q]
      have hdiv_nn : 0 ≤ δ j / (2 * (M_q + 1)) :=
        div_nonneg (hδ_pos j).le (mul_nonneg (by norm_num) hMq1.le)
      have hmul_le : ε * h_val ≤ (δ j / (2 * (M_q + 1))) * (M_q + 1) :=
        mul_le_mul hε_le_δ (by linarith) hh_nn hdiv_nn
      have hhalf : (δ j / (2 * (M_q + 1))) * (M_q + 1) = δ j / 2 := by
        field_simp [hMq1.ne']
      have hδj := hδ_pos j
      linarith
    have hu_upper : g_val - ε * h_val < M := by
      have hηj := hη_pos j
      by_cases hh_pos : 0 < h_val
      · have hg_le : g_val ≤ M := by
          calc g_val ≤ |g_val| := le_abs_self _
            _ = |f x_star| := by
                rw [abs_mul, abs_mul, hs_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul]
            _ ≤ M := hf_le x_star hx_star
        nlinarith
      · have hh0 : h_val ≤ 0 := not_lt.mp hh_pos
        have hh_zero : h_val = 0 := le_antisymm hh0 hh_nn
        have hg_le : g_val ≤ M - η j := hmarg_g hh0
        rw [hh_zero, mul_zero, sub_zero]
        linarith
    have habs_lt : |w x_star * p'.eval x_star| < M := by
      have habs_eq : |g_val - ε * h_val| = |w x_star * p'.eval x_star| := by
        rw [← hu_eq, abs_mul, abs_mul, hs_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul]
      rw [← habs_eq, abs_lt]
      exact ⟨hu_lower, hu_upper⟩
    have hnorm_lt : weightedSupNorm w (Set.Icc a b) p' < M := hmax_star ▸ habs_lt
    have hle_min : M ≤ weightedSupNorm w (Set.Icc a b) p' :=
      hmin ▸ weightedChebyshevNorm_le hp'_mon hp'_deg
    linarith

/-- **Borel–Chebyshev alternation characterization on compact intervals `[a, b]`**:
for continuous non-negative `w` on `[a, b]` (`a < b`) with at least `n + 1` points where `w ≠ 0`,
a monic polynomial `p` of degree `n` is the unique weighted Chebyshev polynomial of degree `n`
if and only if there exist `n + 1` strictly increasing nodes `x j ∈ [a, b]` and `s ∈ {-1, 1}`
such that `w (x j) * p.eval (x j) = s * (-1)^j * weightedSupNorm w (Set.Icc a b) p`. -/
theorem isWeightedChebyshev_iff_alternating {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) (hw_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w x) {n : ℕ}
    (hz : ∃ z : Fin (n + 1) → ℝ, Function.Injective z ∧ ∀ j, z j ∈ Set.Icc a b ∧ w (z j) ≠ 0)
    {p : ℝ[X]} :
    IsWeightedChebyshev w (Set.Icc a b) n p ↔
      p.Monic ∧ p.natDegree = n ∧
        ∃ (x : Fin (n + 1) → ℝ) (s : ℝ), StrictMono x ∧ (∀ j, x j ∈ Set.Icc a b) ∧
          s ∈ ({-1, 1} : Set ℝ) ∧
          ∀ j : Fin (n + 1), w (x j) * p.eval (x j) =
            s * (-1 : ℝ) ^ (j : ℕ) * weightedSupNorm w (Set.Icc a b) p := by
  refine ⟨fun hp ↦ ⟨hp.1, hp.2.1, exists_alternating_of_isWeightedChebyshev hab hw hw_nonneg hz hp⟩,
    ?_⟩
  rintro ⟨hp, hpdeg, x, s, hx, hxK, hs, halt⟩
  exact isWeightedChebyshev_of_alternating isCompact_Icc hw hp hpdeg hx hxK
    (fun j ↦ hw_nonneg (x j) (hxK j)) hs halt

/-- All `n` roots of a weighted Chebyshev polynomial on `[a, b]` (with `w ≥ 0` continuous and
nonzero on at least `n + 1` points) are real, simple, and lie strictly in `(a, b)`. -/
theorem exists_roots_weightedChebyshev_Ioo {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) (hw_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w x) {n : ℕ}
    (hz : ∃ z : Fin (n + 1) → ℝ, Function.Injective z ∧ ∀ j, z j ∈ Set.Icc a b ∧ w (z j) ≠ 0)
    {p : ℝ[X]} (hp : IsWeightedChebyshev w (Set.Icc a b) n p) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ k, r k ∈ Set.Ioo a b) ∧ (∀ k, p.eval (r k) = 0) ∧
      (p = ∏ k : Fin n, (X - C (r k))) ∧ (∀ k, p.rootMultiplicity (r k) = 1) := by
  obtain ⟨x, s, hx, hxK, hs, halt⟩ :=
    exists_alternating_of_isWeightedChebyshev hab hw hw_nonneg hz hp
  obtain ⟨z, hz_inj, hz_spec⟩ := hz
  have hM_pos : 0 < weightedSupNorm w (Set.Icc a b) p :=
    weightedSupNorm_pos_of_inj isCompact_Icc hw hp.1.ne_zero hp.2.1.le hz_inj
      (fun j ↦ (hz_spec j).1) (fun j ↦ (hz_spec j).2)
  exact roots_of_alternating_Ioo hw_nonneg hp.1 hp.2.1 hx hxK hs hM_pos halt

/-- A weighted Chebyshev polynomial on `[a, b]` (with `w ≥ 0` continuous and nonzero at least at
`n + 1` points) has no roots outside the open interval `(a, b)`. -/
theorem weightedChebyshev_eval_ne_zero_outside_Ioo {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) (hw_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w x) {n : ℕ}
    (hz : ∃ z : Fin (n + 1) → ℝ, Function.Injective z ∧ ∀ j, z j ∈ Set.Icc a b ∧ w (z j) ≠ 0)
    {p : ℝ[X]} (hp : IsWeightedChebyshev w (Set.Icc a b) n p) {y : ℝ} (hy : y ∉ Set.Ioo a b) :
    p.eval y ≠ 0 := by
  obtain ⟨r, _, hr_Ioo, _, hp_eq, _⟩ :=
    exists_roots_weightedChebyshev_Ioo hab hw hw_nonneg hz hp
  rw [hp_eq, eval_prod, Finset.prod_ne_zero_iff]
  intro k _
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr (fun heq ↦ hy (heq ▸ hr_Ioo k))

end BorelEquioscillation

end Polynomial
