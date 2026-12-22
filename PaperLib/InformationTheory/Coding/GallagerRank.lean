module

public import PaperLib.InformationTheory.Coding.GallagerEnsemble
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Gallager Ensemble: Clarkson's Inequality and Asymptotic Rank Concentration

This module proves Clarkson's two-point binomial inequality for the even-degree generating
polynomial `evenPoly`, establishes the quantitative and asymptotic Richardson--Urbanke rank
concentration theorems for the $(\ell, r)$-biregular Gallager LDPC configuration-model ensemble
over $\mathbb{F}_2$ (full rank $m$ with high probability for odd $\ell \ge 3$ and rank $m - 1$
with high probability for even $\ell \ge 2$, whenever $\ell < r$), and provides concrete
non-vacuity and sharpness rank witnesses.

## Main declarations (`InformationTheory.GallagerEnsemble`)

- **Clarkson's inequality**: `clarkson_even_binom_le`.
- **Asymptotic rank concentration**: `eventually_prob_rank_lt_of_odd`,
  `eventually_prob_rank_lt_sub_one_of_even`, `scaledBalance`, `tendsto_prob_rank_eq_of_odd`,
  `tendsto_prob_rank_eq_sub_one_of_even`.
- **Concrete rank witnesses**: `rank_even_witness_eq_sub_one`, `rank_odd_witness_full`.

## References

* Benedikt Placke, Grace M. Sommers, Nikolas P. Breuckmann, Tibor Rakovszky, Vedika Khemani,
  *Expansion creates spin-glass order in finite-connectivity models: a rigorous and intuitive
  approach from the theory of LDPC codes*, arXiv:2507.13342 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function Filter
open scoped Matrix Topology Nat

namespace InformationTheory.GallagerEnsemble

/-! ### 1. Even-Subset Generating Function Bounds -/

section EvenPolyHelpers

private lemma sum_even_finsets (ℓ : ℕ) (x : ℝ) :
    ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).powerset.filter (fun s ↦ Even #s), x ^ #s =
      evenPoly ℓ x := by
  have hplus : ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).powerset, x ^ #s = (1 + x) ^ ℓ := by
    calc ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).powerset, x ^ #s
        = ∏ _i : Fin ℓ, (x + 1) := by
          simpa [Fintype.card_fin] using
            (Finset.prod_add (fun _ : Fin ℓ ↦ x) (fun _ : Fin ℓ ↦ (1 : ℝ)) Finset.univ).symm
      _ = (1 + x) ^ ℓ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_comm]
  have hminus : ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).powerset, (-x) ^ #s = (1 - x) ^ ℓ := by
    calc ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).powerset, (-x) ^ #s
        = ∏ _i : Fin ℓ, (-x + 1) := by
          simpa [Fintype.card_fin] using
            (Finset.prod_add (fun _ : Fin ℓ ↦ -x) (fun _ : Fin ℓ ↦ (1 : ℝ)) Finset.univ).symm
      _ = (1 - x) ^ ℓ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_eq_add_neg, add_comm]
  rw [evenPoly_def, ← hplus, ← hminus, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hev : Even #s
  · simp [hev, hev.neg_pow]
  · simp [hev, (Nat.not_even_iff_odd.mp hev).neg_pow]

private lemma evenPolyCoeff_mul_pow_le {n ℓ k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (evenPolyCoeff n ℓ k : ℝ) * x ^ k ≤ (evenPoly ℓ x) ^ n := by
  let E := (Finset.univ : Finset (Fin ℓ)).powerset.filter (fun s ↦ Even #s)
  let F := (Finset.univ : Finset (Fin n → Finset (Fin ℓ))).filter fun f ↦ ∀ v, f v ∈ E
  let Fk := F.filter fun f ↦ ∑ v : Fin n, #(f v) = k
  have hprod : (evenPoly ℓ x) ^ n = ∑ f ∈ F, x ^ (∑ v : Fin n, #(f v)) := by
    calc (evenPoly ℓ x) ^ n
        = ∏ _v : Fin n, ∑ s ∈ E, x ^ #s := by
          rw [← sum_even_finsets, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ f ∈ Fintype.piFinset (fun _ : Fin n ↦ E), ∏ v : Fin n, x ^ #(f v) :=
          Finset.prod_univ_sum (fun _ : Fin n ↦ E) (fun _ s ↦ x ^ #s)
      _ = ∑ f ∈ F, x ^ (∑ v : Fin n, #(f v)) := by
          have hFeq : Fintype.piFinset (fun _ : Fin n ↦ E) = F := by ext f; simp [F]
          rw [hFeq]
          exact Finset.sum_congr rfl fun f _ ↦ Finset.prod_pow_eq_pow_sum _ _ _
  have hcard : #Fk = evenPolyCoeff n ℓ k := by
    rw [evenPolyCoeff_def]
    refine Finset.card_bij
      (fun f _ ↦ Finset.univ.filter fun u : Fin (n * ℓ) ↦
        ((leftSocketEquiv n ℓ).symm u).2 ∈ f ((leftSocketEquiv n ℓ).symm u).1)
      ?_ ?_ ?_
    · intro f hf
      obtain ⟨hfF, hsum⟩ := Finset.mem_filter.mp hf
      have hfE : ∀ v, Even #(f v) := fun v ↦
        (Finset.mem_filter.mp ((Finset.mem_filter.mp hfF).2 v)).2
      rw [mem_evenSubsets_iff]
      refine ⟨?_, fun v ↦ ?_⟩
      · have htot : #(Finset.univ.filter fun u : Fin (n * ℓ) ↦
            ((leftSocketEquiv n ℓ).symm u).2 ∈ f ((leftSocketEquiv n ℓ).symm u).1) =
            ∑ v : Fin n, #(f v) := by
          calc _ = #(Finset.univ.filter fun p : Fin n × Fin ℓ ↦ p.2 ∈ f p.1) := by
                refine Finset.card_bij (fun u _ ↦ (leftSocketEquiv n ℓ).symm u)
                  (fun u hu ↦ Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
                  (fun _ _ _ _ hEq ↦ (leftSocketEquiv n ℓ).symm.injective hEq)
                  (fun p hp ↦ ⟨leftSocketEquiv n ℓ p,
                    Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hp).2⟩,
                    (leftSocketEquiv n ℓ).symm_apply_apply p⟩)
            _ = ∑ v : Fin n, #(f v) := by
                simp only [Finset.card_filter, Fintype.sum_prod_type]
                exact Finset.sum_congr rfl fun v _ ↦ by simp
        rw [htot, hsum]
      · convert hfE v using 2
        ext j; simp
    · intro f₁ _ f₂ _ hEq
      ext v j
      have := Finset.ext_iff.mp hEq (leftSocketEquiv n ℓ (v, j))
      simpa using this
    · intro A hA
      obtain ⟨hAcard, hApar⟩ := mem_evenSubsets_iff.mp hA
      let f : Fin n → Finset (Fin ℓ) :=
        fun v ↦ Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ A
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hApar v⟩⟩, ?_⟩, ?_⟩
      · have htot : ∑ v : Fin n, #(f v) = #A := by
          calc ∑ v : Fin n, #(f v)
              = #(Finset.univ.filter fun p : Fin n × Fin ℓ ↦ leftSocketEquiv n ℓ p ∈ A) := by
                simp only [f, Finset.card_filter, Fintype.sum_prod_type]
            _ = #A := by
                refine Finset.card_bij (fun p _ ↦ leftSocketEquiv n ℓ p)
                  (fun p hp ↦ (Finset.mem_filter.mp hp).2)
                  (fun _ _ _ _ hEq ↦ (leftSocketEquiv n ℓ).injective hEq)
                  (fun u hu ↦ ⟨(leftSocketEquiv n ℓ).symm u,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩,
                    (leftSocketEquiv n ℓ).apply_symm_apply u⟩)
        rw [htot, hAcard]
      · ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Prod.mk.eta,
          Equiv.apply_symm_apply]
  rw [hprod, ← hcard]
  calc (#Fk : ℝ) * x ^ k
      = ∑ _f ∈ Fk, x ^ k := by simp
    _ = ∑ f ∈ Fk, x ^ (∑ v : Fin n, #(f v)) :=
        Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
    _ ≤ ∑ f ∈ F, x ^ (∑ v : Fin n, #(f v)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ F)
          fun _ _ _ ↦ pow_nonneg hx _

private lemma evenPolyCoeff_eq_zero_of_odd {n ℓ k : ℕ} (hℓ : Odd ℓ) (hk : n * (ℓ - 1) < k) :
    evenPolyCoeff n ℓ k = 0 := by
  rw [evenPolyCoeff_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA
  obtain ⟨hAcard, hApar⟩ := mem_evenSubsets_iff.mp hA
  have hsum : ∑ v : Fin n, #(Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ A) =
      k := by
    calc ∑ v : Fin n, #(Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ A)
        = #(Finset.univ.filter fun p : Fin n × Fin ℓ ↦ leftSocketEquiv n ℓ p ∈ A) := by
          simp only [Finset.card_filter, Fintype.sum_prod_type]
      _ = #A := by
          refine Finset.card_bij (fun p _ ↦ leftSocketEquiv n ℓ p)
            (fun p hp ↦ (Finset.mem_filter.mp hp).2)
            (fun _ _ _ _ hEq ↦ (leftSocketEquiv n ℓ).injective hEq)
            (fun u hu ↦ ⟨(leftSocketEquiv n ℓ).symm u,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩,
              (leftSocketEquiv n ℓ).apply_symm_apply u⟩)
      _ = k := hAcard
  have hle : ∑ v : Fin n, #(Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ A) ≤
      n * (ℓ - 1) := by
    calc _ ≤ ∑ _v : Fin n, (ℓ - 1) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have h1 : #(Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ A) ≤ ℓ := by
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin ℓ)) _
          have hne : #(Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ A) ≠ ℓ :=
            fun heq ↦ (Nat.not_even_iff_odd.mpr hℓ) (heq ▸ hApar v)
          omega
      _ = n * (ℓ - 1) := by simp
  omega

private lemma evenPolyCoeff_symm_of_even {n ℓ k : ℕ} (hℓ : Even ℓ) (hk : k ≤ n * ℓ) :
    evenPolyCoeff n ℓ (n * ℓ - k) = evenPolyCoeff n ℓ k := by
  rw [evenPolyCoeff_def, evenPolyCoeff_def]
  have hpar_compl : ∀ (A : Finset (Fin (n * ℓ))) (v : Fin n),
      Even #(Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ A) →
      Even #(Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ Finset.univ \ A) := by
    intro A v hAv
    have hcomp : #(Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ A) +
        #(Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ Finset.univ \ A) = ℓ := by
      simpa [Finset.mem_sdiff] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
          (fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ A)
    rcases hℓ with ⟨a, ha⟩
    rcases hAv with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  refine Finset.card_bij (fun A _ ↦ Finset.univ \ A) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hcard, hApar⟩ := mem_evenSubsets_iff.mp hA
    rw [mem_evenSubsets_iff]
    refine ⟨?_, fun v ↦ hpar_compl A v (hApar v)⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard]
    omega
  · intro A₁ _ A₂ _ hEq
    ext u
    have := Finset.ext_iff.mp hEq u
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
    exact not_iff_not.mp this
  · intro B hB
    obtain ⟨hcard, hBpar⟩ := mem_evenSubsets_iff.mp hB
    refine ⟨Finset.univ \ B, ?_, by ext u; simp⟩
    rw [mem_evenSubsets_iff]
    refine ⟨?_, fun v ↦ hpar_compl B v (hBpar v)⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard]

private lemma evenPoly_le_exp_sq {ℓ : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    evenPoly ℓ x ≤ Real.exp ((2 : ℝ) ^ ℓ * x ^ 2) := by
  have h1 : evenPoly ℓ x ≤ 1 + (2 : ℝ) ^ ℓ * x ^ 2 := by
    rw [← sum_even_finsets]
    let E := (Finset.univ : Finset (Fin ℓ)).powerset.filter (fun s ↦ Even #s)
    have hmem0 : (∅ : Finset (Fin ℓ)) ∈ E := by simp [E]
    rw [← Finset.add_sum_erase _ _ hmem0, Finset.card_empty, pow_zero]
    gcongr
    calc ∑ s ∈ E.erase ∅, x ^ #s
        ≤ ∑ _s ∈ E.erase ∅, x ^ 2 := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hsne : s ≠ ∅ := (Finset.mem_erase.mp hs).1
          have hsev : Even #s := (Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).2
          have hpos : 0 < #s := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hsne)
          have h2 : 2 ≤ #s := by rcases hsev with ⟨k, hk⟩; omega
          exact pow_le_pow_of_le_one hx0 hx1 h2
      _ = (#(E.erase ∅) : ℝ) * x ^ 2 := by simp
      _ ≤ (2 : ℝ) ^ ℓ * x ^ 2 := by
          gcongr
          have hle : #(E.erase ∅) ≤ 2 ^ ℓ := by
            calc #(E.erase ∅) ≤ #((Finset.univ : Finset (Fin ℓ)).powerset) :=
                  Finset.card_le_card ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
              _ = 2 ^ ℓ := by simp
          exact_mod_cast hle
  exact h1.trans (by linarith [Real.add_one_le_exp ((2 : ℝ) ^ ℓ * x ^ 2)])

end EvenPolyHelpers

/-! ### 2. Clarkson's Two-Point Binomial Inequality -/

section Clarkson

private lemma clarkson_ratio_deriv {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x : ℝ ↦ ((1 + x ^ k) ^ (k + 1) + (1 - x ^ k) ^ (k + 1)) / (2 * (1 + x ^ (k + 1)) ^ k))
      ((2 * (k : ℝ) * ((k : ℝ) + 1) * t ^ (k - 1) * (1 + t ^ (k + 1)) ^ (k - 1) *
        ((1 + t ^ k) ^ k * (1 - t) - (1 - t ^ k) ^ k * (1 + t))) /
        (2 * (1 + t ^ (k + 1)) ^ k) ^ 2) t := by
  have hA : HasDerivAt (fun x : ℝ ↦ (1 + x ^ k) ^ (k + 1) + (1 - x ^ k) ^ (k + 1))
      (((k : ℝ) + 1) * (k : ℝ) * t ^ (k - 1) * ((1 + t ^ k) ^ k - (1 - t ^ k) ^ k)) t := by
    have h1 := ((hasDerivAt_pow k t).const_add 1).pow (k + 1)
    have h2 := ((hasDerivAt_pow k t).const_sub 1).pow (k + 1)
    convert h1.add h2 using 1
    simp only [Nat.add_sub_cancel]; push_cast; ring
  have hB : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x ^ (k + 1)) ^ k)
      (2 * (k : ℝ) * ((k : ℝ) + 1) * t ^ k * (1 + t ^ (k + 1)) ^ (k - 1)) t := by
    have h1 := (((hasDerivAt_pow (k + 1) t).const_add 1).pow k).const_mul 2
    convert h1 using 1
    simp only [Nat.add_sub_cancel]; push_cast; ring
  have hden_ne : 2 * (1 + t ^ (k + 1)) ^ k ≠ 0 := by
    have ht0 : 0 ≤ t := ht.1.le
    positivity
  convert hA.div hB hden_ne using 1
  congr 1
  have htk : t ^ k = t ^ (k - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hBpow : (1 + t ^ (k + 1)) ^ k = (1 + t ^ (k + 1)) ^ (k - 1) * (1 + t ^ (k + 1)) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have htk1 : t ^ (k + 1) = t ^ k * t := pow_succ t k
  rw [hBpow, htk1, pow_succ (1 + t ^ k), pow_succ (1 - t ^ k), htk]
  ring

private lemma clarkson_log_deriv {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x : ℝ ↦ (k : ℝ) * Real.log (1 + x ^ k) - (k : ℝ) * Real.log (1 - x ^ k) +
        Real.log (1 - x) - Real.log (1 + x))
      ((2 * t ^ (k - 1) / (1 - t ^ (2 * k))) *
        ((k : ℝ) ^ 2 - ∑ j ∈ Finset.range k, t ^ ((2 * j : ℤ) - (k - 1 : ℤ)))) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have htp1 : 0 < 1 + t := by linarith
  have htk1 : 0 < 1 - t ^ k := sub_pos.mpr (pow_lt_one₀ ht0.le ht.2 (by omega))
  have htkp1 : 0 < 1 + t ^ k := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * Real.log (1 + x ^ k))
      ((k : ℝ) * ((k : ℝ) * t ^ (k - 1) / (1 + t ^ k))) t :=
    (((hasDerivAt_pow k t).const_add 1).log htkp1.ne').const_mul (k : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * Real.log (1 - x ^ k))
      ((k : ℝ) * (-((k : ℝ) * t ^ (k - 1)) / (1 - t ^ k))) t :=
    (((hasDerivAt_pow k t).const_sub 1).log htk1.ne').const_mul (k : ℝ)
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - t)) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).log ht1.ne'
  have h4 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id t).const_add 1).log htp1.ne'
  convert ((h1.sub h2).add h3).sub h4 using 1
  have hgeom : (1 - t ^ 2) * ∑ j ∈ Finset.range k, (t ^ 2) ^ j = 1 - t ^ (2 * k) := by
    rw [mul_comm, ← neg_sub (t ^ 2), mul_neg, geom_sum_mul, neg_sub, ← pow_mul]
  have hsum_eq : t ^ (k - 1) * ∑ j ∈ Finset.range k, t ^ ((2 * j : ℤ) - (k - 1 : ℤ)) =
      ∑ j ∈ Finset.range k, (t ^ 2) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← zpow_natCast t (k - 1), ← zpow_add₀ ht0.ne', ← pow_mul, ← zpow_natCast]
    congr 1; omega
  have h1t2k : 1 - t ^ (2 * k) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ ht0.le ht.2 (by omega))).ne'
  have h1t2 : 1 - t ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ ht0.le ht.2 (by norm_num))).ne'
  have htk2 : 1 - t ^ (2 * k) = (1 + t ^ k) * (1 - t ^ k) := by rw [mul_comm 2 k, pow_mul]; ring
  have ht2 : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
  have hpart1 : (k : ℝ) * ((k : ℝ) * t ^ (k - 1) / (1 + t ^ k)) -
      (k : ℝ) * (-((k : ℝ) * t ^ (k - 1)) / (1 - t ^ k)) =
      2 * (k : ℝ) ^ 2 * t ^ (k - 1) / (1 - t ^ (2 * k)) := by
    rw [htk2]; field_simp [htkp1.ne', htk1.ne']; ring
  have hpart2 : (-1 : ℝ) / (1 - t) - 1 / (1 + t) = -2 / (1 - t ^ 2) := by
    rw [ht2]; field_simp [ht1.ne', htp1.ne']; ring
  have hpart3 : (2 : ℝ) / (1 - t ^ 2) =
      (2 * t ^ (k - 1) / (1 - t ^ (2 * k))) *
        ∑ j ∈ Finset.range k, t ^ ((2 * j : ℤ) - (k - 1 : ℤ)) := by
    rw [div_mul_eq_mul_div, mul_assoc 2, hsum_eq, div_eq_div_iff h1t2 h1t2k, ← hgeom]
    ring
  calc (2 * t ^ (k - 1) / (1 - t ^ (2 * k))) *
        ((k : ℝ) ^ 2 - ∑ j ∈ Finset.range k, t ^ ((2 * j : ℤ) - (k - 1 : ℤ)))
      = 2 * (k : ℝ) ^ 2 * t ^ (k - 1) / (1 - t ^ (2 * k)) -
        (2 * t ^ (k - 1) / (1 - t ^ (2 * k))) *
          ∑ j ∈ Finset.range k, t ^ ((2 * j : ℤ) - (k - 1 : ℤ)) := by ring
    _ = 2 * (k : ℝ) ^ 2 * t ^ (k - 1) / (1 - t ^ (2 * k)) + (-2 / (1 - t ^ 2)) := by
        rw [← hpart3]; ring
    _ = ((k : ℝ) * ((k : ℝ) * t ^ (k - 1) / (1 + t ^ k)) -
          (k : ℝ) * (-((k : ℝ) * t ^ (k - 1)) / (1 - t ^ k))) +
          ((-1) / (1 - t) - 1 / (1 + t)) := by rw [hpart1, hpart2]
    _ = _ := by ring

private lemma clarkson_symm_sum_anti {k : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hc₂ : c₂ ≤ 1) :
    ∑ j ∈ Finset.range k, c₂ ^ ((2 * j : ℤ) - (k - 1 : ℤ)) ≤
      ∑ j ∈ Finset.range k, c₁ ^ ((2 * j : ℤ) - (k - 1 : ℤ)) := by
  have hsym : ∀ t : ℝ,
      2 * ∑ j ∈ Finset.range k, t ^ ((2 * j : ℤ) - (k - 1 : ℤ)) =
        ∑ j ∈ Finset.range k,
          (t ^ ((2 * j : ℤ) - (k - 1 : ℤ)) + t ^ (-((2 * j : ℤ) - (k - 1 : ℤ)))) := by
    intro t
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    congr 1; omega
  have hpair : ∀ e : ℤ, c₂ ^ e + c₂ ^ (-e) ≤ c₁ ^ e + c₁ ^ (-e) := by
    intro e
    let a := e.natAbs
    have ha_eq : ∀ t : ℝ, t ^ e + t ^ (-e) = t ^ a + (t ^ a)⁻¹ := by
      intro t
      rcases Int.natAbs_eq e with he | he
      · rw [he, zpow_natCast, zpow_neg, zpow_natCast]
      · have he' : -e = (a : ℤ) := by omega
        rw [add_comm, he', zpow_natCast, show e = -(a : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [ha_eq c₂, ha_eq c₁]
    have ht₁ : 0 < c₁ ^ a := pow_pos hc₁ a
    have ht₁₂ : c₁ ^ a ≤ c₂ ^ a := pow_le_pow_left₀ hc₁.le hc₁₂ a
    have ht₂ : c₂ ^ a ≤ 1 := pow_le_one₀ (hc₁.trans_le hc₁₂).le hc₂
    have ht₂_pos : 0 < c₂ ^ a := lt_of_lt_of_le ht₁ ht₁₂
    have hdiff : (c₂ ^ a + (c₂ ^ a)⁻¹) - (c₁ ^ a + (c₁ ^ a)⁻¹) =
        (c₂ ^ a - c₁ ^ a) * (c₁ ^ a * c₂ ^ a - 1) / (c₁ ^ a * c₂ ^ a) := by
      field_simp [ht₁.ne', ht₂_pos.ne']; ring
    have hnonpos : (c₂ ^ a - c₁ ^ a) * (c₁ ^ a * c₂ ^ a - 1) / (c₁ ^ a * c₂ ^ a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith))
        (mul_pos ht₁ ht₂_pos).le
    linarith
  have h2 := Finset.sum_le_sum (s := Finset.range k) fun j _ ↦
    hpair ((2 * j : ℤ) - (k - 1 : ℤ))
  rw [← hsym c₂, ← hsym c₁] at h2
  linarith

private lemma clarkson_unit_interval {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((1 + u ^ k) ^ (k + 1) + (1 - u ^ k) ^ (k + 1)) / (2 * (1 + u ^ (k + 1)) ^ k) ≤ 1 := by
  by_cases hk1 : k = 1
  · subst hk1
    have hden : (0 : ℝ) < 2 * (1 + u ^ (1 + 1)) ^ 1 := by positivity
    rw [div_le_one hden]; ring_nf; linarith
  by_contra hgt
  push Not at hgt
  let h : ℝ → ℝ := fun t ↦
    ((1 + t ^ k) ^ (k + 1) + (1 - t ^ k) ^ (k + 1)) / (2 * (1 + t ^ (k + 1)) ^ k)
  have hcont : ContinuousOn h (Set.Icc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1
    positivity
  obtain ⟨um, hum_mem, hum_max⟩ := isCompact_Icc.exists_isMaxOn ⟨u, hu0, hu1⟩ hcont
  have hh0 : h 0 = 1 := by simp [h, show k ≠ 0 by omega]
  have hh1 : h 1 = 1 := by
    simp only [h, one_pow, sub_self, zero_pow (Nat.succ_ne_zero k), add_zero]
    have h2 : (1 + 1 : ℝ) = 2 := by norm_num
    rw [h2, pow_succ']; field_simp
  have hum_gt : 1 < h um := lt_of_lt_of_le hgt (hum_max ⟨hu0, hu1⟩)
  have hum_pos : 0 < um := lt_of_le_of_ne hum_mem.1 fun h0 ↦ by rw [← h0, hh0] at hum_gt; linarith
  have hum_lt1 : um < 1 := lt_of_le_of_ne hum_mem.2 fun h1 ↦ by rw [h1, hh1] at hum_gt; linarith
  let N : ℝ → ℝ := fun t ↦ (1 + t ^ k) ^ k * (1 - t) - (1 - t ^ k) ^ k * (1 + t)
  let h' : ℝ → ℝ := fun t ↦
    (2 * (k : ℝ) * ((k : ℝ) + 1) * t ^ (k - 1) * (1 + t ^ (k + 1)) ^ (k - 1) * N t) /
      (2 * (1 + t ^ (k + 1)) ^ k) ^ 2
  obtain ⟨a, ha_mem, ha_eq⟩ := exists_hasDerivAt_eq_slope h h' hum_pos
    (hcont.mono (Set.Icc_subset_Icc_right hum_mem.2))
    (fun t ht ↦ clarkson_ratio_deriv hk ⟨ht.1, ht.2.trans hum_lt1⟩)
  obtain ⟨b, hb_mem, hb_eq⟩ := exists_hasDerivAt_eq_slope h h' hum_lt1
    (hcont.mono (Set.Icc_subset_Icc_left hum_mem.1))
    (fun t ht ↦ clarkson_ratio_deriv hk ⟨hum_pos.trans ht.1, ht.2⟩)
  have ha_pos_deriv : 0 < h' a := by rw [ha_eq, hh0]; exact div_pos (by linarith) (by linarith)
  have hb_neg_deriv : h' b < 0 := by
    rw [hb_eq, hh1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hsign : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (0 < h' t → 0 < N t) ∧ (h' t < 0 → N t < 0) := by
    intro t ht
    have hfac : 0 < 2 * (k : ℝ) * ((k : ℝ) + 1) * t ^ (k - 1) * (1 + t ^ (k + 1)) ^ (k - 1) /
        (2 * (1 + t ^ (k + 1)) ^ k) ^ 2 := by
      have ht0 : 0 < t := ht.1
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      positivity
    have heq : h' t = (2 * (k : ℝ) * ((k : ℝ) + 1) * t ^ (k - 1) * (1 + t ^ (k + 1)) ^ (k - 1) /
        (2 * (1 + t ^ (k + 1)) ^ k) ^ 2) * N t := by simp only [h']; ring
    rw [heq]
    exact ⟨fun hp ↦ by nlinarith, fun hn ↦ by nlinarith⟩
  have hNa : 0 < N a := (hsign a ⟨ha_mem.1, ha_mem.2.trans hum_lt1⟩).1 ha_pos_deriv
  have hNb : N b < 0 := (hsign b ⟨hum_pos.trans hb_mem.1, hb_mem.2⟩).2 hb_neg_deriv
  let R : ℝ → ℝ := fun t ↦
    (k : ℝ) * Real.log (1 + t ^ k) - (k : ℝ) * Real.log (1 - t ^ k) +
      Real.log (1 - t) - Real.log (1 + t)
  have hR_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      R t = Real.log ((1 + t ^ k) ^ k * (1 - t)) - Real.log ((1 - t ^ k) ^ k * (1 + t)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have htk1 : 0 < 1 - t ^ k := sub_pos.mpr (pow_lt_one₀ ht0.le ht.2 (by omega))
    have htp1 : 0 < 1 + t := by linarith
    have htkp1 : 0 < 1 + t ^ k := by positivity
    rw [Real.log_mul (pow_pos htkp1 k).ne' ht1.ne', Real.log_mul (pow_pos htk1 k).ne' htp1.ne',
      Real.log_pow, Real.log_pow]
    simp only [R]; ring
  have hRa : 0 < R a := by
    have haI : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_mem.1, ha_mem.2.trans hum_lt1⟩
    rw [hR_eq a haI, sub_pos]
    have hpos : 0 < (1 - a ^ k) ^ k * (1 + a) :=
      mul_pos (pow_pos (sub_pos.mpr (pow_lt_one₀ haI.1.le haI.2 (by omega))) k)
        (by linarith [haI.1])
    exact Real.log_lt_log hpos (by simp only [N] at hNa; linarith)
  have hRb : R b < 0 := by
    have hbI : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨hum_pos.trans hb_mem.1, hb_mem.2⟩
    rw [hR_eq b hbI, sub_neg]
    have hpos : 0 < (1 + b ^ k) ^ k * (1 - b) :=
      mul_pos (pow_pos (by linarith [pow_nonneg hbI.1.le k]) k) (sub_pos.mpr hbI.2)
    exact Real.log_lt_log hpos (by simp only [N] at hNb; linarith)
  have hR0 : R 0 = 0 := by simp [R, show k ≠ 0 by omega]
  let g : ℝ → ℝ := fun t ↦
    (k : ℝ) ^ 2 - ∑ j ∈ Finset.range k, t ^ ((2 * j : ℤ) - (k - 1 : ℤ))
  let R' : ℝ → ℝ := fun t ↦ (2 * t ^ (k - 1) / (1 - t ^ (2 * k))) * g t
  have hR_cont : ContinuousOn R (Set.Icc 0 b) := by
    have hlt1 : ∀ t ∈ Set.Icc (0 : ℝ) b, t < 1 := fun t ht ↦ lt_of_le_of_lt ht.2 hb_mem.2
    have h1c : ContinuousOn (fun t : ℝ ↦ (k : ℝ) * Real.log (1 + t ^ k)) (Set.Icc 0 b) :=
      (ContinuousOn.log (by fun_prop) fun t (ht : t ∈ Set.Icc (0 : ℝ) b) ↦ by
        have := ht.1; positivity).const_mul (k : ℝ)
    have h2c : ContinuousOn (fun t : ℝ ↦ (k : ℝ) * Real.log (1 - t ^ k)) (Set.Icc 0 b) :=
      (ContinuousOn.log (by fun_prop) fun t (ht : t ∈ Set.Icc (0 : ℝ) b) ↦
        (sub_pos.mpr (pow_lt_one₀ ht.1 (hlt1 t ht) (by omega))).ne').const_mul (k : ℝ)
    have h3c : ContinuousOn (fun t : ℝ ↦ Real.log (1 - t)) (Set.Icc 0 b) :=
      ContinuousOn.log (by fun_prop) fun t (ht : t ∈ Set.Icc (0 : ℝ) b) ↦
        (sub_pos.mpr (hlt1 t ht)).ne'
    have h4c : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Set.Icc 0 b) :=
      ContinuousOn.log (by fun_prop) fun t (ht : t ∈ Set.Icc (0 : ℝ) b) ↦ by linarith [ht.1]
    exact ((h1c.sub h2c).add h3c).sub h4c
  have hab : a < b := lt_trans ha_mem.2 hb_mem.1
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope R R' ha_mem.1
    (hR_cont.mono (Set.Icc_subset_Icc_right hab.le))
    (fun t ht ↦ clarkson_log_deriv hk ⟨ht.1, ht.2.trans (ha_mem.2.trans hum_lt1)⟩)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope R R' hab
    (hR_cont.mono (Set.Icc_subset_Icc_left ha_mem.1.le))
    (fun t ht ↦ clarkson_log_deriv hk ⟨ha_mem.1.trans ht.1, ht.2.trans hb_mem.2⟩)
  have hc₁_pos : 0 < R' c₁ := by
    rw [hc₁_eq, hR0]; exact div_pos (by linarith) (by linarith [ha_mem.1])
  have hc₂_neg : R' c₂ < 0 := by
    rw [hc₂_eq]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hg_pos : 0 < g c₁ := by
    have hfac : 0 < 2 * c₁ ^ (k - 1) / (1 - c₁ ^ (2 * k)) := by
      have hc₁0 : 0 < c₁ := hc₁_mem.1
      have hc₁1 : c₁ < 1 := hc₁_mem.2.trans (ha_mem.2.trans hum_lt1)
      have hden : 0 < 1 - c₁ ^ (2 * k) := sub_pos.mpr (pow_lt_one₀ hc₁0.le hc₁1 (by omega))
      positivity
    simp only [R'] at hc₁_pos; nlinarith
  have hg_neg : g c₂ < 0 := by
    have hfac : 0 < 2 * c₂ ^ (k - 1) / (1 - c₂ ^ (2 * k)) := by
      have hc₂0 : 0 < c₂ := ha_mem.1.trans hc₂_mem.1
      have hc₂1 : c₂ < 1 := hc₂_mem.2.trans hb_mem.2
      have hden : 0 < 1 - c₂ ^ (2 * k) := sub_pos.mpr (pow_lt_one₀ hc₂0.le hc₂1 (by omega))
      positivity
    simp only [R'] at hc₂_neg; nlinarith
  have hS := clarkson_symm_sum_anti (k := k) hc₁_mem.1 (hc₁_mem.2.trans hc₂_mem.1).le
    (hc₂_mem.2.trans hb_mem.2).le
  simp only [g] at hg_pos hg_neg
  linarith

/-- **Clarkson's two-point binomial inequality**: for every `ℓ ≥ 2` and `x ≥ 0`,
`((1 + x)^ℓ + (1 - x)^ℓ) / 2 ≤ (1 + x^(ℓ / (ℓ - 1)))^(ℓ - 1)`. -/
theorem clarkson_even_binom_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {x : ℝ} (hx : 0 ≤ x) :
    evenPoly ℓ x ≤ (1 + x ^ ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) ^ (ℓ - 1) := by
  let k : ℕ := ℓ - 1
  have hk : 1 ≤ k := by omega
  have hℓk : ℓ = k + 1 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp : (ℓ : ℝ) / ((ℓ : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
    rw [hℓk]; push_cast; ring
  have hunit : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      evenPoly ℓ y ≤ (1 + y ^ ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) ^ (ℓ - 1) := by
    intro y hy0 hy1
    let u : ℝ := y ^ ((k : ℝ)⁻¹)
    have hu0 : 0 ≤ u := Real.rpow_nonneg hy0 _
    have hu1 : u ≤ 1 := Real.rpow_le_one hy0 hy1 (by positivity)
    have huk : u ^ k = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
    have huk1 : u ^ (k + 1) = y ^ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) := by
      rw [hexp, ← Real.rpow_natCast, ← Real.rpow_mul hy0, inv_mul_eq_div]
    have hcl := clarkson_unit_interval hk hu0 hu1
    have hden_pos : 0 < 2 * (1 + u ^ (k + 1)) ^ k := by positivity
    rw [div_le_one hden_pos] at hcl
    rw [evenPoly_def, ← huk1, show ℓ - 1 = k from rfl, ← huk, hℓk]
    linarith
  rcases le_or_gt x 1 with hx1 | hx1
  · exact hunit x hx hx1
  · let y : ℝ := x⁻¹
    have hx_pos : 0 < x := lt_trans zero_lt_one hx1
    have hy0 : 0 ≤ y := inv_nonneg.mpr hx_pos.le
    have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ hx1.le
    have hy_bd := hunit y hy0 hy1
    have h1mx : (1 - x) ^ ℓ ≤ (x - 1) ^ ℓ := by
      rcases Nat.even_or_odd ℓ with hev | hodd
      · rw [show (1 - x) = -(x - 1) by ring, hev.neg_pow]
      · have hneg : (1 - x) ^ ℓ ≤ 0 := by
          rw [show (1 - x) = -(x - 1) by ring, hodd.neg_pow]
          exact neg_nonpos.mpr (pow_nonneg (by linarith) ℓ)
        exact hneg.trans (pow_nonneg (by linarith) ℓ)
    have hlhs : evenPoly ℓ x / x ^ ℓ ≤ evenPoly ℓ y := by
      rw [evenPoly_def, evenPoly_def]
      have hdiv : ((1 + x) ^ ℓ + (x - 1) ^ ℓ) / 2 / x ^ ℓ =
          ((1 + y) ^ ℓ + (1 - y) ^ ℓ) / 2 := by
        have h1 : (1 + x) / x = 1 + y := by simp only [y]; field_simp [hx_pos.ne']; ring
        have h2 : (x - 1) / x = 1 - y := by simp only [y]; field_simp [hx_pos.ne']
        rw [div_div, mul_comm 2, ← div_div, add_div, ← div_pow, ← div_pow, h1, h2]
      rw [← hdiv]
      gcongr
    have hrhs : (1 + y ^ ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) ^ (ℓ - 1) * x ^ ℓ =
        (1 + x ^ ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) ^ (ℓ - 1) := by
      have hxpow : x ^ ℓ = (x ^ ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) ^ (ℓ - 1) := by
        have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le,
          Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one, div_mul_cancel₀ _ (by linarith)]
      rw [hxpow, ← mul_pow]
      congr 1
      rw [add_mul, one_mul, Real.inv_rpow hx_pos.le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hx_pos _).ne', add_comm]
    have hmul := mul_le_mul_of_nonneg_right (hlhs.trans hy_bd) (pow_pos hx_pos ℓ).le
    rw [div_mul_cancel₀ _ (pow_pos hx_pos ℓ).ne', hrhs] at hmul
    exact hmul

end Clarkson

/-! ### 3. Richardson--Urbanke Rank Concentration -/

section RankConcentration

private lemma card_hammingNorm_eq_choose (m w : ℕ) :
    #(Finset.univ.filter fun y : Fin m → ZMod 2 ↦ hammingNorm y = w) = m.choose w := by
  have hz2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  calc #(Finset.univ.filter fun y : Fin m → ZMod 2 ↦ hammingNorm y = w)
      = #((Finset.univ : Finset (Fin m)).powersetCard w) := by
        refine Finset.card_bij (fun y _ ↦ Finset.univ.filter fun c : Fin m ↦ y c ≠ 0)
          (fun y hy ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            (Finset.mem_filter.mp hy).2⟩)
          ?_ ?_
        · intro y₁ _ y₂ _ hEq
          ext c
          have hiff : y₁ c ≠ 0 ↔ y₂ c ≠ 0 := by
            have := Finset.ext_iff.mp hEq c; simpa using this
          rcases hz2 (y₁ c) with h1 | h1 <;> rcases hz2 (y₂ c) with h2 | h2 <;> simp_all
        · intro s hs
          refine ⟨fun c ↦ if c ∈ s then 1 else 0, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hsupp :
                (Finset.univ.filter fun c : Fin m ↦ (if c ∈ s then (1 : ZMod 2) else 0) ≠ 0) =
                  s := by ext c; simp
            rw [hammingNorm, hsupp]
            exact (Finset.mem_powersetCard.mp hs).2
          · ext c; simp
    _ = m.choose w := by simp

private lemma union_bound_rank_lt {n m ℓ r : ℕ} (h : n * ℓ = m * r) :
    prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ (parityCheckMatrix h π).rank < m) ≤
      ∑ w ∈ Finset.Icc 1 m, (m.choose w : ℝ) *
        ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) := by
  have h1 : prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ (parityCheckMatrix h π).rank < m) ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → ZMod 2 ↦ y ≠ 0),
        prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ y ᵥ* parityCheckMatrix h π = 0) := by
    refine (prob_mono fun π hπ ↦ ?_).trans (prob_exists_le_sum _ _)
    obtain ⟨y, hy0, hyH⟩ := (rank_lt_iff_exists_vecMul_eq_zero _).mp hπ
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩, hyH⟩
  refine h1.trans_eq ?_
  have hfib : Finset.univ.filter (fun y : Fin m → ZMod 2 ↦ y ≠ 0) =
      (Finset.Icc 1 m).biUnion fun w ↦
        Finset.univ.filter fun y : Fin m → ZMod 2 ↦ hammingNorm y = w := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · intro hy0
      have hle : hammingNorm y ≤ m := by
        rw [hammingNorm]
        exact (Finset.card_filter_le _ _).trans (by simp)
      exact ⟨hammingNorm y, ⟨hammingNorm_pos_iff.mpr hy0, hle⟩, rfl⟩
    · rintro ⟨w, ⟨hw1, _⟩, hEq⟩
      exact hammingNorm_pos_iff.mp (by omega)
  rw [hfib, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    calc ∑ y ∈ Finset.univ.filter (fun y : Fin m → ZMod 2 ↦ hammingNorm y = w),
            prob (fun π ↦ y ᵥ* parityCheckMatrix h π = 0)
        = ∑ _y ∈ Finset.univ.filter (fun y : Fin m → ZMod 2 ↦ hammingNorm y = w),
            ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [prob_vecMul_parityCheckMatrix_eq_zero h y, (Finset.mem_filter.mp hy).2]
      _ = (m.choose w : ℝ) * ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_hammingNorm_eq_choose m w]
  · intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

private lemma union_bound_rank_lt_sub_one {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (hℓ : Even ℓ) (hm : 0 < m) :
    prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ (parityCheckMatrix h π).rank < m - 1) ≤
      ∑ w ∈ Finset.Icc 1 (m - 1), (m.choose w : ℝ) *
        ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) := by
  have hz2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have h1 : prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ (parityCheckMatrix h π).rank < m - 1) ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → ZMod 2 ↦ y ≠ 0 ∧ y ≠ fun _ ↦ 1),
        prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ y ᵥ* parityCheckMatrix h π = 0) := by
    refine (prob_mono fun π hπ ↦ ?_).trans (prob_exists_le_sum _ _)
    obtain ⟨y, hy0, hy1, hyH⟩ := (rank_lt_sub_one_iff_exists_vecMul_eq_zero _ hm
      (vecMul_one_parityCheckMatrix_of_even h π hℓ)).mp hπ
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0, hy1⟩, hyH⟩
  refine h1.trans_eq ?_
  have hfib : Finset.univ.filter (fun y : Fin m → ZMod 2 ↦ y ≠ 0 ∧ y ≠ fun _ ↦ 1) =
      (Finset.Icc 1 (m - 1)).biUnion fun w ↦
        Finset.univ.filter fun y : Fin m → ZMod 2 ↦ hammingNorm y = w := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hy0, hy1⟩
      have hpos : 1 ≤ hammingNorm y := hammingNorm_pos_iff.mpr hy0
      have hle : hammingNorm y ≤ m := by
        rw [hammingNorm]
        exact (Finset.card_filter_le _ _).trans (by simp)
      have hne_m : hammingNorm y ≠ m := by
        intro heq
        apply hy1
        have hfull : Finset.univ.filter (fun c : Fin m ↦ y c ≠ 0) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [hammingNorm] using heq)
        ext c
        have hc_mem : c ∈ Finset.univ.filter (fun c : Fin m ↦ y c ≠ 0) := by
          rw [hfull]; exact Finset.mem_univ c
        have hne : y c ≠ 0 := (Finset.mem_filter.mp hc_mem).2
        rcases hz2 (y c) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      exact ⟨hammingNorm y, ⟨hpos, by omega⟩, rfl⟩
    · rintro ⟨w, ⟨hw1, hwm⟩, hEq⟩
      refine ⟨hammingNorm_pos_iff.mp (by omega), fun h1 ↦ ?_⟩
      have hnorm : hammingNorm (fun _ : Fin m ↦ (1 : ZMod 2)) = m := by simp [hammingNorm]
      rw [h1, hnorm] at hEq
      omega
  rw [hfib, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    calc ∑ y ∈ Finset.univ.filter (fun y : Fin m → ZMod 2 ↦ hammingNorm y = w),
            prob (fun π ↦ y ᵥ* parityCheckMatrix h π = 0)
        = ∑ _y ∈ Finset.univ.filter (fun y : Fin m → ZMod 2 ↦ hammingNorm y = w),
            ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [prob_vecMul_parityCheckMatrix_eq_zero h y, (Finset.mem_filter.mp hy).2]
      _ = (m.choose w : ℝ) * ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_hammingNorm_eq_choose m w]
  · intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

private lemma rank_term_small_le {n m ℓ r w : ℕ} (h : n * ℓ = m * r)
    (hℓ : 2 ≤ ℓ) (hℓr : ℓ < r) (hw1 : 1 ≤ w) (hwm : w ≤ m) :
    (m.choose w : ℝ) * ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) ≤
      (Real.exp (1 + (r : ℝ) * (2 : ℝ) ^ ℓ / (ℓ : ℝ)) *
        ((w : ℝ) / (m : ℝ)) ^ ((r : ℝ) / 2 - 1)) ^ w := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hw1 hwm)
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : ℝ := Real.sqrt ((w : ℝ) / (m : ℝ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (div_pos hw_pos hm_pos)
  have hx_le1 : x ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hm_pos).mpr (Nat.cast_le.mpr hwm))
  have hcoeff : (evenPolyCoeff n ℓ (r * w) : ℝ) ≤
      Real.exp ((n : ℝ) * (2 : ℝ) ^ ℓ * x ^ 2) / x ^ (r * w) := by
    rw [le_div_iff₀ (pow_pos hx_pos _)]
    calc (evenPolyCoeff n ℓ (r * w) : ℝ) * x ^ (r * w)
        ≤ (evenPoly ℓ x) ^ n := evenPolyCoeff_mul_pow_le hx_pos.le
      _ ≤ (Real.exp ((2 : ℝ) ^ ℓ * x ^ 2)) ^ n := by
          have hev_nn : 0 ≤ evenPoly ℓ x := by
            rw [← sum_even_finsets]
            exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg hx_pos.le _
          exact pow_le_pow_left₀ hev_nn (evenPoly_le_exp_sq hx_pos.le hx_le1) n
      _ = Real.exp ((n : ℝ) * (2 : ℝ) ^ ℓ * x ^ 2) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
  have hbal : (n : ℝ) * (ℓ : ℝ) = (m : ℝ) * (r : ℝ) := by exact_mod_cast h
  have hexp_arg : (n : ℝ) * (2 : ℝ) ^ ℓ * x ^ 2 = ((r : ℝ) * (2 : ℝ) ^ ℓ / (ℓ : ℝ)) * (w : ℝ) := by
    rw [Real.sq_sqrt (div_nonneg hw_pos.le hm_pos.le)]
    field_simp [hm_pos.ne', hℓ_pos.ne']
    nlinarith
  have hch_up : (m.choose w : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (w : ℝ)) ^ w :=
    choose_le_exp_mul_div_pow hw1
  have hch_dn : ((m : ℝ) / (w : ℝ)) ^ (r * w) ≤ ((m * r).choose (r * w) : ℝ) := by
    have h1 := div_pow_le_choose (N := m * r) (k := r * w) (by nlinarith) (by nlinarith)
    convert h1 using 2
    push_cast; field_simp [hr_pos.ne', hw_pos.ne']
  have hch_dn_pos : 0 < ((m : ℝ) / (w : ℝ)) ^ (r * w) := by positivity
  have hcomb : (m.choose w : ℝ) * ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) ≤
      (Real.exp 1 * (m : ℝ) / (w : ℝ)) ^ w *
        (Real.exp (((r : ℝ) * (2 : ℝ) ^ ℓ / (ℓ : ℝ)) * (w : ℝ)) / x ^ (r * w) /
          ((m : ℝ) / (w : ℝ)) ^ (r * w)) := by
    rw [hexp_arg] at hcoeff
    refine mul_le_mul hch_up
      (div_le_div₀ (by positivity) hcoeff hch_dn_pos hch_dn) (by positivity) (by positivity)
  refine hcomb.trans_eq ?_
  have hwm_pos : 0 < (w : ℝ) / (m : ℝ) := div_pos hw_pos hm_pos
  have hxpow : x ^ (r * w) = ((w : ℝ) / (m : ℝ)) ^ ((r : ℝ) / 2 * (w : ℝ)) := by
    rw [show x = ((w : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
      ← Real.rpow_natCast, ← Real.rpow_mul hwm_pos.le]
    push_cast; congr 1; ring
  have hmw_w : ((m : ℝ) / (w : ℝ)) ^ w = ((w : ℝ) / (m : ℝ)) ^ (-(w : ℝ)) := by
    rw [← inv_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hwm_pos.le]
  have hmw_rw : ((m : ℝ) / (w : ℝ)) ^ (r * w) = ((w : ℝ) / (m : ℝ)) ^ (-((r : ℝ) * (w : ℝ))) := by
    rw [← inv_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hwm_pos.le]
    push_cast; rfl
  have hrat_eq : ((w : ℝ) / (m : ℝ)) ^ (-(w : ℝ)) /
      (((w : ℝ) / (m : ℝ)) ^ ((r : ℝ) / 2 * (w : ℝ)) *
        ((w : ℝ) / (m : ℝ)) ^ (-((r : ℝ) * (w : ℝ)))) =
      ((w : ℝ) / (m : ℝ)) ^ (((r : ℝ) / 2 - 1) * (w : ℝ)) := by
    rw [← Real.rpow_add hwm_pos, ← Real.rpow_sub hwm_pos]
    congr 1; ring
  have hexp_eq : Real.exp (w : ℝ) * Real.exp (((r : ℝ) * (2 : ℝ) ^ ℓ / (ℓ : ℝ)) * (w : ℝ)) =
      Real.exp ((w : ℝ) * (1 + (r : ℝ) * (2 : ℝ) ^ ℓ / (ℓ : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_div_assoc, mul_pow, hmw_w, hmw_rw, hxpow, ← Real.exp_natCast_mul, mul_one, mul_pow,
    ← Real.exp_natCast_mul, ← Real.rpow_natCast ((w / m) ^ _), ← Real.rpow_mul hwm_pos.le, div_div]
  calc Real.exp (w : ℝ) * ((w : ℝ) / (m : ℝ)) ^ (-(w : ℝ)) *
        (Real.exp ((r : ℝ) * (2 : ℝ) ^ ℓ / (ℓ : ℝ) * (w : ℝ)) /
          (((w : ℝ) / (m : ℝ)) ^ ((r : ℝ) / 2 * (w : ℝ)) *
            ((w : ℝ) / (m : ℝ)) ^ (-((r : ℝ) * (w : ℝ)))))
      = (Real.exp (w : ℝ) * Real.exp ((r : ℝ) * (2 : ℝ) ^ ℓ / (ℓ : ℝ) * (w : ℝ))) *
          (((w : ℝ) / (m : ℝ)) ^ (-(w : ℝ)) /
            (((w : ℝ) / (m : ℝ)) ^ ((r : ℝ) / 2 * (w : ℝ)) *
              ((w : ℝ) / (m : ℝ)) ^ (-((r : ℝ) * (w : ℝ))))) := by ring
    _ = Real.exp ((w : ℝ) * (1 + (r : ℝ) * (2 : ℝ) ^ ℓ / (ℓ : ℝ))) *
          ((w : ℝ) / (m : ℝ)) ^ (((r : ℝ) / 2 - 1) * (w : ℝ)) := by rw [hexp_eq, hrat_eq]

private lemma rank_term_mid_le {n m ℓ r w : ℕ} (h : n * ℓ = m * r)
    (hℓ : 2 ≤ ℓ) (hℓr : ℓ < r) (hw1 : 1 ≤ w) (hwm : w < m) :
    (m.choose w : ℝ) * ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) ≤
      ((m * r : ℕ) + 1 : ℝ) *
        Real.exp (-((m : ℝ) * ((r : ℝ) / (ℓ : ℝ) - 1) * Real.binEntropy ((w : ℝ) / (m : ℝ)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := (w : ℝ) / (m : ℝ)
  have hθ0 : 0 < θ := div_pos hw_pos hm_pos
  have hθ1 : θ < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hwm)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  let x : ℝ := (θ / (1 - θ)) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (div_pos hθ0 h1θ) _
  have hx_rpow : x ^ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) = θ / (1 - θ) := by
    rw [← Real.rpow_mul (div_pos hθ0 h1θ).le,
      div_mul_div_cancel₀ hℓ_pos.ne', div_self hℓ1_pos.ne', Real.rpow_one]
  have hcl : evenPoly ℓ x ≤ (1 - θ) ^ (-(((ℓ - 1 : ℕ) : ℝ))) := by
    calc evenPoly ℓ x
        ≤ (1 + x ^ ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) ^ (ℓ - 1) := clarkson_even_binom_le hℓ hx_pos.le
      _ = (1 + θ / (1 - θ)) ^ (ℓ - 1) := by rw [hx_rpow]
      _ = ((1 - θ)⁻¹) ^ (ℓ - 1) := by congr 1; field_simp [h1θ.ne']; ring
      _ = (1 - θ) ^ (-(((ℓ - 1 : ℕ) : ℝ))) := by
          rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h1θ.le]
  have hbal : (n : ℝ) * (ℓ : ℝ) = (m : ℝ) * (r : ℝ) := by exact_mod_cast h
  have hcoeff : (evenPolyCoeff n ℓ (r * w) : ℝ) ≤
      Real.exp ((n : ℝ) * ((ℓ : ℝ) - 1) * Real.binEntropy θ) := by
    have h1 : (evenPolyCoeff n ℓ (r * w) : ℝ) ≤ (evenPoly ℓ x) ^ n / x ^ (r * w) := by
      rw [le_div_iff₀ (pow_pos hx_pos _)]
      exact evenPolyCoeff_mul_pow_le hx_pos.le
    have hev_nn : 0 ≤ evenPoly ℓ x := by
      rw [← sum_even_finsets]
      exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg hx_pos.le _
    refine h1.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hev_nn hcl n)
      (pow_pos hx_pos _).le).trans_eq ?_)
    have hnum : ((1 - θ) ^ (-(((ℓ - 1 : ℕ) : ℝ)))) ^ n =
        (1 - θ) ^ (-((n : ℝ) * ((ℓ : ℝ) - 1))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1θ.le, Nat.cast_sub (by omega : 1 ≤ ℓ),
        Nat.cast_one]
      congr 1; ring
    have hden : x ^ (r * w) =
        θ ^ ((n : ℝ) * ((ℓ : ℝ) - 1) * θ) / (1 - θ) ^ ((n : ℝ) * ((ℓ : ℝ) - 1) * θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hθ0 h1θ).le, Real.div_rpow hθ0.le h1θ.le]
      have hexp : (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * ((r * w : ℕ) : ℝ) =
          (n : ℝ) * ((ℓ : ℝ) - 1) * θ := by
        simp only [θ, Nat.cast_mul]
        field_simp [hℓ_pos.ne', hm_pos.ne']
        nlinarith
      rw [hexp]
    rw [hnum, hden, div_div_eq_mul_div, ← Real.rpow_add h1θ,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    rw [Real.rpow_def_of_pos h1θ, Real.rpow_def_of_pos hθ0, ← Real.exp_sub]
    congr 1; ring
  have hup := (binEntropy_choose_bounds (N := m) (k := w) (by omega) hwm.le).2
  have hdn := (binEntropy_choose_bounds (N := m * r) (k := r * w) (by nlinarith) (by nlinarith)).1
  have hrat_θ : ((r * w : ℕ) : ℝ) / ((m * r : ℕ) : ℝ) = θ := by
    simp only [θ, Nat.cast_mul]; field_simp [hr_pos.ne', hm_pos.ne']
  rw [hrat_θ] at hdn
  have hdn_pos : 0 < (((m * r : ℕ) : ℝ) + 1)⁻¹ *
      Real.exp (((m * r : ℕ) : ℝ) * Real.binEntropy θ) := by positivity
  have hcomb := mul_le_mul hup (div_le_div₀ (Real.exp_pos _).le hcoeff hdn_pos hdn)
    (by positivity) (Real.exp_pos _).le
  refine hcomb.trans_eq ?_
  have hcoeff_eq : (m : ℝ) + (n : ℝ) * ((ℓ : ℝ) - 1) - ((m * r : ℕ) : ℝ) =
      -((m : ℝ) * ((r : ℝ) / (ℓ : ℝ) - 1)) := by
    push_cast; field_simp [hℓ_pos.ne']; nlinarith
  rw [div_eq_mul_inv (Real.exp ((n : ℝ) * ((ℓ : ℝ) - 1) * Real.binEntropy θ)), mul_inv, inv_inv,
    ← Real.exp_neg]
  calc Real.exp ((m : ℝ) * Real.binEntropy θ) *
        (Real.exp ((n : ℝ) * ((ℓ : ℝ) - 1) * Real.binEntropy θ) *
          ((((m * r : ℕ) : ℝ) + 1) * Real.exp (-(((m * r : ℕ) : ℝ) * Real.binEntropy θ))))
      = (((m * r : ℕ) : ℝ) + 1) *
          (Real.exp ((m : ℝ) * Real.binEntropy θ) *
            Real.exp ((n : ℝ) * ((ℓ : ℝ) - 1) * Real.binEntropy θ) *
            Real.exp (-(((m * r : ℕ) : ℝ) * Real.binEntropy θ))) := by ring
    _ = (((m * r : ℕ) : ℝ) + 1) *
          Real.exp (((m : ℝ) + (n : ℝ) * ((ℓ : ℝ) - 1) - ((m * r : ℕ) : ℝ)) *
            Real.binEntropy θ) := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = (((m * r : ℕ) : ℝ) + 1) *
          Real.exp (-((m : ℝ) * ((r : ℝ) / (ℓ : ℝ) - 1) * Real.binEntropy θ)) := by
        rw [hcoeff_eq, neg_mul]

private lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s₁ ∩ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg hf
  linarith

private lemma rank_sum_mid_le {n m ℓ r w_max : ℕ} {δ : ℝ} (h : n * ℓ = m * r)
    (hℓ : 2 ≤ ℓ) (hℓr : ℓ < r) (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) (hw_le : w_max ≤ m) :
    ∑ w ∈ (Finset.Icc 1 w_max).filter (fun w : ℕ ↦ δ * (m : ℝ) < (w : ℝ) ∧
        (w : ℝ) ≤ (1 - δ) * (m : ℝ)),
      (m.choose w : ℝ) * ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) ≤
    (m : ℝ) * (((m * r : ℕ) : ℝ) + 1) *
      Real.exp (-(((r : ℝ) / (ℓ : ℝ) - 1) * Real.binEntropy δ) * (m : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hm0 : m = 0
  · subst hm0
    have hw0 : w_max = 0 := by omega
    subst hw0; simp
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  let S_mid : Finset ℕ := (Finset.Icc 1 w_max).filter fun w : ℕ ↦
    δ * (m : ℝ) < (w : ℝ) ∧ (w : ℝ) ≤ (1 - δ) * (m : ℝ)
  have hterm : ∀ w ∈ S_mid,
      (m.choose w : ℝ) * ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) ≤
        (((m * r : ℕ) : ℝ) + 1) *
          Real.exp (-(((r : ℝ) / (ℓ : ℝ) - 1) * Real.binEntropy δ) * (m : ℝ)) := by
    intro w hw
    obtain ⟨hwI, hlo, hhi⟩ := Finset.mem_filter.mp hw
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hwI).1
    have hwm : w < m := by
      have : (w : ℝ) < (m : ℝ) := lt_of_le_of_lt hhi (by nlinarith)
      exact_mod_cast this
    refine (rank_term_mid_le h hℓ hℓr hw1 hwm).trans ?_
    gcongr
    have hθ_lo : δ ≤ (w : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr hlo.le
    have hθ_hi : (w : ℝ) / (m : ℝ) ≤ 1 - δ := (div_le_iff₀ hm_pos).mpr hhi
    have hH_le : Real.binEntropy δ ≤ Real.binEntropy ((w : ℝ) / (m : ℝ)) := by
      rcases le_or_gt ((w : ℝ) / (m : ℝ)) (1 / 2) with hle | hgt
      · exact Real.binEntropy_strictMonoOn.monotoneOn
          ⟨hδ0.le, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hθ_lo
      · rw [← Real.binEntropy_one_sub ((w : ℝ) / (m : ℝ))]
        exact Real.binEntropy_strictMonoOn.monotoneOn
          ⟨hδ0.le, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ (by linarith)
    have hrℓ : 0 ≤ (r : ℝ) / (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) < (r : ℝ) / (ℓ : ℝ) := (one_lt_div hℓ_pos).mpr (Nat.cast_lt.mpr hℓr)
      linarith
    have hmul : (m : ℝ) * ((r : ℝ) / (ℓ : ℝ) - 1) * Real.binEntropy δ ≤
        (m : ℝ) * ((r : ℝ) / (ℓ : ℝ) - 1) * Real.binEntropy ((w : ℝ) / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hH_le (mul_nonneg hm_pos.le hrℓ)
    linarith
  calc ∑ w ∈ S_mid, (m.choose w : ℝ) *
          ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ))
      ≤ ∑ _w ∈ S_mid, (((m * r : ℕ) : ℝ) + 1) *
          Real.exp (-(((r : ℝ) / (ℓ : ℝ) - 1) * Real.binEntropy δ) * (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (#S_mid : ℝ) * ((((m * r : ℕ) : ℝ) + 1) *
          Real.exp (-(((r : ℝ) / (ℓ : ℝ) - 1) * Real.binEntropy δ) * (m : ℝ))) := by simp
    _ ≤ (m : ℝ) * ((((m * r : ℕ) : ℝ) + 1) *
          Real.exp (-(((r : ℝ) / (ℓ : ℝ) - 1) * Real.binEntropy δ) * (m : ℝ))) := by
        gcongr
        have hcard : #S_mid ≤ m := by
          have h1 : #S_mid ≤ #(Finset.Icc 1 w_max) := Finset.card_le_card (Finset.filter_subset _ _)
          rw [Nat.card_Icc] at h1; omega
        exact_mod_cast hcard
    _ = (m : ℝ) * (((m * r : ℕ) : ℝ) + 1) *
          Real.exp (-(((r : ℝ) / (ℓ : ℝ) - 1) * Real.binEntropy δ) * (m : ℝ)) := by ring

private lemma rank_sum_large_le {n m ℓ r w_max : ℕ} {δ : ℝ} (h : n * ℓ = m * r)
    (hℓ : 2 ≤ ℓ) (hℓr : ℓ < r) (hδ_le : δ ≤ 1 / (2 * (ℓ : ℝ)))
    (hcase : (w_max = m ∧ Odd ℓ) ∨ (w_max = m - 1 ∧ Even ℓ)) :
    ∑ w ∈ (Finset.Icc 1 w_max).filter (fun w : ℕ ↦ (1 - δ) * (m : ℝ) < (w : ℝ)),
      (m.choose w : ℝ) * ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) ≤
    ∑ w ∈ Finset.Icc 1 ⌊δ * (m : ℝ)⌋₊,
      (m.choose w : ℝ) * ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let Term : ℕ → ℝ := fun w ↦
    (m.choose w : ℝ) * ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ))
  let S_lg : Finset ℕ := (Finset.Icc 1 w_max).filter fun w : ℕ ↦ (1 - δ) * (m : ℝ) < (w : ℝ)
  rcases hcase with ⟨hw_eq, hℓ_odd⟩ | ⟨hw_eq, hℓ_even⟩
  · have h0 : ∑ w ∈ S_lg, Term w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      obtain ⟨_, hgt⟩ := Finset.mem_filter.mp hw
      have hgt_nat : n * (ℓ - 1) < r * w := by
        have hδl : δ < 1 / (ℓ : ℝ) := lt_of_le_of_lt hδ_le (by
          rw [div_lt_div_iff₀ (by positivity) hℓ_pos]; linarith)
        have h1 : (1 - 1 / (ℓ : ℝ)) * (m : ℝ) < (w : ℝ) := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        have h2 : ((ℓ : ℝ) - 1) * ((m : ℝ) * (r : ℝ)) < (ℓ : ℝ) * ((r : ℝ) * (w : ℝ)) := by
          have hmul := mul_lt_mul_of_pos_left h1 (mul_pos hℓ_pos hr_pos)
          field_simp [hℓ_pos.ne'] at hmul
          nlinarith
        have hbal : (n : ℝ) * (ℓ : ℝ) = (m : ℝ) * (r : ℝ) := by exact_mod_cast h
        rw [← hbal] at h2
        have h3 : ((n * (ℓ - 1) : ℕ) : ℝ) < ((r * w : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
          nlinarith
        exact_mod_cast h3
      simp [Term, evenPolyCoeff_eq_zero_of_odd hℓ_odd hgt_nat]
    rw [h0]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · have hsym : ∑ w ∈ S_lg, Term w = ∑ w ∈ S_lg.image (fun w ↦ m - w), Term w := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwm : w ≤ m := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).2; omega
        have hrw_le : r * w ≤ m * r := by
          rw [mul_comm m r]; exact Nat.mul_le_mul_left r hwm
        have hsub_eq : r * (m - w) = m * r - r * w := by
          rw [Nat.mul_sub_left_distrib, mul_comm r m]
        have hev_eq : evenPolyCoeff n ℓ (m * r - r * w) = evenPolyCoeff n ℓ (r * w) := by
          rw [← h]
          exact evenPolyCoeff_symm_of_even hℓ_even (h.symm ▸ hrw_le)
        simp only [Term, hsub_eq, Nat.choose_symm hwm, Nat.choose_symm hrw_le, hev_eq]
      · intro w₁ hw₁ w₂ hw₂ hEq
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw₁).1).2
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw₂).1).2
        dsimp only at hEq; omega
    rw [hsym]
    have hsub : S_lg.image (fun w ↦ m - w) ⊆ Finset.Icc 1 ⌊δ * (m : ℝ)⌋₊ := by
      intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hwI, hgt⟩ := Finset.mem_filter.mp hw
      have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hwI).1
      have hwm : w ≤ m - 1 := by
        have := (Finset.mem_Icc.mp hwI).2; omega
      refine Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩
      rw [Nat.cast_sub (by omega : w ≤ m)]; linarith
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

private lemma eventually_sum_rank_terms_small {ℓ r : ℕ} (hℓ : 2 ≤ ℓ) (hℓr : ℓ < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n m : ℕ}, n * ℓ = m * r → N₀ ≤ n →
      (∀ (w_max : ℕ), (w_max = m ∧ Odd ℓ) ∨ (w_max = m - 1 ∧ Even ℓ) →
        ∑ w ∈ Finset.Icc 1 w_max,
          (m.choose w : ℝ) *
            ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ)) < ε) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : ℝ := Real.exp (1 + (r : ℝ) * (2 : ℝ) ^ ℓ / (ℓ : ℝ))
  let γ : ℝ := (r : ℝ) / 2 - 1
  have hK : 0 < K := Real.exp_pos _
  have hγ : 0 < γ := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
    simp only [γ]; linarith
  let δ : ℝ := min (1 / (2 * (ℓ : ℝ))) ((1 / (2 * K)) ^ (1 / γ))
  have hδ : 0 < δ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le_half : δ ≤ 1 / (2 * (ℓ : ℝ)) := min_le_left _ _
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt hδ_le_half (by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hKδ : K * δ ^ γ ≤ 1 / 2 := by
    have h1 : δ ≤ (1 / (2 * K)) ^ (1 / γ) := min_le_right _ _
    calc K * δ ^ γ ≤ K * (((1 / (2 * K)) ^ (1 / γ)) ^ γ) := by gcongr
      _ = K * (1 / (2 * K)) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
      _ = 1 / 2 := by field_simp [hK.ne']
  obtain ⟨C, hC_pos, hsmall_sum⟩ := sum_pow_le_of_small_ratio hK hγ hδ hKδ
  let c : ℝ := ((r : ℝ) / (ℓ : ℝ) - 1) * Real.binEntropy δ
  have hc_pos : 0 < c := by
    have hrℓ : (1 : ℝ) < (r : ℝ) / (ℓ : ℝ) := (one_lt_div hℓ_pos).mpr (Nat.cast_lt.mpr hℓr)
    have hH : 0 < Real.binEntropy δ := Real.binEntropy_pos hδ (by linarith)
    exact mul_pos (by linarith) hH
  let M₁ : ℕ := max 2 (⌈(4 * C / ε) ^ (1 / γ)⌉₊ + 1)
  let M₂ : ℕ := ⌈12 * ((r : ℝ) + 1) / (c ^ 3 * ε)⌉₊ + 1
  let M₀ : ℕ := max M₁ M₂
  refine ⟨M₀ * r + 1, fun {n m} h hn w_max hcase ↦ ?_⟩
  have hm_ge : M₀ ≤ m := by
    have : M₀ * r < m * r := by
      calc M₀ * r < n := by omega
        _ ≤ n * ℓ := Nat.le_mul_of_pos_right n (by omega)
        _ = m * r := h
    exact ((Nat.mul_lt_mul_right (by omega : 0 < r)).mp this).le
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let Term : ℕ → ℝ := fun w ↦
    (m.choose w : ℝ) * ((evenPolyCoeff n ℓ (r * w) : ℝ) / ((m * r).choose (r * w) : ℝ))
  have hTerm_nn : ∀ w, 0 ≤ Term w := fun w ↦ by positivity
  let S_sm : Finset ℕ := (Finset.Icc 1 w_max).filter fun w : ℕ ↦ (w : ℝ) ≤ δ * (m : ℝ)
  let S_mid : Finset ℕ := (Finset.Icc 1 w_max).filter fun w : ℕ ↦
    δ * (m : ℝ) < (w : ℝ) ∧ (w : ℝ) ≤ (1 - δ) * (m : ℝ)
  let S_lg : Finset ℕ := (Finset.Icc 1 w_max).filter fun w : ℕ ↦ (1 - δ) * (m : ℝ) < (w : ℝ)
  have hcover : Finset.Icc 1 w_max ⊆ S_sm ∪ (S_mid ∪ S_lg) := by
    intro w hw
    by_cases h1 : (w : ℝ) ≤ δ * (m : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h1⟩)
    · push Not at h1
      by_cases h2 : (w : ℝ) ≤ (1 - δ) * (m : ℝ)
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h1, h2⟩))
      · push Not at h2
        exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h2⟩))
  have hsplit : ∑ w ∈ Finset.Icc 1 w_max, Term w ≤
      (∑ w ∈ S_sm, Term w) + (∑ w ∈ S_mid, Term w) + (∑ w ∈ S_lg, Term w) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover fun w _ _ ↦ hTerm_nn w
    have h2 := sum_union_le_nonneg (s₁ := S_sm) (s₂ := S_mid ∪ S_lg) (f := Term)
      fun w _ ↦ hTerm_nn w
    have h3 := sum_union_le_nonneg (s₁ := S_mid) (s₂ := S_lg) (f := Term) fun w _ ↦ hTerm_nn w
    linarith
  have hsm_bd : ∑ w ∈ Finset.Icc 1 ⌊δ * (m : ℝ)⌋₊, Term w ≤ C * (m : ℝ) ^ (-γ) := by
    calc ∑ w ∈ Finset.Icc 1 ⌊δ * (m : ℝ)⌋₊, Term w
        ≤ ∑ w ∈ Finset.Icc 1 ⌊δ * (m : ℝ)⌋₊, (K * ((w : ℝ) / (m : ℝ)) ^ γ) ^ w := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
          have hwm : w ≤ m := by
            have : (w : ℝ) ≤ (m : ℝ) :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hw).2).trans
                ((Nat.floor_le (by positivity)).trans (by nlinarith))
            exact_mod_cast this
          exact rank_term_small_le h hℓ hℓr hw1 hwm
      _ ≤ C * (m : ℝ) ^ (-γ) := hsmall_sum m (by omega)
  have hB_sm : ∑ w ∈ S_sm, Term w ≤ C * (m : ℝ) ^ (-γ) := by
    have hsub : S_sm ⊆ Finset.Icc 1 ⌊δ * (m : ℝ)⌋₊ := fun w hw ↦ by
      obtain ⟨hwI, hwδ⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hwI).1, Nat.le_floor hwδ⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hTerm_nn _).trans hsm_bd
  have hw_le_m : w_max ≤ m := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hB_mid : ∑ w ∈ S_mid, Term w ≤ (m : ℝ) * (((m * r : ℕ) : ℝ) + 1) * Real.exp (-c * (m : ℝ)) :=
    rank_sum_mid_le h hℓ hℓr hδ hδ_lt_half hw_le_m
  have hB_lg : ∑ w ∈ S_lg, Term w ≤ C * (m : ℝ) ^ (-γ) :=
    (rank_sum_large_le h hℓ hℓr hδ_le_half hcase).trans hsm_bd
  have hC_lt : C * (m : ℝ) ^ (-γ) < ε / 4 := by
    have hm1 : (4 * C / ε) ^ (1 / γ) < (m : ℝ) := by
      have : ⌈(4 * C / ε) ^ (1 / γ)⌉₊ < m := by omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr this)
    have hpow : 4 * C / ε < (m : ℝ) ^ γ := by
      have h1 := Real.rpow_lt_rpow (by positivity) hm1 hγ
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one] at h1
    rw [Real.rpow_neg hm_pos.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hm_pos γ)]
    rw [div_lt_iff₀ hε] at hpow
    linarith
  have hmid_lt : (m : ℝ) * (((m * r : ℕ) : ℝ) + 1) * Real.exp (-c * (m : ℝ)) < ε / 2 := by
    have hpow := Real.pow_div_factorial_le_exp (c * (m : ℝ)) (by positivity) 3
    have hcm3 : (c * (m : ℝ)) ^ 3 / 6 ≤ Real.exp (c * (m : ℝ)) := by
      simpa [Nat.factorial] using hpow
    have hexp_le : Real.exp (-c * (m : ℝ)) ≤ 6 / (c ^ 3 * (m : ℝ) ^ 3) := by
      rw [show -c * (m : ℝ) = -(c * (m : ℝ)) by ring, Real.exp_neg,
        le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)] at hcm3
      have : (c * (m : ℝ)) ^ 3 = c ^ 3 * (m : ℝ) ^ 3 := mul_pow c (m : ℝ) 3
      linarith
    have hm2 : 12 * ((r : ℝ) + 1) / (c ^ 3 * ε) < (m : ℝ) := by
      have : ⌈12 * ((r : ℝ) + 1) / (c ^ 3 * ε)⌉₊ < m := by omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr this)
    have h1 : (((m * r : ℕ) : ℝ) + 1) ≤ (m : ℝ) * ((r : ℝ) + 1) := by
      push_cast
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith
    calc (m : ℝ) * (((m * r : ℕ) : ℝ) + 1) * Real.exp (-c * (m : ℝ))
        ≤ (m : ℝ) * ((m : ℝ) * ((r : ℝ) + 1)) * (6 / (c ^ 3 * (m : ℝ) ^ 3)) := by gcongr
      _ = 6 * ((r : ℝ) + 1) / (c ^ 3 * (m : ℝ)) := by field_simp [hm_pos.ne', hc_pos.ne']
      _ < ε / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ (by positivity)] at hm2
          nlinarith
  linarith

/-- **Richardson--Urbanke rank concentration (odd degree, quantitative)**: for odd `ℓ ≥ 3` and
`ℓ < r`, the failure probability of full rank `m` vanishes uniformly over all balanced `(n, m)` as
`n → ∞`. -/
theorem eventually_prob_rank_lt_of_odd {ℓ r : ℕ} (hℓ_odd : Odd ℓ) (hℓ : 3 ≤ ℓ) (hℓr : ℓ < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n m : ℕ} (h : n * ℓ = m * r), N₀ ≤ n →
      prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ (parityCheckMatrix h π).rank < m) < ε := by
  obtain ⟨N₀, hN₀⟩ := eventually_sum_rank_terms_small (by omega : 2 ≤ ℓ) hℓr hε
  exact ⟨N₀, fun h hn ↦ (union_bound_rank_lt h).trans_lt (hN₀ h hn _ (Or.inl ⟨rfl, hℓ_odd⟩))⟩

/-- **Richardson--Urbanke rank concentration (even degree, quantitative)**: for even `ℓ ≥ 2` and
`ℓ < r`, the probability that the rank falls below `m - 1` vanishes uniformly over all balanced
`(n, m)` as `n → ∞`. -/
theorem eventually_prob_rank_lt_sub_one_of_even {ℓ r : ℕ} (hℓ_even : Even ℓ) (hℓ : 2 ≤ ℓ)
    (hℓr : ℓ < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n m : ℕ} (h : n * ℓ = m * r), N₀ ≤ n →
      prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ (parityCheckMatrix h π).rank < m - 1) < ε := by
  obtain ⟨N₀, hN₀⟩ := eventually_sum_rank_terms_small hℓ hℓr hε
  refine ⟨max N₀ 1, fun {n m} h hn ↦ ?_⟩
  have hm : 0 < m := by
    have : 0 < m * r := by rw [← h]; exact Nat.mul_pos (by omega) (by omega)
    exact Nat.pos_of_mul_pos_right this
  exact (union_bound_rank_lt_sub_one h hℓ_even hm).trans_lt
    (hN₀ h (le_trans (le_max_left _ _) hn) _ (Or.inr ⟨rfl, hℓ_even⟩))

/-- Degree-balance identity for the primitive scaled sequence
`n_k = k * (r / gcd ℓ r)`, `m_k = k * (ℓ / gcd ℓ r)`. -/
theorem scaledBalance (ℓ r k : ℕ) :
    k * (r / Nat.gcd ℓ r) * ℓ = k * (ℓ / Nat.gcd ℓ r) * r := by
  have h1 : (r / Nat.gcd ℓ r) * ℓ = (ℓ / Nat.gcd ℓ r) * r := by
    have hdl : Nat.gcd ℓ r ∣ ℓ := Nat.gcd_dvd_left ℓ r
    have hdr : Nat.gcd ℓ r ∣ r := Nat.gcd_dvd_right ℓ r
    calc (r / Nat.gcd ℓ r) * ℓ
        = (r / Nat.gcd ℓ r) * (Nat.gcd ℓ r * (ℓ / Nat.gcd ℓ r)) := by rw [Nat.mul_div_cancel' hdl]
      _ = ((r / Nat.gcd ℓ r) * Nat.gcd ℓ r) * (ℓ / Nat.gcd ℓ r) := by rw [mul_assoc]
      _ = r * (ℓ / Nat.gcd ℓ r) := by rw [Nat.div_mul_cancel hdr]
      _ = (ℓ / Nat.gcd ℓ r) * r := mul_comm _ _
  rw [mul_assoc, mul_assoc, h1]

/-- **Richardson--Urbanke rank concentration (odd degree)**: for odd `ℓ ≥ 3` and `ℓ < r`, the
probability that `parityCheckMatrix` has full rank `m` converges to `1` along all balanced
sizes. -/
theorem tendsto_prob_rank_eq_of_odd {ℓ r : ℕ} (hℓ_odd : Odd ℓ) (hℓ : 3 ≤ ℓ) (hℓr : ℓ < r) :
    Tendsto
      (fun k : ℕ ↦ prob (fun π : Equiv.Perm (Fin (k * (r / Nat.gcd ℓ r) * ℓ)) ↦
        (parityCheckMatrix (scaledBalance ℓ r k) π).rank = k * (ℓ / Nat.gcd ℓ r)))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_prob_rank_lt_of_odd hℓ_odd hℓ hℓr hε
  have hr0_pos : 0 < r / Nat.gcd ℓ r := Nat.div_pos (Nat.gcd_le_right ℓ (by omega))
    (Nat.gcd_pos_of_pos_left r (by omega))
  refine ⟨N₀, fun k hk ↦ ?_⟩
  have hcomp : prob (fun π : Equiv.Perm (Fin (k * (r / Nat.gcd ℓ r) * ℓ)) ↦
        (parityCheckMatrix (scaledBalance ℓ r k) π).rank = k * (ℓ / Nat.gcd ℓ r)) =
      1 - prob (fun π : Equiv.Perm (Fin (k * (r / Nat.gcd ℓ r) * ℓ)) ↦
        (parityCheckMatrix (scaledBalance ℓ r k) π).rank < k * (ℓ / Nat.gcd ℓ r)) := by
    rw [← prob_compl]
    congr 1; funext π
    have hle : (parityCheckMatrix (scaledBalance ℓ r k) π).rank ≤ k * (ℓ / Nat.gcd ℓ r) := by
      simpa [Fintype.card_fin] using
        Matrix.rank_le_height (parityCheckMatrix (scaledBalance ℓ r k) π)
    exact propext ⟨fun hEq hlt ↦ (ne_of_lt hlt) hEq,
      fun hnot ↦ le_antisymm hle (not_lt.mp hnot)⟩
  rw [Real.dist_eq, hcomp]
  have hlt := hN₀ (scaledBalance ℓ r k) (hk.trans (Nat.le_mul_of_pos_right k hr0_pos))
  have hnn := prob_nonneg (fun π : Equiv.Perm (Fin (k * (r / Nat.gcd ℓ r) * ℓ)) ↦
    (parityCheckMatrix (scaledBalance ℓ r k) π).rank < k * (ℓ / Nat.gcd ℓ r))
  rw [show 1 - prob _ - 1 = -prob _ by ring, abs_neg, abs_of_nonneg hnn]
  exact hlt

/-- **Richardson--Urbanke rank concentration (even degree)**: for even `ℓ ≥ 2` and `ℓ < r`, the
probability that `parityCheckMatrix` has rank `m - 1` converges to `1` along all balanced
sizes. -/
theorem tendsto_prob_rank_eq_sub_one_of_even {ℓ r : ℕ} (hℓ_even : Even ℓ) (hℓ : 2 ≤ ℓ)
    (hℓr : ℓ < r) :
    Tendsto
      (fun k : ℕ ↦ prob (fun π : Equiv.Perm (Fin (k * (r / Nat.gcd ℓ r) * ℓ)) ↦
        (parityCheckMatrix (scaledBalance ℓ r k) π).rank = k * (ℓ / Nat.gcd ℓ r) - 1))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_prob_rank_lt_sub_one_of_even hℓ_even hℓ hℓr hε
  have hr0_pos : 0 < r / Nat.gcd ℓ r := Nat.div_pos (Nat.gcd_le_right ℓ (by omega))
    (Nat.gcd_pos_of_pos_left r (by omega))
  have hℓ0_pos : 0 < ℓ / Nat.gcd ℓ r := Nat.div_pos (Nat.gcd_le_left r (by omega))
    (Nat.gcd_pos_of_pos_left r (by omega))
  refine ⟨max N₀ 1, fun k hk ↦ ?_⟩
  have hm_pos : 0 < k * (ℓ / Nat.gcd ℓ r) := Nat.mul_pos (by omega) hℓ0_pos
  have hcomp : prob (fun π : Equiv.Perm (Fin (k * (r / Nat.gcd ℓ r) * ℓ)) ↦
        (parityCheckMatrix (scaledBalance ℓ r k) π).rank = k * (ℓ / Nat.gcd ℓ r) - 1) =
      1 - prob (fun π : Equiv.Perm (Fin (k * (r / Nat.gcd ℓ r) * ℓ)) ↦
        (parityCheckMatrix (scaledBalance ℓ r k) π).rank < k * (ℓ / Nat.gcd ℓ r) - 1) := by
    rw [← prob_compl]
    congr 1; funext π
    exact propext ⟨fun hEq hlt ↦ (ne_of_lt hlt) hEq,
      fun hnot ↦ le_antisymm
        (rank_parityCheckMatrix_le_sub_one_of_even (scaledBalance ℓ r k) π hℓ_even hm_pos)
        (not_lt.mp hnot)⟩
  rw [Real.dist_eq, hcomp]
  have hlt := hN₀ (scaledBalance ℓ r k)
    ((le_max_left N₀ 1).trans (hk.trans (Nat.le_mul_of_pos_right k hr0_pos)))
  have hnn := prob_nonneg (fun π : Equiv.Perm (Fin (k * (r / Nat.gcd ℓ r) * ℓ)) ↦
    (parityCheckMatrix (scaledBalance ℓ r k) π).rank < k * (ℓ / Nat.gcd ℓ r) - 1)
  rw [show 1 - prob _ - 1 = -prob _ by ring, abs_neg, abs_of_nonneg hnn]
  exact hlt

end RankConcentration

/-! ### 4. Concrete Non-Vacuity and Sharpness Rank Witnesses -/

section Witnesses

/-- Sharpness witness for `rank_parityCheckMatrix_le_sub_one_of_even`: on `(n, m, ℓ, r) =
(2, 2, 2, 2)`, the transposition swapping sockets `1` and `2` produces the all-ones `2 × 2`
parity-check matrix of rank exactly `1 = m - 1`. -/
theorem rank_even_witness_eq_sub_one :
    (parityCheckMatrix (n := 2) (m := 2) (ℓ := 2) (r := 2) (by decide : 2 * 2 = 2 * 2)
      (Equiv.swap (⟨1, by decide⟩ : Fin 4) ⟨2, by decide⟩)).rank = 1 := by
  let h : 2 * 2 = 2 * 2 := by decide
  let π : Equiv.Perm (Fin 4) := Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩
  have hle : (parityCheckMatrix (n := 2) (m := 2) (ℓ := 2) (r := 2) h π).rank ≤ 1 :=
    rank_parityCheckMatrix_le_sub_one_of_even h π (⟨1, rfl⟩ : Even 2) (by decide)
  have hge : 1 ≤ (parityCheckMatrix (n := 2) (m := 2) (ℓ := 2) (r := 2) h π).rank := by
    by_contra hlt
    have h0 : (parityCheckMatrix (n := 2) (m := 2) (ℓ := 2) (r := 2) h π).rank = 0 := by omega
    have hzero : parityCheckMatrix (n := 2) (m := 2) (ℓ := 2) (r := 2) h π = 0 := by
      have hr : LinearMap.range
          (parityCheckMatrix (n := 2) (m := 2) (ℓ := 2) (r := 2) h π).mulVecLin = ⊥ := by
        rw [Matrix.range_mulVecLin]
        exact Submodule.finrank_eq_zero.mp ((Matrix.finrank_span_range_col _).trans h0)
      ext c v
      have hmem : (parityCheckMatrix (n := 2) (m := 2) (ℓ := 2) (r := 2) h π).mulVecLin
            (Pi.single v 1) ∈
          LinearMap.range
            (parityCheckMatrix (n := 2) (m := 2) (ℓ := 2) (r := 2) h π).mulVecLin :=
        ⟨Pi.single v 1, rfl⟩
      rw [hr, Submodule.mem_bot] at hmem
      have := congrFun hmem c
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this
    have hentry : parityCheckMatrix (n := 2) (m := 2) (ℓ := 2) (r := 2) h π 0 0 = 1 := by decide
    have h00 : parityCheckMatrix (n := 2) (m := 2) (ℓ := 2) (r := 2) h π 0 0 = 0 := by
      rw [hzero]; rfl
    exact one_ne_zero (hentry.symm.trans h00)
  exact le_antisymm hle hge

/-- Concrete odd-degree full-rank witness: on `(n, m, ℓ, r) = (4, 3, 3, 4)`, swapping sockets `5`
and `8` yields a `(4, 3)`-sparse `3 × 4` binary parity-check matrix of full rank `3`. -/
theorem rank_odd_witness_full :
    (parityCheckMatrix (n := 4) (m := 3) (ℓ := 3) (r := 4) (by decide : 4 * 3 = 3 * 4)
      (Equiv.swap (⟨5, by decide⟩ : Fin 12) ⟨8, by decide⟩)).rank = 3 := by
  let h : 4 * 3 = 3 * 4 := by decide
  let π : Equiv.Perm (Fin 12) := Equiv.swap ⟨5, by decide⟩ ⟨8, by decide⟩
  let H : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
    parityCheckMatrix (n := 4) (m := 3) (ℓ := 3) (r := 4) h π
  have hle : H.rank ≤ 3 := by
    simpa [Fintype.card_fin] using Matrix.rank_le_height H
  refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
  obtain ⟨y, hy0, hyH⟩ := (rank_lt_iff_exists_vecMul_eq_zero H).mp hlt
  have h0 : H 0 0 = 1 ∧ H 1 0 = 0 ∧ H 2 0 = 0 := by decide
  have h2 : H 0 2 = 0 ∧ H 1 2 = 1 ∧ H 2 2 = 0 := by decide
  have h3 : H 0 3 = 0 ∧ H 1 3 = 0 ∧ H 2 3 = 1 := by decide
  have hy_zero : y = 0 := by
    ext c
    fin_cases c
    · have := congrFun hyH 0
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Pi.zero_apply, h0.1, h0.2.1,
        h0.2.2, mul_one, mul_zero, add_zero] at this
      exact this
    · have := congrFun hyH 2
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Pi.zero_apply, h2.1, h2.2.1,
        h2.2.2, mul_one, mul_zero, zero_add, add_zero] at this
      exact this
    · have := congrFun hyH 3
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Pi.zero_apply, h3.1, h3.2.1,
        h3.2.2, mul_one, mul_zero, zero_add] at this
      exact this
  exact hy0 hy_zero

end Witnesses

end InformationTheory.GallagerEnsemble
