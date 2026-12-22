module

public import PaperLib.GroupTheory.Order.MinMax
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Landau's Asymptotic Formula for Maximum Permutation Orders

This module proves Landau's asymptotic theorem for the maximum element order $g(n)$ of the
symmetric group $S_n$ (`Equiv.Perm.landau`):
$$
  \log g(n) \sim \sqrt{n \log n} \qquad (n \to \infty).
$$
All results are proved under standard Lean axioms using the Mathlib prime number theorem
`Chebyshev.tendsto_theta_div_atTop` and `Nat.isEquivalent_primeCounting`
(`Mathlib.NumberTheory.LSeries.WeakPNT`) together with Landau's partition-LCM characterization
from `PaperLib.GroupTheory.Order.MinMax`.

## Main declarations

- `Nat.sum_primesLE_isEquivalent`: the sum of primes up to $N$ satisfies
  $\sum_{p \le N} p \sim N^2 / (2 \log N)$ as $N \to \infty$.
- `Equiv.Perm.sum_primeFactors_pow_factorization_le_of_mem_orderSpectrum`: every element order
  $m \in \omega(S_n)$ satisfies $\sum_{p \mid m} p^{v_p(m)} \le n$.
- `Equiv.Perm.log_landau_isEquivalent_sqrt_mul_log`:
  $\log g(n) \sim \sqrt{n \log n}$ as $n \to \infty$.
- `Equiv.Perm.tendsto_log_landau_div_sqrt_mul_log`:
  $\log g(n) / \sqrt{n \log n} \to 1$ as $n \to \infty$.
- `Equiv.Perm.tendsto_log_landau_floor_div_sqrt_mul_log`:
  $\log g(\lfloor x \rfloor) / \sqrt{x \log x} \to 1$ as $x \to \infty$.

## References

* Manuel M. Aguilera, *On the Modern Structure of the Gauss-Landau Theorem*, arXiv:2506.15101
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Asymptotics
open scoped Topology

/-! ### Elementary Analytic and Arithmetic Helpers -/

private lemma tendsto_natFloor_atTop :
    Tendsto (Nat.floor : ℝ → ℕ) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(b : ℝ), fun x hx ↦ ?_⟩
  exact Nat.le_floor hx

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 ((2 / ε + 1) ^ 2), fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 / ε + 1) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos hsq_pos
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt (le_of_lt hx0)]
      ring
    linarith
  have hdiv_le : Real.log x / x ≤ 2 / Real.sqrt x := by
    rw [div_le_div_iff₀ hx0 hsq_pos]
    have : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx0)
    nlinarith
  have hsq_ge : 2 / ε + 1 ≤ Real.sqrt x := by
    have hpos : 0 ≤ 2 / ε + 1 := by positivity
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_le_sqrt hx2
  have h2_lt : 2 / Real.sqrt x < ε := by
    rw [div_lt_iff₀ hsq_pos]
    have hmul : 2 / ε * ε = 2 := div_mul_cancel₀ 2 (ne_of_gt hε)
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nonneg (le_of_lt hx0))]
  exact lt_of_le_of_lt hdiv_le h2_lt

private lemma tendsto_natFloor_div_atTop :
    Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun x : ℝ ↦ 1 - 1 / x) (h := fun _ : ℝ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have hdiv : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hlt : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hrew : 1 - 1 / x = (x - 1) / x := by field_simp
    rw [hrew]
    exact div_le_div_of_nonneg_right (le_of_lt hlt) (le_of_lt hx)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (div_le_one hx).mpr (Nat.floor_le (le_of_lt hx))

private lemma tendsto_log_natFloor_div_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun x : ℝ ↦ 1 - Real.log 2 / Real.log x) (h := fun _ : ℝ ↦ (1 : ℝ))
    ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hhalf : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
      have hlt : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      linarith
    have hlog_ge : Real.log x - Real.log 2 ≤ Real.log (⌊x⌋₊ : ℝ) := by
      rw [← Real.log_div (ne_of_gt hx0) two_ne_zero]
      exact Real.log_le_log (by linarith) hhalf
    have : 1 - Real.log 2 / Real.log x = (Real.log x - Real.log 2) / Real.log x := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hlog_ge (le_of_lt hlogx)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
      have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1
    exact (div_le_one hlogx).mpr (Real.log_le_log hfl_pos (Nat.floor_le (by linarith)))

private lemma sum_primesLE_add_sum_primeCounting (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, p) + (∑ k ∈ Finset.range N, Nat.primeCounting k) =
      N * Nat.primeCounting N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.primesLE_succ]
    have hnotmem : N + 1 ∉ Nat.primesLE N := by
      intro hmem
      have hle : N + 1 ≤ N := (Nat.mem_primesLE.mp hmem).1
      omega
    have hcard : ∀ k : ℕ, Nat.primeCounting k = (Nat.primesLE k).card :=
      fun k ↦ (Nat.primesLE_card_eq_primeCounting k).symm
    split_ifs with hp
    · rw [Finset.sum_insert hnotmem]
      have hpc : Nat.primeCounting (N + 1) = Nat.primeCounting N + 1 := by
        rw [hcard (N + 1), hcard N, Nat.primesLE_succ,
          ite_eq_left_iff.mpr (fun h ↦ absurd hp h), Finset.card_insert_of_notMem hnotmem]
      rw [hpc]
      nlinarith
    · have hpc : Nat.primeCounting (N + 1) = Nat.primeCounting N := by
        rw [hcard (N + 1), hcard N, Nat.primesLE_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      rw [hpc]
      nlinarith

private lemma sum_range_cast_real (N : ℕ) :
    (∑ k ∈ Finset.range N, (k : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma log_div_le_log_div {a b : ℝ} (ha0 : 0 < a) (ha1 : 1 ≤ Real.log a) (hab : a ≤ b) :
    Real.log b / b ≤ Real.log a / a := by
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hba_pos : 0 < b / a := div_pos hb0 ha0
  have hba_ge : 1 ≤ b / a := (one_le_div ha0).mpr hab
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos hba_pos
  rw [Real.log_div (ne_of_gt hb0) (ne_of_gt ha0)] at hlog
  have hmul : b / a - 1 ≤ (b / a - 1) * Real.log a := le_mul_of_one_le_right (by linarith) ha1
  have hle : Real.log b ≤ b / a * Real.log a := by linarith
  rw [div_le_iff₀ hb0]
  calc
    Real.log b ≤ b / a * Real.log a := hle
    _ = Real.log a / a * b := by ring

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have h : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  simpa using Real.log_le_log (Real.exp_pos 1) h

private lemma log_div_le_prime {y : ℝ} {p : ℕ} (hy : 4 ≤ y) (hp : p.Prime)
    (hpy : (p : ℝ) ≤ y) : Real.log y / y ≤ Real.log (p : ℝ) / (p : ℝ) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have h4_log : (1 : ℝ) ≤ Real.log 4 :=
      le_trans one_le_log_three (Real.log_le_log (by norm_num) (by norm_num))
    have h4 : Real.log y / y ≤ Real.log 4 / 4 := log_div_le_log_div (by norm_num) h4_log hy
    have heq : Real.log 4 / 4 = Real.log (2 : ℝ) / 2 := by
      have h4eq : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h4eq, Real.log_mul two_ne_zero two_ne_zero]
      ring
    simpa [heq] using h4
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hlogp : (1 : ℝ) ≤ Real.log (p : ℝ) :=
      le_trans one_le_log_three (Real.log_le_log (by norm_num) hp3')
    exact log_div_le_log_div (by linarith) hlogp hpy

private lemma list_foldr_lcm_pos :
    ∀ {l : List ℕ}, (∀ c ∈ l, 0 < c) → 0 < l.foldr Nat.lcm 1
  | [], _ => Nat.zero_lt_one
  | a :: t, h => by
    simp only [List.foldr_cons]
    exact Nat.lcm_pos (h a (List.mem_cons_self ..))
      (list_foldr_lcm_pos fun c hc ↦ h c (List.mem_cons_of_mem a hc))

private lemma prime_pow_dvd_exists_mem_of_dvd_foldr_lcm {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ∀ {l : List ℕ}, (∀ c ∈ l, 0 < c) → p ^ k ∣ l.foldr Nat.lcm 1 → ∃ c ∈ l, p ^ k ∣ c
  | [], _, hdvd => by
    have hle : p ^ k ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdvd
    have hge : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  | a :: t, hpos, hdvd => by
    simp only [List.foldr_cons] at hdvd
    have ha0 : a ≠ 0 := Nat.ne_of_gt (hpos a (List.mem_cons_self ..))
    have ht0 : t.foldr Nat.lcm 1 ≠ 0 :=
      Nat.ne_of_gt (list_foldr_lcm_pos fun c hc ↦ hpos c (List.mem_cons_of_mem a hc))
    have hlcm0 : Nat.lcm a (t.foldr Nat.lcm 1) ≠ 0 := Nat.lcm_ne_zero ha0 ht0
    have hfact := (hp.pow_dvd_iff_le_factorization hlcm0).mp hdvd
    rw [Nat.factorization_lcm ha0 ht0, Finsupp.sup_apply] at hfact
    rcases le_max_iff.mp hfact with ha | ht
    · exact ⟨a, List.mem_cons_self .., (hp.pow_dvd_iff_le_factorization ha0).mpr ha⟩
    · obtain ⟨c, hc, hcdvd⟩ := prime_pow_dvd_exists_mem_of_dvd_foldr_lcm hp hk
        (fun c hc ↦ hpos c (List.mem_cons_of_mem a hc))
        ((hp.pow_dvd_iff_le_factorization ht0).mpr ht)
      exact ⟨c, List.mem_cons_of_mem a hc, hcdvd⟩

private lemma sum_le_prod_of_two_le {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 2 ≤ f x) : ∑ x ∈ s, f x ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 2 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 2 ≤ f x := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hih := ih hfs
    by_cases hs : s = ∅
    · subst hs; simp
    · obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp hs
      have hprod_ge : 2 ≤ ∏ x ∈ s, f x := by
        have hfb : 2 ≤ f b := hfs b hb
        have hle : f b ≤ ∏ x ∈ s, f x :=
          Finset.single_le_prod (f := f) (fun x hx ↦ le_trans (by decide : 1 ≤ 2) (hfs x hx)) hb
        exact le_trans hfb hle
      nlinarith

private lemma prod_prime_pow_dvd_of_dvd (T : Finset ℕ) (e : ℕ → ℕ) {c : ℕ}
    (hprime : ∀ p ∈ T, p.Prime) (hdvd : ∀ p ∈ T, p ^ e p ∣ c) :
    (∏ p ∈ T, p ^ e p) ∣ c := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hprime a (Finset.mem_insert_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp ↦ hprime p (Finset.mem_insert_of_mem hp)
    have ha_dvd : a ^ e a ∣ c := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ p ∈ s, p ^ e p) ∣ c :=
      ih hs_p (fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ s, p ^ e p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      have hap : a ≠ p := fun h ↦ ha (h ▸ hp)
      exact ((Nat.coprime_primes ha_p (hs_p p hp)).mpr hap).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private lemma coprime_list_prod_right {a : ℕ} :
    ∀ {l : List ℕ}, (∀ b ∈ l, Nat.Coprime a b) → Nat.Coprime a l.prod
  | [], _ => Nat.coprime_one_right a
  | b :: t, h => by
    simp only [List.prod_cons]
    exact (h b (List.mem_cons_self ..)).mul_right
      (coprime_list_prod_right fun c hc ↦ h c (List.mem_cons_of_mem b hc))

private lemma list_foldr_lcm_eq_prod_of_pairwise_coprime :
    ∀ {l : List ℕ}, l.Pairwise Nat.Coprime → l.foldr Nat.lcm 1 = l.prod
  | [], _ => rfl
  | a :: t, h => by
    rw [List.pairwise_cons] at h
    simp only [List.foldr_cons, List.prod_cons]
    rw [list_foldr_lcm_eq_prod_of_pairwise_coprime h.2]
    exact (coprime_list_prod_right h.1).lcm_eq_mul

/-! ### Sum of Primes Asymptotic -/

private lemma sum_primesLE_upper_step {N M : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 8) (hMN : M ≤ N) (hNpos : (0 : ℝ) < (N : ℝ))
    (hlogN_pos : 0 < Real.log (N : ℝ)) (hM_le : (M : ℝ) ≤ ε * (N : ℝ))
    (hNinv : 2 / ε ≤ (N : ℝ))
    (hpiN_hi : (Nat.primeCounting N : ℝ) ≤ (1 + ε) * ((N : ℝ) / Real.log (N : ℝ)))
    (hpi_lo : ∀ k ∈ Finset.Ico M N,
      (1 - ε) * ((k : ℝ) / Real.log (k : ℝ)) ≤ (Nat.primeCounting k : ℝ))
    (hM3 : 3 ≤ M) :
    (∑ p ∈ Nat.primesLE N, (p : ℝ)) ≤
      (1 + 5 * ε) * ((N : ℝ) ^ 2 / (2 * Real.log (N : ℝ))) := by
  set g : ℝ := (N : ℝ) ^ 2 / (2 * Real.log (N : ℝ))
  have hg_pos : 0 < g := by positivity
  have hS_eq : (∑ p ∈ Nat.primesLE N, (p : ℝ)) =
      (N : ℝ) * (Nat.primeCounting N : ℝ) - ∑ k ∈ Finset.range N, (Nat.primeCounting k : ℝ) := by
    have hnat := sum_primesLE_add_sum_primeCounting N
    have hreal : ((∑ p ∈ Nat.primesLE N, p) + (∑ k ∈ Finset.range N, Nat.primeCounting k) : ℝ) =
        ((N * Nat.primeCounting N : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hreal
    linarith
  have hsum_Ico_k :
      (∑ k ∈ Finset.Ico M N, (k : ℝ)) =
        ((N : ℝ) * ((N : ℝ) - 1) - (M : ℝ) * ((M : ℝ) - 1)) / 2 := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun k : ℕ ↦ (k : ℝ)) hMN
    rw [sum_range_cast_real M, sum_range_cast_real N] at hsplit
    linarith
  have hεN_ge : 2 ≤ ε * (N : ℝ) := by
    have hmul : 2 = ε * (2 / ε) := by field_simp
    nlinarith
  have hIco_ge : (1 - 2 * ε) * (N : ℝ) ^ 2 / 2 ≤ ∑ k ∈ Finset.Ico M N, (k : ℝ) := by
    rw [hsum_Ico_k]
    have h1 : (N : ℝ) ≤ ε * (N : ℝ) ^ 2 := by nlinarith
    have h2 : (M : ℝ) * ((M : ℝ) - 1) ≤ (M : ℝ) ^ 2 := by nlinarith
    have h3 : (M : ℝ) ^ 2 ≤ ε ^ 2 * (N : ℝ) ^ 2 := by nlinarith
    have h4 : ε ^ 2 * (N : ℝ) ^ 2 ≤ ε * (N : ℝ) ^ 2 := by nlinarith
    linarith
  have hsplit : ∑ k ∈ Finset.Ico M N, (Nat.primeCounting k : ℝ) ≤
      ∑ k ∈ Finset.range N, (Nat.primeCounting k : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hMN]
    have hnn : 0 ≤ ∑ k ∈ Finset.range M, (Nat.primeCounting k : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have hIco_pi : (1 - ε) / Real.log (N : ℝ) * (∑ k ∈ Finset.Ico M N, (k : ℝ)) ≤
      ∑ k ∈ Finset.Ico M N, (Nat.primeCounting k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkM : M ≤ k := (Finset.mem_Ico.mp hk).1
    have hkN : k < N := (Finset.mem_Ico.mp hk).2
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlogk_pos : 0 < Real.log (k : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hkpos (by exact_mod_cast le_of_lt hkN)
    have hdiv : (k : ℝ) / Real.log (N : ℝ) ≤ (k : ℝ) / Real.log (k : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hkpos) hlogk_pos hlogk_le
    calc
      (1 - ε) / Real.log (N : ℝ) * (k : ℝ) = (1 - ε) * ((k : ℝ) / Real.log (N : ℝ)) := by ring
      _ ≤ (1 - ε) * ((k : ℝ) / Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (by linarith)
      _ ≤ (Nat.primeCounting k : ℝ) := hpi_lo k hk
  have hsum_pi_ge : (1 - ε) * (1 - 2 * ε) * g ≤
      ∑ k ∈ Finset.range N, (Nat.primeCounting k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hIco_ge
      (div_nonneg (by linarith : 0 ≤ 1 - ε) (le_of_lt hlogN_pos))
    have heq : (1 - ε) / Real.log (N : ℝ) * ((1 - 2 * ε) * (N : ℝ) ^ 2 / 2) =
        (1 - ε) * (1 - 2 * ε) * g := by
      simp only [g]
      ring
    linarith
  have hNpi : (N : ℝ) * (Nat.primeCounting N : ℝ) ≤ (2 + 2 * ε) * g := by
    have hmul := mul_le_mul_of_nonneg_left hpiN_hi (le_of_lt hNpos)
    have heq : (N : ℝ) * ((1 + ε) * ((N : ℝ) / Real.log (N : ℝ))) = (2 + 2 * ε) * g := by
      simp only [g]
      ring
    linarith
  have hcoeff : (2 + 2 * ε) - (1 - ε) * (1 - 2 * ε) ≤ 1 + 5 * ε := by nlinarith
  have hmul_g : ((2 + 2 * ε) - (1 - ε) * (1 - 2 * ε)) * g ≤ (1 + 5 * ε) * g :=
    mul_le_mul_of_nonneg_right hcoeff (le_of_lt hg_pos)
  linarith

private lemma sum_primesLE_lower_step {N M : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 8) (hMN : M ≤ N) (hNpos : (0 : ℝ) < (N : ℝ))
    (hlogN_pos : 0 < Real.log (N : ℝ)) (hM_le : (M : ℝ) ≤ ε * (N : ℝ))
    (hlogM_ge : (1 - ε) * Real.log (N : ℝ) ≤ Real.log (M : ℝ))
    (hpiN_lo : (1 - ε) * ((N : ℝ) / Real.log (N : ℝ)) ≤ (Nat.primeCounting N : ℝ))
    (hpiM_hi : (Nat.primeCounting M : ℝ) ≤ (1 + ε) * ((M : ℝ) / Real.log (M : ℝ)))
    (hpi_hi : ∀ k ∈ Finset.Ico M N,
      (Nat.primeCounting k : ℝ) ≤ (1 + ε) * ((k : ℝ) / Real.log (k : ℝ)))
    (hM3 : 3 ≤ M) :
    (1 - 6 * ε) * ((N : ℝ) ^ 2 / (2 * Real.log (N : ℝ))) ≤
      ∑ p ∈ Nat.primesLE N, (p : ℝ) := by
  set g : ℝ := (N : ℝ) ^ 2 / (2 * Real.log (N : ℝ))
  have hg_pos : 0 < g := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hden : 0 < (1 - ε) * Real.log (N : ℝ) := mul_pos (by linarith) hlogN_pos
  have hS_eq : (∑ p ∈ Nat.primesLE N, (p : ℝ)) =
      (N : ℝ) * (Nat.primeCounting N : ℝ) - ∑ k ∈ Finset.range N, (Nat.primeCounting k : ℝ) := by
    have hnat := sum_primesLE_add_sum_primeCounting N
    have hreal : ((∑ p ∈ Nat.primesLE N, p) + (∑ k ∈ Finset.range N, Nat.primeCounting k) : ℝ) =
        ((N * Nat.primeCounting N : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hreal
    linarith
  have hIco_le : ∑ k ∈ Finset.Ico M N, (k : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun k : ℕ ↦ (k : ℝ)) hMN
    rw [sum_range_cast_real M, sum_range_cast_real N] at hsplit
    have hM1 : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      nlinarith
    nlinarith
  have hsum_rangeM_le : ∑ k ∈ Finset.range M, (Nat.primeCounting k : ℝ) ≤ ε * g := by
    have hle_M : ∑ k ∈ Finset.range M, (Nat.primeCounting k : ℝ) ≤
        (M : ℝ) * (Nat.primeCounting M : ℝ) := by
      calc
        ∑ k ∈ Finset.range M, (Nat.primeCounting k : ℝ) ≤
            ∑ _k ∈ Finset.range M, (Nat.primeCounting M : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact_mod_cast Nat.monotone_primeCounting (le_of_lt (Finset.mem_range.mp hk))
        _ = (M : ℝ) * (Nat.primeCounting M : ℝ) := by simp
    have hM_sq : (M : ℝ) * (Nat.primeCounting M : ℝ) ≤
        (1 + ε) * ((M : ℝ) ^ 2 / Real.log (M : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hpiM_hi (le_of_lt hMpos)
      have heq : (M : ℝ) * ((1 + ε) * ((M : ℝ) / Real.log (M : ℝ))) =
          (1 + ε) * ((M : ℝ) ^ 2 / Real.log (M : ℝ)) := by ring
      linarith
    have hdiv_M : (M : ℝ) ^ 2 / Real.log (M : ℝ) ≤
        (ε * (N : ℝ)) ^ 2 / ((1 - ε) * Real.log (N : ℝ)) :=
      div_le_div₀ (by positivity) (by nlinarith) hden hlogM_ge
    have h1 : (1 + ε) * ((ε * (N : ℝ)) ^ 2 / ((1 - ε) * Real.log (N : ℝ))) =
        (2 * (1 + ε) * ε ^ 2 / (1 - ε)) * g := by
      simp only [g]
      field_simp
    have hcoeff : 2 * (1 + ε) * ε ^ 2 / (1 - ε) ≤ ε := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - ε)]
      nlinarith
    have h2 : (2 * (1 + ε) * ε ^ 2 / (1 - ε)) * g ≤ ε * g :=
      mul_le_mul_of_nonneg_right hcoeff (le_of_lt hg_pos)
    have h3 : (1 + ε) * ((M : ℝ) ^ 2 / Real.log (M : ℝ)) ≤
        (1 + ε) * ((ε * (N : ℝ)) ^ 2 / ((1 - ε) * Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hdiv_M (by linarith)
    linarith
  have hsum_Ico_le : ∑ k ∈ Finset.Ico M N, (Nat.primeCounting k : ℝ) ≤ (1 + 3 * ε) * g := by
    have hIco_pi : ∑ k ∈ Finset.Ico M N, (Nat.primeCounting k : ℝ) ≤
        (1 + ε) / ((1 - ε) * Real.log (N : ℝ)) * (∑ k ∈ Finset.Ico M N, (k : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkM : M ≤ k := (Finset.mem_Ico.mp hk).1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlogk_ge : (1 - ε) * Real.log (N : ℝ) ≤ Real.log (k : ℝ) :=
        le_trans hlogM_ge (Real.log_le_log hMpos (by exact_mod_cast hkM))
      have hdiv : (k : ℝ) / Real.log (k : ℝ) ≤ (k : ℝ) / ((1 - ε) * Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_left (le_of_lt hkpos) hden hlogk_ge
      calc
        (Nat.primeCounting k : ℝ) ≤ (1 + ε) * ((k : ℝ) / Real.log (k : ℝ)) := hpi_hi k hk
        _ ≤ (1 + ε) * ((k : ℝ) / ((1 - ε) * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv (by linarith)
        _ = (1 + ε) / ((1 - ε) * Real.log (N : ℝ)) * (k : ℝ) := by ring
    have hmul : (1 + ε) / ((1 - ε) * Real.log (N : ℝ)) * (∑ k ∈ Finset.Ico M N, (k : ℝ)) ≤
        ((1 + ε) / (1 - ε)) * g := by
      have h1 := mul_le_mul_of_nonneg_left hIco_le
        (div_nonneg (by linarith : (0 : ℝ) ≤ 1 + ε) (le_of_lt hden))
      have heq : (1 + ε) / ((1 - ε) * Real.log (N : ℝ)) * ((N : ℝ) ^ 2 / 2) =
          ((1 + ε) / (1 - ε)) * g := by
        simp only [g]
        field_simp
      linarith
    have hcoeff : (1 + ε) / (1 - ε) ≤ 1 + 3 * ε := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - ε)]
      nlinarith
    have h2 : ((1 + ε) / (1 - ε)) * g ≤ (1 + 3 * ε) * g :=
      mul_le_mul_of_nonneg_right hcoeff (le_of_lt hg_pos)
    linarith
  have hNpi : (2 - 2 * ε) * g ≤ (N : ℝ) * (Nat.primeCounting N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hpiN_lo (le_of_lt hNpos)
    have heq : (N : ℝ) * ((1 - ε) * ((N : ℝ) / Real.log (N : ℝ))) = (2 - 2 * ε) * g := by
      simp only [g]
      ring
    linarith
  have hsplit := Finset.sum_range_add_sum_Ico (fun k : ℕ ↦ (Nat.primeCounting k : ℝ)) hMN
  linarith

namespace Nat

/-- The sum of all primes up to `N` is asymptotic to `N ^ 2 / (2 * Real.log N)` as `N → ∞`. -/
theorem sum_primesLE_isEquivalent :
    (fun N : ℕ ↦ ∑ p ∈ Nat.primesLE N, (p : ℝ)) ~[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ 2 / (2 * Real.log (N : ℝ))) := by
  have hg_ne : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ 2 / (2 * Real.log (N : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hg_ne, Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := min (δ / 7) (1 / 8)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_le : ε ≤ 1 / 8 := min_le_right _ _
  have hε_δ : 6 * ε < δ := by
    have : ε ≤ δ / 7 := min_le_left _ _
    linarith
  have hpi_nat :
      (fun N : ℕ ↦ (Nat.primeCounting N : ℝ)) ~[atTop]
        (fun N : ℕ ↦ (N : ℝ) / Real.log (N : ℝ)) := by
    have hcomp := Nat.isEquivalent_primeCounting.comp_tendsto
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Nat.floor_natCast] using hcomp
  have hpi_tendsto :
      Tendsto (fun N : ℕ ↦ (Nat.primeCounting N : ℝ) / ((N : ℝ) / Real.log (N : ℝ)))
        atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hpi_nat
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    positivity
  have hpi_bounds : ∃ K : ℕ, 3 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      (1 - ε) * ((k : ℝ) / Real.log (k : ℝ)) ≤ (Nat.primeCounting k : ℝ) ∧
      (Nat.primeCounting k : ℝ) ≤ (1 + ε) * ((k : ℝ) / Real.log (k : ℝ)) := by
    rw [Metric.tendsto_atTop] at hpi_tendsto
    obtain ⟨K₀, hK₀⟩ := hpi_tendsto ε hε_pos
    refine ⟨max K₀ 3, le_max_right _ _, fun k hk ↦ ?_⟩
    have hk3 : 3 ≤ k := le_trans (le_max_right _ _) hk
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlogk : (0 : ℝ) < Real.log (k : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hden : (0 : ℝ) < (k : ℝ) / Real.log (k : ℝ) := _root_.div_pos hk0 hlogk
    have hdist := hK₀ k (le_trans (le_max_left _ _) hk)
    rw [Real.dist_eq, abs_lt] at hdist
    constructor
    · have hlo : 1 - ε < (Nat.primeCounting k : ℝ) / ((k : ℝ) / Real.log (k : ℝ)) := by linarith
      exact le_of_lt ((lt_div_iff₀ hden).mp hlo)
    · have hhi : (Nat.primeCounting k : ℝ) / ((k : ℝ) / Real.log (k : ℝ)) < 1 + ε := by linarith
      exact le_of_lt ((div_lt_iff₀ hden).mp hhi)
  obtain ⟨K, hK3, hK⟩ := hpi_bounds
  have hev_M : ∀ᶠ N : ℕ in atTop, K ≤ ⌊ε * (N : ℝ)⌋₊ :=
    (tendsto_natFloor_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hε_pos)).eventually_ge_atTop K
  have hev_N_inv : ∀ᶠ N : ℕ in atTop, 2 / ε ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / ε)
  have hev_log : ∀ᶠ N : ℕ in atTop, -Real.log (ε / 2) / ε ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (-Real.log (ε / 2) / ε)
  have hev : ∀ᶠ N : ℕ in atTop,
      dist ((∑ p ∈ Nat.primesLE N, (p : ℝ)) / ((N : ℝ) ^ 2 / (2 * Real.log (N : ℝ)))) 1 < δ := by
    filter_upwards [hev_M, hev_N_inv, hev_log, eventually_ge_atTop K] with N hMK hNinv hlogN hNK
    set M : ℕ := ⌊ε * (N : ℝ)⌋₊
    have hN3 : 3 ≤ N := le_trans hK3 hNK
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hM3 : 3 ≤ M := le_trans hK3 hMK
    have hM_le : (M : ℝ) ≤ ε * (N : ℝ) := Nat.floor_le (by positivity)
    have hMN : M ≤ N := by
      have hreal : (M : ℝ) ≤ (N : ℝ) := by nlinarith
      exact_mod_cast hreal
    have hεN_ge : 2 ≤ ε * (N : ℝ) := by
      have hmul : 2 = ε * (2 / ε) := by field_simp
      nlinarith
    have hM_ge_half : (ε / 2) * (N : ℝ) ≤ (M : ℝ) := by
      have hlt : ε * (N : ℝ) - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (ε * (N : ℝ))]
      linarith
    have hlogM_ge : (1 - ε) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) := by
      have h1 : Real.log ((ε / 2) * (N : ℝ)) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by positivity) hM_ge_half
      rw [Real.log_mul (by positivity) (ne_of_gt hNpos)] at h1
      have h2 : -Real.log (ε / 2) ≤ ε * Real.log (N : ℝ) := by
        linarith [(div_le_iff₀ hε_pos).mp hlogN]
      linarith
    set g : ℝ := (N : ℝ) ^ 2 / (2 * Real.log (N : ℝ))
    have hg_pos : 0 < g := by positivity
    have hS_upper := sum_primesLE_upper_step hε_pos hε_le hMN hNpos hlogN_pos hM_le hNinv
      (hK N hNK).2 (fun k hk ↦ (hK k (le_trans hMK (Finset.mem_Ico.mp hk).1)).1) hM3
    have hS_lower := sum_primesLE_lower_step hε_pos hε_le hMN hNpos hlogN_pos hM_le hlogM_ge
      (hK N hNK).1 (hK M hMK).2
      (fun k hk ↦ (hK k (le_trans hMK (Finset.mem_Ico.mp hk).1)).2) hM3
    rw [Real.dist_eq, abs_lt]
    constructor
    · have h1 : 1 - 6 * ε ≤ (∑ p ∈ Nat.primesLE N, (p : ℝ)) / g :=
        (le_div_iff₀ hg_pos).mpr hS_lower
      linarith
    · have h2 : (∑ p ∈ Nat.primesLE N, (p : ℝ)) / g ≤ 1 + 5 * ε :=
        (div_le_iff₀ hg_pos).mpr hS_upper
      linarith
  exact Filter.eventually_atTop.mp hev

end Nat

/-! ### Prime-Power Sum Bound and Landau's Asymptotic Formula -/

namespace Equiv.Perm

/-- Every element order `m` realized in the symmetric group `Equiv.Perm (Fin n)` satisfies
`∑ p ∈ m.primeFactors, p ^ m.factorization p ≤ n`. -/
theorem sum_primeFactors_pow_factorization_le_of_mem_orderSpectrum {n m : ℕ}
    (hm : m ∈ Monoid.orderSpectrum (Equiv.Perm (Fin n))) :
    ∑ p ∈ m.primeFactors, p ^ m.factorization p ≤ n := by
  classical
  obtain ⟨l, hl_pos, hl_sum, hl_lcm⟩ := mem_orderSpectrum_fin_iff.mp hm
  by_cases hl : l = []
  · subst hl
    simp only [List.foldr_nil] at hl_lcm
    rw [← hl_lcm]
    simp
  · have hl_len : 0 < l.length := List.length_pos_of_ne_nil hl
    have hm_ne : m ≠ 0 := by
      rw [← hl_lcm]
      exact Nat.ne_of_gt (list_foldr_lcm_pos hl_pos)
    have hex : ∀ p ∈ m.primeFactors, ∃ i : Fin l.length, p ^ m.factorization p ∣ l[i] := by
      intro p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hfk : 1 ≤ m.factorization p := by
        have hne : m.factorization p ≠ 0 := (Finsupp.mem_support_iff.mp hp)
        omega
      have hdvd : p ^ m.factorization p ∣ l.foldr Nat.lcm 1 := by
        rw [hl_lcm]
        exact Nat.ordProj_dvd m p
      obtain ⟨c, hc_mem, hc_dvd⟩ := prime_pow_dvd_exists_mem_of_dvd_foldr_lcm hprime hfk hl_pos hdvd
      obtain ⟨i, hi_lt, hi⟩ := List.mem_iff_getElem.mp hc_mem
      exact ⟨⟨i, hi_lt⟩, by simpa [hi] using hc_dvd⟩
    let i₀ : Fin l.length := ⟨0, hl_len⟩
    let idx : ℕ → Fin l.length := fun p ↦
      if h : p ∈ m.primeFactors then (hex p h).choose else i₀
    have hidx : ∀ p ∈ m.primeFactors, p ^ m.factorization p ∣ l[idx p] := by
      intro p hp
      have hval : idx p = (hex p hp).choose := by
        simp only [idx, hp, dite_true]
      simpa [hval] using (hex p hp).choose_spec
    have hfib : ∑ p ∈ m.primeFactors, p ^ m.factorization p =
        ∑ i : Fin l.length,
          ∑ p ∈ m.primeFactors.filter (fun p ↦ idx p = i), p ^ m.factorization p := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [hfib]
    calc
      ∑ i : Fin l.length,
          ∑ p ∈ m.primeFactors.filter (fun p ↦ idx p = i), p ^ m.factorization p
        ≤ ∑ i : Fin l.length, l[i] := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          set T := m.primeFactors.filter (fun p ↦ idx p = i)
          have htwo : ∀ p ∈ T, 2 ≤ p ^ m.factorization p := by
            intro p hp
            have hpm : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
            have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
            have hfk : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hpm
            exact le_trans hprime.two_le (Nat.le_self_pow hfk p)
          have hsum_prod : ∑ p ∈ T, p ^ m.factorization p ≤ ∏ p ∈ T, p ^ m.factorization p :=
            sum_le_prod_of_two_le T (fun p ↦ p ^ m.factorization p) htwo
          have hdvd_i : (∏ p ∈ T, p ^ m.factorization p) ∣ l[i] := by
            refine prod_prime_pow_dvd_of_dvd T (fun p ↦ m.factorization p) ?_ ?_
            · intro p hp
              exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            · intro p hp
              have hpm : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
              have heq : idx p = i := (Finset.mem_filter.mp hp).2
              simpa [heq] using hidx p hpm
          have hli_pos : 0 < l[i] := hl_pos l[i] (List.getElem_mem i.isLt)
          exact le_trans hsum_prod (Nat.le_of_dvd hli_pos hdvd_i)
      _ = l.sum := by simp
      _ ≤ n := hl_sum

private lemma tendsto_sqrt_mul_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp h1 ((max b 0) ^ 2)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : (max b 0) ^ 2 ≤ (n : ℝ) * Real.log (n : ℝ) := hN n hn
  calc
    b ≤ max b 0 := le_max_left b 0
    _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
    _ ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hle

private lemma tendsto_log_sqrt_mul_log_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) / Real.log (n : ℝ))
      atTop (𝓝 (1 / 2)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 +
      (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) / 2) atTop (𝓝 (1 / 2)) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) :=
      tendsto_log_div_self_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add (hlog_div.div_const 2)
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.log_sqrt (mul_nonneg (le_of_lt hn0) (le_of_lt hlogn)),
    Real.log_mul (ne_of_gt hn0) (ne_of_gt hlogn)]
  field_simp

private lemma tendsto_log_floor_mul_sqrt_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      Real.log (⌊c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 (1 / 2)) := by
  have hcy : Tendsto (fun n : ℕ ↦ c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) atTop atTop :=
    tendsto_sqrt_mul_log_atTop.const_mul_atTop hc
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ Real.log (c / 2) / Real.log (n : ℝ) +
      Real.log (Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) / Real.log (n : ℝ))
    (h := fun n : ℕ ↦ Real.log c / Real.log (n : ℝ) +
      Real.log (Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) / Real.log (n : ℝ))
    ?_ ?_ ?_ ?_
  · simpa using (tendsto_const_nhds.div_atTop hlog_n).add tendsto_log_sqrt_mul_log_div_log
  · simpa using (tendsto_const_nhds.div_atTop hlog_n).add tendsto_log_sqrt_mul_log_div_log
  · filter_upwards [hcy.eventually_ge_atTop 2, eventually_ge_atTop 3] with n hcy2 hn3
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hy0 : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by nlinarith
    have hfl : c / 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
        (⌊c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ : ℝ) := by
      have hlt : c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 <
          (⌊c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))]
      linarith
    have hlog_ge := Real.log_le_log (by positivity) hfl
    rw [Real.log_mul (by positivity) (ne_of_gt hy0)] at hlog_ge
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog_ge (le_of_lt hlogn)
  · filter_upwards [hcy.eventually_ge_atTop 2, eventually_ge_atTop 3] with n hcy2 hn3
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hy0 : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by nlinarith
    have hfl_pos : (0 : ℝ) < (⌊c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ : ℝ) := by
      have h1 : 1 ≤ ⌊c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ :=
        Nat.le_floor (by rw [Nat.cast_one]; linarith)
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1
    have hlog_le := Real.log_le_log hfl_pos (Nat.floor_le (by linarith))
    rw [Real.log_mul (ne_of_gt hc) (ne_of_gt hy0)] at hlog_le
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog_le (le_of_lt hlogn)

private lemma eventually_log_landau_div_ge {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      1 - 2 * ε ≤ Real.log (landau n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  set c : ℝ := 1 - ε
  have hc : 0 < c := by linarith
  have hc1 : c ^ 2 < 1 := by nlinarith
  let y : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  let N : ℕ → ℕ := fun n ↦ ⌊c * y n⌋₊
  have hcy : Tendsto (fun n ↦ c * y n) atTop atTop :=
    tendsto_sqrt_mul_log_atTop.const_mul_atTop hc
  have hN_atTop : Tendsto N atTop atTop := tendsto_natFloor_atTop.comp hcy
  have hN_div_y : Tendsto (fun n ↦ (N n : ℝ) / y n) atTop (𝓝 c) := by
    have h1 : Tendsto (fun n ↦ (N n : ℝ) / (c * y n) * c) atTop (𝓝 (1 * c)) :=
      (tendsto_natFloor_div_atTop.comp hcy).mul_const c
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [tendsto_sqrt_mul_log_atTop.eventually_gt_atTop 0] with n hy
    field_simp
  have hlogN_div : Tendsto (fun n ↦ Real.log (N n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (1 / 2)) :=
    tendsto_log_floor_mul_sqrt_div_log hc
  have hsum_ratio : Tendsto (fun n ↦ (∑ p ∈ Nat.primesLE (N n), (p : ℝ)) / (n : ℝ))
      atTop (𝓝 (c ^ 2)) := by
    have hprime_ratio : Tendsto (fun k : ℕ ↦ (∑ p ∈ Nat.primesLE k, (p : ℝ)) /
        ((k : ℝ) ^ 2 / (2 * Real.log (k : ℝ)))) atTop (𝓝 1) := by
      refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp Nat.sum_primesLE_isEquivalent
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      positivity
    have h1 := hprime_ratio.comp hN_atTop
    have h2 : Tendsto (fun n ↦ ((N n : ℝ) / y n) ^ 2) atTop (𝓝 (c ^ 2)) := hN_div_y.pow 2
    have h3 : Tendsto (fun n ↦ (2 * (Real.log (N n : ℝ) / Real.log (n : ℝ)))⁻¹)
        atTop (𝓝 ((2 * (1 / 2 : ℝ))⁻¹)) :=
      (hlogN_div.const_mul 2).inv₀ (by norm_num)
    have hprod := (h1.mul h2).mul h3
    simp only [one_mul, show (2 * (1 / 2 : ℝ))⁻¹ = 1 by norm_num, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hN_atTop.eventually_ge_atTop 2, eventually_ge_atTop 3] with n hN2 hn3
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hN0 : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast (by omega : 0 < N n)
    have hlogN : 0 < Real.log (N n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N n))
    have hy_sq : (y n) ^ 2 = (n : ℝ) * Real.log (n : ℝ) :=
      Real.sq_sqrt (mul_nonneg (le_of_lt hn0) (le_of_lt hlogn))
    have hy0 : y n ≠ 0 := by
      have : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn0 hlogn
      exact ne_of_gt (Real.sqrt_pos.mpr this)
    simp only [Function.comp_def]
    calc
      (∑ p ∈ Nat.primesLE (N n), (p : ℝ)) / ((N n : ℝ) ^ 2 / (2 * Real.log (N n : ℝ))) *
          ((N n : ℝ) / y n) ^ 2 * (2 * (Real.log (N n : ℝ) / Real.log (n : ℝ)))⁻¹
        = (∑ p ∈ Nat.primesLE (N n), (p : ℝ)) * (Real.log (n : ℝ) / (y n) ^ 2) := by
          field_simp
      _ = (∑ p ∈ Nat.primesLE (N n), (p : ℝ)) / (n : ℝ) := by
          rw [hy_sq]
          field_simp
  have htheta_ratio : Tendsto (fun n ↦ Chebyshev.theta (N n : ℝ) / y n) atTop (𝓝 c) := by
    have h1 := Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop.comp hN_atTop)
    have hprod := h1.mul hN_div_y
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hN_atTop.eventually_ge_atTop 1] with n hN1
    have hN0 : (N n : ℝ) ≠ 0 := by exact_mod_cast (by omega : N n ≠ 0)
    simp only [Function.comp_def]
    field_simp
  have hev_sum : ∀ᶠ n : ℕ in atTop, (∑ p ∈ Nat.primesLE (N n), (p : ℝ)) / (n : ℝ) < 1 :=
    hsum_ratio.eventually (gt_mem_nhds hc1)
  have hev_th : ∀ᶠ n : ℕ in atTop, 1 - 2 * ε < Chebyshev.theta (N n : ℝ) / y n :=
    htheta_ratio.eventually (lt_mem_nhds (by linarith : 1 - 2 * ε < c))
  filter_upwards [hev_sum, hev_th, eventually_ge_atTop 3] with n hsum_lt hth_gt hn3
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hy0 : 0 < y n := Real.sqrt_pos.mpr (mul_pos hn0 hlogn)
  have hsum_nat : ∑ p ∈ Nat.primesLE (N n), p ≤ n := by
    have hreal : (∑ p ∈ Nat.primesLE (N n), (p : ℝ)) < (n : ℝ) := (div_lt_one hn0).mp hsum_lt
    have hcast : ((∑ p ∈ Nat.primesLE (N n), p : ℕ) : ℝ) ≤ (n : ℝ) := by
      simpa using le_of_lt hreal
    exact_mod_cast hcast
  let l : List ℕ := (Nat.primesLE (N n)).toList
  have hl_pos : ∀ a ∈ l, 0 < a := by
    intro a ha
    have hmem : a ∈ Nat.primesLE (N n) := Finset.mem_toList.mp ha
    exact (Nat.mem_primesLE.mp hmem).2.pos
  have hl_sum : l.sum ≤ n := by
    simpa [l, Finset.sum_toList] using hsum_nat
  have hl_cop : l.Pairwise Nat.Coprime := by
    refine (Finset.nodup_toList (Nat.primesLE (N n))).imp_of_mem ?_
    intro a b ha hb hab
    have ha' : a.Prime := (Nat.mem_primesLE.mp (Finset.mem_toList.mp ha)).2
    have hb' : b.Prime := (Nat.mem_primesLE.mp (Finset.mem_toList.mp hb)).2
    exact (Nat.coprime_primes ha' hb').mpr hab
  have hl_lcm : l.foldr Nat.lcm 1 = ∏ p ∈ Nat.primesLE (N n), p := by
    rw [list_foldr_lcm_eq_prod_of_pairwise_coprime hl_cop]
    exact Finset.prod_toList (Nat.primesLE (N n))
  have hprod_le : ∏ p ∈ Nat.primesLE (N n), p ≤ landau n :=
    (isGreatest_landau n).2 ⟨l, hl_pos, hl_sum, hl_lcm⟩
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ Nat.primesLE (N n), p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp ↦ (Nat.mem_primesLE.mp hp).2.pos
  have hlog_le : Chebyshev.theta (N n : ℝ) ≤ Real.log (landau n : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log (N n)]
    have hlog_prod : Real.log ((∏ p ∈ Nat.primesLE (N n), p : ℕ) : ℝ) =
        ∑ p ∈ Nat.primesLE (N n), Real.log (p : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero
    rw [← hlog_prod]
    exact Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
  have hdiv_le : Chebyshev.theta (N n : ℝ) / y n ≤ Real.log (landau n : ℝ) / y n :=
    div_le_div_of_nonneg_right hlog_le (le_of_lt hy0)
  exact le_of_lt (lt_of_lt_of_le hth_gt hdiv_le)

private lemma log_landau_upper_bound {n : ℕ} {y : ℝ} (hy : 4 ≤ y) :
    Real.log (landau n : ℝ) ≤
      (Real.log y / y) * (n : ℝ) + Chebyshev.theta y -
        (Real.log y / y) * (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)) +
        Real.sqrt y * Real.log y := by
  set m : ℕ := landau n
  set lam : ℝ := Real.log y / y
  have hy0 : 0 < y := by linarith
  have hlogy_nonneg : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlam_nonneg : 0 ≤ lam := div_nonneg hlogy_nonneg (le_of_lt hy0)
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (one_le_landau n)
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm_pos
  have hm_spec : m ∈ Monoid.orderSpectrum (Equiv.Perm (Fin n)) := by
    obtain ⟨σ, hσ⟩ := exists_orderOf_eq_landau n
    exact ⟨σ, isOfFinOrder_of_finite σ, hσ⟩
  have hsum_q_le : ∑ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast sum_primeFactors_pow_factorization_le_of_mem_orderSpectrum hm_spec
  have hlog_m : Real.log (m : ℝ) =
      ∑ p ∈ m.primeFactors, Real.log ((p ^ m.factorization p : ℕ) : ℝ) := by
    have hprod := Nat.prod_primeFactors_pow_factorization hm_ne
    conv_lhs => rw [hprod, Nat.cast_prod]
    rw [Real.log_prod]
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact_mod_cast Nat.ne_of_gt (pow_pos hprime.pos _)
  have hterm_nonneg : ∀ p ∈ Nat.primesLE ⌊y⌋₊, 0 ≤ Real.log (p : ℝ) - lam * (p : ℝ) := by
    intro p hp
    have hle_fl : p ≤ ⌊y⌋₊ := (Nat.mem_primesLE.mp hp).1
    have hprime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff (le_of_lt hy0)).mp hle_fl
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hdiv := log_div_le_prime hy hprime hpy
    have hmul : lam * (p : ℝ) ≤ Real.log (p : ℝ) := (le_div_iff₀ hp0).mp hdiv
    linarith
  have hpt : ∀ p ∈ m.primeFactors,
      Real.log ((p ^ m.factorization p : ℕ) : ℝ) - lam * ((p ^ m.factorization p : ℕ) : ℝ) ≤
        (if p ≤ ⌊y⌋₊ then Real.log (p : ℝ) - lam * (p : ℝ) else 0) +
        (if p ≤ ⌊Real.sqrt y⌋₊ then Real.log y else 0) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hfk : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    set q : ℕ := p ^ m.factorization p
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast pow_pos hprime.pos (m.factorization p)
    have hfirst_nn : 0 ≤ (if p ≤ ⌊y⌋₊ then Real.log (p : ℝ) - lam * (p : ℝ) else 0) := by
      split_ifs with hle
      · exact hterm_nonneg p (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
      · exact le_rfl
    have hsecond_nn : 0 ≤ (if p ≤ ⌊Real.sqrt y⌋₊ then Real.log y else 0) := by
      split_ifs <;> linarith
    by_cases hqy : y ≤ (q : ℝ)
    · have hlogy1 : 1 ≤ Real.log y :=
        le_trans one_le_log_three (Real.log_le_log (by norm_num) (by linarith))
      have hdiv : Real.log (q : ℝ) / (q : ℝ) ≤ lam := log_div_le_log_div hy0 hlogy1 hqy
      have hmul : Real.log (q : ℝ) ≤ lam * (q : ℝ) := (div_le_iff₀ hq_pos).mp hdiv
      linarith
    · push Not at hqy
      by_cases hfk1 : m.factorization p = 1
      · have hqp : q = p := by simp [q, hfk1]
        have hple : p ≤ ⌊y⌋₊ := Nat.le_floor (by rw [← hqp]; exact le_of_lt hqy)
        rw [hqp, ite_eq_left_iff.mpr (fun h ↦ absurd hple h)]
        linarith
      · have hfk2 : 2 ≤ m.factorization p := by omega
        have hp2_le : p ^ 2 ≤ q := Nat.pow_le_pow_right hprime.pos hfk2
        have hp2_real : (p : ℝ) ^ 2 ≤ y := by
          have : ((p ^ 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp2_le
          push_cast at this
          linarith
        have hp_le_sq : p ≤ ⌊Real.sqrt y⌋₊ :=
          Nat.le_floor (Real.le_sqrt_of_sq_le hp2_real)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp_le_sq h)]
        have hlogq : Real.log (q : ℝ) ≤ Real.log y := Real.log_le_log hq_pos (le_of_lt hqy)
        have hlamq : 0 ≤ lam * (q : ℝ) := mul_nonneg hlam_nonneg (le_of_lt hq_pos)
        linarith
  have hsum_pt := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hlog_m, Finset.sum_add_distrib] at hsum_pt
  have hsum1 :
      ∑ p ∈ m.primeFactors, (if p ≤ ⌊y⌋₊ then Real.log (p : ℝ) - lam * (p : ℝ) else 0) ≤
        Chebyshev.theta y - lam * (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)) := by
    rw [← Finset.sum_filter]
    have hsub : m.primeFactors.filter (· ≤ ⌊y⌋₊) ⊆ Nat.primesLE ⌊y⌋₊ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primesLE.mpr ⟨hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    calc
      ∑ p ∈ m.primeFactors.filter (· ≤ ⌊y⌋₊), (Real.log (p : ℝ) - lam * (p : ℝ))
        ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, (Real.log (p : ℝ) - lam * (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hterm_nonneg p hp
      _ = (∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ)) -
            lam * (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = Chebyshev.theta y - lam * (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)) := by
          rw [Chebyshev.theta_eq_sum_primesLE y]
  have hsum2 :
      ∑ p ∈ m.primeFactors, (if p ≤ ⌊Real.sqrt y⌋₊ then Real.log y else 0) ≤
        Real.sqrt y * Real.log y := by
    rw [← Finset.sum_filter]
    have hsub : m.primeFactors.filter (· ≤ ⌊Real.sqrt y⌋₊) ⊆ Nat.primesLE ⌊Real.sqrt y⌋₊ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primesLE.mpr ⟨hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    have hcard_le : (Nat.primesLE ⌊Real.sqrt y⌋₊).card ≤ ⌊Real.sqrt y⌋₊ := by
      have hsubIcc : Nat.primesLE ⌊Real.sqrt y⌋₊ ⊆ Finset.Icc 1 ⌊Real.sqrt y⌋₊ := by
        rw [Nat.primesLE_eq_filter_Icc_one]
        exact Finset.filter_subset _ _
      simpa [Nat.card_Icc] using Finset.card_le_card hsubIcc
    calc
      ∑ _p ∈ m.primeFactors.filter (· ≤ ⌊Real.sqrt y⌋₊), Real.log y
        ≤ ∑ _p ∈ Nat.primesLE ⌊Real.sqrt y⌋₊, Real.log y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hlogy_nonneg
      _ = ((Nat.primesLE ⌊Real.sqrt y⌋₊).card : ℝ) * Real.log y := by simp
      _ ≤ (⌊Real.sqrt y⌋₊ : ℝ) * Real.log y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlogy_nonneg
      _ ≤ Real.sqrt y * Real.log y :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg y)) hlogy_nonneg
  have hlam_n : lam * (∑ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ)) ≤ lam * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hsum_q_le hlam_nonneg
  linarith

private lemma eventually_log_landau_div_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (landau n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 + ε := by
  let y : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hy_atTop : Tendsto y atTop atTop := tendsto_sqrt_mul_log_atTop
  have hterm1 : Tendsto (fun n ↦ (Real.log (y n) / y n) * (n : ℝ) / y n) atTop (𝓝 (1 / 2)) := by
    refine tendsto_log_sqrt_mul_log_div_log.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn3
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hy_sq : (y n) ^ 2 = (n : ℝ) * Real.log (n : ℝ) :=
      Real.sq_sqrt (mul_nonneg (le_of_lt hn0) (le_of_lt hlogn))
    have hy0 : y n ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hn0 hlogn))
    calc
      Real.log (y n) / Real.log (n : ℝ) = Real.log (y n) * (n : ℝ) / (y n) ^ 2 := by
        rw [hy_sq]
        field_simp
      _ = (Real.log (y n) / y n) * (n : ℝ) / y n := by field_simp
  have hterm2 : Tendsto (fun n ↦ Chebyshev.theta (y n) / y n) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp hy_atTop
  have hterm3 : Tendsto (fun n ↦ (Real.log (y n) / y n) *
      (∑ p ∈ Nat.primesLE ⌊y n⌋₊, (p : ℝ)) / y n) atTop (𝓝 (1 / 2)) := by
    let M : ℕ → ℕ := fun n ↦ ⌊y n⌋₊
    have hM_atTop : Tendsto M atTop atTop := tendsto_natFloor_atTop.comp hy_atTop
    have hprime_ratio : Tendsto (fun k : ℕ ↦ (∑ p ∈ Nat.primesLE k, (p : ℝ)) /
        ((k : ℝ) ^ 2 / (2 * Real.log (k : ℝ)))) atTop (𝓝 1) := by
      refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp Nat.sum_primesLE_isEquivalent
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      positivity
    have h1 := hprime_ratio.comp hM_atTop
    have h2 : Tendsto (fun n ↦ ((M n : ℝ) / y n) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_natFloor_div_atTop.comp hy_atTop).pow 2
    have h3 : Tendsto (fun n ↦ (Real.log (M n : ℝ) / Real.log (y n))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_log_natFloor_div_log_atTop.comp hy_atTop).inv₀ one_ne_zero
    have hprod := ((h1.mul h2).mul h3).mul_const (1 / 2 : ℝ)
    simp only [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hM_atTop.eventually_ge_atTop 2, hy_atTop.eventually_ge_atTop 2] with n hM2 hy2
    have hy0 : (0 : ℝ) < y n := by linarith
    have hlogy : 0 < Real.log (y n) := Real.log_pos (by linarith)
    have hM0 : (0 : ℝ) < (⌊y n⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < M n)
    have hlogM : 0 < Real.log (⌊y n⌋₊ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M n))
    simp only [Function.comp_def, M]
    field_simp
  have hterm4 : Tendsto (fun n ↦ Real.sqrt (y n) * Real.log (y n) / y n) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ Real.sqrt (y n)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hy_atTop ((max b 0) ^ 2)
      refine ⟨N, fun n hn ↦ ?_⟩
      calc
        b ≤ max b 0 := le_max_left b 0
        _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt (y n) := Real.sqrt_le_sqrt (hN n hn)
    have h0 : Tendsto (fun n ↦ 2 * (Real.log (Real.sqrt (y n)) / Real.sqrt (y n)))
        atTop (𝓝 0) := by
      simpa using (tendsto_log_div_self_atTop.comp hsq).const_mul 2
    refine h0.congr' ?_
    filter_upwards [hy_atTop.eventually_gt_atTop 0] with n hy0
    have hsq0 : 0 < Real.sqrt (y n) := Real.sqrt_pos.mpr hy0
    have hlog_eq : Real.log (y n) = 2 * Real.log (Real.sqrt (y n)) := by
      rw [Real.log_sqrt (le_of_lt hy0)]
      ring
    have hsq_sq : Real.sqrt (y n) * Real.sqrt (y n) = y n := Real.mul_self_sqrt (le_of_lt hy0)
    rw [hlog_eq]
    calc
      2 * (Real.log (Real.sqrt (y n)) / Real.sqrt (y n))
        = Real.sqrt (y n) * (2 * Real.log (Real.sqrt (y n))) /
            (Real.sqrt (y n) * Real.sqrt (y n)) := by
          field_simp
      _ = Real.sqrt (y n) * (2 * Real.log (Real.sqrt (y n))) / y n := by rw [hsq_sq]
  have hrhs : Tendsto (fun n ↦
      (Real.log (y n) / y n) * (n : ℝ) / y n + Chebyshev.theta (y n) / y n -
        (Real.log (y n) / y n) * (∑ p ∈ Nat.primesLE ⌊y n⌋₊, (p : ℝ)) / y n +
        Real.sqrt (y n) * Real.log (y n) / y n) atTop (𝓝 1) := by
    have h := ((hterm1.add hterm2).sub hterm3).add hterm4
    norm_num at h
    exact h
  filter_upwards [hrhs.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)),
    hy_atTop.eventually_ge_atTop 4] with n hrhs_lt hy4
  have hy0 : 0 < y n := by linarith
  have hup := log_landau_upper_bound (n := n) hy4
  have hdiv : Real.log (landau n : ℝ) / y n ≤
      ((Real.log (y n) / y n) * (n : ℝ) + Chebyshev.theta (y n) -
        (Real.log (y n) / y n) * (∑ p ∈ Nat.primesLE ⌊y n⌋₊, (p : ℝ)) +
        Real.sqrt (y n) * Real.log (y n)) / y n :=
    div_le_div_of_nonneg_right hup (le_of_lt hy0)
  have hrew : ((Real.log (y n) / y n) * (n : ℝ) + Chebyshev.theta (y n) -
        (Real.log (y n) / y n) * (∑ p ∈ Nat.primesLE ⌊y n⌋₊, (p : ℝ)) +
        Real.sqrt (y n) * Real.log (y n)) / y n =
      (Real.log (y n) / y n) * (n : ℝ) / y n + Chebyshev.theta (y n) / y n -
        (Real.log (y n) / y n) * (∑ p ∈ Nat.primesLE ⌊y n⌋₊, (p : ℝ)) / y n +
        Real.sqrt (y n) * Real.log (y n) / y n := by
    ring
  linarith

/-- The ratio `Real.log (landau n) / Real.sqrt (n * Real.log n)` converges to `1` as `n → ∞`. -/
theorem tendsto_log_landau_div_sqrt_mul_log :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (landau n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := min (δ / 3) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε2 : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h2εδ : 2 * ε < δ := by
    have : ε ≤ δ / 3 := min_le_left _ _
    linarith
  have hev : ∀ᶠ n : ℕ in atTop,
      dist (Real.log (landau n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) 1 < δ := by
    filter_upwards [eventually_log_landau_div_ge hε_pos hε2,
      eventually_log_landau_div_le hε_pos] with n hlo hhi
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact Filter.eventually_atTop.mp hev

/-- Landau's asymptotic formula: `Real.log (landau n)` is asymptotic to
`Real.sqrt (n * Real.log n)` as `n → ∞`. -/
theorem log_landau_isEquivalent_sqrt_mul_log :
    (fun n : ℕ ↦ Real.log (landau n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr tendsto_log_landau_div_sqrt_mul_log
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos hn0 hlogn))

/-- Continuous-variable form of Landau's asymptotic formula:
`Real.log (landau ⌊x⌋₊) / Real.sqrt (x * Real.log x)` converges to `1` as `x → ∞`. -/
theorem tendsto_log_landau_floor_div_sqrt_mul_log :
    Filter.Tendsto
      (fun x : ℝ ↦ Real.log (landau ⌊x⌋₊ : ℝ) / Real.sqrt (x * Real.log x))
      Filter.atTop (nhds 1) := by
  have h1 := tendsto_log_landau_div_sqrt_mul_log.comp tendsto_natFloor_atTop
  have h2 : Tendsto (fun x : ℝ ↦
      Real.sqrt (((⌊x⌋₊ : ℝ) / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x)))
      atTop (𝓝 1) := by
    have hprod : Tendsto (fun x : ℝ ↦
        ((⌊x⌋₊ : ℝ) / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x)) atTop (𝓝 1) := by
      simpa using tendsto_natFloor_div_atTop.mul tendsto_log_natFloor_div_log_atTop
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hprod
  have hmul : Tendsto (fun x : ℝ ↦
      (Real.log (landau ⌊x⌋₊ : ℝ) / Real.sqrt ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ))) *
        Real.sqrt (((⌊x⌋₊ : ℝ) / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using h1.mul h2
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hfl3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hfl0 : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
  have hlogfl : 0 < Real.log (⌊x⌋₊ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊x⌋₊))
  have hsq1 : 0 < Real.sqrt ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hfl0 hlogfl)
  have hsq_eq : Real.sqrt (((⌊x⌋₊ : ℝ) / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x)) =
      Real.sqrt ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) / Real.sqrt (x * Real.log x) := by
    rw [← Real.sqrt_div (mul_nonneg (le_of_lt hfl0) (le_of_lt hlogfl))]
    congr 1
    ring
  rw [hsq_eq]
  field_simp

end Equiv.Perm
