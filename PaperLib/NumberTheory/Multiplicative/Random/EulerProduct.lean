module

public import PaperLib.NumberTheory.Multiplicative.Random.Models
public import PaperLib.NumberTheory.Multiplicative.Random.Orthogonality
public import PaperLib.NumberTheory.Multiplicative.Random.SmoothFiltrations

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Truncated Random Euler Products and Mean-Square Normalizations

Truncated random Dirichlet series / Euler products $F_y(s) = \sum_{P(n) \le y} f(n) n^{-s}$,
prime-step factorizations, $\mathcal{F}_y$-measurability, and vertical-line $L^2$ mean-square
normalizations $C_f(y) = \mathbb{E}[|F_y(1/2 + it)|^2]$ for Steinhaus and Rademacher random
multiplicative functions.

## Main declarations

- `RandomMultiplicative.eulerProd`, `RandomMultiplicative.IsSteinhausRandomMult.eulerProd_eq_prod`,
  `RandomMultiplicative.IsRademacherRandomMult.eulerProd_eq_prod`,
  `RandomMultiplicative.IsSteinhausRandomMult.eulerProd_prime_eq_mul_pred`,
  `RandomMultiplicative.IsRademacherRandomMult.eulerProd_prime_eq_mul_pred`,
  `RandomMultiplicative.IsRandomMultiplicative.norm_eulerProd_le_prod`,
  `RandomMultiplicative.IsRandomMultiplicative.tendsto_partial_eulerProd`:
  truncated Euler products, prime-step factorizations, bounds, and partial-sum convergence.
- `RandomMultiplicative.eulerMeanSq`,
  `RandomMultiplicative.IsSteinhausRandomMult.eulerMeanSq_eq_prod`,
  `RandomMultiplicative.IsRademacherRandomMult.eulerMeanSq_eq_prod`,
  `RandomMultiplicative.IsRandomMultiplicative.integral_norm_eulerProd_sq_eq_eulerMeanSq`,
  `RandomMultiplicative.IsRandomMultiplicative.one_le_eulerMeanSq`,
  `RandomMultiplicative.IsRandomMultiplicative.eulerMeanSq_pos`,
  `RandomMultiplicative.IsRandomMultiplicative.eulerMeanSq_one`,
  `RandomMultiplicative.IsRandomMultiplicative.eulerMeanSq_mono`,
  `RandomMultiplicative.IsRandomMultiplicative.eulerMeanSq_eq_of_no_prime`:
  mean-square normalization $C_f(y)$ and vertical-line $L^2$ invariance.

## References

* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal Real

namespace RandomMultiplicative


/-! ### 1. Truncated Euler Products and Factorizations -/

section EulerProduct

variable {Ω : Type*}

private lemma largestPrimeFactor_le_iff_primeFactors_subset {y : ℝ} (hy : 1 ≤ y) {n : ℕ}
    (hn : 1 ≤ n) :
    (largestPrimeFactor n : ℝ) ≤ y ↔ n.primeFactors ⊆ Nat.primesLE ⌊y⌋₊ := by
  have hy0 : 0 ≤ y := by linarith
  have h1 : (largestPrimeFactor n : ℝ) ≤ y ↔ n.maxPrimeFac ≤ ⌊y⌋₊ := by
    rw [largestPrimeFactor_eq_maxPrimeFac_of_pos hn, ← Nat.le_floor_iff hy0]
  rw [h1]
  constructor
  · intro hmax p hp
    rw [Nat.mem_primesLE]
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨?_, hp_prime⟩
    have hle : p ≤ largestPrimeFactor n := prime_le_largestPrimeFactor hp_prime (by omega) hp_dvd
    rw [largestPrimeFactor_eq_maxPrimeFac_of_pos hn] at hle
    exact hle.trans hmax
  · intro hsub
    by_cases hn2 : 2 ≤ n
    · have hp : (largestPrimeFactor n).Prime := prime_largestPrimeFactor hn2
      have hmem : largestPrimeFactor n ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, largestPrimeFactor_dvd n, by omega⟩
      have hle := (Nat.mem_primesLE.mp (hsub hmem)).1
      rwa [largestPrimeFactor_eq_maxPrimeFac_of_pos hn] at hle
    · have : n = 1 := by omega
      subst this
      rw [← h1, largestPrimeFactor_one]
      exact_mod_cast hy

private lemma prime_dvd_prod_iff {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    p ∣ ∏ q ∈ s, q ↔ ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, hp.dvd_mul, ih, Finset.exists_mem_insert]

private lemma primeFactors_subset_insert_decomp {P : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hpP : p ∉ P) {n : ℕ} (hn1 : 1 ≤ n) (hsub : n.primeFactors ⊆ insert p P) :
    let k := n.factorization p
    let m := n / p ^ k
    1 ≤ m ∧ m.primeFactors ⊆ P ∧ p ^ k * m = n := by
  intro k m
  have hn0 : n ≠ 0 := by omega
  have hmul : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm0 : m ≠ 0 := fun h ↦ hn0 (by simp [← hmul, h])
  have hp_not_dvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  refine ⟨Nat.pos_of_ne_zero hm0, ?_, hmul⟩
  intro q hq
  have hq_mem : q ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors] at hq ⊢
    exact ⟨hq.1, hq.2.1.trans (Dvd.intro_left (p ^ k) hmul), hn0⟩
  rcases Finset.mem_insert.mp (hsub hq_mem) with rfl | hqP
  · exact (hp_not_dvd (Nat.dvd_of_mem_primeFactors hq)).elim
  · exact hqP

private lemma factorization_pow_mul_of_not_mem {P : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hpP : p ∉ P) {m : ℕ} (hm1 : 1 ≤ m) (hmP : m.primeFactors ⊆ P) (k : ℕ) :
    (p ^ k * m).factorization p = k ∧ (p ^ k * m) / p ^ k = m := by
  have hm0 : m ≠ 0 := by omega
  have hp_not_dvd : ¬ p ∣ m := fun hdvd ↦
    hpP (hmP (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩))
  have hfac_m : m.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hp_not_dvd
  have h1 : (p ^ k * m).factorization p = k := by
    rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, add_apply,
      hp.factorization_pow, Finsupp.single_eq_same, hfac_m, add_zero]
  exact ⟨h1, Nat.mul_div_right m (pow_pos hp.pos k)⟩

private lemma tsum_factored_completely_mult {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℂ} (hg1 : g 1 = 1) (hgmul : ∀ a b, 1 ≤ a → 1 ≤ b → g (a * b) = g a * g b)
    (hgnorm : ∀ p ∈ P, ‖g p‖ < 1) :
    Summable (fun n : ℕ ↦ if 1 ≤ n ∧ n.primeFactors ⊆ P then ‖g n‖ else 0) ∧
      (∑' n : ℕ, if 1 ≤ n ∧ n.primeFactors ⊆ P then g n else 0) =
        ∏ p ∈ P, (1 - g p)⁻¹ := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have hcond : ∀ n : ℕ, (1 ≤ n ∧ n.primeFactors ⊆ (∅ : Finset ℕ)) ↔ n = 1 := fun n ↦ by
      constructor
      · rintro ⟨hn1, hsub⟩
        by_contra hne
        have hn2 : 2 ≤ n := by omega
        have hp := prime_largestPrimeFactor hn2
        exact Finset.notMem_empty _ (hsub (Nat.mem_primeFactors.mpr
          ⟨hp, largestPrimeFactor_dvd n, by omega⟩))
      · rintro rfl; simp
    have h1 : (fun n : ℕ ↦ if 1 ≤ n ∧ n.primeFactors ⊆ (∅ : Finset ℕ) then ‖g n‖ else 0) =
        fun n ↦ if n = 1 then ‖g 1‖ else 0 := funext fun n ↦ by
      by_cases hn1 : n = 1
      · subst hn1; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hcond n).mp h) hn1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn1]
    have h2 : (fun n : ℕ ↦ if 1 ≤ n ∧ n.primeFactors ⊆ (∅ : Finset ℕ) then g n else 0) =
        fun n ↦ if n = 1 then g 1 else 0 := funext fun n ↦ by
      by_cases hn1 : n = 1
      · subst hn1; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hcond n).mp h) hn1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn1]
    rw [h1, h2, tsum_ite_eq, hg1, Finset.prod_empty]
    exact ⟨summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      have hne : n ≠ 1 := fun h ↦ hn (Finset.mem_singleton.mpr h)
      simp [hne], rfl⟩
  | insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    have hgnorm' : ∀ q ∈ P, ‖g q‖ < 1 := fun q hq ↦ hgnorm q (Finset.mem_insert_of_mem hq)
    obtain ⟨hsummP, htsumP⟩ := ih hP' hgnorm'
    have hgp : ‖g p‖ < 1 := hgnorm p (Finset.mem_insert_self p P)
    have hgpow : ∀ k : ℕ, g (p ^ k) = g p ^ k := fun k ↦ by
      induction k with
      | zero => simpa using hg1
      | succ k ihk => rw [pow_succ, hgmul _ _ (Nat.one_le_pow k p hp.pos) hp.one_le, ihk, pow_succ]
    let S := {m : ℕ // 1 ≤ m ∧ m.primeFactors ⊆ P}
    let T := {n : ℕ // 1 ≤ n ∧ n.primeFactors ⊆ insert p P}
    let e : ℕ × S ≃ T :=
      { toFun := fun km ↦
          ⟨p ^ km.1 * km.2.val,
            Nat.mul_pos (pow_pos hp.pos km.1) km.2.property.1,
            fun q hq ↦ by
              rw [Nat.primeFactors_mul (pow_ne_zero km.1 hp.ne_zero)
                (by have := km.2.property.1; omega)] at hq
              rcases Finset.mem_union.mp hq with hq1 | hq2
              · have hqp : q = p := by
                  have hqp_dvd : q ∣ p ^ km.1 := Nat.dvd_of_mem_primeFactors hq1
                  exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq1) hp).mp
                    ((Nat.prime_of_mem_primeFactors hq1).dvd_of_dvd_pow hqp_dvd)
                exact hqp ▸ Finset.mem_insert_self p P
              · exact Finset.mem_insert_of_mem (km.2.property.2 hq2)⟩
        invFun := fun n ↦
          let h := primeFactors_subset_insert_decomp hp hpP n.property.1 n.property.2
          (n.val.factorization p, ⟨n.val / p ^ (n.val.factorization p), h.1, h.2.1⟩)
        left_inv := fun ⟨k, ⟨m, hm1, hmP⟩⟩ ↦ by
          have h := factorization_pow_mul_of_not_mem hp hpP hm1 hmP k
          exact Prod.ext h.1 (Subtype.ext (by simpa [h.1] using h.2))
        right_inv := fun ⟨n, hn1, hnP⟩ ↦ Subtype.ext
          (primeFactors_subset_insert_decomp hp hpP hn1 hnP).2.2 }
    have hsummS : Summable (fun m : S ↦ ‖g m.val‖) := by
      have h := hsummP.subtype (fun n : ℕ ↦ 1 ≤ n ∧ n.primeFactors ⊆ P)
      refine h.congr fun m ↦ ?_
      simp [m.property]
    have hsummK : Summable (fun k : ℕ ↦ ‖g p ^ k‖) := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hgp
    have hsummProd : Summable (fun km : ℕ × S ↦ ‖g p ^ km.1‖ * ‖g km.2.val‖) :=
      hsummK.mul_of_nonneg hsummS (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hsummT : Summable (fun n : T ↦ ‖g n.val‖) := by
      refine (e.summable_iff).mp (hsummProd.congr fun ⟨k, m⟩ ↦ ?_)
      simp [e, hgmul _ _ (Nat.one_le_pow k p hp.pos) m.property.1, hgpow k]
    have hsumm_ins :
        Summable (fun n : ℕ ↦ if 1 ≤ n ∧ n.primeFactors ⊆ insert p P then ‖g n‖ else 0) := by
      have hind : Summable (Set.indicator {n : ℕ | 1 ≤ n ∧ n.primeFactors ⊆ insert p P}
          (fun n ↦ ‖g n‖)) :=
        (summable_subtype_iff_indicator).mp hsummT
      exact hind.congr fun n ↦ by
        by_cases h : 1 ≤ n ∧ n.primeFactors ⊆ insert p P <;> simp [Set.indicator, h]
    refine ⟨hsumm_ins, ?_⟩
    have htsum_eq_T : (∑' n : ℕ, if 1 ≤ n ∧ n.primeFactors ⊆ insert p P then g n else 0) =
        ∑' n : T, g n.val := by
      rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | 1 ≤ n ∧ n.primeFactors ⊆ insert p P})]
      · exact tsum_congr fun ⟨n, hn1, hnP⟩ ↦ by simp [hn1, hnP]
      · intro n hn; simp only [Function.mem_support, ne_eq] at hn
        by_contra h; exact hn (ite_eq_right_iff.mpr fun hc ↦ (h hc).elim)
    have htsum_eq_S : (∑' m : S, g m.val) =
        ∑' n : ℕ, if 1 ≤ n ∧ n.primeFactors ⊆ P then g n else 0 := by
      symm
      rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | 1 ≤ n ∧ n.primeFactors ⊆ P})]
      · exact tsum_congr fun ⟨m, hm1, hmP⟩ ↦ by simp [hm1, hmP]
      · intro n hn; simp only [Function.mem_support, ne_eq] at hn
        by_contra h; exact hn (ite_eq_right_iff.mpr fun hc ↦ (h hc).elim)
    rw [htsum_eq_T, ← e.tsum_eq]
    have hfun : (fun km : ℕ × S ↦ g (e km).val) = fun km ↦ g p ^ km.1 * g km.2.val := by
      ext ⟨k, m⟩
      simp [e, hgmul _ _ (Nat.one_le_pow k p hp.pos) m.property.1, hgpow k]
    rw [hfun, ← tsum_mul_tsum_of_summable_norm hsummK hsummS, htsum_eq_S, htsumP,
      tsum_geometric_of_norm_lt_one hgp, Finset.prod_insert hpP]

private lemma tsum_factored_squarefree {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℂ} (hg1 : g 1 = 1) (hgmul : ∀ a b, Nat.Coprime a b → g (a * b) = g a * g b)
    (hgsq : ∀ n, ¬ Squarefree n → g n = 0) :
    (∑' n : ℕ, if 1 ≤ n ∧ n.primeFactors ⊆ P then g n else 0) =
      ∏ p ∈ P, (1 + g p) := by
  classical
  have hprod_sq : ∀ Q : Finset ℕ, Q ⊆ P → Squarefree (∏ p ∈ Q, p) := fun Q hQP ↦ by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro r hr hsq
    have hmem : r ∈ Q := by
      have hr_dvd : r ∣ ∏ p ∈ Q, p := (dvd_mul_right r r).trans hsq
      obtain ⟨q, hqQ, hrq⟩ := (prime_dvd_prod_iff hr Q).mp hr_dvd
      rwa [(Nat.prime_dvd_prime_iff_eq hr (hP q (hQP hqQ))).mp hrq]
    have hsplit : ∏ p ∈ Q, p = r * ∏ p ∈ Q.erase r, p := (Finset.mul_prod_erase Q id hmem).symm
    have hdvd_erase : r ∣ ∏ p ∈ Q.erase r, p := by
      rw [hsplit] at hsq
      exact (Nat.mul_dvd_mul_iff_left hr.pos).mp hsq
    obtain ⟨q, hqE, hrq⟩ := (prime_dvd_prod_iff hr (Q.erase r)).mp hdvd_erase
    have hqp := (Nat.prime_dvd_prime_iff_eq hr (hP q (hQP (Finset.mem_of_mem_erase hqE)))).mp hrq
    exact (Finset.ne_of_mem_erase hqE) hqp.symm
  have hprod_val : ∀ Q : Finset ℕ, Q ⊆ P → g (∏ p ∈ Q, p) = ∏ p ∈ Q, g p := fun Q hQP ↦ by
    induction Q using Finset.induction_on with
    | empty => simpa using hg1
    | insert a s has ih =>
      have haP : a ∈ P := hQP (Finset.mem_insert_self a s)
      have hsP : s ⊆ P := Finset.Subset.trans (Finset.subset_insert a s) hQP
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        refine Nat.Coprime.prod_right fun q hqs ↦ ?_
        have hne : a ≠ q := fun h ↦ has (h ▸ hqs)
        exact (Nat.coprime_primes (hP a haP) (hP q (hsP hqs))).mpr hne
      rw [Finset.prod_insert has, Finset.prod_insert has, hgmul _ _ hcop, ih hsP]
  have hsupp : Function.support (fun n : ℕ ↦ if 1 ≤ n ∧ n.primeFactors ⊆ P then g n else 0) ⊆
      (P.powerset.image (fun Q ↦ ∏ p ∈ Q, p) : Set ℕ) := by
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    have hcond : 1 ≤ n ∧ n.primeFactors ⊆ P := by
      by_contra h; exact hn (ite_eq_right_iff.mpr fun hc ↦ (h hc).elim)
    have hsq : Squarefree n := by
      by_contra hnsq
      exact hn (by rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, hgsq n hnsq])
    simp only [Finset.coe_image, Finset.coe_powerset, Set.mem_image]
    refine ⟨n.primeFactors, hcond.2, ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hsq
  rw [tsum_eq_sum (s := P.powerset.image (fun Q ↦ ∏ p ∈ Q, p)) fun n hn ↦ by
    by_contra hne; exact hn (hsupp hne)]
  rw [Finset.sum_image]
  · rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    have hQP : Q ⊆ P := Finset.mem_powerset.mp hQ
    have hpos : 1 ≤ ∏ p ∈ Q, p :=
      Finset.one_le_prod fun p hp ↦ (hP p (hQP hp)).one_le
    have hpf : (∏ p ∈ Q, p).primeFactors ⊆ P := fun q hq ↦ by
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      obtain ⟨r, hrQ, hqr⟩ :=
        (prime_dvd_prod_iff hq_prime Q).mp (Nat.dvd_of_mem_primeFactors hq)
      have := (Nat.prime_dvd_prime_iff_eq hq_prime (hP r (hQP hrQ))).mp hqr
      exact this ▸ hQP hrQ
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hpos, hpf⟩).elim, hprod_val Q hQP]
  · intro Q₁ hQ₁ Q₂ hQ₂ heq
    have hQ₁P := Finset.mem_powerset.mp hQ₁
    have hQ₂P := Finset.mem_powerset.mp hQ₂
    have hpf : ∀ Q : Finset ℕ, Q ⊆ P → (∏ p ∈ Q, p).primeFactors = Q := fun Q hQP ↦ by
      ext r; rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hr, hdvd, _⟩
        obtain ⟨q, hqQ, hrq⟩ := (prime_dvd_prod_iff hr Q).mp hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hr (hP q (hQP hqQ))).mp hrq]
      · intro hrQ
        have hposQ : 1 ≤ ∏ q ∈ Q, q := Finset.one_le_prod fun q hq ↦ (hP q (hQP hq)).one_le
        exact ⟨hP r (hQP hrQ), Finset.dvd_prod_of_mem id hrQ, by omega⟩
    dsimp only at heq
    rw [← hpf Q₁ hQ₁P, heq, hpf Q₂ hQ₂P]

/-- Truncated random Dirichlet series (Euler product) $F_y(s) = \sum_{P(n) \le y} f(n) n^{-s}$. -/
def eulerProd (f : ℕ → Ω → ℂ) (y : ℝ) (s : ℂ) (ω : Ω) : ℂ :=
  ∑' n : ℕ, if 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y then f n ω * (n : ℂ) ^ (-s) else 0

theorem eulerProd_def (f : ℕ → Ω → ℂ) (y : ℝ) (s : ℂ) (ω : Ω) :
    eulerProd f y s ω =
      ∑' n : ℕ, if 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y then f n ω * (n : ℂ) ^ (-s) else 0 := by
  rfl

@[simp] theorem eulerProd_apply (f : ℕ → Ω → ℂ) (y : ℝ) (s : ℂ) (ω : Ω) :
    eulerProd f y s ω =
      ∑' n : ℕ, if 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y then f n ω * (n : ℂ) ^ (-s) else 0 := by
  rfl

/-- At $y = 1$, the truncated Euler product collapses to $f(1)$. -/
theorem eulerProd_one (f : ℕ → Ω → ℂ) (s : ℂ) (ω : Ω) :
    eulerProd f 1 s ω = f 1 ω := by
  rw [eulerProd_def]
  have hcond : ∀ n : ℕ, (1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ 1) ↔ n = 1 := fun n ↦ by
    constructor
    · rintro ⟨hn1, hle⟩
      by_contra hne
      have hp := prime_largestPrimeFactor (show 2 ≤ n by omega)
      have : (2 : ℝ) ≤ (largestPrimeFactor n : ℝ) := by exact_mod_cast hp.two_le
      linarith
    · rintro rfl; simp [largestPrimeFactor_one]
  simp_rw [hcond]
  rw [tsum_ite_eq]
  simp

/-- Invariance of `eulerProd` under replacing $y \ge 1$ by $\lfloor y \rfloor$. -/
theorem eulerProd_eq_floor (f : ℕ → Ω → ℂ) {y : ℝ} (hy : 1 ≤ y) (s : ℂ) (ω : Ω) :
    eulerProd f y s ω = eulerProd f (⌊y⌋₊ : ℝ) s ω := by
  simp only [eulerProd_def]
  refine tsum_congr fun n ↦ ?_
  have hiff : (largestPrimeFactor n : ℝ) ≤ y ↔ (largestPrimeFactor n : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
    rw [Nat.cast_le, Nat.le_floor_iff (by linarith)]
  simp [hiff]

/-- Invariance of `eulerProd` across intervals $(y_1, y_2]$ containing no primes. -/
theorem eulerProd_eq_of_no_prime (f : ℕ → Ω → ℂ) {y₁ y₂ : ℝ} (hy₁ : 1 ≤ y₁) (hy₁₂ : y₁ ≤ y₂)
    (hno : ∀ p : ℕ, p.Prime → y₁ < (p : ℝ) → y₂ < (p : ℝ)) (s : ℂ) (ω : Ω) :
    eulerProd f y₁ s ω = eulerProd f y₂ s ω := by
  simp only [eulerProd_def]
  refine tsum_congr fun n ↦ ?_
  have hiff : (largestPrimeFactor n : ℝ) ≤ y₁ ↔ (largestPrimeFactor n : ℝ) ≤ y₂ := by
    constructor
    · exact fun h ↦ h.trans hy₁₂
    · intro hle
      by_cases hn2 : 2 ≤ n
      · by_contra hgt; push Not at hgt
        exact (not_le_of_gt (hno _ (prime_largestPrimeFactor hn2) hgt)) hle
      · have h1 : largestPrimeFactor n = 1 := by
          rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
          · exact largestPrimeFactor_zero
          · exact largestPrimeFactor_one
        simpa [h1] using hy₁
  simp [hiff]

variable [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}

private lemma norm_natCast_cpow_neg {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]

/-- **Steinhaus Euler product factorization:** for $y \ge 1$ and $\mathrm{Re}(s) > 0$,
$F_y(s) = \prod_{p \le y} (1 - f(p) p^{-s})^{-1}$. -/
theorem IsSteinhausRandomMult.eulerProd_eq_prod (hf : IsSteinhausRandomMult μ f) {y : ℝ}
    (hy : 1 ≤ y) {s : ℂ} (hs : 0 < s.re) (ω : Ω) :
    eulerProd f y s ω = ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - f p ω * (p : ℂ) ^ (-s))⁻¹ := by
  rw [eulerProd_def]
  have hcond : ∀ n : ℕ, (1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y) ↔
      (1 ≤ n ∧ n.primeFactors ⊆ Nat.primesLE ⌊y⌋₊) := fun n ↦
    ⟨fun ⟨hn, hle⟩ ↦ ⟨hn, (largestPrimeFactor_le_iff_primeFactors_subset hy hn).mp hle⟩,
     fun ⟨hn, hsub⟩ ↦ ⟨hn, (largestPrimeFactor_le_iff_primeFactors_subset hy hn).mpr hsub⟩⟩
  simp_rw [hcond]
  refine (tsum_factored_completely_mult (fun p hp ↦ (Nat.mem_primesLE.mp hp).2)
    (by simp [hf.apply_one])
    (fun a b _ _ ↦ by rw [hf.map_mul, Nat.cast_mul, Complex.natCast_mul_cpow]; ring)
    (fun p hp ↦ ?_)).2
  have hp_prime := (Nat.mem_primesLE.mp hp).2
  rw [norm_mul, hf.norm_prime hp_prime ω, one_mul, norm_natCast_cpow_neg hp_prime.one_le]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp_prime.one_lt) (by linarith)

/-- **Rademacher Euler product factorization:** for $y \ge 1$ and any $s \in \mathbb{C}$,
$F_y(s) = \prod_{p \le y} (1 + f(p) p^{-s})$. -/
theorem IsRademacherRandomMult.eulerProd_eq_prod (hf : IsRademacherRandomMult μ f) {y : ℝ}
    (hy : 1 ≤ y) (s : ℂ) (ω : Ω) :
    eulerProd f y s ω = ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + f p ω * (p : ℂ) ^ (-s)) := by
  rw [eulerProd_def]
  have hcond : ∀ n : ℕ, (1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y) ↔
      (1 ≤ n ∧ n.primeFactors ⊆ Nat.primesLE ⌊y⌋₊) := fun n ↦
    ⟨fun ⟨hn, hle⟩ ↦ ⟨hn, (largestPrimeFactor_le_iff_primeFactors_subset hy hn).mp hle⟩,
     fun ⟨hn, hsub⟩ ↦ ⟨hn, (largestPrimeFactor_le_iff_primeFactors_subset hy hn).mpr hsub⟩⟩
  simp_rw [hcond]
  exact tsum_factored_squarefree (fun p hp ↦ (Nat.mem_primesLE.mp hp).2)
    (by simp [hf.apply_one])
    (fun a b hcop ↦ by
      rw [hf.map_mul_of_coprime hcop, Nat.cast_mul, Complex.natCast_mul_cpow]; ring)
    (fun n hn ↦ by simp [hf.apply_of_not_squarefree hn])

private lemma primesLE_prime_eq_insert {p : ℕ} (hp : p.Prime) :
    Nat.primesLE p = insert p (Nat.primesLE (p - 1)) := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  conv_lhs => rw [← hp1, Nat.primesLE_succ]
  rw [hp1, ite_eq_left_iff.mpr fun h ↦ (h hp).elim]

private lemma notMem_primesLE_pred {p : ℕ} (hp : p.Prime) :
    p ∉ Nat.primesLE (p - 1) := by
  rw [Nat.mem_primesLE]
  have := hp.one_le
  omega

/-- Prime-step factorization of the Steinhaus Euler product at a prime $p$. -/
theorem IsSteinhausRandomMult.eulerProd_prime_eq_mul_pred (hf : IsSteinhausRandomMult μ f)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) (ω : Ω) :
    eulerProd f (p : ℝ) s ω =
      (1 - f p ω * (p : ℂ) ^ (-s))⁻¹ * eulerProd f ((p - 1 : ℕ) : ℝ) s ω := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hpred1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ p - 1 by have := hp.two_le; omega)
  rw [hf.eulerProd_eq_prod hp1 hs ω, hf.eulerProd_eq_prod hpred1 hs ω,
    Nat.floor_natCast, Nat.floor_natCast, primesLE_prime_eq_insert hp,
    Finset.prod_insert (notMem_primesLE_pred hp)]

/-- Prime-step factorization of the Rademacher Euler product at a prime $p$. -/
theorem IsRademacherRandomMult.eulerProd_prime_eq_mul_pred (hf : IsRademacherRandomMult μ f)
    {p : ℕ} (hp : p.Prime) (s : ℂ) (ω : Ω) :
    eulerProd f (p : ℝ) s ω =
      (1 + f p ω * (p : ℂ) ^ (-s)) * eulerProd f ((p - 1 : ℕ) : ℝ) s ω := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hpred1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ p - 1 by have := hp.two_le; omega)
  rw [hf.eulerProd_eq_prod hp1 s ω, hf.eulerProd_eq_prod hpred1 s ω,
    Nat.floor_natCast, Nat.floor_natCast, primesLE_prime_eq_insert hp,
    Finset.prod_insert (notMem_primesLE_pred hp)]

/-- At $y = 1$, `eulerProd` equals $1$ for any Steinhaus or Rademacher model. -/
theorem IsRandomMultiplicative.eulerProd_one (hf : IsRandomMultiplicative μ f) (s : ℂ) (ω : Ω) :
    eulerProd f 1 s ω = 1 := by
  rw [RandomMultiplicative.eulerProd_one, hf.apply_one]

/-- $\mathcal{F}_y$-measurability of the truncated Euler product $F_y(s)$ for $y \ge 1$ and
$\mathrm{Re}(s) > 0$. -/
theorem IsRandomMultiplicative.measurable_eulerProd_primeSigma (hf : IsRandomMultiplicative μ f)
    {y : ℝ} (hy : 1 ≤ y) {s : ℂ} (hs : 0 < s.re) :
    Measurable[primeSigma f y] (eulerProd f y s) := by
  rcases isRandomMultiplicative_iff.mp hf with hS | hR
  · have heq : eulerProd f y s = fun ω ↦
        ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - f p ω * (p : ℂ) ^ (-s))⁻¹ :=
      funext (hS.eulerProd_eq_prod hy hs)
    rw [heq]
    refine Finset.measurable_prod _ fun p hp ↦ ?_
    obtain ⟨hple, hp_prime⟩ := Nat.mem_primesLE.mp hp
    have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp hple
    exact ((measurable_const.sub ((measurable_prime_primeSigma hp_prime hpy).mul_const _)).inv)
  · have heq : eulerProd f y s = fun ω ↦
        ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + f p ω * (p : ℂ) ^ (-s)) :=
      funext (hR.eulerProd_eq_prod hy s)
    rw [heq]
    refine Finset.measurable_prod _ fun p hp ↦ ?_
    obtain ⟨hple, hp_prime⟩ := Nat.mem_primesLE.mp hp
    have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp hple
    exact measurable_const.add ((measurable_prime_primeSigma hp_prime hpy).mul_const _)

private lemma summable_smooth_rpow_neg {y σ : ℝ} (hy : 1 ≤ y) (hσ : 0 < σ) :
    Summable (fun n : ℕ ↦ if 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y then (n : ℝ) ^ (-σ) else 0) ∧
      (∑' n : ℕ, if 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y then (n : ℝ) ^ (-σ) else 0) =
        ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have hcond : ∀ n : ℕ, (1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y) ↔
      (1 ≤ n ∧ n.primeFactors ⊆ Nat.primesLE ⌊y⌋₊) := fun n ↦
    ⟨fun ⟨hn, hle⟩ ↦ ⟨hn, (largestPrimeFactor_le_iff_primeFactors_subset hy hn).mp hle⟩,
     fun ⟨hn, hsub⟩ ↦ ⟨hn, (largestPrimeFactor_le_iff_primeFactors_subset hy hn).mpr hsub⟩⟩
  have hmain := tsum_factored_completely_mult (P := Nat.primesLE ⌊y⌋₊)
    (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) (g := fun n : ℕ ↦ Complex.ofReal ((n : ℝ) ^ (-σ)))
    (by simp)
    (fun a b _ _ ↦ by
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b), Complex.ofReal_mul])
    (fun p hp ↦ by
      have hp_prime := (Nat.mem_primesLE.mp hp).2
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp_prime.one_lt) (by linarith))
  refine ⟨?_, ?_⟩
  · refine hmain.1.congr fun n ↦ ?_
    simp_rw [hcond n]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    · rfl
  · apply Complex.ofReal_injective
    have hlhs : Complex.ofReal (∑' n : ℕ, if 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y then
          (n : ℝ) ^ (-σ) else 0) =
        ∑' n : ℕ, if 1 ≤ n ∧ n.primeFactors ⊆ Nat.primesLE ⌊y⌋₊ then
          Complex.ofReal ((n : ℝ) ^ (-σ)) else 0 := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      simp_rw [hcond n]
      split_ifs <;> simp
    rw [hlhs, hmain.2]
    push_cast
    rfl

private lemma summable_eulerProd_norm (hf : IsRandomMultiplicative μ f) {y : ℝ} (hy : 1 ≤ y)
    {s : ℂ} (hs : 0 < s.re) (ω : Ω) :
    Summable (fun n : ℕ ↦
      ‖if 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y then f n ω * (n : ℂ) ^ (-s) else 0‖) := by
  refine (summable_smooth_rpow_neg hy hs).1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  split_ifs with h
  · rw [norm_mul, norm_natCast_cpow_neg h.1]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) (hf.norm_le_one n ω)
  · simp

/-- Pointwise upper bound on the truncated Euler product on $\mathrm{Re}(s) > 0$. -/
theorem IsRandomMultiplicative.norm_eulerProd_le_prod (hf : IsRandomMultiplicative μ f)
    {y : ℝ} (hy : 1 ≤ y) {s : ℂ} (hs : 0 < s.re) (ω : Ω) :
    ‖eulerProd f y s ω‖ ≤ ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-s.re))⁻¹ := by
  rw [eulerProd_def]
  calc
    ‖∑' n : ℕ, if 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y then f n ω * (n : ℂ) ^ (-s) else 0‖
      ≤ ∑' n : ℕ, ‖if 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y then
          f n ω * (n : ℂ) ^ (-s) else 0‖ :=
        norm_tsum_le_tsum_norm (summable_eulerProd_norm hf hy hs ω)
    _ ≤ ∑' n : ℕ, if 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y then (n : ℝ) ^ (-s.re) else 0 := by
        refine (summable_eulerProd_norm hf hy hs ω).tsum_le_tsum (fun n ↦ ?_)
          (summable_smooth_rpow_neg hy hs).1
        split_ifs with h
        · rw [norm_mul, norm_natCast_cpow_neg h.1]
          exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) (hf.norm_le_one n ω)
        · simp
    _ = ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-s.re))⁻¹ :=
        (summable_smooth_rpow_neg hy hs).2

/-! ### 2. Mean-Square Normalization `eulerMeanSq` -/

/-- Mean-square normalization $C_f(y) = \mathbb{E}[|F_y(1/2)|^2]$ of the truncated Euler product. -/
def eulerMeanSq (μ : Measure Ω) (f : ℕ → Ω → ℂ) (y : ℝ) : ℝ :=
  ∫ ω, ‖eulerProd f y (1 / 2 : ℂ) ω‖ ^ 2 ∂μ

theorem eulerMeanSq_def (μ : Measure Ω) (f : ℕ → Ω → ℂ) (y : ℝ) :
    eulerMeanSq μ f y = ∫ ω, ‖eulerProd f y (1 / 2 : ℂ) ω‖ ^ 2 ∂μ := by rfl

@[simp] theorem eulerMeanSq_apply (μ : Measure Ω) (f : ℕ → Ω → ℂ) (y : ℝ) :
    eulerMeanSq μ f y = ∫ ω, ‖eulerProd f y (1 / 2 : ℂ) ω‖ ^ 2 ∂μ := by rfl

theorem eulerMeanSq_nonneg (μ : Measure Ω) (f : ℕ → Ω → ℂ) (y : ℝ) :
    0 ≤ eulerMeanSq μ f y :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Convergence of smooth Dirichlet partial sums to `eulerProd` on $\mathrm{Re}(s) > 0$. -/
theorem IsRandomMultiplicative.tendsto_partial_eulerProd (hf : IsRandomMultiplicative μ f)
    {y : ℝ} (hy : 1 ≤ y) {s : ℂ} (hs : 0 < s.re) (ω : Ω) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Nat.smoothUpToReal (N : ℝ) y, (n : ℂ) ^ (-s) * f n ω)
      atTop (𝓝 (eulerProd f y s ω)) := by
  have hsum := (summable_eulerProd_norm hf hy hs ω).of_norm
  have htend := hsum.hasSum.tendsto_sum_nat
  have hshift : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
      if 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y then f n ω * (n : ℂ) ^ (-s) else 0)
      atTop (𝓝 (eulerProd f y s ω)) :=
    htend.comp (tendsto_add_atTop_nat 1)
  refine hshift.congr fun N ↦ ?_
  rw [← Finset.sum_filter, ← filter_largestPrimeFactor_le_eq_smoothUpToReal (N : ℝ) hy,
    Nat.floor_natCast]
  have hfilt : (Finset.range (N + 1)).filter (fun n ↦ 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y) =
      (Finset.Icc 1 N).filter (fun n ↦ (largestPrimeFactor n : ℝ) ≤ y) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, by omega⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨by omega, h1, h3⟩⟩
  rw [hfilt]
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

private lemma integral_norm_eulerProd_sq_steinhaus (hf : IsSteinhausRandomMult μ f) {y : ℝ}
    (hy : 1 ≤ y) (t : ℝ) :
    (∫ ω, ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ) =
      ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹ := by
  have := hf.isProbabilityMeasure
  set s : ℂ := (1 / 2 : ℝ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_pos : 0 < s.re := by linarith
  set C : ℝ := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  let F : ℕ → Ω → ℝ := fun N ω ↦ ‖∑ n ∈ Nat.smoothUpToReal (N : ℝ) y, (n : ℂ) ^ (-s) * f n ω‖ ^ 2
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) μ := fun N ↦ by
    have hm : Measurable (fun ω ↦ ∑ n ∈ Nat.smoothUpToReal (N : ℝ) y, (n : ℂ) ^ (-s) * f n ω) :=
      Finset.measurable_sum _ fun n _ ↦ measurable_const.mul (hf.measurable n)
    exact (hm.norm.pow_const 2).aestronglyMeasurable
  have hF_bound : ∀ N, ∀ᵐ ω ∂μ, ‖F N ω‖ ≤ C ^ 2 := fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖∑ n ∈ Nat.smoothUpToReal (N : ℝ) y, (n : ℂ) ^ (-s) * f n ω‖ ≤ C := by
      calc
        ‖∑ n ∈ Nat.smoothUpToReal (N : ℝ) y, (n : ℂ) ^ (-s) * f n ω‖
          ≤ ∑ n ∈ Nat.smoothUpToReal (N : ℝ) y, ‖(n : ℂ) ^ (-s) * f n ω‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Nat.smoothUpToReal (N : ℝ) y, (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn1 : 1 ≤ n := (Nat.mem_smoothUpToReal.mp hn).1.1
            rw [norm_mul, norm_natCast_cpow_neg hn1, hs_re]
            exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg n) _)
              (hf.norm_le_one n ω)
        _ ≤ C := Nat.sum_smoothUpToReal_rpow_neg_le_prod (by linarith) (by positivity)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hF_lim : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ F N ω) atTop (𝓝 (‖eulerProd f y s ω‖ ^ 2)) :=
    Filter.Eventually.of_forall fun ω ↦
      ((hf.isRandomMultiplicative.tendsto_partial_eulerProd hy hs_pos ω).norm).pow 2
  have hlim_int : Tendsto (fun N ↦ ∫ ω, F N ω ∂μ) atTop (𝓝 (∫ ω, ‖eulerProd f y s ω‖ ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C ^ 2) hF_meas (integrable_const _)
      hF_bound hF_lim
  have hF_eval : ∀ N : ℕ, (∫ ω, F N ω ∂μ) =
      ∑ n ∈ Finset.range (N + 1),
        if 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y then (n : ℝ) ^ (- (1 : ℝ)) else 0 := fun N ↦ by
    rw [hf.integral_norm_sum_mul_sq]
    have hfilt1 : (Nat.smoothUpToReal (N : ℝ) y).filter (· ≠ 0) = Nat.smoothUpToReal (N : ℝ) y :=
      Finset.filter_true_of_mem fun n hn ↦ by have := (Nat.mem_smoothUpToReal.mp hn).1.1; omega
    rw [hfilt1, ← filter_largestPrimeFactor_le_eq_smoothUpToReal (N : ℝ) hy, Nat.floor_natCast]
    have hfilt2 : (Finset.range (N + 1)).filter (fun n ↦ 1 ≤ n ∧ (largestPrimeFactor n : ℝ) ≤ y) =
        (Finset.Icc 1 N).filter (fun n ↦ (largestPrimeFactor n : ℝ) ≤ y) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, by omega⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨by omega, h1, h3⟩⟩
    rw [← Finset.sum_filter, hfilt2]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    rw [norm_natCast_cpow_neg hn1, hs_re, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hlim_sum : Tendsto (fun N ↦ ∫ ω, F N ω ∂μ) atTop
      (𝓝 (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹)) := by
    simp_rw [hF_eval]
    have h1 := (summable_smooth_rpow_neg hy (show (0 : ℝ) < 1 by norm_num))
    have htend := (h1.1.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    rw [h1.2] at htend
    have hprod_eq : ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ =
        ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹ :=
      Finset.prod_congr rfl fun p _ ↦ by rw [Real.rpow_neg_one, one_div]
    rwa [hprod_eq] at htend
  exact tendsto_nhds_unique hlim_int hlim_sum

private lemma integral_norm_eulerProd_sq_rademacher (hf : IsRademacherRandomMult μ f) {y : ℝ}
    (hy : 1 ≤ y) (t : ℝ) :
    (∫ ω, ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ) =
      ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ)) := by
  have := hf.isProbabilityMeasure
  set s : ℂ := (1 / 2 : ℝ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 := by simp [s]
  let P := Nat.primesLE ⌊y⌋₊
  let J : Finset ℕ := P.powerset.image (fun Q ↦ ∏ p ∈ Q, p)
  have hprod_mem : ∀ n : ℕ, 1 ≤ n → (largestPrimeFactor n : ℝ) ≤ y → Squarefree n → n ∈ J := by
    intro n hn1 hle hsq
    have hsub : n.primeFactors ⊆ P := (largestPrimeFactor_le_iff_primeFactors_subset hy hn1).mp hle
    exact Finset.mem_image.mpr ⟨n.primeFactors, Finset.mem_powerset.mpr hsub,
      Nat.prod_primeFactors_of_squarefree hsq⟩
  have heuler_eq_sum : ∀ ω : Ω, eulerProd f y s ω = ∑ n ∈ J, (n : ℂ) ^ (-s) * f n ω := fun ω ↦ by
    rw [eulerProd_def]
    rw [tsum_eq_sum (s := J) fun n hnJ ↦ ?_]
    · refine Finset.sum_congr rfl fun n hnJ ↦ ?_
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hnJ
      have hQP : Q ⊆ P := Finset.mem_powerset.mp hQ
      have hpos : 1 ≤ ∏ p ∈ Q, p :=
        Finset.one_le_prod fun p hp ↦ ((Nat.mem_primesLE.mp (hQP hp)).2).one_le
      have hpf : (∏ p ∈ Q, p).primeFactors ⊆ P := fun q hq ↦ by
        have hq_prime := Nat.prime_of_mem_primeFactors hq
        obtain ⟨r, hrQ, hqr⟩ := (prime_dvd_prod_iff hq_prime Q).mp
          (Nat.dvd_of_mem_primeFactors hq)
        have hr_prime := (Nat.mem_primesLE.mp (hQP hrQ)).2
        exact ((Nat.prime_dvd_prime_iff_eq hq_prime hr_prime).mp hqr) ▸ hQP hrQ
      rw [ite_eq_left_iff.mpr fun h ↦
        (h ⟨hpos, (largestPrimeFactor_le_iff_primeFactors_subset hy hpos).mpr hpf⟩).elim,
        mul_comm]
    · split_ifs with h
      · by_cases hsq : Squarefree n
        · exact (hnJ (hprod_mem n h.1 h.2 hsq)).elim
        · simp [hf.apply_of_not_squarefree hsq]
      · rfl
  simp_rw [heuler_eq_sum]
  rw [hf.integral_norm_sum_mul_sq]
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hJ_sq : J.filter Squarefree = J := Finset.filter_true_of_mem fun n hnJ ↦ by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hnJ
    have hQP := Finset.mem_powerset.mp hQ
    rw [Nat.squarefree_iff_prime_squarefree]
    intro r hr hsq
    have hmem : r ∈ Q := by
      have hr_dvd : r ∣ ∏ p ∈ Q, p := (dvd_mul_right r r).trans hsq
      obtain ⟨q, hqQ, hrq⟩ := (prime_dvd_prod_iff hr Q).mp hr_dvd
      rwa [(Nat.prime_dvd_prime_iff_eq hr (hP_prime q (hQP hqQ))).mp hrq]
    have hsplit : ∏ p ∈ Q, p = r * ∏ p ∈ Q.erase r, p := (Finset.mul_prod_erase Q id hmem).symm
    have hdvd_erase : r ∣ ∏ p ∈ Q.erase r, p := by
      rw [hsplit] at hsq
      exact (Nat.mul_dvd_mul_iff_left hr.pos).mp hsq
    obtain ⟨q, hqE, hrq⟩ := (prime_dvd_prod_iff hr (Q.erase r)).mp hdvd_erase
    exact (Finset.ne_of_mem_erase hqE)
      ((Nat.prime_dvd_prime_iff_eq hr (hP_prime q (hQP (Finset.mem_of_mem_erase hqE)))).mp hrq).symm
  rw [hJ_sq, Finset.sum_image]
  · rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    have hQP := Finset.mem_powerset.mp hQ
    have hpos : 1 ≤ ∏ p ∈ Q, p := Finset.one_le_prod fun p hp ↦ (hP_prime p (hQP hp)).one_le
    rw [norm_natCast_cpow_neg hpos, hs_re, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
    rw [Real.rpow_neg_one]
  · intro Q₁ hQ₁ Q₂ hQ₂ heq
    have hpf : ∀ Q : Finset ℕ, Q ⊆ P → (∏ p ∈ Q, p).primeFactors = Q := fun Q hQP ↦ by
      ext r; rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hr, hdvd, _⟩
        obtain ⟨q, hqQ, hrq⟩ := (prime_dvd_prod_iff hr Q).mp hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hr (hP_prime q (hQP hqQ))).mp hrq]
      · intro hrQ
        have hposQ : 1 ≤ ∏ q ∈ Q, q :=
          Finset.one_le_prod fun q hq ↦ (hP_prime q (hQP hq)).one_le
        exact ⟨hP_prime r (hQP hrQ), Finset.dvd_prod_of_mem id hrQ, by omega⟩
    dsimp only at heq
    rw [← hpf Q₁ (Finset.mem_powerset.mp hQ₁), heq, hpf Q₂ (Finset.mem_powerset.mp hQ₂)]

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ s, 1 ≤ g i) : 1 ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := hg a (Finset.mem_insert_self a s)
    have hs1 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_le_prod_of_subset_real {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    {g : ι → ℝ} (hg : ∀ i ∈ t, 1 ≤ g i) : ∏ i ∈ s, g i ≤ ∏ i ∈ t, g i := by
  classical
  have hdiff : 1 ≤ ∏ i ∈ t \ s, g i :=
    one_le_prod_real _ fun i hi ↦ hg i (Finset.mem_sdiff.mp hi).1
  have hpos : 0 ≤ ∏ i ∈ s, g i :=
    le_trans zero_le_one (one_le_prod_real s fun i hi ↦ hg i (hst hi))
  have hunion : t = s ∪ (t \ s) := (Finset.union_sdiff_of_subset hst).symm
  rw [hunion, Finset.prod_union Finset.disjoint_sdiff]
  nlinarith

/-- **Steinhaus mean-square product formula:**
$C_f(y) = \prod_{p \le y} (1 - 1/p)^{-1}$ for $y \ge 1$. -/
theorem IsSteinhausRandomMult.eulerMeanSq_eq_prod (hf : IsSteinhausRandomMult μ f) {y : ℝ}
    (hy : 1 ≤ y) :
    eulerMeanSq μ f y = ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹ := by
  simpa [eulerMeanSq_def] using integral_norm_eulerProd_sq_steinhaus hf hy 0

/-- **Rademacher mean-square product formula:**
$C_f(y) = \prod_{p \le y} (1 + 1/p)$ for $y \ge 1$. -/
theorem IsRademacherRandomMult.eulerMeanSq_eq_prod (hf : IsRademacherRandomMult μ f) {y : ℝ}
    (hy : 1 ≤ y) :
    eulerMeanSq μ f y = ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ)) := by
  simpa [eulerMeanSq_def] using integral_norm_eulerProd_sq_rademacher hf hy 0

/-- **Vertical-line $L^2$ invariance:** for all $y \ge 1$ and $t \in \mathbb{R}$,
$\mathbb{E}[|F_y(1/2 + it)|^2] = C_f(y)$. -/
theorem IsRandomMultiplicative.integral_norm_eulerProd_sq_eq_eulerMeanSq
    (hf : IsRandomMultiplicative μ f) {y : ℝ} (hy : 1 ≤ y) (t : ℝ) :
    (∫ ω, ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ) = eulerMeanSq μ f y := by
  rcases isRandomMultiplicative_iff.mp hf with hS | hR
  · rw [integral_norm_eulerProd_sq_steinhaus hS hy t, hS.eulerMeanSq_eq_prod hy]
  · rw [integral_norm_eulerProd_sq_rademacher hR hy t, hR.eulerMeanSq_eq_prod hy]

/-- Lower bound $1 \le C_f(y)$ for all $y \ge 1$. -/
theorem IsRandomMultiplicative.one_le_eulerMeanSq (hf : IsRandomMultiplicative μ f) {y : ℝ}
    (hy : 1 ≤ y) : 1 ≤ eulerMeanSq μ f y := by
  rcases isRandomMultiplicative_iff.mp hf with hS | hR
  · rw [hS.eulerMeanSq_eq_prod hy]
    refine one_le_prod_real _ fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hle : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    rw [one_le_inv₀ (by linarith)]
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith
  · rw [hR.eulerMeanSq_eq_prod hy]
    refine one_le_prod_real _ fun p _ ↦ ?_
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith

/-- Strict positivity $0 < C_f(y)$ for all $y \ge 1$. -/
theorem IsRandomMultiplicative.eulerMeanSq_pos (hf : IsRandomMultiplicative μ f) {y : ℝ}
    (hy : 1 ≤ y) : 0 < eulerMeanSq μ f y :=
  lt_of_lt_of_le zero_lt_one (hf.one_le_eulerMeanSq hy)

/-- Normalization $C_f(1) = 1$. -/
theorem IsRandomMultiplicative.eulerMeanSq_one (hf : IsRandomMultiplicative μ f) :
    eulerMeanSq μ f 1 = 1 := by
  rcases isRandomMultiplicative_iff.mp hf with hS | hR
  · rw [hS.eulerMeanSq_eq_prod le_rfl]; simp [Nat.primesLE_one]
  · rw [hR.eulerMeanSq_eq_prod le_rfl]; simp [Nat.primesLE_one]

/-- Monotonicity of $C_f(y)$ in $y \ge 1$. -/
theorem IsRandomMultiplicative.eulerMeanSq_mono (hf : IsRandomMultiplicative μ f) {y₁ y₂ : ℝ}
    (h1 : 1 ≤ y₁) (h12 : y₁ ≤ y₂) : eulerMeanSq μ f y₁ ≤ eulerMeanSq μ f y₂ := by
  have h2 : 1 ≤ y₂ := h1.trans h12
  have hsub : Nat.primesLE ⌊y₁⌋₊ ⊆ Nat.primesLE ⌊y₂⌋₊ := Nat.primesLE_mono (Nat.floor_mono h12)
  rcases isRandomMultiplicative_iff.mp hf with hS | hR
  · rw [hS.eulerMeanSq_eq_prod h1, hS.eulerMeanSq_eq_prod h2]
    refine prod_le_prod_of_subset_real hsub fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hle : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    rw [one_le_inv₀ (by linarith)]
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith
  · rw [hR.eulerMeanSq_eq_prod h1, hR.eulerMeanSq_eq_prod h2]
    refine prod_le_prod_of_subset_real hsub fun p _ ↦ ?_
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith

/-- Invariance of $C_f(y)$ across intervals $(y_1, y_2]$ containing no primes. -/
theorem IsRandomMultiplicative.eulerMeanSq_eq_of_no_prime (hf : IsRandomMultiplicative μ f)
    {y₁ y₂ : ℝ} (hy₁ : 1 ≤ y₁) (hy₁₂ : y₁ ≤ y₂)
    (hno : ∀ p : ℕ, p.Prime → y₁ < (p : ℝ) → y₂ < (p : ℝ)) :
    eulerMeanSq μ f y₁ = eulerMeanSq μ f y₂ := by
  have _ := hf
  simp only [eulerMeanSq_def]
  congr 1; ext ω
  rw [eulerProd_eq_of_no_prime f hy₁ hy₁₂ hno]

end EulerProduct
end RandomMultiplicative

end

end
