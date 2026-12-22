module

public import PaperLib.NumberTheory.BoundedPrimeGaps.Basic

import PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift
import PaperLib.NumberTheory.CongruentPrimes.SelbergMatrix
import PaperLib.NumberTheory.CongruentPrimes.SimplexConcentration
import PaperLib.NumberTheory.CongruentPrimes.WeightedThetaBombieri
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Unconditional Maynard–Tao Prime Clusters in Arithmetic Progressions

This module assembles the multidimensional Selberg sieve, $W$-trick Chinese Remainder Theorem
modulus lifting, unified gcd-matrix quadratic-form diagonalization, symmetric Maynard simplex
product-measure concentration, and composite-modulus Bombieri–Vinogradov equidistribution to
prove unconditional existence of bounded-gap prime clusters inside coprime arithmetic progressions
under standard Lean axioms:

1. **Elementary progression-cluster base cases and coprimality sharpness**
   (`Nat.admissible_prime_clusters_modEq_zero`, `Nat.admissible_prime_clusters_modEq_one`,
   `Nat.not_prime_clusters_modEq_card_of_not_coprime`,
   `Nat.not_prime_clusters_modEq_zero_two_mod_four`): unconditional $m = 0$ and $m = 1$
   progression-cluster theorems (via Dirichlet's theorem on primes in arithmetic progressions) and
   local greatest-common-divisor obstructions when $(b_0 + h_0, W_0) > 1$.
2. **Progression Selberg sieve moments $S_1$ and $S_2$**: upper bounds for the $S_1$ progression
   weight sum on $[N, 4N) \cap \{n \equiv \nu_0 \pmod W\}$ and lower bounds for the $S_2$
   prime-logarithm sum across shifted coordinates $n + h_j$, cancelling $\varphi(W)$ against the
   Maynard simplex concentration ratio.
3. **Unconditional Maynard–Tao prime clusters in arithmetic progressions**
   (`Nat.maynard_tao_admissible_prime_clusters_modEq`,
   `Nat.maynard_tao_admissible_prime_clusters_modEq_ge`): for every $m \in \mathbb{N}$, there
   exists $k \ge m$ such that every prime-admissible $H \subseteq \mathbb{N}$ of size $|H| = k$
   (or $|H| \ge k$) and every progression $b_0 \pmod{W_0}$ ($W_0 \ge 1$) with $\gcd(b_0 + h, W_0)
   = 1$ for all $h \in H$ yields infinitely many $n \equiv b_0 \pmod{W_0}$ for which $n + H$
   contains at least $m$ primes.

## Main declarations

- `Nat.admissible_prime_clusters_modEq_zero`, `Nat.admissible_prime_clusters_modEq_one`:
  elementary $m = 0$ and Dirichlet $m = 1$ progression-cluster base cases.
- `Nat.not_prime_clusters_modEq_card_of_not_coprime`,
  `Nat.not_prime_clusters_modEq_zero_two_mod_four`: coprimality sharpness obstructions.
- `Nat.maynard_tao_admissible_prime_clusters_modEq`: unconditional Maynard–Tao theorem for
  $m$-prime clusters in coprime arithmetic progressions on exact-cardinality prime-admissible
  sets.
- `Nat.maynard_tao_admissible_prime_clusters_modEq_ge`: subset-monotonicity corollary for
  prime-admissible sets of cardinality at least $k$.
-/

public section

namespace Nat

/-! ### 1. Elementary progression-cluster base cases and coprimality sharpness -/

/-- Unconditional $m = 0$ base case of prime clusters in arithmetic progressions ($k = 0$). -/
theorem admissible_prime_clusters_modEq_zero :
    ∀ H : Finset ℕ, H.card = 0 → H.IsPrimeAdmissible →
      ∀ {W₀ b₀ : ℕ}, 1 ≤ W₀ → (∀ h ∈ H, (b₀ + h).Coprime W₀) →
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≡ b₀ [MOD W₀] ∧
          0 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  refine fun _ _ _ {W₀ b₀} hW₀ _ N ↦ ⟨W₀ * N + b₀, ?_, ?_, Nat.zero_le _⟩
  · exact (Nat.le_mul_of_pos_left N hW₀).trans (Nat.le_add_right _ _)
  · simp [Nat.ModEq]

/-- Unconditional $m = 1$ base case of prime clusters in arithmetic progressions ($k = 1$),
proved directly from Dirichlet's theorem on primes in arithmetic progressions. -/
theorem admissible_prime_clusters_modEq_one :
    ∀ H : Finset ℕ, H.card = 1 → H.IsPrimeAdmissible →
      ∀ {W₀ b₀ : ℕ}, 1 ≤ W₀ → (∀ h ∈ H, (b₀ + h).Coprime W₀) →
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≡ b₀ [MOD W₀] ∧
          1 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  intro H hcard _ W₀ b₀ hW₀ hb₀ N
  obtain ⟨h₀, hh₀⟩ := Finset.card_eq_one.mp hcard
  have hcop : (b₀ + h₀).Coprime W₀ := hb₀ h₀ (hh₀ ▸ Finset.mem_singleton_self h₀)
  obtain ⟨p, hp_gt, hp, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (N + h₀) (by omega : W₀ ≠ 0) hcop
  have hp_add : p - h₀ + h₀ = p := by omega
  refine ⟨p - h₀, by omega, ?_, ?_⟩
  · exact Nat.ModEq.add_right_cancel' h₀ (hp_add.symm ▸ hp_mod)
  · refine Finset.card_pos.mpr ⟨h₀, Finset.mem_filter.mpr ⟨?_, hp_add.symm ▸ hp⟩⟩
    exact hh₀ ▸ Finset.mem_singleton_self h₀

/-- Coprimality obstruction for prime clusters in arithmetic progressions: if $h_0 \in H$,
$1 \le W_0$, and $\gcd(b_0 + h_0, W_0) > 1$, then $n + H$ cannot consist entirely of primes for
arbitrarily large $n \equiv b_0 \pmod{W_0}$. -/
theorem not_prime_clusters_modEq_card_of_not_coprime {H : Finset ℕ} {h₀ W₀ b₀ : ℕ}
    (hh₀ : h₀ ∈ H) (hW₀ : 1 ≤ W₀) (hg : 1 < Nat.gcd (b₀ + h₀) W₀) :
    ¬ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≡ b₀ [MOD W₀] ∧
      H.card ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  let _ := hW₀
  set g := Nat.gcd (b₀ + h₀) W₀
  intro hall
  obtain ⟨n, hn_ge, hn_mod, hn_card⟩ := hall (g + 1)
  have hfilt_eq : H.filter (fun h ↦ Nat.Prime (n + h)) = H :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ H) hn_card
  have hh₀_filt : h₀ ∈ H.filter (fun h ↦ Nat.Prime (n + h)) := by rwa [hfilt_eq]
  have hp : Nat.Prime (n + h₀) := (Finset.mem_filter.mp hh₀_filt).2
  have hmod_g : n + h₀ ≡ b₀ + h₀ [MOD g] :=
    (hn_mod.add_right h₀).of_dvd (Nat.gcd_dvd_right (b₀ + h₀) W₀)
  have hdvd_b : g ∣ b₀ + h₀ := Nat.gcd_dvd_left (b₀ + h₀) W₀
  have hdvd_n : g ∣ n + h₀ := by
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hdvd_b] at hmod_g
    exact Nat.dvd_of_mod_eq_zero hmod_g
  have heq : g = n + h₀ := ((hp.dvd_iff_eq hg.ne').mp hdvd_n).symm
  omega

/-- Concrete sharpness witness on the prime-admissible twin-prime shift set $H = \{0, 2\}$: at
$W_0 = 4$ and $b_0 = 2$ ($\gcd(2 + 0, 4) = 2 > 1$), arbitrarily large $n \equiv 2 \pmod 4$ cannot
make both $n$ and $n + 2$ prime. -/
theorem not_prime_clusters_modEq_zero_two_mod_four :
    ({0, 2} : Finset ℕ).IsPrimeAdmissible ∧
      ¬ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≡ 2 [MOD 4] ∧
        ({0, 2} : Finset ℕ).card ≤
          (({0, 2} : Finset ℕ).filter (fun h ↦ Nat.Prime (n + h))).card :=
  ⟨Finset.isPrimeAdmissible_zero_two,
    not_prime_clusters_modEq_card_of_not_coprime (h₀ := 0) (by simp) (by decide) (by decide)⟩

/-! ### 2. Progression Selberg sieve sum $S_1$ upper bound -/

section SieveMoments

private def apWindow (N W ν₀ : ℕ) : Finset ℕ :=
  (Finset.Ico N (4 * N)).filter (fun n ↦ n ≡ ν₀ [MOD W])

private noncomputable def progressionSieveSum (d W R : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) (n : ℕ) : ℝ :=
  ∑ v ∈ selbergSupportFinset (d + 1) W R,
    if ∀ i, v i ∣ (n + h i) then selbergTupleLambda W R y v else 0

private noncomputable def progressionSieveWeight (d W R : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) (n : ℕ) : ℝ :=
  (progressionSieveSum d W R y h n) ^ 2

private noncomputable def maynardDForm (d W R : ℕ) : ℝ :=
  ∑ u ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ sqfreeCoprimeFinset W R),
    (maynardSimplexTuple (d + 1) W R u) ^ 2 / ∏ i : Fin (d + 1), ((u i).totient : ℝ)

private noncomputable def maynardNDiagForm (d W R : ℕ) : ℝ :=
  ∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R),
    (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
      (∑ r₀ ∈ sqfreeCoprimeFinset W R,
        maynardSimplexTuple (d + 1) W R (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2

private lemma progressionSieveWeight_nonneg (d W R : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) (n : ℕ) : 0 ≤ progressionSieveWeight d W R y h n :=
  sq_nonneg _

private lemma pos_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) (i : Fin r) : 1 ≤ v i := by
  obtain ⟨_, hsq, _⟩ := mem_selbergSupportFinset_iff.mp hv
  exact Nat.pos_of_ne_zero
    (hsq.squarefree_of_dvd (Finset.dvd_prod_of_mem v (Finset.mem_univ i))).ne_zero

private lemma coprime_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) (i : Fin r) : (v i).Coprime W :=
  (mem_selbergSupportFinset_iff.mp hv).2.2.coprime_dvd_left
    (Finset.dvd_prod_of_mem v (Finset.mem_univ i))

private lemma pairwise_coprime_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) : Pairwise fun i₁ i₂ ↦ (v i₁).Coprime (v i₂) := by
  obtain ⟨_, hsq, _⟩ := mem_selbergSupportFinset_iff.mp hv
  intro i₁ i₂ hne
  refine Nat.coprime_of_dvd fun p hp hp₁ hp₂ ↦ ?_
  have hdvd : v i₁ * v i₂ ∣ ∏ j, v j := by
    simpa only [Finset.prod_pair hne] using
      Finset.prod_dvd_prod_of_subset ({i₁, i₂} : Finset (Fin r)) Finset.univ v
        (Finset.subset_univ _)
  exact hp.not_isUnit (hsq p ((mul_dvd_mul hp₁ hp₂).trans hdvd))

private lemma sum_progressionSieveWeight_eq {d W R N ν₀ : ℕ} (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) :
    (∑ n ∈ apWindow N W ν₀, progressionSieveWeight d W R y h n) =
      ∑ v₁ ∈ selbergSupportFinset (d + 1) W R,
        ∑ v₂ ∈ selbergSupportFinset (d + 1) W R,
          selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ *
            ((((apWindow N W ν₀).filter
              (fun n ↦ ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i))).card : ℕ) : ℝ) := by
  have hpt : ∀ n : ℕ, progressionSieveWeight d W R y h n =
      ∑ v₁ ∈ selbergSupportFinset (d + 1) W R,
        ∑ v₂ ∈ selbergSupportFinset (d + 1) W R,
          if ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i) then
            selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂
          else 0 := fun n ↦ by
    unfold progressionSieveWeight progressionSieveSum
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
    by_cases h1 : ∀ i, v₁ i ∣ (n + h i) <;>
      by_cases h2 : ∀ i, v₂ i ∣ (n + h i) <;> simp [forall_and, h1, h2]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma s1_pair_count_term_le {d B₀ W R N ν₀ : ℕ} (hW : 1 ≤ W)
    {h : Fin (d + 1) → ℕ} (h_inj : Function.Injective h) (h_lt : ∀ i, h i < B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) (y : (Fin (d + 1) → ℕ) → ℝ)
    {v₁ v₂ : Fin (d + 1) → ℕ} (hv₁ : v₁ ∈ selbergSupportFinset (d + 1) W R)
    (hv₂ : v₂ ∈ selbergSupportFinset (d + 1) W R) :
    let lam₁ := selbergTupleLambda W R y v₁
    let lam₂ := selbergTupleLambda W R y v₂
    lam₁ * lam₂ *
      ((((apWindow N W ν₀).filter
        (fun n ↦ ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i))).card : ℕ) : ℝ) ≤
      (3 * (N : ℝ) / (W : ℝ)) *
        (if ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          lam₁ * lam₂ / ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) + 2 * (|lam₁| * |lam₂|) := by
  intro lam₁ lam₂
  by_cases hcross : ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)
  · obtain ⟨c, _, hc_iff, _⟩ :=
      exists_crossCoprime_crt_residue (ν₀ := ν₀) hW h_inj h_lt hW_primes hv₁ hv₂ hcross
    set M := ∏ i : Fin (d + 1), Nat.lcm (v₁ i) (v₂ i)
    have hM_pos : 1 ≤ M := Finset.prod_pos fun i _ ↦
      Nat.lcm_pos (pos_of_mem_selbergSupportFinset hv₁ i)
        (pos_of_mem_selbergSupportFinset hv₂ i)
    have hfilt_eq : (apWindow N W ν₀).filter
        (fun n ↦ ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i)) =
        (Finset.Ico N (4 * N)).filter (fun n ↦ n ≡ c [MOD W * M]) := by
      ext n
      simp only [apWindow, Finset.mem_filter, and_assoc]
      exact and_congr_right fun _ ↦ hc_iff n
    rw [hfilt_eq, ite_eq_left hcross]
    set cnt : ℝ :=
      ((((Finset.Ico N (4 * N)).filter (fun n ↦ n ≡ c [MOD W * M])).card : ℕ) : ℝ)
    have habs :=
      abs_card_Ico_modEq_sub_le N (4 * N) c (Nat.mul_pos hW hM_pos) (by omega : N ≤ 4 * N)
    have hlen : ((4 * N - N : ℕ) : ℝ) / ((W * M : ℕ) : ℝ) =
        (3 * (N : ℝ) / (W : ℝ)) / (M : ℝ) := by
      rw [show 4 * N - N = 3 * N by omega]; push_cast; ring
    rw [hlen] at habs
    set δ : ℝ := cnt - (3 * (N : ℝ) / (W : ℝ)) / (M : ℝ)
    have hcnt_eq : cnt = (3 * (N : ℝ) / (W : ℝ)) / (M : ℝ) + δ := by dsimp [δ]; ring
    have hM_cast : (M : ℝ) = ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ) := by
      dsimp [M]; push_cast; rfl
    have hprod_err : lam₁ * lam₂ * δ ≤ 2 * (|lam₁| * |lam₂|) := by
      calc lam₁ * lam₂ * δ ≤ |lam₁ * lam₂ * δ| := le_abs_self _
        _ = (|lam₁| * |lam₂|) * |δ| := by rw [abs_mul, abs_mul]
        _ ≤ (|lam₁| * |lam₂|) * 2 := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = 2 * (|lam₁| * |lam₂|) := mul_comm _ _
    have hmain_eq : lam₁ * lam₂ * ((3 * (N : ℝ) / (W : ℝ)) / (M : ℝ)) =
        (3 * (N : ℝ) / (W : ℝ)) *
          (lam₁ * lam₂ / ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)) := by
      rw [hM_cast]; ring
    change lam₁ * lam₂ * cnt ≤ _
    rw [hcnt_eq, mul_add, hmain_eq]
    linarith
  · have hemp : (apWindow N W ν₀).filter
        (fun n ↦ ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_I, hn_dvd⟩
      exact not_exists_modEq_dvd_of_not_crossCoprime h_inj h_lt hW_primes hv₁ hv₂ hcross
        ⟨n, (Finset.mem_filter.mp hn_I).2, hn_dvd⟩
    rw [hemp, ite_eq_right hcross]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_add]
    positivity

private lemma sum_progressionSieveWeight_le {d B₀ W R N ν₀ : ℕ} {c_base : ℝ}
    (hW : 2 ≤ W) (hR : 2 ≤ R) (hc_pos : 0 < c_base)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {h : Fin (d + 1) → ℕ} (h_inj : Function.Injective h) (h_lt : ∀ i, h i < B₀)
    (hQ1_le : (∑ v₁ ∈ selbergSupportFinset (d + 1) W R,
      ∑ v₂ ∈ selbergSupportFinset (d + 1) W R,
        if ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          selbergTupleLambda W R (maynardSimplexTuple (d + 1) W R) v₁ *
            selbergTupleLambda W R (maynardSimplexTuple (d + 1) W R) v₂ /
            ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) ≤ (3 / 2 : ℝ) * maynardDForm d W R)
    (hD_low : c_base * (sqfreeTotientSum W (R : ℝ)) ^ (d + 1) ≤ maynardDForm d W R)
    (hrem_S1 : 2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
      (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1))) ^ 2 ≤
        ((N : ℝ) / (W : ℝ)) * (c_base / 2)) :
    (∑ n ∈ apWindow N W ν₀,
      progressionSieveWeight d W R (maynardSimplexTuple (d + 1) W R) h n) ≤
      6 * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R := by
  have hR1 : 1 ≤ R := by omega
  set y := maynardSimplexTuple (d + 1) W R
  set S_sup := selbergSupportFinset (d + 1) W R
  have hy_abs : ∀ r, |y r| ≤ 1 := fun r ↦ abs_le.mpr
    ⟨by linarith [maynardSimplexTuple_nonneg (d + 1) W R r],
      maynardSimplexTuple_le_one (d + 1) W R r⟩
  have hsum_lam_abs : (∑ v ∈ S_sup, |selbergTupleLambda W R y v|) ≤
      (R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
        (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) := by
    calc ∑ v ∈ S_sup, |selbergTupleLambda W R y v|
        ≤ ∑ _v ∈ S_sup, (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
          Finset.sum_le_sum fun v _ ↦ abs_selbergTupleLambda_le (by omega) hR1 hy_abs v
      _ = (S_sup.card : ℝ) * (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
            (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
          mul_le_mul_of_nonneg_right (card_selbergSupportFinset_le (d + 1) W hR1)
            (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) _)
  have hc_le_D : c_base ≤ maynardDForm d W R :=
    (le_mul_of_one_le_right hc_pos.le
      (one_le_pow₀ (one_le_sqfreeTotientSum (by exact_mod_cast hR1)))).trans hD_low
  have herr_sum : 2 * ((∑ v ∈ S_sup, |selbergTupleLambda W R y v|) *
      (∑ v ∈ S_sup, |selbergTupleLambda W R y v|)) ≤
        ((N : ℝ) / (W : ℝ)) * (maynardDForm d W R / 2) := by
    rw [← sq]
    calc 2 * (∑ v ∈ S_sup, |selbergTupleLambda W R y v|) ^ 2
        ≤ 2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
            (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_lam_abs 2)
            (by norm_num)
      _ ≤ ((N : ℝ) / (W : ℝ)) * (c_base / 2) := hrem_S1
      _ ≤ ((N : ℝ) / (W : ℝ)) * (maynardDForm d W R / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [sum_progressionSieveWeight_eq]
  have hpair_sum := Finset.sum_le_sum fun v₁ hv₁ ↦ Finset.sum_le_sum fun v₂ hv₂ ↦
    s1_pair_count_term_le (R := R) (N := N) (ν₀ := ν₀) (by omega) h_inj h_lt hW_primes y hv₁ hv₂
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hpair_sum
  refine hpair_sum.trans ?_
  have hmain_mul : (3 * (N : ℝ) / (W : ℝ)) *
      (∑ v₁ ∈ S_sup, ∑ v₂ ∈ S_sup,
        if ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
            ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) ≤ (9 / 2 : ℝ) * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R := by
    calc _ ≤ (3 * (N : ℝ) / (W : ℝ)) * ((3 / 2 : ℝ) * maynardDForm d W R) :=
          mul_le_mul_of_nonneg_left hQ1_le (by positivity)
      _ = (9 / 2 : ℝ) * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R := by ring
  have hNW_D_nn : 0 ≤ ((N : ℝ) / (W : ℝ)) * maynardDForm d W R :=
    mul_nonneg (by positivity) (le_trans hc_pos.le hc_le_D)
  have h56 : (9 / 2 : ℝ) * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R +
      ((N : ℝ) / (W : ℝ)) * (maynardDForm d W R / 2) ≤
      6 * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R := by
    have hdiff : 6 * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R -
        ((9 / 2 : ℝ) * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R +
          ((N : ℝ) / (W : ℝ)) * (maynardDForm d W R / 2)) =
        ((N : ℝ) / (W : ℝ)) * maynardDForm d W R := by ring
    linarith
  exact (_root_.add_le_add hmain_mul herr_sum).trans h56

/-! ### 3. Prime-logarithm progression Selberg sieve sum $S_2$ lower bound -/

private lemma totient_finset_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i₁ i₂ ↦ (f i₁).Coprime (f i₂)) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hcop_a : (f a).Coprime (∏ b ∈ t, f b) :=
      Nat.Coprime.prod_right fun b hb ↦
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    rw [Finset.prod_insert ha, Nat.totient_mul hcop_a, Finset.prod_insert ha,
      ih (hcop.mono (Finset.subset_insert a t))]

private lemma totient_mul_prod_lcm_of_crossCoprime {d W R : ℕ}
    {v₁' v₂' : Fin d → ℕ} (hv₁' : v₁' ∈ selbergSupportFinset d W R)
    (hv₂' : v₂' ∈ selbergSupportFinset d W R)
    (hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)) :
    (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)).totient =
      W.totient * ∏ i : Fin d, (Nat.lcm (v₁' i) (v₂' i)).totient := by
  let m : Fin d → ℕ := fun i ↦ Nat.lcm (v₁' i) (v₂' i)
  have hm_cop_W : ∀ i : Fin d, W.Coprime (m i) := fun i ↦
    (((coprime_of_mem_selbergSupportFinset hv₁' i).mul_left
      (coprime_of_mem_selbergSupportFinset hv₂' i)).coprime_dvd_left
      (Nat.lcm_dvd_mul (v₁' i) (v₂' i))).symm
  have hW_prod : W.Coprime (∏ i : Fin d, m i) := Nat.Coprime.prod_right fun i _ ↦ hm_cop_W i
  have hm_pair : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise
      fun i₁ i₂ ↦ (m i₁).Coprime (m i₂) := by
    intro i₁ _ i₂ _ hne
    have hc1 := pairwise_coprime_of_mem_selbergSupportFinset hv₁' hne
    have hc2 := pairwise_coprime_of_mem_selbergSupportFinset hv₂' hne
    have hmul : (v₁' i₁ * v₂' i₁).Coprime (v₁' i₂ * v₂' i₂) :=
      (hc1.mul_right (hcross i₁ i₂ hne)).mul_left (((hcross i₂ i₁ hne.symm).symm).mul_right hc2)
    exact (hmul.coprime_dvd_left (Nat.lcm_dvd_mul _ _)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  rw [Nat.totient_mul hW_prod, totient_finset_prod_of_pairwise_coprime Finset.univ m hm_pair]

private lemma sum_prime_log_progressionSieveWeight_coord_eq {d W R N ν₀ : ℕ}
    (hN1 : 1 ≤ N) (hRN : R ≤ N) (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) (j : Fin (d + 1)) :
    (∑ n ∈ (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
      Real.log ((n + h j : ℕ) : ℝ) * progressionSieveWeight d W R y h n) =
      ∑ v₁' ∈ selbergSupportFinset d W R,
        ∑ v₂' ∈ selbergSupportFinset d W R,
          selbergTupleLambda W R y (j.insertNth 1 v₁') *
            selbergTupleLambda W R y (j.insertNth 1 v₂') *
            (∑ n ∈ (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime ∧
              ∀ i : Fin d, v₁' i ∣ (n + h (j.succAbove i)) ∧
                v₂' i ∣ (n + h (j.succAbove i))),
              Real.log ((n + h j : ℕ) : ℝ)) := by
  set P_j := (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime)
  have hpt : ∀ n ∈ P_j,
      Real.log ((n + h j : ℕ) : ℝ) * progressionSieveWeight d W R y h n =
        ∑ v₁' ∈ selbergSupportFinset d W R,
          ∑ v₂' ∈ selbergSupportFinset d W R,
            if ∀ i : Fin d, v₁' i ∣ (n + h (j.succAbove i)) ∧
                v₂' i ∣ (n + h (j.succAbove i)) then
              selbergTupleLambda W R y (j.insertNth 1 v₁') *
                selbergTupleLambda W R y (j.insertNth 1 v₂') *
                Real.log ((n + h j : ℕ) : ℝ)
            else 0 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_I, hn_pr⟩
    have hNn : N ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn_I).1).1
    have hred := sum_selbergTupleLambda_of_prime (W := W) (R := R) y j
      (n := fun l ↦ n + h l) (fun l ↦ by omega) hn_pr (by omega)
    unfold progressionSieveWeight progressionSieveSum
    rw [hred, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₂' _ ↦ ?_
    by_cases h1 : ∀ i : Fin d, v₁' i ∣ (n + h (j.succAbove i)) <;>
      by_cases h2 : ∀ i : Fin d, v₂' i ∣ (n + h (j.succAbove i)) <;>
        simp [forall_and, h1, h2]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₂' _ ↦ ?_
  have hflt : P_j.filter (fun n ↦ ∀ i : Fin d,
      v₁' i ∣ (n + h (j.succAbove i)) ∧ v₂' i ∣ (n + h (j.succAbove i))) =
      (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime ∧ ∀ i : Fin d,
        v₁' i ∣ (n + h (j.succAbove i)) ∧ v₂' i ∣ (n + h (j.succAbove i))) := by
    dsimp [P_j]; rw [Finset.filter_filter]
  rw [← Finset.sum_filter, hflt, ← Finset.mul_sum]

private lemma s2_pair_theta_term_ge {d B₀ W R N ν₀ : ℕ} (hW : 1 ≤ W) (hN1 : 1 ≤ N)
    (hR1 : 1 ≤ R) {h : Fin (d + 1) → ℕ} (h_inj : Function.Injective h)
    (h_lt : ∀ i, h i < B₀) (hν_cop : ∀ i, (ν₀ + h i).Coprime W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {y : (Fin (d + 1) → ℕ) → ℝ} (hy_abs : ∀ r, |y r| ≤ 1) (j : Fin (d + 1))
    {v₁' v₂' : Fin d → ℕ} (hv₁' : v₁' ∈ selbergSupportFinset d W R)
    (hv₂' : v₂' ∈ selbergSupportFinset d W R) :
    let x₁ : ℝ := ((N + h j - 1 : ℕ) : ℝ)
    let x₂ : ℝ := ((4 * N + h j - 1 : ℕ) : ℝ)
    let Δθ : ℝ := Chebyshev.theta x₂ - Chebyshev.theta x₁
    let Λ_sq : ℝ := (4 * (1 + Real.log (R : ℝ))) ^ (4 * (d + 1))
    let lam₁' := selbergTupleLambda W R y (j.insertNth 1 v₁')
    let lam₂' := selbergTupleLambda W R y (j.insertNth 1 v₂')
    let q' := W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)
    (Δθ / (W.totient : ℝ)) *
        (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          lam₁' * lam₂' / ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
        else 0) -
      Λ_sq *
        ((if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x₂ q' else 0) +
          (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x₁ q' else 0)) ≤
      lam₁' * lam₂' *
        (∑ n ∈ (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime ∧
          ∀ i : Fin d, v₁' i ∣ (n + h (j.succAbove i)) ∧
            v₂' i ∣ (n + h (j.succAbove i))),
          Real.log ((n + h j : ℕ) : ℝ)) := by
  intro x₁ x₂ Δθ Λ_sq lam₁' lam₂' q'
  let h' : Fin d → ℕ := fun i ↦ h (j.succAbove i)
  have hh'_inj : Function.Injective h' := h_inj.comp j.succAbove_right_injective
  have hh'_lt : ∀ i : Fin d, h' i < B₀ := fun i ↦ h_lt (j.succAbove i)
  by_cases hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)
  · obtain ⟨c, _, hc_iff, hc_ext⟩ :=
      exists_crossCoprime_crt_residue (ν₀ := ν₀) hW hh'_inj hh'_lt hW_primes hv₁' hv₂' hcross
    have hq'_pos : 1 ≤ q' := Nat.mul_pos hW (Finset.prod_pos fun i _ ↦
      Nat.lcm_pos (pos_of_mem_selbergSupportFinset hv₁' i)
        (pos_of_mem_selbergSupportFinset hv₂' i))
    have hiscop : IsCoprime ((c + h j : ℕ) : ℤ) (q' : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr
        (hc_ext (h_lt j) (fun i heq ↦ (Fin.succAbove_ne j i).symm (h_inj heq)) (hν_cop j))
    have hdom_eq : (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime ∧
        ∀ i : Fin d, v₁' i ∣ (n + h (j.succAbove i)) ∧ v₂' i ∣ (n + h (j.succAbove i))) =
        (Finset.Ico N (4 * N)).filter (fun n ↦ n ≡ c [MOD q'] ∧ (n + h j).Prime) := by
      ext n
      simp only [apWindow, Finset.mem_filter]
      exact ⟨fun ⟨⟨hn_Ico, hn_W⟩, hn_pr, hn_dvd⟩ ↦ ⟨hn_Ico, (hc_iff n).mp ⟨hn_W, hn_dvd⟩, hn_pr⟩,
        fun ⟨hn_Ico, hn_c, hn_pr⟩ ↦
          let ⟨hn_W, hn_dvd⟩ := (hc_iff n).mpr hn_c
          ⟨⟨hn_Ico, hn_W⟩, hn_pr, hn_dvd⟩⟩
    rw [hdom_eq, sum_Ico_modEq_prime_log_eq_thetaIntMod_sub hN1 c q' (h j),
      ite_eq_left hcross, ite_eq_left hcross, ite_eq_left hcross]
    set T_diff := Chebyshev.thetaIntMod x₂ q' ((c + h j : ℕ) : ℤ) -
      Chebyshev.thetaIntMod x₁ q' ((c + h j : ℕ) : ℤ)
    have herr₂ := Chebyshev.abs_thetaIntMod_sub_le_maxThetaModError x₂ hq'_pos hiscop
    have herr₁ := Chebyshev.abs_thetaIntMod_sub_le_maxThetaModError x₁ hq'_pos hiscop
    set δ_θ : ℝ := T_diff - Δθ / (q'.totient : ℝ)
    have hδ_abs : |δ_θ| ≤
        Chebyshev.maxThetaModError x₂ q' + Chebyshev.maxThetaModError x₁ q' := by
      have hsplit : δ_θ =
          (Chebyshev.thetaIntMod x₂ q' ((c + h j : ℕ) : ℤ) -
            Chebyshev.theta x₂ / (q'.totient : ℝ)) -
          (Chebyshev.thetaIntMod x₁ q' ((c + h j : ℕ) : ℤ) -
            Chebyshev.theta x₁ / (q'.totient : ℝ)) := by dsimp [δ_θ, T_diff, Δθ]; ring
      rw [hsplit]
      exact (abs_sub _ _).trans (_root_.add_le_add herr₂ herr₁)
    have hlam₁_abs : |lam₁'| ≤ (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
      abs_selbergTupleLambda_le (by omega) hR1 hy_abs _
    have hlam₂_abs : |lam₂'| ≤ (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
      abs_selbergTupleLambda_le (by omega) hR1 hy_abs _
    have hlam_prod_le : |lam₁' * lam₂'| ≤ Λ_sq := by
      rw [abs_mul]
      calc |lam₁'| * |lam₂'|
          ≤ (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) *
              (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
            mul_le_mul hlam₁_abs hlam₂_abs (abs_nonneg _)
              (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) _)
        _ = Λ_sq := by dsimp [Λ_sq]; rw [← _root_.pow_add]; ring_nf
    have hprod_err : -(Λ_sq *
        (Chebyshev.maxThetaModError x₂ q' + Chebyshev.maxThetaModError x₁ q')) ≤
        lam₁' * lam₂' * δ_θ := by
      have habs_mul : |lam₁' * lam₂' * δ_θ| ≤
          Λ_sq * (Chebyshev.maxThetaModError x₂ q' + Chebyshev.maxThetaModError x₁ q') := by
        rw [abs_mul]
        exact mul_le_mul hlam_prod_le hδ_abs (abs_nonneg _)
          (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) _)
      linarith [neg_abs_le (lam₁' * lam₂' * δ_θ)]
    have htot_eq : (q'.totient : ℝ) =
        (W.totient : ℝ) * ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ) := by
      have hnat := totient_mul_prod_lcm_of_crossCoprime hv₁' hv₂' hcross
      dsimp [q']; rw [hnat, Nat.cast_mul, Nat.cast_prod]
    have hmain_eq : lam₁' * lam₂' * (Δθ / (q'.totient : ℝ)) =
        (Δθ / (W.totient : ℝ)) *
          (lam₁' * lam₂' / ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)) := by
      rw [htot_eq]; ring
    have hT_eq : T_diff = Δθ / (q'.totient : ℝ) + δ_θ := by dsimp [δ_θ]; ring
    have hRHS : lam₁' * lam₂' * T_diff =
        (Δθ / (W.totient : ℝ)) *
          (lam₁' * lam₂' / ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)) +
          lam₁' * lam₂' * δ_θ := by
      rw [hT_eq, mul_add, hmain_eq]
    change _ ≤ lam₁' * lam₂' * T_diff
    rw [hRHS]
    linarith
  · have hemp : (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime ∧
        ∀ i : Fin d, v₁' i ∣ (n + h (j.succAbove i)) ∧ v₂' i ∣ (n + h (j.succAbove i))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_I, _, hn_dvd⟩
      exact not_exists_modEq_dvd_of_not_crossCoprime hh'_inj hh'_lt hW_primes hv₁' hv₂' hcross
        ⟨n, (Finset.mem_filter.mp hn_I).2, hn_dvd⟩
    rw [hemp, ite_eq_right hcross, ite_eq_right hcross, ite_eq_right hcross]
    simp

private lemma sum_prime_log_progressionSieveWeight_coord_ge {d B₀ W R N ν₀ : ℕ}
    {B_BV C_BV : ℝ} (hW : 2 ≤ W) (hR : 3 ≤ R) (hRN : R ≤ N) (hB₀_N : B₀ + 4 ≤ N)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {h : Fin (d + 1) → ℕ} (h_inj : Function.Injective h) (h_lt : ∀ i, h i < B₀)
    (hν_cop : ∀ i, (ν₀ + h i).Coprime W)
    (j : Fin (d + 1))
    (hQ2_ge : maynardNDiagForm d W R / 2 ≤
      ∑ v₁' ∈ selbergSupportFinset d W R,
        ∑ v₂' ∈ selbergSupportFinset d W R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            selbergTupleLambda W R (maynardSimplexTuple (d + 1) W R) (j.insertNth 1 v₁') *
              selbergTupleLambda W R (maynardSimplexTuple (d + 1) W R) (j.insertNth 1 v₂') /
              ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
          else 0)
    (hC_BV_pos : 0 < C_BV)
    (hBV : ∀ {x : ℝ}, 3 ≤ x →
      ((W * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV →
      (∑ v₁' ∈ selbergSupportFinset d W R,
        ∑ v₂' ∈ selbergSupportFinset d W R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤ C_BV * x / (Real.log x) ^ (((4 * (d + 1) : ℕ) : ℝ)))
    (hR4_le_N : R ^ 4 ≤ N - 1)
    (hWR_x : ((W * R ^ 2 : ℕ) : ℝ) ≤
        Real.sqrt (((N + h j - 1 : ℕ) : ℝ)) /
          (Real.log (((N + h j - 1 : ℕ) : ℝ))) ^ B_BV ∧
      ((W * R ^ 2 : ℕ) : ℝ) ≤
        Real.sqrt (((4 * N + h j - 1 : ℕ) : ℝ)) /
          (Real.log (((4 * N + h j - 1 : ℕ) : ℝ))) ^ B_BV)
    (htheta_ge : Real.log 2 * (N : ℝ) ≤
      Chebyshev.theta (((4 * N + h j - 1 : ℕ) : ℝ)) -
        Chebyshev.theta (((N + h j - 1 : ℕ) : ℝ))) :
    ((Real.log 2 * (N : ℝ)) / (W.totient : ℝ)) * (maynardNDiagForm d W R / 2) -
        10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) ≤
      ∑ n ∈ (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
        Real.log ((n + h j : ℕ) : ℝ) *
          progressionSieveWeight d W R (maynardSimplexTuple (d + 1) W R) h n := by
  set y := maynardSimplexTuple (d + 1) W R
  have hy_abs : ∀ r, |y r| ≤ 1 := fun r ↦ abs_le.mpr
    ⟨by linarith [maynardSimplexTuple_nonneg (d + 1) W R r],
      maynardSimplexTuple_le_one (d + 1) W R r⟩
  set x₁ : ℝ := ((N + h j - 1 : ℕ) : ℝ)
  set x₂ : ℝ := ((4 * N + h j - 1 : ℕ) : ℝ)
  set Δθ : ℝ := Chebyshev.theta x₂ - Chebyshev.theta x₁
  set Λ_sq : ℝ := (4 * (1 + Real.log (R : ℝ))) ^ (4 * (d + 1))
  set S_d := selbergSupportFinset d W R
  rw [sum_prime_log_progressionSieveWeight_coord_eq (by omega) hRN y h j]
  have hpt_sum := Finset.sum_le_sum fun v₁' hv₁' ↦ Finset.sum_le_sum fun v₂' hv₂' ↦
    s2_pair_theta_term_ge (B₀ := B₀) (W := W) (R := R) (N := N) (ν₀ := ν₀)
      (by omega) (by omega) (by omega) h_inj h_lt hν_cop hW_primes hy_abs j hv₁' hv₂'
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hpt_sum
  have hN_diag_nn : 0 ≤ maynardNDiagForm d W R :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg zero_le_one
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (sq_nonneg _)
  have hΔθ_div_ge : (Real.log 2 * (N : ℝ)) / (W.totient : ℝ) ≤ Δθ / (W.totient : ℝ) :=
    div_le_div_of_nonneg_right htheta_ge (Nat.cast_nonneg _)
  have hmain_ge := mul_le_mul hΔθ_div_ge hQ2_ge (by linarith)
    (div_nonneg (le_trans (mul_nonneg (Real.log_nonneg one_le_two) (Nat.cast_nonneg N)) htheta_ge)
      (Nat.cast_nonneg _))
  have hx_err : ∀ x : ℝ, ((R ^ 4 : ℕ) : ℝ) ≤ x → x ≤ 5 * (N : ℝ) →
      ((W * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV →
      Λ_sq *
        (∑ v₁' ∈ S_d, ∑ v₂' ∈ S_d,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤
        5 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) := by
    intro x hx_lo hx_hi hx_WR
    have hR4_ge81 : (81 : ℝ) ≤ ((R ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_left hR 4 : 3 ^ 4 ≤ R ^ 4)
    have hx3 : 3 ≤ x := by linarith
    have hlogR_ge1 : 1 ≤ Real.log (R : ℝ) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr
        (Real.exp_one_lt_three.le.trans (by exact_mod_cast hR))
    have h4logR_le : 4 * Real.log (R : ℝ) ≤ Real.log x := by
      have hpow : Real.log (((R ^ 4 : ℕ) : ℝ)) = 4 * Real.log (R : ℝ) := by
        push_cast; rw [Real.log_pow]; norm_num
      rw [← hpow]; exact Real.log_le_log (by linarith) hx_lo
    have hlogx_pos : 0 < Real.log x := by linarith
    have hΛ_le : Λ_sq ≤ (2 : ℝ) ^ (4 * (d + 1)) * (Real.log x) ^ (4 * (d + 1)) := by
      dsimp [Λ_sq]
      calc (4 * (1 + Real.log (R : ℝ))) ^ (4 * (d + 1))
          ≤ (2 * Real.log x) ^ (4 * (d + 1)) :=
            pow_le_pow_left₀ (by positivity) (by linarith) (4 * (d + 1))
        _ = (2 : ℝ) ^ (4 * (d + 1)) * (Real.log x) ^ (4 * (d + 1)) :=
            mul_pow 2 (Real.log x) (4 * (d + 1))
    have hBV_x := hBV hx3 hx_WR
    rw [Real.rpow_natCast] at hBV_x
    have hpow_ne : (Real.log x) ^ (4 * (d + 1)) ≠ 0 := pow_ne_zero _ hlogx_pos.ne'
    calc Λ_sq * (∑ v₁' ∈ S_d, ∑ v₂' ∈ S_d, _)
        ≤ ((2 : ℝ) ^ (4 * (d + 1)) * (Real.log x) ^ (4 * (d + 1))) *
            (C_BV * x / (Real.log x) ^ (4 * (d + 1))) :=
          mul_le_mul hΛ_le hBV_x
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
              split_ifs; exacts [Chebyshev.maxThetaModError_nonneg _ _, le_rfl])
            (by positivity)
      _ = (2 : ℝ) ^ (4 * (d + 1)) * C_BV * x := by field_simp [hpow_ne]
      _ ≤ (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (5 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hx_hi (by positivity)
      _ = 5 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) := by ring
  have hhj_lt : h j < B₀ := h_lt j
  have hx₁_lo : ((R ^ 4 : ℕ) : ℝ) ≤ x₁ :=
    Nat.cast_le.mpr (hR4_le_N.trans (by omega : N - 1 ≤ N + h j - 1))
  have hx₂_lo : ((R ^ 4 : ℕ) : ℝ) ≤ x₂ :=
    hx₁_lo.trans (Nat.cast_le.mpr (by omega : N + h j - 1 ≤ 4 * N + h j - 1))
  have hx₂_hi : x₂ ≤ 5 * (N : ℝ) := by
    dsimp [x₂]; exact_mod_cast (by omega : 4 * N + h j - 1 ≤ 5 * N)
  have hx₁_hi : x₁ ≤ 5 * (N : ℝ) :=
    (Nat.cast_le.mpr (by omega : N + h j - 1 ≤ 4 * N + h j - 1)).trans hx₂_hi
  have herr₁ := hx_err x₁ hx₁_lo hx₁_hi hWR_x.1
  have herr₂ := hx_err x₂ hx₂_lo hx₂_hi hWR_x.2
  have herr12 : Λ_sq *
      ((∑ v₁' ∈ S_d, ∑ v₂' ∈ S_d,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x₂ (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0) +
        (∑ v₁' ∈ S_d, ∑ v₂' ∈ S_d,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x₁ (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0)) ≤
      10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) := by
    rw [mul_add]
    have h10 : 5 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) +
        5 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) =
        10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) := by ring
    linarith
  linarith

/-! ### 4. Asymptotic scale construction ($R = m_u^{4E}$, $N = R^5$) and cluster pigeonhole -/

private lemma exists_progression_sieve_scale {d B₀ W R₀ N_min : ℕ}
    {c_base B_BV C_BV : ℝ} (hd : 7 ≤ d) (hW : 2 ≤ W)
    (hc_pos : 0 < c_base) (hB_BV_pos : 0 < B_BV) (hC_BV_pos : 0 < C_BV)
    (h : Fin (d + 1) → ℕ) (h_lt : ∀ i, h i < B₀) :
    ∃ R N : ℕ, R₀ ≤ R ∧ 5 ≤ R ∧ R ≤ N ∧ N_min ≤ N ∧ B₀ + 4 ≤ N ∧ R ^ 4 ≤ N - 1 ∧
      (1 / 6 : ℝ) * Real.log (5 * (N : ℝ)) ≤ Real.log (R : ℝ) ∧
      (∀ j : Fin (d + 1),
        ((W * R ^ 2 : ℕ) : ℝ) ≤
          Real.sqrt (((N + h j - 1 : ℕ) : ℝ)) /
            (Real.log (((N + h j - 1 : ℕ) : ℝ))) ^ B_BV ∧
        ((W * R ^ 2 : ℕ) : ℝ) ≤
          Real.sqrt (((4 * N + h j - 1 : ℕ) : ℝ)) /
            (Real.log (((4 * N + h j - 1 : ℕ) : ℝ))) ^ B_BV) ∧
      2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
        (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1))) ^ 2 ≤
          ((N : ℝ) / (W : ℝ)) * (c_base / 2) ∧
      10 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) ≤
        (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) *
          ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * c_base := by
  let _ := hB_BV_pos
  let _ := hC_BV_pos
  let b : ℕ := ⌈B_BV⌉₊ + 1
  let E : ℕ := max b (d + 1)
  have hb_ge : B_BV ≤ (E : ℝ) :=
    (Nat.le_ceil B_BV).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_left b (d + 1))))
  have hdE : d + 1 ≤ E := le_max_right b (d + 1)
  have hE_pos : 1 ≤ E := by omega
  have hlog_d1_pos : 0 < Real.log ((d + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < d + 1))
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_W1 : ℝ := 2 * (W : ℝ) * (24 * (E : ℝ)) ^ E
  let C_W2 : ℝ :=
    (2 * (4 : ℝ) ^ (4 * (d + 1)) * (8 * (E : ℝ)) ^ (6 * E)) / (c_base / (2 * (W : ℝ)))
  let M_BV : ℝ :=
    (10 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (W : ℝ)) /
      ((Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) * c_base)
  let m_nat : ℕ := max 5 (max R₀ (max N_min (B₀ + 4)))
  let m_real : ℕ := max ⌈C_W1⌉₊ (max ⌈C_W2⌉₊ ⌈Real.exp M_BV⌉₊)
  let m_u : ℕ := max m_nat m_real
  have hm5 : 5 ≤ m_u := (le_max_left 5 _).trans (le_max_left m_nat m_real)
  have hm_R₀ : R₀ ≤ m_u :=
    ((le_max_left R₀ _).trans (le_max_right 5 _)).trans (le_max_left m_nat m_real)
  have hm_Nmin : N_min ≤ m_u :=
    ((le_max_left N_min _).trans ((le_max_right R₀ _).trans (le_max_right 5 _))).trans
      (le_max_left m_nat m_real)
  have hm_B₀ : B₀ + 4 ≤ m_u :=
    ((le_max_right N_min _).trans ((le_max_right R₀ _).trans (le_max_right 5 _))).trans
      (le_max_left m_nat m_real)
  have hm_CW1 : C_W1 ≤ (m_u : ℝ) :=
    (Nat.le_ceil C_W1).trans
      (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right m_nat m_real)))
  have hm_CW2 : C_W2 ≤ (m_u : ℝ) :=
    (Nat.le_ceil C_W2).trans (Nat.cast_le.mpr
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right m_nat m_real)))
  have hm_exp : Real.exp M_BV ≤ (m_u : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right m_nat m_real)))
  let R : ℕ := m_u ^ (4 * E)
  let N : ℕ := R ^ 5
  have hmu_le_R : m_u ≤ R := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < m_u) (by omega : 1 ≤ 4 * E)
  have hR5 : 5 ≤ R := hm5.trans hmu_le_R
  have hR_le_N : R ≤ N := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < R) (by decide : 1 ≤ 5)
  have hR4_N : R ^ 4 ≤ N - 1 := by
    have hpow5 : R ^ 5 = R * R ^ 4 := by ring
    have hR4_pos : 1 ≤ R ^ 4 := Nat.one_le_pow 4 R (by omega)
    have hmul : 5 * R ^ 4 ≤ R * R ^ 4 := Nat.mul_le_mul_right (R ^ 4) hR5
    dsimp [N]; omega
  have h5N_le_R6 : 5 * (N : ℝ) ≤ (R : ℝ) ^ 6 := by
    have hR5_real : (5 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR5
    have hN_eq : (N : ℝ) = (R : ℝ) ^ 5 := by dsimp [N]; push_cast; rfl
    rw [hN_eq, show (R : ℝ) ^ 6 = (R : ℝ) * (R : ℝ) ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right hR5_real (by positivity)
  have hlog5N_le : (1 / 6 : ℝ) * Real.log (5 * (N : ℝ)) ≤ Real.log (R : ℝ) := by
    have h1 : Real.log (5 * (N : ℝ)) ≤ Real.log ((R : ℝ) ^ 6) :=
      Real.log_le_log (by positivity) h5N_le_R6
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlogR_le : Real.log (R : ℝ) ≤ (4 * (E : ℝ)) * ((m_u : ℝ) - 1) := by
    have hR_cast : (R : ℝ) = (m_u : ℝ) ^ (4 * E) := by dsimp [R]; push_cast; rfl
    rw [hR_cast, Real.log_pow]; push_cast
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (by positivity)
  have hone_add_logR : 1 + Real.log (R : ℝ) ≤ (4 * (E : ℝ)) * (m_u : ℝ) := by
    have hE1 : (1 : ℝ) ≤ 4 * (E : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * E)
    nlinarith
  refine ⟨R, N, hm_R₀.trans hmu_le_R, hR5, hR_le_N,
    (hm_Nmin.trans hmu_le_R).trans hR_le_N,
    (hm_B₀.trans hmu_le_R).trans hR_le_N,
    hR4_N, hlog5N_le, ?_, ?_, ?_⟩
  · intro j
    have hsingle : ∀ x : ℝ, ((N - 1 : ℕ) : ℝ) ≤ x → x ≤ 5 * (N : ℝ) →
        ((W * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV := by
      intro x hx_lo hx_hi
      have hN_ge5 : 5 ≤ N := hR5.trans hR_le_N
      have hx_ge_half : (N : ℝ) / 2 ≤ x := by
        have hsub : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        have hN5_real : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge5
        linarith
      have hx3 : 3 ≤ x := by
        have hN6 : (6 : ℝ) ≤ (N : ℝ) := by
          have : 5 ^ 5 ≤ N := Nat.pow_le_pow_left hR5 5
          exact_mod_cast (by omega : 6 ≤ N)
        linarith
      have hlogx_ge1 : 1 ≤ Real.log x :=
        (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx3)
      have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlogx_ge1
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos B_BV)]
      have hrpow_le : (Real.log x) ^ B_BV ≤ (Real.log x) ^ E := by
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hb_ge
      have hlogx_le : Real.log x ≤ (24 * (E : ℝ)) * (m_u : ℝ) := by
        have h1 : Real.log x ≤ Real.log (5 * (N : ℝ)) := Real.log_le_log (by linarith) hx_hi
        nlinarith [hlog5N_le, hlogR_le, show (0 : ℝ) ≤ (E : ℝ) by positivity]
      have hpowE_le : (Real.log x) ^ B_BV ≤ (24 * (E : ℝ)) ^ E * (m_u : ℝ) ^ E :=
        hrpow_le.trans ((pow_le_pow_left₀ hlogx_pos.le hlogx_le E).trans_eq (mul_pow _ _ E))
      have hWR_eq : ((W * R ^ 2 : ℕ) : ℝ) = (W : ℝ) * (m_u : ℝ) ^ (8 * E) := by
        dsimp [R]; push_cast; rw [← pow_mul, show 4 * E * 2 = 8 * E by ring]
      have hsqrt_ge : (1 / 2 : ℝ) * (m_u : ℝ) ^ (10 * E) ≤ Real.sqrt x := by
        refine Real.le_sqrt_of_sq_le ?_
        have hN_cast : (N : ℝ) = (m_u : ℝ) ^ (20 * E) := by
          dsimp [N, R]; push_cast; rw [← pow_mul, show 4 * E * 5 = 20 * E by ring]
        have hsq : ((1 / 2 : ℝ) * (m_u : ℝ) ^ (10 * E)) ^ 2 = (1 / 4 : ℝ) * (N : ℝ) := by
          rw [mul_pow, ← pow_mul, show 10 * E * 2 = 20 * E by ring, hN_cast]; norm_num
        linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
      have hmu_pow1 : (m_u : ℝ) ≤ (m_u : ℝ) ^ E := by
        simpa only [pow_one] using
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m_u)) hE_pos
      calc ((W * R ^ 2 : ℕ) : ℝ) * (Real.log x) ^ B_BV
          ≤ ((W : ℝ) * (m_u : ℝ) ^ (8 * E)) * ((24 * (E : ℝ)) ^ E * (m_u : ℝ) ^ E) := by
            rw [hWR_eq]
            exact mul_le_mul_of_nonneg_left hpowE_le (by positivity)
        _ = ((1 / 2 : ℝ) * C_W1) * (m_u : ℝ) ^ (9 * E) := by
            dsimp [C_W1]
            rw [show (W : ℝ) * (m_u : ℝ) ^ (8 * E) * ((24 * (E : ℝ)) ^ E * (m_u : ℝ) ^ E) =
                (1 / 2 : ℝ) * (2 * (W : ℝ) * (24 * (E : ℝ)) ^ E) *
                  ((m_u : ℝ) ^ (8 * E) * (m_u : ℝ) ^ E) by ring,
              ← _root_.pow_add, show 8 * E + E = 9 * E by ring]
        _ ≤ ((1 / 2 : ℝ) * (m_u : ℝ)) * (m_u : ℝ) ^ (9 * E) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ ((1 / 2 : ℝ) * (m_u : ℝ) ^ E) * (m_u : ℝ) ^ (9 * E) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (1 / 2 : ℝ) * (m_u : ℝ) ^ (10 * E) := by
            rw [mul_assoc, ← _root_.pow_add, show E + 9 * E = 10 * E by ring]
        _ ≤ Real.sqrt x := hsqrt_ge
    have hNB₀ : B₀ + 4 ≤ N := (hm_B₀.trans hmu_le_R).trans hR_le_N
    have hhj : h j < B₀ := h_lt j
    exact ⟨hsingle _ (Nat.cast_le.mpr (by omega))
        (by exact_mod_cast (by omega : N + h j - 1 ≤ 5 * N)),
      hsingle _ (Nat.cast_le.mpr (by omega))
        (by exact_mod_cast (by omega : 4 * N + h j - 1 ≤ 5 * N))⟩
  · have h1_ge1 : (1 : ℝ) ≤ (4 * (E : ℝ)) * (m_u : ℝ) := by
      have : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE_pos
      have : (5 : ℝ) ≤ (m_u : ℝ) := by exact_mod_cast hm5
      nlinarith
    have hpow_log : (1 + Real.log (R : ℝ)) ^ (6 * (d + 1)) ≤
        (8 * (E : ℝ)) ^ (6 * E) * (m_u : ℝ) ^ (6 * E) := by
      have h1 : 1 + Real.log (R : ℝ) ≤ (8 * (E : ℝ)) * (m_u : ℝ) := by
        nlinarith [hone_add_logR, show (0 : ℝ) ≤ (E : ℝ) * (m_u : ℝ) by positivity]
      calc (1 + Real.log (R : ℝ)) ^ (6 * (d + 1))
          ≤ ((8 * (E : ℝ)) * (m_u : ℝ)) ^ (6 * (d + 1)) :=
            pow_le_pow_left₀ (by have := Real.log_natCast_nonneg R; positivity) h1 _
        _ ≤ ((8 * (E : ℝ)) * (m_u : ℝ)) ^ (6 * E) :=
            pow_le_pow_right₀ (by linarith) (by omega : 6 * (d + 1) ≤ 6 * E)
        _ = (8 * (E : ℝ)) ^ (6 * E) * (m_u : ℝ) ^ (6 * E) := mul_pow _ _ _
    have hlhs_eq : 2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
        (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1))) ^ 2 =
        (2 * (4 : ℝ) ^ (4 * (d + 1))) * (R : ℝ) ^ 2 *
          (1 + Real.log (R : ℝ)) ^ (6 * (d + 1)) := by
      set t : ℝ := 1 + Real.log (R : ℝ)
      have hinner : (R : ℝ) * t ^ (d + 1) * (4 * t) ^ (2 * (d + 1)) =
          (R : ℝ) * (4 : ℝ) ^ (2 * (d + 1)) * t ^ (3 * (d + 1)) := by
        rw [mul_pow 4 t (2 * (d + 1)),
          show (R : ℝ) * t ^ (d + 1) * ((4 : ℝ) ^ (2 * (d + 1)) * t ^ (2 * (d + 1))) =
            (R : ℝ) * (4 : ℝ) ^ (2 * (d + 1)) * (t ^ (d + 1) * t ^ (2 * (d + 1))) by ring,
          ← _root_.pow_add, show (d + 1) + 2 * (d + 1) = 3 * (d + 1) by ring]
      rw [hinner, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring_nf
    have hR2_eq : (R : ℝ) ^ 2 = (m_u : ℝ) ^ (8 * E) := by
      dsimp [R]; push_cast; rw [← pow_mul, show 4 * E * 2 = 8 * E by ring]
    have hN_eq : (N : ℝ) = (m_u : ℝ) ^ (20 * E) := by
      dsimp [N, R]; push_cast; rw [← pow_mul, show 4 * E * 5 = 20 * E by ring]
    have hmu_pow6 : (m_u : ℝ) ≤ (m_u : ℝ) ^ (6 * E) := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m_u)) (by omega : 1 ≤ 6 * E)
    have hcW_pos : 0 < c_base / (2 * (W : ℝ)) := by positivity
    have hCW2_mul : 2 * (4 : ℝ) ^ (4 * (d + 1)) * (8 * (E : ℝ)) ^ (6 * E) ≤
        (c_base / (2 * (W : ℝ))) * (m_u : ℝ) := by
      have := (div_le_iff₀ hcW_pos).mp hm_CW2; linarith
    rw [hlhs_eq, hR2_eq]
    calc (2 * (4 : ℝ) ^ (4 * (d + 1))) * (m_u : ℝ) ^ (8 * E) *
          (1 + Real.log (R : ℝ)) ^ (6 * (d + 1))
        ≤ (2 * (4 : ℝ) ^ (4 * (d + 1))) * (m_u : ℝ) ^ (8 * E) *
            ((8 * (E : ℝ)) ^ (6 * E) * (m_u : ℝ) ^ (6 * E)) :=
          mul_le_mul_of_nonneg_left hpow_log (by positivity)
      _ = (2 * (4 : ℝ) ^ (4 * (d + 1)) * (8 * (E : ℝ)) ^ (6 * E)) *
            (m_u : ℝ) ^ (14 * E) := by
          rw [show (2 * (4 : ℝ) ^ (4 * (d + 1))) * (m_u : ℝ) ^ (8 * E) *
              ((8 * (E : ℝ)) ^ (6 * E) * (m_u : ℝ) ^ (6 * E)) =
            (2 * (4 : ℝ) ^ (4 * (d + 1)) * (8 * (E : ℝ)) ^ (6 * E)) *
              ((m_u : ℝ) ^ (8 * E) * (m_u : ℝ) ^ (6 * E)) by ring,
            ← _root_.pow_add, show 8 * E + 6 * E = 14 * E by ring]
      _ ≤ ((c_base / (2 * (W : ℝ))) * (m_u : ℝ)) * (m_u : ℝ) ^ (14 * E) :=
          mul_le_mul_of_nonneg_right hCW2_mul (by positivity)
      _ ≤ ((c_base / (2 * (W : ℝ))) * (m_u : ℝ) ^ (6 * E)) * (m_u : ℝ) ^ (14 * E) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmu_pow6 hcW_pos.le) (by positivity)
      _ = ((N : ℝ) / (W : ℝ)) * (c_base / 2) := by
          rw [mul_assoc, ← _root_.pow_add, show 6 * E + 14 * E = 20 * E by ring, ← hN_eq]
          ring
  · have hMBV_le : M_BV ≤ Real.log (R : ℝ) :=
      ((Real.log_exp M_BV ▸ Real.log_le_log (Real.exp_pos M_BV) hm_exp) :
        M_BV ≤ Real.log (m_u : ℝ)).trans
        (Real.log_le_log (by positivity) (by exact_mod_cast hmu_le_R))
    have hden_pos : 0 < (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) * c_base := by
      positivity
    have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
    have hcoef : 10 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 * (d + 1)) * C_BV ≤
        (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) * c_base *
          Real.log (R : ℝ) / (W : ℝ) := by
      rw [le_div_iff₀ hW_pos]
      have hmul := (div_le_iff₀ hden_pos).mp hMBV_le; linarith
    calc 10 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ)
        ≤ ((Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) * c_base *
            Real.log (R : ℝ) / (W : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg N)
      _ = (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) *
            ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * c_base := by ring

private lemma sum_coord_prime_log_le_mul_sum_card_filter {d W R N B₀ ν₀ : ℕ}
    (hN1 : 1 ≤ N) (hB₀_N : B₀ ≤ N)
    {H : Finset ℕ} {h : Fin (d + 1) → ℕ} (h_inj : Function.Injective h)
    (h_img : Finset.univ.image h = H) (h_lt : ∀ i, h i < B₀)
    (y : (Fin (d + 1) → ℕ) → ℝ) :
    (∑ j : Fin (d + 1),
      ∑ n ∈ (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
        Real.log ((n + h j : ℕ) : ℝ) * progressionSieveWeight d W R y h n) ≤
      Real.log (5 * (N : ℝ)) *
        ∑ n ∈ apWindow N W ν₀, (((H.filter (fun x ↦ (n + x).Prime)).card : ℕ) : ℝ) *
          progressionSieveWeight d W R y h n := by
  let _ := hN1
  have hterm_j : ∀ j : Fin (d + 1),
      (∑ n ∈ (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
        Real.log ((n + h j : ℕ) : ℝ) * progressionSieveWeight d W R y h n) ≤
        ∑ n ∈ apWindow N W ν₀, (if (n + h j).Prime then (1 : ℝ) else 0) *
          (Real.log (5 * (N : ℝ)) * progressionSieveWeight d W R y h n) := by
    intro j
    have hrw : (∑ n ∈ apWindow N W ν₀, (if (n + h j).Prime then (1 : ℝ) else 0) *
          (Real.log (5 * (N : ℝ)) * progressionSieveWeight d W R y h n)) =
        ∑ n ∈ (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
          Real.log (5 * (N : ℝ)) * progressionSieveWeight d W R y h n := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    rw [hrw]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    have hpos : (0 : ℝ) < ((n + h j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + h j)
    have hle5 : ((n + h j : ℕ) : ℝ) ≤ 5 * (N : ℝ) := by
      have := h_lt j; exact_mod_cast (by omega : n + h j ≤ 5 * N)
    exact mul_le_mul_of_nonneg_right (Real.log_le_log hpos hle5)
      (progressionSieveWeight_nonneg d W R y h n)
  calc (∑ j : Fin (d + 1),
        ∑ n ∈ (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
          Real.log ((n + h j : ℕ) : ℝ) * progressionSieveWeight d W R y h n)
      ≤ ∑ j : Fin (d + 1),
          ∑ n ∈ apWindow N W ν₀, (if (n + h j).Prime then (1 : ℝ) else 0) *
            (Real.log (5 * (N : ℝ)) * progressionSieveWeight d W R y h n) :=
        Finset.sum_le_sum fun j _ ↦ hterm_j j
    _ = Real.log (5 * (N : ℝ)) *
          ∑ n ∈ apWindow N W ν₀, (∑ j : Fin (d + 1), if (n + h j).Prime then (1 : ℝ) else 0) *
            progressionSieveWeight d W R y h n := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = Real.log (5 * (N : ℝ)) *
          ∑ n ∈ apWindow N W ν₀, (((H.filter (fun x ↦ (n + x).Prime)).card : ℕ) : ℝ) *
            progressionSieveWeight d W R y h n := by
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hcard : (∑ j : Fin (d + 1), if (n + h j).Prime then (1 : ℝ) else 0) =
            (((H.filter (fun x ↦ (n + x).Prime)).card : ℕ) : ℝ) := by
          rw [← h_img, Finset.card_filter,
            Finset.sum_image (fun i₁ _ i₂ _ heq ↦ h_inj heq), Nat.cast_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        rw [hcard]

end SieveMoments

/-! ### 5. Unconditional Maynard–Tao prime clusters in arithmetic progressions -/

/-- **Unconditional Maynard–Tao prime clusters in arithmetic progressions** (Maynard 2015,
Banks–Freiberg–Turnage-Butterbaugh 2015): for every cluster multiplicity $m \in \mathbb{N}$,
there exists a tuple size $k \ge m$ such that for every prime-admissible finite set
$H \subseteq \mathbb{N}$ of cardinality $k$, every modulus $W_0 \ge 1$, every residue $b_0 \in
\mathbb{N}$ satisfying $\gcd(b_0 + h, W_0) = 1$ for all $h \in H$, and every threshold $N \in
\mathbb{N}$, there exists $n \ge N$ with $n \equiv b_0 \pmod{W_0}$ such that at least $m$ elements
of $n + H$ are prime. -/
theorem maynard_tao_admissible_prime_clusters_modEq (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ ∀ H : Finset ℕ, H.card = k → H.IsPrimeAdmissible →
      ∀ {W₀ b₀ : ℕ}, 1 ≤ W₀ → (∀ h ∈ H, (b₀ + h).Coprime W₀) →
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≡ b₀ [MOD W₀] ∧
          m ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨0, le_rfl, admissible_prime_clusters_modEq_zero⟩
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M_d : ℝ := (m : ℝ) * 10000000 / Real.log 2 + 1
  let d : ℕ := max 7 (max m ⌈Real.exp M_d⌉₊)
  have hd7 : 7 ≤ d := le_max_left 7 _
  have hmd : m ≤ d + 1 := ((le_max_left m _).trans (le_max_right 7 _)).trans (Nat.le_succ d)
  have hd_log_gt : (m : ℝ) < (Real.log 2 / 10000000) * Real.log ((d + 1 : ℕ) : ℝ) := by
    have hexp_lt : Real.exp M_d < ((d + 1 : ℕ) : ℝ) :=
      ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr ((le_max_right m _).trans (le_max_right 7 _)))).trans_lt
        (Nat.cast_lt.mpr (Nat.lt_succ_self d))
    have hMd_lt : M_d < Real.log ((d + 1 : ℕ) : ℝ) :=
      Real.log_exp M_d ▸ Real.log_lt_log (Real.exp_pos M_d) hexp_lt
    have hmul := mul_lt_mul_of_pos_left hMd_lt (by positivity : 0 < Real.log 2 / 10000000)
    have hval : (Real.log 2 / 10000000) * M_d = (m : ℝ) + Real.log 2 / 10000000 := by
      dsimp [M_d]; field_simp [hl2_pos.ne']
    linarith
  obtain ⟨c_base, hc_pos, hconc⟩ := exists_maynardSimplexTuple_concentration hd7
  obtain ⟨C₁, hC₁_pos, hS1_quad⟩ := selbergS1QuadForm_le d
  obtain ⟨C₂, hC₂_pos, hS2_quad⟩ := selbergS2QuadForm_ge (d := d) (by omega)
  refine ⟨d + 1, hmd, fun H hHcard hadm {W₀ b₀} hW₀ hb₀ N_in ↦ ?_⟩
  let eH : Fin (d + 1) ≃ {x // x ∈ H} := (H.equivFinOfCardEq hHcard).symm
  let h : Fin (d + 1) → ℕ := fun i ↦ (eH i).val
  have h_inj : Function.Injective h := fun i₁ i₂ heq ↦ eH.injective (Subtype.ext heq)
  have h_mem : ∀ i : Fin (d + 1), h i ∈ H := fun i ↦ (eH i).property
  have h_img : Finset.univ.image h = H := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact h_mem i, fun hx ↦ ⟨eH.symm ⟨x, hx⟩, by simp [h]⟩⟩
  let B_nat : ℕ := max 9 (max W₀ (max (H.sup id + 1) (100 * (d + 1) ^ 2)))
  let B₀ : ℕ := max B_nat ⌈2 * (C₁ + C₂) / c_base + 2⌉₊
  have hB₀9 : 9 ≤ B₀ := (le_max_left 9 _).trans (le_max_left B_nat _)
  have hW₀_B₀ : W₀ ≤ B₀ :=
    ((le_max_left W₀ _).trans (le_max_right 9 _)).trans (le_max_left B_nat _)
  have h_lt : ∀ i : Fin (d + 1), h i < B₀ := fun i ↦ by
    have hsup : h i + 1 ≤ B₀ :=
      (Nat.add_le_add_right (Finset.le_sup (f := id) (h_mem i)) 1).trans
        (((le_max_left _ _).trans ((le_max_right W₀ _).trans (le_max_right 9 _))).trans
          (le_max_left B_nat _))
    omega
  have hB₀_sq : 100 * (d + 1) ^ 2 ≤ B₀ :=
    ((le_max_right _ _).trans ((le_max_right W₀ _).trans (le_max_right 9 _))).trans
      (le_max_left B_nat _)
  have hB₀_real : 2 * (C₁ + C₂) / c_base + 2 ≤ (B₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right B_nat _))
  have hB₀_sub_pos : 0 < (B₀ : ℝ) - 1 := by
    have : (9 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB₀9
    linarith
  have hC₁_le : C₁ / ((B₀ : ℝ) - 1) ≤ c_base / 2 := by
    rw [div_le_iff₀ hB₀_sub_pos]
    have h1 := (div_le_iff₀ hc_pos).mp (by linarith : 2 * (C₁ + C₂) / c_base ≤ (B₀ : ℝ) - 2)
    nlinarith
  have hC₂_le : C₂ / ((B₀ : ℝ) - 1) ≤ c_base / 2 := by
    rw [div_le_iff₀ hB₀_sub_pos]
    have h1 := (div_le_iff₀ hc_pos).mp (by linarith : 2 * (C₁ + C₂) / c_base ≤ (B₀ : ℝ) - 2)
    nlinarith
  obtain ⟨W, ν₀, hW2, hW₀W, hW_primes, hν₀_b₀, hν₀_cop⟩ :=
    exists_wtrick_modulus_and_residue hadm hW₀ hb₀ hB₀9 hW₀_B₀
  obtain ⟨R₀, _, hconc_R⟩ := hconc hB₀_sq hW2 hW_primes
  obtain ⟨N_θ, _, htheta⟩ := exists_theta_four_mul_sub_ge B₀
  obtain ⟨B_BV, C_BV, hB_BV_pos, hC_BV_pos, hBV⟩ :=
    exists_sum_selbergSupport_maxThetaModError_le (d := d) (W := W) (by omega) (by omega)
      (((4 * (d + 1) : ℕ) : ℝ)) (by positivity)
  obtain ⟨R, N, hR_R₀, hR5, hRN, hN_min, hB₀_N, hR4_N, hlog5N_R, hWR_x, hrem_S1, hrem_S2⟩ :=
    exists_progression_sieve_scale hd7 hW2 hc_pos hB_BV_pos hC_BV_pos h h_lt
      (R₀ := R₀) (N_min := max N_in N_θ)
  have hNin_N : N_in ≤ N := (le_max_left N_in N_θ).trans hN_min
  have hNθ_N : N_θ ≤ N := (le_max_right N_in N_θ).trans hN_min
  obtain ⟨hD_low_raw, hN_low_raw, hratio_raw⟩ := hconc_R hR_R₀
  have hD_low : c_base * (sqfreeTotientSum W (R : ℝ)) ^ (d + 1) ≤ maynardDForm d W R := hD_low_raw
  have hN_low : c_base * (sqfreeTotientSum W (R : ℝ)) ^ (d + 2) ≤ maynardNDiagForm d W R :=
    hN_low_raw
  set L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
  have hratio : (Real.log ((d + 1 : ℕ) : ℝ) / 40000) * L * maynardDForm d W R ≤
      ((d + 1 : ℕ) : ℝ) * maynardNDiagForm d W R := hratio_raw
  set y := maynardSimplexTuple (d + 1) W R
  have hy_bounds : ∀ r, 0 ≤ y r ∧ y r ≤ 1 := fun r ↦
    ⟨maynardSimplexTuple_nonneg (d + 1) W R r, maynardSimplexTuple_le_one (d + 1) W R r⟩
  have hQ1_le : (∑ v₁ ∈ selbergSupportFinset (d + 1) W R,
      ∑ v₂ ∈ selbergSupportFinset (d + 1) W R,
        if ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
            ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) ≤ (3 / 2 : ℝ) * maynardDForm d W R := by
    have hq := hS1_quad hB₀9 hW2 (by omega) hW_primes
      (fun _ hr ↦ maynardSimplexTuple_support hr) hy_bounds
    have hoff := mul_le_mul_of_nonneg_right hC₁_le
      (pow_nonneg (sqfreeTotientSum_nonneg W (R : ℝ)) (d + 1))
    change _ ≤ maynardDForm d W R + _ at hq
    linarith
  set S₁ := ∑ n ∈ apWindow N W ν₀, progressionSieveWeight d W R y h n
  set S₂ := ∑ j : Fin (d + 1),
    ∑ n ∈ (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
      Real.log ((n + h j : ℕ) : ℝ) * progressionSieveWeight d W R y h n
  have hS1_bound : S₁ ≤ 6 * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R :=
    sum_progressionSieveWeight_le hW2 (by omega) hc_pos hW_primes h_inj h_lt hQ1_le hD_low hrem_S1
  have hS2_coord : ∀ j : Fin (d + 1),
      ((Real.log 2 * (N : ℝ)) / (W.totient : ℝ)) * (maynardNDiagForm d W R / 2) -
        10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) ≤
      ∑ n ∈ (apWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
        Real.log ((n + h j : ℕ) : ℝ) * progressionSieveWeight d W R y h n := fun j ↦ by
    have hQ2_j : maynardNDiagForm d W R / 2 ≤
        ∑ v₁' ∈ selbergSupportFinset d W R,
          ∑ v₂' ∈ selbergSupportFinset d W R,
            if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              selbergTupleLambda W R y (j.insertNth 1 v₁') *
                selbergTupleLambda W R y (j.insertNth 1 v₂') /
                ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
            else 0 := by
      have hq := hS2_quad hB₀9 hW2 (by omega) hW_primes
        (fun _ hr ↦ maynardSimplexTuple_support hr) hy_bounds
        (fun j' r₀ u' ↦ maynardSimplexTuple_insertNth j' r₀ u') j
      have hoff := mul_le_mul_of_nonneg_right hC₂_le
        (pow_nonneg (sqfreeTotientSum_nonneg W (R : ℝ)) (d + 2))
      change maynardNDiagForm d W R - _ ≤ _ at hq
      linarith
    exact sum_prime_log_progressionSieveWeight_coord_ge hW2 (by omega) hRN hB₀_N hW_primes h_inj
      h_lt (fun i ↦ hν₀_cop (h i) (h_mem i)) j hQ2_j hC_BV_pos
      (fun hx hWR ↦ hBV (by omega) hx hWR) hR4_N (hWR_x j) (htheta hNθ_N (h_lt j))
  have hc_le_D : c_base ≤ maynardDForm d W R :=
    (le_mul_of_one_le_right hc_pos.le
      (one_le_pow₀ (one_le_sqfreeTotientSum (by exact_mod_cast (by omega : 1 ≤ R))))).trans hD_low
  have hD_pos : 0 < maynardDForm d W R := hc_pos.trans_le hc_le_D
  have htotW_pos : (0 : ℝ) < (W.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega : 0 < W))
  have hS2_sum_ge :
      (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) *
        ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * maynardDForm d W R ≤ S₂ := by
    have hsum_j := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (d + 1))))
      fun j _ ↦ hS2_coord j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_j
    have hmain_L :
        (Real.log 2 / 80000) * Real.log ((d + 1 : ℕ) : ℝ) *
          ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * maynardDForm d W R ≤
        ((d + 1 : ℕ) : ℝ) *
          (((Real.log 2 * (N : ℝ)) / (W.totient : ℝ)) * (maynardNDiagForm d W R / 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hratio
        (by positivity : 0 ≤ (Real.log 2 * (N : ℝ)) / (2 * (W.totient : ℝ)))
      have hlhs_cancel :
          ((Real.log 2 * (N : ℝ)) / (2 * (W.totient : ℝ))) *
            ((Real.log ((d + 1 : ℕ) : ℝ) / 40000) * L * maynardDForm d W R) =
          (Real.log 2 / 80000) * Real.log ((d + 1 : ℕ) : ℝ) *
            ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * maynardDForm d W R := by
        dsimp [L]
        field_simp [htotW_pos.ne', (show (0 : ℝ) < (W : ℝ) by positivity).ne']
        ring
      have hrhs_eq :
          ((Real.log 2 * (N : ℝ)) / (2 * (W.totient : ℝ))) *
            (((d + 1 : ℕ) : ℝ) * maynardNDiagForm d W R) =
          ((d + 1 : ℕ) : ℝ) *
            (((Real.log 2 * (N : ℝ)) / (W.totient : ℝ)) * (maynardNDiagForm d W R / 2)) := by
        ring
      linarith
    have herr_D :
        ((d + 1 : ℕ) : ℝ) * (10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ)) ≤
        (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) *
          ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * maynardDForm d W R := by
      have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_natCast_nonneg R
      have hcD := mul_le_mul_of_nonneg_left hc_le_D
        (by positivity : 0 ≤ (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) *
          ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ))
      linarith
    have hexpand :
        ((d + 1 : ℕ) : ℝ) *
          (((Real.log 2 * (N : ℝ)) / (W.totient : ℝ)) * (maynardNDiagForm d W R / 2) -
            10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ)) =
        ((d + 1 : ℕ) : ℝ) *
          (((Real.log 2 * (N : ℝ)) / (W.totient : ℝ)) * (maynardNDiagForm d W R / 2)) -
          ((d + 1 : ℕ) : ℝ) * (10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ)) := by ring
    linarith
  have hlog5N_pos : 0 < Real.log (5 * (N : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 5 * N))
  have hNW_D_pos : 0 < 6 * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : 0 < N)
    positivity
  have hS2_gt : (m : ℝ) * Real.log (5 * (N : ℝ)) * S₁ < S₂ := by
    have hlog_d1_pos : 0 < Real.log ((d + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < d + 1))
    have hstep1 :
        (Real.log 2 / 5760000) * Real.log ((d + 1 : ℕ) : ℝ) *
          Real.log (5 * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R) ≤ S₂ := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog5N_R
          (by positivity :
            0 ≤ (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) * ((N : ℝ) / (W : ℝ))))
        hD_pos.le
      linarith
    have hstep2 :
        (Real.log 2 / 10000000) * Real.log ((d + 1 : ℕ) : ℝ) *
          Real.log (5 * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R) <
        (Real.log 2 / 5760000) * Real.log ((d + 1 : ℕ) : ℝ) *
          Real.log (5 * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R) := by
      have hfac_pos : 0 < Real.log 2 * Real.log ((d + 1 : ℕ) : ℝ) *
          Real.log (5 * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * maynardDForm d W R) := by
        positivity
      linarith
    have hstep3 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hd_log_gt hlog5N_pos) hNW_D_pos
    have hstep4 := mul_le_mul_of_nonneg_left hS1_bound (by positivity :
      0 ≤ (m : ℝ) * Real.log (5 * (N : ℝ)))
    linarith
  have hS2_upper :=
    sum_coord_prime_log_le_mul_sum_card_filter (W := W) (R := R) (N := N) (B₀ := B₀) (ν₀ := ν₀)
      (by omega) (by omega) h_inj h_img h_lt y
  have hsum_strict :
      ∑ n ∈ apWindow N W ν₀, (m : ℝ) * progressionSieveWeight d W R y h n <
        ∑ n ∈ apWindow N W ν₀, (((H.filter (fun x ↦ (n + x).Prime)).card : ℕ) : ℝ) *
          progressionSieveWeight d W R y h n := by
    rw [← Finset.mul_sum]
    exact lt_of_mul_lt_mul_left (by linarith) hlog5N_pos.le
  obtain ⟨n, hn_mem, hn_gt⟩ : ∃ n ∈ apWindow N W ν₀,
      m ≤ (H.filter (fun x ↦ (n + x).Prime)).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ n ∈ apWindow N W ν₀,
          (((H.filter (fun x ↦ (n + x).Prime)).card : ℕ) : ℝ) *
            progressionSieveWeight d W R y h n ≤
        ∑ n ∈ apWindow N W ν₀, (m : ℝ) * progressionSieveWeight d W R y h n :=
      Finset.sum_le_sum fun n hn ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hall n hn).le)
          (progressionSieveWeight_nonneg d W R y h n)
    linarith
  rcases Finset.mem_filter.mp hn_mem with ⟨hn_Ico, hn_modW⟩
  exact ⟨n, hNin_N.trans (Finset.mem_Ico.mp hn_Ico).1,
    (hn_modW.of_dvd hW₀W).trans hν₀_b₀, hn_gt⟩

/-- Subset-monotonicity form of `Nat.maynard_tao_admissible_prime_clusters_modEq`: for every
$m \in \mathbb{N}$, there exists $k \ge m$ such that every prime-admissible $H \subseteq
\mathbb{N}$ of cardinality at least $k$ and every progression $b_0 \pmod{W_0}$ ($W_0 \ge 1$)
coprime to $b_0 + h$ for all $h \in H$ produces arbitrarily large $n \equiv b_0 \pmod{W_0}$ with
at least $m$ primes in $n + H$. -/
theorem maynard_tao_admissible_prime_clusters_modEq_ge (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ ∀ H : Finset ℕ, k ≤ H.card → H.IsPrimeAdmissible →
      ∀ {W₀ b₀ : ℕ}, 1 ≤ W₀ → (∀ h ∈ H, (b₀ + h).Coprime W₀) →
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≡ b₀ [MOD W₀] ∧
          m ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  obtain ⟨k, hmk, hk⟩ := maynard_tao_admissible_prime_clusters_modEq m
  refine ⟨k, hmk, fun H hcard hadm {W₀ b₀} hW₀ hb₀ N ↦ ?_⟩
  obtain ⟨H', hH'_sub, hH'_card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨n, hnN, hn_mod, hn_card⟩ :=
    hk H' hH'_card (hadm.subset hH'_sub) hW₀ (fun h hh ↦ hb₀ h (hH'_sub hh)) N
  exact ⟨n, hnN, hn_mod,
    hn_card.trans (Finset.card_le_card (Finset.filter_subset_filter _ hH'_sub))⟩

end Nat
