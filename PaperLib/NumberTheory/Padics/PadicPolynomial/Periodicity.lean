module

public import PaperLib.NumberTheory.Padics.UltrametricRoot
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Polynomial.AlgebraMap

import PaperLib.NumberTheory.Padics.PadicPolynomial.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Minimal Periodicity and $p$-adic Polynomial Valuation Sequences

Reusable infrastructure for minimal periods of $\mathbb{N}$-indexed sequences
(`PaperLib.Function.IsMinimalPeriod`) and periodicity/boundedness of $p$-adic valuation sequences
`PaperLib.Polynomial.padicValSeq` of integer polynomials, including the Medina–Moll–Rowland
dichotomy relating periodicity to absence of roots in $\mathbb{Z}_p$ and prime-power minimal
periods.

## Main definitions

- `PaperLib.Function.IsMinimalPeriod`: minimal positive period of an $\mathbb{N}$-indexed sequence.
- `PaperLib.Polynomial.padicValSeq`: $p$-adic valuation sequence
  $n \mapsto v_p(P(n)) \in \mathbb{N}_\infty$ of an integer polynomial $P \in \mathbb{Z}[X]$.

## Main results

- Minimal periods: `PaperLib.Function.isMinimalPeriod_def`, `PaperLib.Function.isMinimalPeriod_iff`,
  `PaperLib.Function.Periodic.nat_sub`, `PaperLib.Function.Periodic.nat_gcd`,
  `PaperLib.Function.Periodic.exists_isMinimalPeriod`,
  `PaperLib.Function.isMinimalPeriod_dvd_of_periodic`,
  `PaperLib.Function.isMinimalPeriod_eq_of_periodic_prime_pow`,
  `PaperLib.Function.isMinimalPeriod_eq_of_periodic_two_pow`.
- Valuation sequence API: `PaperLib.Polynomial.padicValSeq_def`,
  `PaperLib.Polynomial.padicValSeq_apply`, `PaperLib.Polynomial.padicValSeq_eq_enatVal_aeval`,
  `PaperLib.Polynomial.padicValSeq_mul`.
- Boundedness and periodicity dichotomy: `PaperLib.Polynomial.exists_le_padicValSeq_of_root`,
  `PaperLib.Polynomial.exists_bound_of_forall_aeval_ne_zero`,
  `PaperLib.Polynomial.periodic_pow_of_bound`,
  `PaperLib.Polynomial.padicValSeq_periodic_iff_no_root`,
  `PaperLib.Polynomial.exists_prime_pow_isMinimalPeriod_of_no_root`,
  `PaperLib.Polynomial.medina_moll_rowland`.
- Concrete witnesses: `PaperLib.Polynomial.isMinimalPeriod_x_sq_add_one_two`,
  `PaperLib.Polynomial.unbounded_x_sq_sub_seventeen_two`.

## References

- Luis A. Medina, Victor H. Moll, and Eric Rowland, *Periodicity in the $p$-adic valuation of a
  polynomial*, Journal of Number Theory 180 (2017), 138–153, doi:10.1016/j.jnt.2017.03.006.
- Alain M. Robert, *A Course in $p$-adic Analysis*, Graduate Texts in Mathematics, Springer, 2000,
  doi:10.1007/978-1-4757-3254-2.
* Will Boultinghouse, Jane Long, Olena Kozhushkina, Justin Trulen, *2-adic Valuations of
  Quadratic Sequences*, arXiv:2012.10332 (2020) (source licensed under CC BY 4.0).
-/

public section

open Function Polynomial PadicInt

namespace PaperLib

namespace Function

section MinimalPeriod

variable {α : Type*}

/-- $T \ge 1$ is the minimal positive period of a sequence $f : \mathbb{N} \to \alpha$. -/
def IsMinimalPeriod (f : ℕ → α) (T : ℕ) : Prop :=
  1 ≤ T ∧ Periodic f T ∧ ∀ T', 1 ≤ T' → Periodic f T' → T ≤ T'

theorem isMinimalPeriod_def (f : ℕ → α) (T : ℕ) :
    IsMinimalPeriod f T ↔ 1 ≤ T ∧ Periodic f T ∧ ∀ T', 1 ≤ T' → Periodic f T' → T ≤ T' :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.Function.IsMinimalPeriod`. -/
theorem isMinimalPeriod_iff (f : ℕ → α) (T : ℕ) :
    IsMinimalPeriod f T ↔ 1 ≤ T ∧ Periodic f T ∧ ∀ T', 1 ≤ T' → Periodic f T' → T ≤ T' :=
  Iff.rfl

/-- If $a \le b$ are periods of $f : \mathbb{N} \to \alpha$, then $b - a$ is also a period of
$f$. -/
theorem Periodic.nat_sub {f : ℕ → α} {a b : ℕ} (hab : a ≤ b)
    (ha : Periodic f a) (hb : Periodic f b) : Periodic f (b - a) := fun n ↦ by
  have h1 := ha (n + (b - a))
  have h2 := hb n
  have heq : n + (b - a) + a = n + b := by omega
  rw [heq, h2] at h1
  exact h1.symm

/-- If $a$ and $b$ are periods of $f : \mathbb{N} \to \alpha$, then $\gcd(a, b)$ is also a period
of $f$. -/
theorem Periodic.nat_gcd {f : ℕ → α} {a b : ℕ} (ha : Periodic f a) (hb : Periodic f b) :
    Periodic f (Nat.gcd a b) := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b _ha_pos ih =>
    rw [Nat.gcd_rec]
    refine ih ?_ ha
    have hq : Periodic f (a * (b / a)) := by
      simpa [mul_comm] using ha.nat_mul (b / a)
    have hle : a * (b / a) ≤ b := Nat.mul_div_le b a
    have hsub : b - a * (b / a) = b % a := by
      have hdiv := Nat.div_add_mod b a
      omega
    rw [← hsub]
    exact Periodic.nat_sub hle hq hb

/-- Any minimal positive period of $f : \mathbb{N} \to \alpha$ divides every period of $f$. -/
theorem isMinimalPeriod_dvd_of_periodic {f : ℕ → α} {T₀ T : ℕ}
    (hmin : IsMinimalPeriod f T₀) (hT : Periodic f T) : T₀ ∣ T := by
  rcases hmin with ⟨hT₀_pos, hT₀_per, hT₀_min⟩
  have hrem_per : Periodic f (T % T₀) := by
    have hq : Periodic f (T₀ * (T / T₀)) := by
      simpa [mul_comm] using hT₀_per.nat_mul (T / T₀)
    have hsub : T - T₀ * (T / T₀) = T % T₀ := by
      have hdiv := Nat.div_add_mod T T₀
      omega
    rw [← hsub]
    exact Periodic.nat_sub (Nat.mul_div_le T T₀) hq hT
  by_contra hndvd
  have hrem_pos : 1 ≤ T % T₀ := Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
  have hle := hT₀_min (T % T₀) hrem_pos hrem_per
  have hlt := Nat.mod_lt T (by omega : 0 < T₀)
  omega

/-- Every periodic sequence $f : \mathbb{N} \to \alpha$ with a positive period $T$ has a minimal
positive period $T_0 \mid T$. -/
theorem Periodic.exists_isMinimalPeriod {f : ℕ → α} {T : ℕ} (hT_pos : 1 ≤ T) (hT : Periodic f T) :
    ∃ T₀ : ℕ, IsMinimalPeriod f T₀ ∧ T₀ ∣ T := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ Periodic f n := ⟨T, hT_pos, hT⟩
  let T₀ := Nat.find hex
  have hspec := Nat.find_spec hex
  have hmin : IsMinimalPeriod f T₀ :=
    ⟨hspec.1, hspec.2, fun T' h1 hper ↦ Nat.find_min' hex ⟨h1, hper⟩⟩
  exact ⟨T₀, hmin, isMinimalPeriod_dvd_of_periodic hmin hT⟩

/-- If $f : \mathbb{N} \to \alpha$ has period $p^\ell$ for a prime $p$ and (for $\ell \ge 1$) does
not have period $p^{\ell - 1}$, then $p^\ell$ is its minimal positive period. -/
theorem isMinimalPeriod_eq_of_periodic_prime_pow {f : ℕ → α} {p ℓ : ℕ} (hp : p.Prime)
    (hper : Periodic f (p ^ ℓ)) (hnot : 1 ≤ ℓ → ¬ Periodic f (p ^ (ℓ - 1))) :
    IsMinimalPeriod f (p ^ ℓ) := by
  have hpos : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp.pos
  obtain ⟨T₀, hmin, hdvd⟩ := Periodic.exists_isMinimalPeriod hpos hper
  obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  rcases eq_or_lt_of_le hk_le with rfl | hlt
  · exact hmin
  · exfalso
    have hℓ_pos : 1 ≤ ℓ := by omega
    have hkdvd : p ^ k ∣ p ^ (ℓ - 1) := pow_dvd_pow p (by omega)
    obtain ⟨m, hm⟩ := hkdvd
    have hprev : Periodic f (p ^ (ℓ - 1)) := by
      rw [hm, mul_comm]
      exact hmin.2.1.nat_mul m
    exact hnot hℓ_pos hprev

/-- If $f : \mathbb{N} \to \alpha$ has period $2^\ell$ and (for $\ell \ge 1$) does not have period
$2^{\ell - 1}$, then $2^\ell$ is its minimal positive period. -/
theorem isMinimalPeriod_eq_of_periodic_two_pow {f : ℕ → α} {ℓ : ℕ}
    (hper : Periodic f (2 ^ ℓ)) (hnot : 1 ≤ ℓ → ¬ Periodic f (2 ^ (ℓ - 1))) :
    IsMinimalPeriod f (2 ^ ℓ) :=
  isMinimalPeriod_eq_of_periodic_prime_pow Nat.prime_two hper hnot

end MinimalPeriod

end Function

namespace Polynomial

section PadicValSeq

/-- The $p$-adic valuation sequence $n \mapsto v_p(P(n)) \in \mathbb{N}_\infty$ of an integer
polynomial $P \in \mathbb{Z}[X]$. -/
noncomputable def padicValSeq (p : ℕ) [Fact p.Prime] (P : ℤ[X]) (n : ℕ) : ℕ∞ :=
  PadicInt.enatVal (Int.cast (R := ℤ_[p]) (P.eval (n : ℤ)))

theorem padicValSeq_def (p : ℕ) [Fact p.Prime] (P : ℤ[X]) (n : ℕ) :
    padicValSeq p P n = PadicInt.enatVal (Int.cast (R := ℤ_[p]) (P.eval (n : ℤ))) := by
  rw [padicValSeq]

/-- Simplification of `PaperLib.Polynomial.padicValSeq`. -/
theorem padicValSeq_apply (p : ℕ) [Fact p.Prime] (P : ℤ[X]) (n : ℕ) :
    padicValSeq p P n = PadicInt.enatVal (Int.cast (R := ℤ_[p]) (P.eval (n : ℤ))) :=
  padicValSeq_def p P n

variable {p : ℕ} [hp : Fact p.Prime]

/-- Evaluation of `PaperLib.Polynomial.padicValSeq` expressed via `Polynomial.aeval` in
$\mathbb{Z}_p$. -/
theorem padicValSeq_eq_enatVal_aeval (P : ℤ[X]) (n : ℕ) :
    padicValSeq p P n = PadicInt.enatVal (P.aeval (n : ℤ_[p])) := by
  rw [padicValSeq_apply]
  congr 1
  simp [Polynomial.aeval_def]

/-- `PaperLib.Polynomial.padicValSeq` is additive on products of polynomials. -/
theorem padicValSeq_mul (P Q : ℤ[X]) (n : ℕ) :
    padicValSeq p (P * Q) n = padicValSeq p P n + padicValSeq p Q n := by
  rw [padicValSeq_apply, padicValSeq_apply, padicValSeq_apply, eval_mul, Int.cast_mul,
    PadicInt.enatVal_mul]

/-- If a nonzero polynomial $P \in \mathbb{Z}[X]$ has a root $\xi \in \mathbb{Z}_p$, then its
$p$-adic valuation sequence on $\mathbb{N}$ attains arbitrarily large finite values. -/
theorem exists_le_padicValSeq_of_root {P : ℤ[X]} (hP : P ≠ 0) {ξ : ℤ_[p]} (hξ : P.aeval ξ = 0)
    (M : ℕ) :
    ∃ n : ℕ, P.eval (n : ℤ) ≠ 0 ∧ M ≤ padicValInt p (P.eval (n : ℤ)) ∧
      (M : ℕ∞) ≤ padicValSeq p P n := by
  have hfin : {k : ℕ | P.eval (k : ℤ) = 0}.Finite := by
    refine (P.roots.toFinset.finite_toSet.preimage
      (fun a _ b _ h ↦ Nat.cast_injective h)).subset ?_
    intro k hk
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    exact hk
  have hinf : (Set.range (fun j : ℕ ↦ ξ.appr M + j * p ^ M)).Infinite := by
    refine Set.infinite_range_of_injective (fun j₁ j₂ h ↦ ?_)
    have hmul : j₁ * p ^ M = j₂ * p ^ M := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos M) hmul
  obtain ⟨n, hn_mem, hn_not_root⟩ := (hinf.sdiff hfin).nonempty
  obtain ⟨j, rfl⟩ := hn_mem
  have hne : P.eval ((ξ.appr M + j * p ^ M : ℕ) : ℤ) ≠ 0 := hn_not_root
  have hclose_appr : ‖(ξ.appr M : ℤ_[p]) - ξ‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
    rw [norm_sub_rev, PadicInt.norm_le_pow_iff_mem_span_pow]
    exact PadicInt.appr_spec M ξ
  have hclose_n : ‖((ξ.appr M + j * p ^ M : ℕ) : ℤ_[p]) - ξ‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
    have hsplit : ((ξ.appr M + j * p ^ M : ℕ) : ℤ_[p]) - ξ =
        ((ξ.appr M : ℤ_[p]) - ξ) + (j : ℤ_[p]) * (p : ℤ_[p]) ^ M := by
      push_cast
      ring
    rw [hsplit]
    refine (PadicInt.nonarchimedean _ _).trans (max_le hclose_appr ?_)
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    exact dvd_mul_left _ _
  have hnorm_eval : ‖P.aeval ((ξ.appr M + j * p ^ M : ℕ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
    have hlip := padic_polynomial_dist P ((ξ.appr M + j * p ^ M : ℕ) : ℤ_[p]) ξ
    rw [hξ, sub_zero] at hlip
    exact hlip.trans hclose_n
  have hen : (M : ℕ∞) ≤ padicValSeq p P (ξ.appr M + j * p ^ M) := by
    rw [padicValSeq_eq_enatVal_aeval, PadicInt.le_enatVal_iff_norm_le]
    exact hnorm_eval
  have hpad : M ≤ padicValInt p (P.eval ((ξ.appr M + j * p ^ M : ℕ) : ℤ)) := by
    rw [padicValSeq_apply, PadicInt.enatVal_intCast_eq_padicValInt hne] at hen
    exact_mod_cast hen
  exact ⟨ξ.appr M + j * p ^ M, hne, hpad, hen⟩

/-- If $P \in \mathbb{Z}[X]$ has no root in $\mathbb{Z}_p$, then `PadicInt.enatVal (P.aeval x)` is
uniformly bounded above on $\mathbb{Z}_p$. -/
theorem exists_bound_of_forall_aeval_ne_zero {P : ℤ[X]} (hno : ∀ x : ℤ_[p], P.aeval x ≠ 0) :
    ∃ B : ℕ, ∀ x : ℤ_[p], PadicInt.enatVal (P.aeval x) ≤ B := by
  let Q : ℤ_[p][X] := P.map (Int.castRingHom ℤ_[p])
  have hQ : ∀ x : ℤ_[p], Q.eval x = P.aeval x := fun x ↦ by
    simp [Q, Polynomial.aeval_def, Polynomial.eval_map]
  have hcont : Continuous (fun x : ℤ_[p] ↦ ‖P.aeval x‖) := by
    have : (fun x : ℤ_[p] ↦ ‖P.aeval x‖) = fun x ↦ ‖Q.eval x‖ := by
      ext x
      rw [hQ]
    rw [this]
    exact continuous_norm.comp Q.continuous
  obtain ⟨x₀, -, hx₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hpos : 0 < ‖P.aeval x₀‖ := norm_pos_iff.mpr (hno x₀)
  obtain ⟨B, hB⟩ := PadicInt.exists_pow_neg_lt p hpos
  refine ⟨B, fun x ↦ ?_⟩
  have hx_ge : (p : ℝ) ^ (-(B : ℤ)) < ‖P.aeval x‖ := hB.trans_le (hx₀_min (Set.mem_univ x))
  have hnot_le : ¬ ((B : ℕ∞) ≤ PadicInt.enatVal (P.aeval x)) := by
    rw [PadicInt.le_enatVal_iff_norm_le]
    exact not_le.mpr hx_ge
  exact le_of_lt (lt_of_not_ge hnot_le)

/-- If $v_p(P(n)) \le B$ for all $n \in \mathbb{N}$, then `PaperLib.Polynomial.padicValSeq p P` is
periodic with period $p^{B + 1}$. -/
theorem periodic_pow_of_bound {P : ℤ[X]} {B : ℕ} (hB : ∀ n : ℕ, padicValSeq p P n ≤ B) :
    Function.Periodic (padicValSeq p P) (p ^ (B + 1)) := by
  intro n
  rw [padicValSeq_eq_enatVal_aeval, padicValSeq_eq_enatVal_aeval]
  have hdiff_norm : ‖P.aeval ((n + p ^ (B + 1) : ℕ) : ℤ_[p]) - P.aeval (n : ℤ_[p])‖ ≤
      (p : ℝ) ^ (-((B + 1 : ℕ) : ℤ)) := by
    refine (padic_polynomial_dist P _ _).trans ?_
    have hsub : ((n + p ^ (B + 1) : ℕ) : ℤ_[p]) - (n : ℤ_[p]) = (p : ℤ_[p]) ^ (B + 1) := by
      push_cast
      ring
    rw [hsub, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  have hdiff_val : ((B + 1 : ℕ) : ℕ∞) ≤
      PadicInt.enatVal (P.aeval ((n + p ^ (B + 1) : ℕ) : ℤ_[p]) - P.aeval (n : ℤ_[p])) :=
    (PadicInt.le_enatVal_iff_norm_le _ (B + 1)).mpr hdiff_norm
  have hval_lt : PadicInt.enatVal (P.aeval (n : ℤ_[p])) <
      PadicInt.enatVal (P.aeval ((n + p ^ (B + 1) : ℕ) : ℤ_[p]) - P.aeval (n : ℤ_[p])) := by
    have hle : PadicInt.enatVal (P.aeval (n : ℤ_[p])) ≤ (B : ℕ∞) := by
      rw [← padicValSeq_eq_enatVal_aeval]
      exact hB n
    exact hle.trans_lt (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self B) hdiff_val)
  have hsum : P.aeval ((n + p ^ (B + 1) : ℕ) : ℤ_[p]) =
      P.aeval (n : ℤ_[p]) + (P.aeval ((n + p ^ (B + 1) : ℕ) : ℤ_[p]) - P.aeval (n : ℤ_[p])) := by
    ring
  rw [hsum, PadicInt.enatVal_add_eq_min_of_ne hval_lt.ne, min_eq_left hval_lt.le]

/-- **Periodicity dichotomy for $p$-adic polynomial valuation sequences**: a nonzero polynomial
$P \in \mathbb{Z}[X]$ has periodic $p$-adic valuation sequence if and only if $P$ has no root in
$\mathbb{Z}_p$. -/
theorem padicValSeq_periodic_iff_no_root {P : ℤ[X]} (hP : P ≠ 0) :
    (∃ T ≥ 1, Function.Periodic (padicValSeq p P) T) ↔ ∀ x : ℤ_[p], P.aeval x ≠ 0 := by
  constructor
  · rintro ⟨T, hT_pos, hper⟩ ξ hξ
    have hvals_ne_top : ∀ r < T, padicValSeq p P r ≠ ⊤ := by
      intro r _ htop
      rw [padicValSeq_apply, PadicInt.enatVal_eq_top_iff] at htop
      have hroot_r : P.eval (r : ℤ) = 0 := Int.cast_injective (α := ℤ_[p]) (by simpa using htop)
      have hinf_roots : ∀ k : ℕ, P.eval ((r + k * T : ℕ) : ℤ) = 0 := fun k ↦ by
        have hk : padicValSeq p P (r + k * T) = ⊤ := by
          have hstep := (hper.nsmul k) r
          rw [smul_eq_mul] at hstep
          rw [hstep, padicValSeq_apply, hroot_r, Int.cast_zero, PadicInt.enatVal_zero]
        rw [padicValSeq_apply, PadicInt.enatVal_eq_top_iff] at hk
        exact Int.cast_injective (α := ℤ_[p]) (by simpa using hk)
      have hfin : {n : ℕ | P.eval (n : ℤ) = 0}.Finite := by
        refine (P.roots.toFinset.finite_toSet.preimage
          (fun a _ b _ h ↦ Nat.cast_injective h)).subset ?_
        intro n hn
        simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP,
          IsRoot.def]
        exact hn
      have hinf : (Set.range (fun k : ℕ ↦ r + k * T)).Infinite :=
        Set.infinite_range_of_injective (fun k₁ k₂ h ↦
          Nat.eq_of_mul_eq_mul_right (by omega : 0 < T) (Nat.add_left_cancel h))
      exact hinf (hfin.subset (by rintro _ ⟨k, rfl⟩; exact hinf_roots k))
    let M : ℕ := (Finset.range T).sup (fun r ↦ (padicValSeq p P r).toNat) + 1
    obtain ⟨n, -, -, hn_ge⟩ := exists_le_padicValSeq_of_root hP hξ M
    have hmod_eq : padicValSeq p P n = padicValSeq p P (n % T) := by
      have hstep := (hper.nsmul (n / T)) (n % T)
      rw [smul_eq_mul, mul_comm, Nat.mod_add_div] at hstep
      exact hstep
    have hlt_T : n % T < T := Nat.mod_lt n (by omega)
    have hle_sup : (padicValSeq p P (n % T)).toNat ≤
        (Finset.range T).sup (fun r ↦ (padicValSeq p P r).toNat) :=
      Finset.le_sup (f := fun r ↦ (padicValSeq p P r).toNat) (Finset.mem_range.mpr hlt_T)
    have hne_top : padicValSeq p P (n % T) ≠ ⊤ := hvals_ne_top (n % T) hlt_T
    rw [hmod_eq, ← ENat.natCast_toNat hne_top] at hn_ge
    have hM_le : M ≤ (padicValSeq p P (n % T)).toNat := by exact_mod_cast hn_ge
    omega
  · intro hno
    obtain ⟨B, hB⟩ := exists_bound_of_forall_aeval_ne_zero hno
    refine ⟨p ^ (B + 1), Nat.one_le_pow _ _ hp.out.pos, periodic_pow_of_bound fun n ↦ ?_⟩
    rw [padicValSeq_eq_enatVal_aeval]
    exact hB (n : ℤ_[p])

/-- If a polynomial $P \in \mathbb{Z}[X]$ has no root in $\mathbb{Z}_p$, then
`PaperLib.Polynomial.padicValSeq p P` has a minimal positive period which is a power of $p$. -/
theorem exists_prime_pow_isMinimalPeriod_of_no_root {P : ℤ[X]}
    (hno : ∀ x : ℤ_[p], P.aeval x ≠ 0) :
    ∃ T₀ : ℕ, Function.IsMinimalPeriod (padicValSeq p P) T₀ ∧ ∃ k : ℕ, T₀ = p ^ k := by
  obtain ⟨B, hB⟩ := exists_bound_of_forall_aeval_ne_zero hno
  have hper : Function.Periodic (padicValSeq p P) (p ^ (B + 1)) :=
    periodic_pow_of_bound fun n ↦ by
      rw [padicValSeq_eq_enatVal_aeval]
      exact hB (n : ℤ_[p])
  obtain ⟨T₀, hmin, hdvd⟩ :=
    Function.Periodic.exists_isMinimalPeriod (Nat.one_le_pow _ _ hp.out.pos) hper
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  exact ⟨p ^ k, hmin, k, rfl⟩

/-- **Medina–Moll–Rowland theorem** (2017, Theorem 2.1): for an irreducible polynomial
$P \in \mathbb{Z}[X]$, the $p$-adic valuation sequence $n \mapsto v_p(P(n))$ is either periodic or
unbounded, is periodic if and only if $P$ has no root in $\mathbb{Z}_p$, and in the periodic case
has minimal positive period equal to a power of $p$. (The proof only uses $P \ne 0$; see also
`PaperLib.Polynomial.padicValSeq_periodic_iff_no_root`.) -/
theorem medina_moll_rowland {P : ℤ[X]} (hP : Irreducible P) :
    ((∃ T ≥ 1, Function.Periodic (padicValSeq p P) T) ∨
        (∀ M : ℕ, ∃ n : ℕ, (M : ℕ∞) ≤ padicValSeq p P n)) ∧
      ((∃ T ≥ 1, Function.Periodic (padicValSeq p P) T) ↔ ∀ x : ℤ_[p], P.aeval x ≠ 0) ∧
      ((∀ x : ℤ_[p], P.aeval x ≠ 0) →
        ∃ T₀ : ℕ, Function.IsMinimalPeriod (padicValSeq p P) T₀ ∧ ∃ k : ℕ, T₀ = p ^ k) := by
  refine ⟨?_, padicValSeq_periodic_iff_no_root hP.ne_zero,
    exists_prime_pow_isMinimalPeriod_of_no_root⟩
  by_cases hroot : ∃ x : ℤ_[p], P.aeval x = 0
  · obtain ⟨ξ, hξ⟩ := hroot
    refine Or.inr fun M ↦ ?_
    obtain ⟨n, -, -, hle⟩ := exists_le_padicValSeq_of_root hP.ne_zero hξ M
    exact ⟨n, hle⟩
  · push Not at hroot
    exact Or.inl ((padicValSeq_periodic_iff_no_root hP.ne_zero).mpr hroot)

end PadicValSeq

section Witnesses

/-- Concrete witness: the $2$-adic valuation sequence of $X^2 + 1$ has minimal period $2$. -/
theorem isMinimalPeriod_x_sq_add_one_two :
    Function.IsMinimalPeriod (padicValSeq 2 (X ^ 2 + 1 : ℤ[X])) 2 := by
  have hval : ∀ n : ℕ, padicValSeq 2 (X ^ 2 + 1 : ℤ[X]) n = if Even n then 0 else 1 := by
    intro n
    rw [padicValSeq_apply]
    have hev : (X ^ 2 + 1 : ℤ[X]).eval (n : ℤ) = (n : ℤ) ^ 2 + 1 := by simp
    rw [hev]
    have hne : (n : ℤ) ^ 2 + 1 ≠ 0 := by nlinarith
    rw [PadicInt.enatVal_intCast_eq_padicValInt hne]
    split_ifs with hn
    · obtain ⟨k, rfl⟩ := hn
      have hndvd : ¬ ((2 : ℤ) ∣ (((k + k : ℕ) : ℤ) ^ 2 + 1)) := by
        rintro ⟨q, hq⟩
        have : (2 : ℤ) * (2 * (k : ℤ) ^ 2 - q) = -1 := by push_cast at hq; linarith
        omega
      rw [padicValInt.eq_zero_of_not_dvd hndvd, Nat.cast_zero]
    · rw [Nat.not_even_iff_odd] at hn
      obtain ⟨k, rfl⟩ := hn
      have hdvd2 : (2 : ℤ) ∣ (((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1) :=
        ⟨2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) + 1, by push_cast; ring⟩
      have hndvd4 : ¬ ((4 : ℤ) ∣ (((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1)) := by
        rintro ⟨q, hq⟩
        have : (4 : ℤ) * ((k : ℤ) ^ 2 + (k : ℤ) - q) = -2 := by push_cast at hq; linarith
        omega
      have hge1 : 1 ≤ padicValInt 2 (((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1) := by
        have hpos : (((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
        have hdvd_nat : 2 ∣ (((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1).natAbs :=
          Int.ofNat_dvd_left.mp hdvd2
        exact one_le_multiplicity_of_dvd hpos hdvd_nat
      have hlt2 : padicValInt 2 (((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1) < 2 := by
        by_contra hge2
        push Not at hge2
        have hdvd4_nat : 2 ^ 2 ∣ (((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1).natAbs :=
          (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hne)).mpr hge2
        have hdvd4 : (4 : ℤ) ∣ (((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1) := by
          simpa using Int.ofNat_dvd_left.mpr hdvd4_nat
        exact hndvd4 hdvd4
      have heq1 : padicValInt 2 (((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1) = 1 := by omega
      rw [heq1, Nat.cast_one]
  have hper2 : Function.Periodic (padicValSeq 2 (X ^ 2 + 1 : ℤ[X])) (2 ^ 1) := by
    intro n
    rw [pow_one, hval, hval]
    have hiff : Even (n + 2) ↔ Even n := by
      simp [Nat.even_add]
    simp [hiff]
  have hnot1 : 1 ≤ 1 → ¬ Function.Periodic (padicValSeq 2 (X ^ 2 + 1 : ℤ[X])) (2 ^ (1 - 1)) := by
    intro _ hper1
    have h01 := hper1 0
    rw [show 1 - 1 = 0 by decide, pow_zero, zero_add, hval 1, hval 0] at h01
    simp at h01
  simpa using Function.isMinimalPeriod_eq_of_periodic_two_pow hper2 hnot1

/-- Concrete witness: the $2$-adic valuation sequence of $X^2 - 17$ is unbounded (attains
arbitrarily large finite values) because $17$ is a square in $\mathbb{Z}_2$. -/
theorem unbounded_x_sq_sub_seventeen_two :
    ∀ M : ℕ, ∃ n : ℕ, (X ^ 2 - C 17 : ℤ[X]).eval (n : ℤ) ≠ 0 ∧
      (M : ℕ∞) ≤ padicValSeq 2 (X ^ 2 - C 17 : ℤ[X]) n := by
  intro M
  obtain ⟨ξ, hξ, -, -⟩ := PadicInt.existsUnique_root_sq_sub_seventeen
  have hP : (X ^ 2 - C 17 : ℤ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun Q : ℤ[X] ↦ Q.eval 0) h0
    simp at this
  have haeval : (X ^ 2 - C 17 : ℤ[X]).aeval ξ = 0 := by
    simpa [map_ofNat] using hξ
  obtain ⟨n, hne, -, hle⟩ := exists_le_padicValSeq_of_root hP haeval M
  exact ⟨n, hne, hle⟩

end Witnesses

end Polynomial

end PaperLib
