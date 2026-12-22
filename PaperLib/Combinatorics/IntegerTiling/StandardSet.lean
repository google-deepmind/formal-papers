module

public import PaperLib.Combinatorics.IntegerTiling.ArrayCoord

import PaperLib.Combinatorics.IntegerTiling.BoxProduct

/-!
# Periodic Integer Tilings: Standard Tiling Sets, `(T2)` Sufficiency, and Replacement Theory

This module develops standard tiling sets $A^\flat \subseteq \mathbb{Z}/M\mathbb{Z}$ and spectrum
standard sets $\mathcal{S}^\flat \subseteq \mathbb{Z}/M\mathbb{Z}$ in primary CRT array coordinates,
computes their divisor sets, mask polynomials, cardinalities, and cyclotomic spectra, proves
Coven–Meyerowitz `(T1) ∧ (T2)` sufficiency via $B^\flat = (\mathcal{P}_M \setminus S_A)^\flat$,
establishes the replacement `TFAE` characterization of `(T2)` and `(T2)`-equivalence, and proves
$\mathrm{Div}_M(A^\flat) \not\subseteq \mathrm{Div}_M(A)$ on $\mathbb{Z}/18\mathbb{Z}$ and
$\mathbb{Z}/(p^2 q)\mathbb{Z}$ ($q < p$).

## Main declarations

* `ZMod.primeExponents`, `ZMod.spectrumStandardSet`, `ZMod.standardSet`,
  `ZMod.complementStandardSet`, `ZMod.IsTiling.complementStandardSet_eq`,
  `ZMod.arrayCoord_eq_sum_primeExponents_of_mem_standardSet`.
* `ZMod.mem_divSet_spectrumStandardSet_iff`, `ZMod.mem_divSet_standardSet_iff`,
  `ZMod.mem_divSet_standardSet_iff_exists_prod`, `ZMod.divSet_standardSet`,
  `ZMod.div_prime_mem_divSet_standardSet_iff`,
  `ZMod.div_prime_mem_divSet_standardSet_iff_cyclotomic_dvd`.
* `ZMod.X_pow_sub_one_dvd_setMaskPoly_spectrumStandardSet_sub_prod`,
  `ZMod.X_pow_sub_one_dvd_setMaskPoly_standardSet_sub_prod`, `ZMod.card_standardSet`,
  `ZMod.cyclotomic_dvd_setMaskPoly_standardSet_iff`, `ZMod.primePowCyclotomicDivisors_standardSet`,
  `ZMod.satisfiesT1_standardSet`, `ZMod.satisfiesT2_standardSet`,
  `ZMod.isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2`.
* `ZMod.IsTiling.satisfiesT2_right_tfae`, `ZMod.IsTiling.satisfiesT2_left_tfae`,
  `ZMod.IsT2Equivalent`, `ZMod.IsT2Equivalent.satisfiesT2_of_standardSet`.
* `ZMod.isTiling_and_not_divSet_standardSet_subset_zmod_eighteen`,
  `ZMod.exists_isTiling_and_not_divSet_standardSet_subset`.

## References

* Izabella Laba, Itay Londner, *The Coven–Meyerowitz tiling conditions for 3 odd prime factors*,
  arXiv:2106.14044 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Pointwise

namespace ZMod

/-! ### Standard Tiling Sets and Standard Divisor Sets -/

section StandardSetDefs

variable {M : ℕ}

/-- The set $\mathfrak{A}_p(A) = \{\alpha \in \{1, \dots, v_p(M)\} : p^\alpha \in S_A\}$ of
$p$-primary cyclotomic exponents of $A \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
noncomputable def primeExponents (A : Finset (ZMod M)) (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (M.factorization p)).filter fun α ↦ p ^ α ∈ primePowCyclotomicDivisors A

theorem primeExponents_def (A : Finset (ZMod M)) (p : ℕ) :
    primeExponents A p =
      (Finset.Icc 1 (M.factorization p)).filter fun α ↦ p ^ α ∈ primePowCyclotomicDivisors A := rfl

theorem mem_primeExponents_iff_mem_primePowCyclotomicDivisors {A : Finset (ZMod M)} {p α : ℕ} :
    α ∈ primeExponents A p ↔
      1 ≤ α ∧ α ≤ M.factorization p ∧ p ^ α ∈ primePowCyclotomicDivisors A := by
  rw [primeExponents_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

@[simp, grind =]
theorem mem_primeExponents_iff {A : Finset (ZMod M)} {p α : ℕ} :
    α ∈ primeExponents A p ↔
      1 ≤ α ∧ α ≤ M.factorization p ∧ Polynomial.cyclotomic (p ^ α) ℤ ∣ setMaskPoly A := by
  rw [mem_primeExponents_iff_mem_primePowCyclotomicDivisors]
  by_cases hM : M = 0
  · subst hM; simp; lia
  · by_cases hp : p.Prime
    · have : NeZero M := ⟨hM⟩; rw [mem_primePowCyclotomicDivisors_iff]
      exact ⟨fun ⟨h1, h2, _, _, hd⟩ ↦ ⟨h1, h2, hd⟩, fun ⟨h1, h2, hd⟩ ↦
        ⟨h1, h2, (pow_dvd_pow p h2).trans (Nat.ordProj_dvd M p), hp.isPrimePow.pow (by lia), hd⟩⟩
    · rw [Nat.factorization_eq_zero_of_not_prime M hp]; lia

@[simp, grind =]
theorem primeExponents_vadd [NeZero M] (t : ZMod M) (A : Finset (ZMod M)) (p : ℕ) :
    primeExponents (t +ᵥ A) p = primeExponents A p := by
  rw [primeExponents_def, primeExponents_def, primePowCyclotomicDivisors_vadd]

/-- The standard set $\mathcal{S}^\flat \subseteq \mathbb{Z}/M\mathbb{Z}$ associated with a
spectrum $S \subseteq \mathbb{N}$, consisting of all $x \in \mathbb{Z}/M\mathbb{Z}$ whose base-$p$
array digit $\pi_{p, \alpha - 1}(x)$ vanishes whenever $p \mid M$, $1 \le \alpha \le v_p(M)$, and
$p^\alpha \notin S$. -/
def spectrumStandardSet (M : ℕ) [NeZero M] (S : Finset ℕ) : Finset (ZMod M) :=
  Finset.univ.filter fun x : ZMod M ↦ ∀ p ∈ M.primeFactors,
    ∀ α ∈ Finset.Icc 1 (M.factorization p), p ^ α ∉ S → arrayDigit x p (α - 1) = 0

theorem spectrumStandardSet_def (M : ℕ) [NeZero M] (S : Finset ℕ) :
    spectrumStandardSet M S = Finset.univ.filter fun x : ZMod M ↦ ∀ p ∈ M.primeFactors,
      ∀ α ∈ Finset.Icc 1 (M.factorization p), p ^ α ∉ S → arrayDigit x p (α - 1) = 0 := rfl

@[simp, grind =]
theorem mem_spectrumStandardSet_iff [NeZero M] {S : Finset ℕ} {x : ZMod M} :
    x ∈ spectrumStandardSet M S ↔ ∀ p ∈ M.primeFactors,
      ∀ α ∈ Finset.Icc 1 (M.factorization p), p ^ α ∉ S → arrayDigit x p (α - 1) = 0 := by
  simp [spectrumStandardSet_def]

/-- Zero always belongs to `spectrumStandardSet M S`. -/
theorem zero_mem_spectrumStandardSet (M : ℕ) [NeZero M] (S : Finset ℕ) :
    (0 : ZMod M) ∈ spectrumStandardSet M S := by simp

/-- Every `spectrumStandardSet M S` is nonempty. -/
theorem spectrumStandardSet_nonempty (M : ℕ) [NeZero M] (S : Finset ℕ) :
    (spectrumStandardSet M S).Nonempty := ⟨0, zero_mem_spectrumStandardSet M S⟩

/-- The standard tiling set $A^\flat = (S_A)^\flat \subseteq \mathbb{Z}/M\mathbb{Z}$ associated
with $A \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
noncomputable def standardSet [NeZero M] (A : Finset (ZMod M)) : Finset (ZMod M) :=
  spectrumStandardSet M (primePowCyclotomicDivisors A)

theorem standardSet_def [NeZero M] (A : Finset (ZMod M)) :
    standardSet A = spectrumStandardSet M (primePowCyclotomicDivisors A) := rfl

@[simp, grind =]
theorem mem_standardSet_iff [NeZero M] {A : Finset (ZMod M)} {x : ZMod M} :
    x ∈ standardSet A ↔ ∀ p ∈ M.primeFactors, ∀ α ∈ Finset.Icc 1 (M.factorization p),
      α ∉ primeExponents A p → arrayDigit x p (α - 1) = 0 := by
  rw [standardSet_def, mem_spectrumStandardSet_iff]
  refine forall₂_congr fun p _ ↦ forall₂_congr fun α hα ↦ ?_
  rcases Finset.mem_Icc.mp hα with ⟨hα1, hαn⟩
  rw [mem_primeExponents_iff_mem_primePowCyclotomicDivisors]; simp [hα1, hαn]

/-- Zero always belongs to `standardSet A`. -/
theorem zero_mem_standardSet [NeZero M] (A : Finset (ZMod M)) :
    (0 : ZMod M) ∈ standardSet A := zero_mem_spectrumStandardSet M _

/-- Every `standardSet A` is nonempty. -/
theorem standardSet_nonempty [NeZero M] (A : Finset (ZMod M)) :
    (standardSet A).Nonempty := ⟨0, zero_mem_standardSet A⟩

@[simp, grind =]
theorem standardSet_vadd [NeZero M] (t : ZMod M) (A : Finset (ZMod M)) :
    standardSet (t +ᵥ A) = standardSet A := by
  rw [standardSet_def, standardSet_def, primePowCyclotomicDivisors_vadd]

/-- Every element $x \in A^\flat$ has $p$-primary array coordinate supported on $\mathfrak{A}_p(A)$:
$\pi_p(x) = \sum_{\alpha \in \mathfrak{A}_p(A)} \pi_{p, \alpha - 1}(x) p^{\alpha - 1}$. -/
theorem arrayCoord_eq_sum_primeExponents_of_mem_standardSet [NeZero M] {A : Finset (ZMod M)}
    {x : ZMod M} (hx : x ∈ standardSet A) {p : ℕ} (hp : p ∈ M.primeFactors) :
    arrayCoord x p = ∑ α ∈ primeExponents A p, arrayDigit x p (α - 1) * p ^ (α - 1) := by
  have hIcc : (∑ j ∈ Finset.range (M.factorization p), arrayDigit x p j * p ^ j) =
      ∑ α ∈ Finset.Icc 1 (M.factorization p), arrayDigit x p (α - 1) * p ^ (α - 1) :=
    Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by lia, by have := Finset.mem_range.mp hj; lia⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun α hα ↦ ⟨α - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hα; lia),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hα).1⟩) fun _ _ ↦ rfl
  rw [← sum_arrayDigit_mul_pow x p, hIcc]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot ↦ by
    rw [(mem_standardSet_iff.mp hx) p hp α hα hnot, zero_mul]).symm

/-- The complementary standard set $B^\flat = (\mathcal{P}_M \setminus S_A)^\flat \subseteq
\mathbb{Z}/M\mathbb{Z}$ built from the prime-power divisors of $M$ outside $S_A$. -/
noncomputable def complementStandardSet [NeZero M] (A : Finset (ZMod M)) : Finset (ZMod M) :=
  spectrumStandardSet M ((M.divisors.filter IsPrimePow) \ primePowCyclotomicDivisors A)

theorem complementStandardSet_def [NeZero M] (A : Finset (ZMod M)) :
    complementStandardSet A =
      spectrumStandardSet M ((M.divisors.filter IsPrimePow) \ primePowCyclotomicDivisors A) := rfl

@[simp, grind =]
theorem mem_complementStandardSet_iff [NeZero M] {A : Finset (ZMod M)} {x : ZMod M} :
    x ∈ complementStandardSet A ↔ ∀ p ∈ M.primeFactors, ∀ α ∈ Finset.Icc 1 (M.factorization p),
      α ∈ primeExponents A p → arrayDigit x p (α - 1) = 0 := by
  rw [complementStandardSet_def, mem_spectrumStandardSet_iff]
  refine forall₂_congr fun p hp ↦ forall₂_congr fun α hα ↦ ?_
  rcases Finset.mem_Icc.mp hα with ⟨hα1, hαn⟩
  have hmemP : p ^ α ∈ M.divisors.filter IsPrimePow := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨(pow_dvd_pow p hαn).trans (Nat.ordProj_dvd M p), NeZero.ne M⟩,
      (Nat.prime_of_mem_primeFactors hp).isPrimePow.pow (by lia)⟩
  rw [Finset.mem_sdiff, mem_primeExponents_iff_mem_primePowCyclotomicDivisors]
  simp [hmemP, hα1, hαn]

/-- In any cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$,
$S_B = \mathcal{P}_M \setminus S_A$. -/
theorem IsTiling.primePowCyclotomicDivisors_right_eq_sdiff [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) :
    primePowCyclotomicDivisors B =
      (M.divisors.filter IsPrimePow) \ primePowCyclotomicDivisors A := by
  rw [← h.union_primePowCyclotomicDivisors,
    Finset.union_sdiff_cancel_left h.disjoint_primePowCyclotomicDivisors]

/-- In any cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$, `complementStandardSet A` coincides
with `standardSet B`. -/
theorem IsTiling.complementStandardSet_eq [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B) :
    complementStandardSet A = standardSet B := by
  rw [complementStandardSet_def, standardSet_def, h.primePowCyclotomicDivisors_right_eq_sdiff]

end StandardSetDefs

/-! ### Exact Divisor Sets of Spectrum Standard Sets and Standard Tiling Sets -/

section StandardDivisorSet

variable {M : ℕ}

private lemma prod_primeFactors_pow_factorization_of_dvd [NeZero M] {m : ℕ} (hm : m ∣ M) :
    ∏ p ∈ M.primeFactors, p ^ m.factorization p = m := by
  have hm_ne : m ≠ 0 := (Nat.pos_of_dvd_of_pos hm (NeZero.pos M)).ne'
  refine (Finset.prod_subset (f := fun p ↦ p ^ m.factorization p)
    (Nat.primeFactors_mono hm (NeZero.ne M)) fun p _ hpm ↦ ?_).symm.trans
    (by simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hm_ne)
  rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]

/-- Exact characterization of the divisor set of `spectrumStandardSet M S`: $m \in
\mathrm{Div}_M(\mathcal{S}^\flat)$ if and only if $m \mid M$ and for every prime factor $p \mid M$,
either $v_p(m) = v_p(M)$ or $p^{v_p(m) + 1} \in S$. -/
theorem mem_divSet_spectrumStandardSet_iff [NeZero M] {S : Finset ℕ} {m : ℕ} :
    m ∈ divSet (spectrumStandardSet M S) ↔ m ∣ M ∧ ∀ p ∈ M.primeFactors,
      m.factorization p = M.factorization p ∨ p ^ (m.factorization p + 1) ∈ S := by
  refine ⟨fun hm ↦ ⟨dvd_of_mem_divSetAt hm, fun p hp ↦ ?_⟩, fun ⟨hmM, hall⟩ ↦ ?_⟩
  · have hp_prime := Nat.prime_of_mem_primeFactors hp
    rcases mem_divSet_iff.mp hm with ⟨x, hx, x', hx', rfl⟩
    by_cases hcoord : arrayCoord x p = arrayCoord x' p
    · exact Or.inl (factorization_gcd_val_sub_of_arrayCoord_eq hp_prime hcoord)
    · refine Or.inr ?_; rw [factorization_gcd_val_sub_of_arrayCoord_ne hp_prime hcoord]
      have hspec := Nat.find_spec (exists_arrayDigit_ne_of_arrayCoord_ne hp_prime hcoord)
      set j₀ := Nat.find (exists_arrayDigit_ne_of_arrayCoord_ne hp_prime hcoord)
      by_contra hnotS
      have hα : j₀ + 1 ∈ Finset.Icc 1 (M.factorization p) :=
        Finset.mem_Icc.mpr ⟨by lia, by have := hspec.1; lia⟩
      have hx0 := (mem_spectrumStandardSet_iff.mp hx) p hp (j₀ + 1) hα hnotS
      have hx'0 := (mem_spectrumStandardSet_iff.mp hx') p hp (j₀ + 1) hα hnotS
      simp only [Nat.add_sub_cancel] at hx0 hx'0; exact hspec.2 (hx0.trans hx'0.symm)
  · have hm_ne : m ≠ 0 := (Nat.pos_of_dvd_of_pos hmM (NeZero.pos M)).ne'
    let d : ℕ → ℕ → ℕ := fun p j ↦
      if m.factorization p < M.factorization p ∧ j = m.factorization p then 1 else 0
    have hd_lt : ∀ p ∈ M.primeFactors, ∀ j < M.factorization p, d p j < p := fun p hp _ _ ↦ by
      have hp_p := Nat.prime_of_mem_primeFactors hp
      dsimp only [d]; split_ifs; exacts [hp_p.one_lt, hp_p.pos]
    have hx_mem : mkOfDigits M d ∈ spectrumStandardSet M S :=
      mem_spectrumStandardSet_iff.mpr fun p hp α hα hnotS ↦ by
        rcases Finset.mem_Icc.mp hα with ⟨hα1, hαn⟩
        rw [arrayDigit_mkOfDigits hd_lt hp (by lia : α - 1 < M.factorization p)]
        dsimp only [d]; split_ifs with hcond
        · exact (hall p hp).elim (by lia) fun hS ↦
            absurd (by rwa [show m.factorization p + 1 = α by lia] at hS) hnotS
        · rfl
    refine mem_divSet_iff.mpr ⟨mkOfDigits M d, hx_mem, 0, zero_mem_spectrumStandardSet M S, ?_⟩
    rw [gcd_val_sub_eq_prod_pow_factorization _ 0, ← prod_primeFactors_pow_factorization_of_dvd hmM]
    refine Finset.prod_congr rfl fun p hp ↦ congrArg (p ^ ·) ?_
    have hp_p := Nat.prime_of_mem_primeFactors hp
    rcases eq_or_lt_of_le ((Nat.factorization_le_iff_dvd hm_ne (NeZero.ne M)).mpr hmM p) with
      heq | hlt
    · rw [factorization_gcd_val_sub_of_arrayCoord_eq hp_p
        ((arrayCoord_eq_iff_forall_arrayDigit_eq _ 0 hp_p).mpr fun j hj ↦ by
          rw [arrayDigit_mkOfDigits hd_lt hp hj, arrayDigit_zero]; simp [d, heq]), heq]
    · exact (factorization_gcd_val_sub_eq_iff hp_p hlt).mpr ⟨fun j hj ↦ by
        rw [arrayDigit_mkOfDigits hd_lt hp (hj.trans hlt), arrayDigit_zero]; simp [d, hj.ne], by
        rw [arrayDigit_mkOfDigits hd_lt hp hlt, arrayDigit_zero]; simp [d, hlt]⟩

/-- Exact characterization of the standard divisor set $\mathrm{Div}_M(A^\flat)$:
$m \in \mathrm{Div}_M(A^\flat)$ if and only if $m \mid M$ and for every prime factor $p \mid M$,
either $v_p(m) = v_p(M)$ or $v_p(m) + 1 \in \mathfrak{A}_p(A)$. -/
theorem mem_divSet_standardSet_iff [NeZero M] {A : Finset (ZMod M)} {m : ℕ} :
    m ∈ divSet (standardSet A) ↔ m ∣ M ∧ ∀ p ∈ M.primeFactors,
      m.factorization p = M.factorization p ∨ m.factorization p + 1 ∈ primeExponents A p := by
  rw [standardSet_def, mem_divSet_spectrumStandardSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  rw [mem_primeExponents_iff_mem_primePowCyclotomicDivisors]
  refine ⟨fun h ↦ h.elim Or.inl fun hS ↦ Or.inr ⟨by lia, ?_, hS⟩,
    fun h ↦ h.elim Or.inl fun ⟨_, _, hS⟩ ↦ Or.inr hS⟩
  exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (NeZero.ne M)).mp
    (mem_primePowCyclotomicDivisors_iff.mp hS).1

/-- Product representation of $\mathrm{Div}_M(A^\flat)$: $m \in \mathrm{Div}_M(A^\flat)$ if and only
if $m = \prod_{p \mid M} p^{\alpha_p - 1}$ with
$\alpha_p \in \mathfrak{A}_p(A) \cup \{v_p(M) + 1\}$. -/
theorem mem_divSet_standardSet_iff_exists_prod [NeZero M] {A : Finset (ZMod M)} {m : ℕ} :
    m ∈ divSet (standardSet A) ↔ ∃ α : ℕ → ℕ,
      (∀ p ∈ M.primeFactors, α p ∈ insert (M.factorization p + 1) (primeExponents A p)) ∧
      m = ∏ p ∈ M.primeFactors, p ^ (α p - 1) := by
  rw [mem_divSet_standardSet_iff]
  refine ⟨fun ⟨hmM, hall⟩ ↦ ⟨fun p ↦ m.factorization p + 1, fun p hp ↦ Finset.mem_insert.mpr
    ((hall p hp).imp (congrArg (· + 1)) id),
    by simpa using (prod_primeFactors_pow_factorization_of_dvd hmM).symm⟩,
    fun ⟨α, hα, hm_eq⟩ ↦ ?_⟩
  have hbound : ∀ p ∈ M.primeFactors, 1 ≤ α p ∧ α p - 1 ≤ M.factorization p := fun p hp ↦ by
    rcases Finset.mem_insert.mp (hα p hp) with htop | hexp
    · lia
    · have := mem_primeExponents_iff_mem_primePowCyclotomicDivisors.mp hexp; lia
  refine ⟨by conv_rhs => rw [← prod_primeFactors_pow_factorization_of_dvd (M := M) dvd_rfl]
             rw [hm_eq]; exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦
               pow_dvd_pow p (hbound p hp).2, fun p hp ↦ ?_⟩
  have hfac_m : m.factorization p = α p - 1 := by
    rw [hm_eq, Nat.factorization_prod_apply fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero, Finset.sum_eq_single p]
    · rw [(Nat.prime_of_mem_primeFactors hp).factorization_pow, Finsupp.single_eq_same]
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
    · exact fun hnot ↦ absurd hp hnot
  rcases Finset.mem_insert.mp (hα p hp) with htop | hexp
  · left; lia
  · right; rwa [hfac_m, Nat.sub_add_cancel (hbound p hp).1]

/-- Filter formula for the standard divisor set $\mathrm{Div}_M(A^\flat)$ inside `M.divisors`. -/
theorem divSet_standardSet [NeZero M] (A : Finset (ZMod M)) :
    divSet (standardSet A) = M.divisors.filter fun m ↦ ∀ p ∈ M.primeFactors,
      m.factorization p = M.factorization p ∨ m.factorization p + 1 ∈ primeExponents A p := by
  ext m; simp only [mem_divSet_standardSet_iff, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨fun ⟨hmM, hall⟩ ↦ ⟨⟨hmM, NeZero.ne M⟩, hall⟩, fun ⟨⟨hmM, _⟩, hall⟩ ↦ ⟨hmM, hall⟩⟩

/-- Top-exponent prime-quotient criterion: for every prime factor $p \mid M$,
$M / p \in \mathrm{Div}_M(A^\flat)$ if and only if $p^{v_p(M)} \in S_A$. -/
theorem div_prime_mem_divSet_standardSet_iff [NeZero M] {A : Finset (ZMod M)} {p : ℕ}
    (hp : p ∈ M.primeFactors) :
    M / p ∈ divSet (standardSet A) ↔ p ^ M.factorization p ∈ primePowCyclotomicDivisors A := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hnp_pos : 1 ≤ M.factorization p :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hdiv_p : (M / p).factorization p = M.factorization p - 1 := by
    rw [Nat.factorization_div hp_dvd, Finsupp.tsub_apply, hp_prime.factorization_self]
  rw [mem_divSet_standardSet_iff, and_iff_right (Nat.div_dvd_of_dvd hp_dvd)]
  refine ⟨fun hall ↦ ?_, fun hmem q _ ↦ ?_⟩
  · rcases hall p hp with heq | hexp
    · rw [hdiv_p] at heq; lia
    · rw [hdiv_p, Nat.sub_add_cancel hnp_pos] at hexp
      exact (mem_primeExponents_iff_mem_primePowCyclotomicDivisors.mp hexp).2.2
  · by_cases hqp : q = p
    · subst hqp; right
      rw [hdiv_p, Nat.sub_add_cancel hnp_pos, mem_primeExponents_iff_mem_primePowCyclotomicDivisors]
      exact ⟨hnp_pos, le_rfl, hmem⟩
    · left; rw [Nat.factorization_div hp_dvd, Finsupp.tsub_apply, hp_prime.factorization,
        Finsupp.single_eq_of_ne hqp, Nat.sub_zero]

/-- Cyclotomic divisibility form of `div_prime_mem_divSet_standardSet_iff`: for $p \in
\mathrm{primeFactors}(M)$, $M / p \in \mathrm{Div}_M(A^\flat)$ if and only if
$\Phi_{p^{v_p(M)}}(X) \mid A(X)$ in $\mathbb{Z}[X]$. -/
theorem div_prime_mem_divSet_standardSet_iff_cyclotomic_dvd [NeZero M] {A : Finset (ZMod M)}
    {p : ℕ} (hp : p ∈ M.primeFactors) :
    M / p ∈ divSet (standardSet A) ↔
      Polynomial.cyclotomic (p ^ M.factorization p) ℤ ∣ setMaskPoly A := by
  have hnp_ne : M.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  rw [div_prime_mem_divSet_standardSet_iff hp, mem_primePowCyclotomicDivisors_iff]
  exact ⟨fun ⟨_, _, hdvd⟩ ↦ hdvd, fun hdvd ↦
    ⟨Nat.ordProj_dvd M p, (Nat.prime_of_mem_primeFactors hp).isPrimePow.pow hnp_ne, hdvd⟩⟩

end StandardDivisorSet

/-! ### Mask Polynomial, Cardinality, Cyclotomic Spectrum, `(T2)`, and `(T1) ∧ (T2)` Sufficiency -/

section StandardSetSpectrumAndT2

variable {M : ℕ}

private def activeDigits (M : ℕ) (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (Finset.range (M.factorization p)).filter fun j ↦ p ^ (j + 1) ∈ S

private def activePositions (M : ℕ) (S : Finset ℕ) : Finset (Sigma fun _ : ℕ ↦ ℕ) :=
  M.primeFactors.sigma (activeDigits M S)

private def activeDigitMap (M : ℕ) (S : Finset ℕ) (x : ZMod M) :
    ∀ u ∈ activePositions M S, ℕ := fun u _ ↦ arrayDigit x u.1 u.2

private lemma activeDigitMap_mem_pi (S : Finset ℕ) {x : ZMod M} :
    activeDigitMap M S x ∈ (activePositions M S).pi (fun u ↦ Finset.range u.1) :=
  Finset.mem_pi.mpr fun _ hu ↦ Finset.mem_range.mpr
    (arrayDigit_lt x (Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hu).1) _)

private lemma activeDigitMap_injOn [NeZero M] (S : Finset ℕ) {x₁ x₂ : ZMod M}
    (hx₁ : x₁ ∈ spectrumStandardSet M S) (hx₂ : x₂ ∈ spectrumStandardSet M S)
    (heq : activeDigitMap M S x₁ = activeDigitMap M S x₂) : x₁ = x₂ := by
  rw [eq_iff_forall_arrayDigit_eq]; intro p hp j hj
  by_cases hmemS : p ^ (j + 1) ∈ S
  · exact congrArg (fun f : ∀ u ∈ activePositions M S, ℕ ↦ f ⟨p, j⟩
      (Finset.mem_sigma.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hmemS⟩⟩)) heq
  · have hα : j + 1 ∈ Finset.Icc 1 (M.factorization p) := Finset.mem_Icc.mpr ⟨by lia, by lia⟩
    have h1 := (mem_spectrumStandardSet_iff.mp hx₁) p hp (j + 1) hα hmemS
    have h2 := (mem_spectrumStandardSet_iff.mp hx₂) p hp (j + 1) hα hmemS
    simpa using h1.trans h2.symm

private lemma activeDigitMap_surjOn [NeZero M] (S : Finset ℕ)
    {g : ∀ u ∈ activePositions M S, ℕ}
    (hg : g ∈ (activePositions M S).pi (fun u ↦ Finset.range u.1)) :
    ∃ (x : ZMod M) (_ : x ∈ spectrumStandardSet M S), activeDigitMap M S x = g := by
  let d : ℕ → ℕ → ℕ := fun p j ↦
    if hu : (⟨p, j⟩ : Sigma fun _ : ℕ ↦ ℕ) ∈ activePositions M S then g ⟨p, j⟩ hu else 0
  have hd_lt : ∀ p ∈ M.primeFactors, ∀ j < M.factorization p, d p j < p := fun p hp j _ ↦ by
    dsimp only [d]; split_ifs with hu
    · exact Finset.mem_range.mp (Finset.mem_pi.mp hg ⟨p, j⟩ hu)
    · exact (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨mkOfDigits M d, mem_spectrumStandardSet_iff.mpr fun p hp α hα hnotS ↦ ?_, ?_⟩
  · rcases Finset.mem_Icc.mp hα with ⟨hα1, hαn⟩
    rw [arrayDigit_mkOfDigits hd_lt hp (by lia : α - 1 < M.factorization p)]
    have hnotU : (⟨p, α - 1⟩ : Sigma fun _ : ℕ ↦ ℕ) ∉ activePositions M S := fun hu ↦ hnotS
      (by simpa [Nat.sub_add_cancel hα1] using (Finset.mem_filter.mp (Finset.mem_sigma.mp hu).2).2)
    simp [d, hnotU]
  · funext ⟨p, j⟩ hu
    rcases Finset.mem_sigma.mp hu with ⟨hp, hjD⟩
    change arrayDigit (mkOfDigits M d) p j = g ⟨p, j⟩ hu
    rw [arrayDigit_mkOfDigits hd_lt hp (Finset.mem_range.mp (Finset.mem_filter.mp hjD).1)]
    dsimp only [d]; split_ifs; rfl

private lemma X_pow_sub_one_dvd_X_pow_sub_X_pow_of_zmod_eq_std {N a b : ℕ}
    (hab : (a : ZMod N) = (b : ZMod N)) :
    (X ^ N - 1 : Polynomial ℤ) ∣ (X : Polynomial ℤ) ^ a - X ^ b := by
  have hmod : a % N = b % N := by simpa [ZMod.natCast_eq_natCast_iff, Nat.ModEq] using hab
  have hdiv : ∀ k : ℕ, (X ^ N - 1 : Polynomial ℤ) ∣ (X : Polynomial ℤ) ^ k - X ^ (k % N) :=
    fun k ↦ by
      conv_rhs => arg 1; rw [(Nat.div_add_mod k N).symm, pow_add, pow_mul]
      rw [show ((X : Polynomial ℤ) ^ N) ^ (k / N) * X ^ (k % N) - X ^ (k % N) =
        (((X : Polynomial ℤ) ^ N) ^ (k / N) - 1 ^ (k / N)) * X ^ (k % N) by rw [one_pow]; ring]
      exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow ((X : Polynomial ℤ) ^ N) 1 (k / N)) _
  have h1 := hdiv a; rw [hmod] at h1; simpa using dvd_sub h1 (hdiv b)

private lemma eval_one_cyclotomic_of_isPrimePow_std {s : ℕ} (hs : IsPrimePow s) :
    (Polynomial.cyclotomic s ℤ).eval 1 = (s.minFac : ℤ) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have : Fact p.Prime := ⟨hp⟩; rw [eval_one_cyclotomic_prime_pow, hp.pow_minFac hk.ne']

private lemma prod_eval_one_primePowDivisors_std [NeZero M] :
    (∏ s ∈ M.divisors.filter IsPrimePow, (Polynomial.cyclotomic s ℤ).eval 1) = (M : ℤ) := by
  have hgeom := congrArg (eval 1) (prod_cyclotomic_eq_geom_sum (NeZero.pos M) ℤ)
  simp only [eval_prod, eval_finsetSum, eval_pow, eval_X, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at hgeom
  rw [← hgeom]
  refine Finset.prod_subset (fun s hs ↦ Finset.mem_erase.mpr
    ⟨(Finset.mem_filter.mp hs).2.ne_one, (Finset.mem_filter.mp hs).1⟩) fun s hs hnot ↦ ?_
  rcases Finset.mem_erase.mp hs with ⟨hs1, hsM⟩
  exact eval_one_cyclotomic_of_not_isPrimePow hs1 fun hP ↦
    hnot (Finset.mem_filter.mpr ⟨hsM, hP⟩)

private lemma cyclotomic_dvd_finset_prod_iff {ι : Type*} {s : ℕ} (hs : 0 < s) (I : Finset ι)
    (f : ι → Polynomial ℤ) :
    Polynomial.cyclotomic s ℤ ∣ (∏ i ∈ I, f i) ↔ ∃ i ∈ I, Polynomial.cyclotomic s ℤ ∣ f i := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    intro hdvd; have hdeg := natDegree_le_of_dvd hdvd one_ne_zero
    rw [natDegree_one, natDegree_cyclotomic] at hdeg; have := Nat.totient_pos.mpr hs; lia
  | insert a I ha ih =>
    rw [Finset.prod_insert ha, cyclotomic_dvd_mul_iff hs, ih, Finset.exists_mem_insert]

private lemma primePowCyclotomicDivisors_subset_filter [NeZero M] (A : Finset (ZMod M)) :
    primePowCyclotomicDivisors A ⊆ M.divisors.filter IsPrimePow := fun _ hs ↦ by
  rcases mem_primePowCyclotomicDivisors_iff.mp hs with ⟨hsM, hsP, _⟩
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hsM, NeZero.ne M⟩, hsP⟩

private lemma dvd_and_one_lt_prod_of_subset_primePowCyclotomicDivisors [NeZero M]
    {A : Finset (ZMod M)} {T : Finset ℕ} (hT : T ⊆ primePowCyclotomicDivisors A)
    (hcop : (T : Set ℕ).Pairwise Nat.Coprime) {t₀ : ℕ} (ht₀ : t₀ ∈ T) :
    (∏ t ∈ T, t) ∣ M ∧ 1 < ∏ t ∈ T, t := by
  classical
  refine ⟨prod_dvd_of_pairwise_coprime hcop fun t ht ↦
    (mem_primePowCyclotomicDivisors_iff.mp (hT ht)).1, ?_⟩
  calc 1 < t₀ := (mem_primePowCyclotomicDivisors_iff.mp (hT ht₀)).2.1.one_lt
    _ = t₀ * 1 := (mul_one t₀).symm
    _ ≤ t₀ * ∏ t ∈ T.erase t₀, t := Nat.mul_le_mul_left t₀
        (Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun t ht ↦
          (mem_primePowCyclotomicDivisors_iff.mp (hT (Finset.mem_of_mem_erase ht))).2.1.ne_zero))
    _ = ∏ t ∈ T, t := Finset.mul_prod_erase T id ht₀

/-- Mask polynomial congruence modulo $X^M - 1$ for `spectrumStandardSet M S`:
$\mathcal{S}^\flat(X) \equiv \prod_{p \mid M} \prod_{\alpha \in \{1, \dots, v_p(M)\},\,
p^\alpha \in S} \Phi_p(X^{M_p p^{\alpha - 1}}) \pmod{X^M - 1}$ in $\mathbb{Z}[X]$. -/
theorem X_pow_sub_one_dvd_setMaskPoly_spectrumStandardSet_sub_prod [NeZero M] (S : Finset ℕ) :
    (X ^ M - 1 : Polynomial ℤ) ∣
      setMaskPoly (spectrumStandardSet M S) -
        ∏ p ∈ M.primeFactors,
          ∏ α ∈ (Finset.Icc 1 (M.factorization p)).filter (fun α ↦ p ^ α ∈ S),
            (Polynomial.cyclotomic p ℤ).comp (X ^ (primeCofactor M p * p ^ (α - 1))) := by
  have hshift : ∀ p ∈ M.primeFactors,
      (∏ α ∈ (Finset.Icc 1 (M.factorization p)).filter (fun α ↦ p ^ α ∈ S),
        (Polynomial.cyclotomic p ℤ).comp ((X : Polynomial ℤ) ^ (primeCofactor M p * p ^ (α - 1)))) =
        ∏ j ∈ activeDigits M S p,
          ∑ c ∈ Finset.range p, (X : Polynomial ℤ) ^ (c * (primeCofactor M p * p ^ j)) := by
    intro p hp; have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩; symm
    refine Finset.prod_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by lia, by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; lia⟩,
        (Finset.mem_filter.mp hj).2⟩) (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun α hα ↦ by
        rcases Finset.mem_filter.mp hα with ⟨hI, hS⟩; rcases Finset.mem_Icc.mp hI with ⟨h1, hn⟩
        exact ⟨α - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by lia),
          by rwa [Nat.sub_add_cancel h1]⟩, Nat.sub_add_cancel h1⟩) fun j _ ↦ ?_
    rw [Nat.add_sub_cancel, Polynomial.cyclotomic_prime ℤ p, Polynomial.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_comp, X_comp, ← pow_mul, mul_comm]
  have hprod_eq : (∏ p ∈ M.primeFactors,
      ∏ α ∈ (Finset.Icc 1 (M.factorization p)).filter (fun α ↦ p ^ α ∈ S),
        (Polynomial.cyclotomic p ℤ).comp (X ^ (primeCofactor M p * p ^ (α - 1)))) =
      ∑ x ∈ spectrumStandardSet M S,
        (X : Polynomial ℤ) ^ (∑ u ∈ (activePositions M S).attach,
          arrayDigit x u.val.1 u.val.2 * (primeCofactor M u.val.1 * u.val.1 ^ u.val.2)) := by
    rw [Finset.prod_congr rfl hshift, ← Finset.prod_sigma M.primeFactors (activeDigits M S)
      (fun u ↦ ∑ c ∈ Finset.range u.1,
        (X : Polynomial ℤ) ^ (c * (primeCofactor M u.1 * u.1 ^ u.2))),
      Finset.prod_sum, Finset.sum_congr rfl fun _ _ ↦ Finset.prod_pow_eq_pow_sum _ _ _]; symm
    exact Finset.sum_bij (fun x _ ↦ activeDigitMap M S x)
      (fun _ _ ↦ activeDigitMap_mem_pi S) (fun _ hx₁ _ hx₂ h ↦ activeDigitMap_injOn S hx₁ hx₂ h)
      (fun _ hg ↦ activeDigitMap_surjOn S hg) fun _ _ ↦ rfl
  rw [hprod_eq, setMaskPoly_def, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x hx ↦ X_pow_sub_one_dvd_X_pow_sub_X_pow_of_zmod_eq_std ?_
  rw [natCast_zmod_val, Finset.sum_attach (activePositions M S) (fun u ↦
    arrayDigit x u.1 u.2 * (primeCofactor M u.1 * u.1 ^ u.2))]
  dsimp only [activePositions]
  rw [Finset.sum_sigma M.primeFactors (activeDigits M S)
    (fun u ↦ arrayDigit x u.1 u.2 * (primeCofactor M u.1 * u.1 ^ u.2))]
  have hexp_eq : (∑ p ∈ M.primeFactors, ∑ j ∈ activeDigits M S p,
      arrayDigit x p j * (primeCofactor M p * p ^ j)) =
      ∑ p ∈ M.primeFactors, arrayCoord x p * primeCofactor M p :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [← sum_arrayDigit_mul_pow x p, Finset.sum_mul]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_).trans
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
      have h0 := (mem_spectrumStandardSet_iff.mp hx) p hp (j + 1)
        (Finset.mem_Icc.mpr ⟨by lia, by have := Finset.mem_range.mp hj; lia⟩)
        (fun hS ↦ hnot (Finset.mem_filter.mpr ⟨hj, hS⟩))
      simp only [Nat.add_sub_cancel] at h0; rw [h0, zero_mul]
  rw [hexp_eq, Nat.cast_sum]; simp_rw [Nat.cast_mul]
  exact (sum_arrayCoord_mul_primeCofactor x).symm

/-- Mask polynomial congruence modulo $X^M - 1$ for `standardSet A`:
$A^\flat(X) \equiv \prod_{p \mid M} \prod_{\alpha \in \mathfrak{A}_p(A)}
\Phi_p(X^{M_p p^{\alpha - 1}}) \pmod{X^M - 1}$ in $\mathbb{Z}[X]$. -/
theorem X_pow_sub_one_dvd_setMaskPoly_standardSet_sub_prod [NeZero M] (A : Finset (ZMod M)) :
    (X ^ M - 1 : Polynomial ℤ) ∣
      setMaskPoly (standardSet A) -
        ∏ p ∈ M.primeFactors,
          ∏ α ∈ primeExponents A p,
            (Polynomial.cyclotomic p ℤ).comp (X ^ (primeCofactor M p * p ^ (α - 1))) :=
  X_pow_sub_one_dvd_setMaskPoly_spectrumStandardSet_sub_prod (primePowCyclotomicDivisors A)

private lemma card_spectrumStandardSet_eq_prod_inter [NeZero M] (S : Finset ℕ) :
    (spectrumStandardSet M S).card = ∏ s ∈ S ∩ M.divisors.filter IsPrimePow, s.minFac := by
  rw [Finset.card_bij (fun x _ ↦ activeDigitMap M S x) (fun _ _ ↦ activeDigitMap_mem_pi S)
    (fun _ hx₁ _ hx₂ h ↦ activeDigitMap_injOn S hx₁ hx₂ h) (fun _ hg ↦ activeDigitMap_surjOn S hg),
    Finset.card_pi]; simp_rw [Finset.card_range]
  refine Finset.prod_bij (fun u _ ↦ u.1 ^ (u.2 + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨p, j⟩ hu
    rcases Finset.mem_sigma.mp hu with ⟨hp, hjD⟩; rcases Finset.mem_filter.mp hjD with ⟨hjR, hmemS⟩
    exact Finset.mem_inter.mpr ⟨hmemS, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(pow_dvd_pow p (Nat.succ_le_of_lt (Finset.mem_range.mp hjR))).trans
        (Nat.ordProj_dvd M p), NeZero.ne M⟩,
        (Nat.prime_of_mem_primeFactors hp).isPrimePow.pow (Nat.succ_ne_zero j)⟩⟩
  · rintro ⟨p₁, j₁⟩ hu₁ ⟨p₂, j₂⟩ hu₂ heq
    have hp₁ := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hu₁).1
    have hp₂ := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hu₂).1
    have hp_eq : p₁ = p₂ := by
      have hmin := congrArg Nat.minFac heq
      rwa [hp₁.pow_minFac (Nat.succ_ne_zero _), hp₂.pow_minFac (Nat.succ_ne_zero _)] at hmin
    subst hp_eq
    exact Sigma.ext rfl (heq_of_eq (Nat.succ.inj (Nat.pow_right_injective hp₁.one_lt heq)))
  · intro s hs
    rcases Finset.mem_inter.mp hs with ⟨hsS, hsP⟩
    rcases Finset.mem_filter.mp hsP with ⟨hsM_div, hsPP⟩
    obtain ⟨p, α, hp, hα, rfl⟩ := (isPrimePow_nat_iff s).mp hsPP
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα.ne'
    exact ⟨⟨p, j⟩, Finset.mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_pow_self p (Nat.succ_ne_zero j)).trans (Nat.dvd_of_mem_divisors hsM_div),
        NeZero.ne M⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        ((hp.pow_dvd_iff_le_factorization (NeZero.ne M)).mp (Nat.dvd_of_mem_divisors hsM_div)),
        hsS⟩⟩, rfl⟩
  · rintro ⟨p, j⟩ hu
    exact ((Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hu).1).pow_minFac
      (Nat.succ_ne_zero j)).symm

/-- For any spectrum $S \subseteq \mathcal{P}_M$ of prime-power divisors of $M$,
$|\mathcal{S}^\flat| = \prod_{s \in S} \mathrm{minFac}(s)$. -/
theorem card_spectrumStandardSet [NeZero M] {S : Finset ℕ}
    (hS : S ⊆ M.divisors.filter IsPrimePow) :
    (spectrumStandardSet M S).card = ∏ s ∈ S, s.minFac := by
  rw [card_spectrumStandardSet_eq_prod_inter, Finset.inter_eq_left.mpr hS]

/-- Integer-cast cardinality formula for `spectrumStandardSet M S` when $S \subseteq \mathcal{P}_M$:
$|\mathcal{S}^\flat| = \prod_{s \in S} \Phi_s(1)$. -/
theorem natCast_card_spectrumStandardSet [NeZero M] {S : Finset ℕ}
    (hS : S ⊆ M.divisors.filter IsPrimePow) :
    ((spectrumStandardSet M S).card : ℤ) = ∏ s ∈ S, (Polynomial.cyclotomic s ℤ).eval 1 := by
  rw [card_spectrumStandardSet hS, Nat.cast_prod]
  exact Finset.prod_congr rfl fun s hs ↦
    (eval_one_cyclotomic_of_isPrimePow_std (Finset.mem_filter.mp (hS hs)).2).symm

/-- Natural-number cardinality formula for `standardSet A`:
$|A^\flat| = \prod_{s \in S_A} \mathrm{minFac}(s)$. -/
theorem card_standardSet [NeZero M] (A : Finset (ZMod M)) :
    (standardSet A).card = ∏ s ∈ primePowCyclotomicDivisors A, s.minFac :=
  card_spectrumStandardSet (primePowCyclotomicDivisors_subset_filter A)

/-- Integer-cast cardinality formula for `standardSet A`:
$|A^\flat| = \prod_{s \in S_A} \Phi_s(1)$. -/
theorem natCast_card_standardSet [NeZero M] (A : Finset (ZMod M)) :
    ((standardSet A).card : ℤ) =
      ∏ s ∈ primePowCyclotomicDivisors A, (Polynomial.cyclotomic s ℤ).eval 1 :=
  natCast_card_spectrumStandardSet (primePowCyclotomicDivisors_subset_filter A)

theorem satisfiesT1_iff_card_standardSet_eq [NeZero M] {A : Finset (ZMod M)} :
    SatisfiesT1 A ↔ (standardSet A).card = A.card := by
  rw [satisfiesT1_iff_nat, card_standardSet, eq_comm]

/-- In any cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$, $|A^\flat| = |A|$. -/
theorem IsTiling.card_standardSet [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B) :
    (standardSet A).card = A.card := satisfiesT1_iff_card_standardSet_eq.mp h.satisfiesT1_left

/-- Cyclotomic divisibility characterization for `spectrumStandardSet M S`: for $s \mid M$ with
$1 < s$, $\Phi_s(X) \mid \mathcal{S}^\flat(X)$ if and only if $\exists p \mid s$,
$p^{v_p(s)} \in S$. -/
theorem cyclotomic_dvd_setMaskPoly_spectrumStandardSet_iff [NeZero M] (S : Finset ℕ)
    {s : ℕ} (hsM : s ∣ M) (hs1 : 1 < s) :
    Polynomial.cyclotomic s ℤ ∣ setMaskPoly (spectrumStandardSet M S) ↔
      ∃ p ∈ s.primeFactors, p ^ s.factorization p ∈ S := by
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hdiff : Polynomial.cyclotomic s ℤ ∣
      setMaskPoly (spectrumStandardSet M S) -
        ∏ p ∈ M.primeFactors,
          ∏ α ∈ (Finset.Icc 1 (M.factorization p)).filter (fun α ↦ p ^ α ∈ S),
            (Polynomial.cyclotomic p ℤ).comp (X ^ (primeCofactor M p * p ^ (α - 1))) := by
    refine (?_ : Polynomial.cyclotomic s ℤ ∣ X ^ M - 1).trans
      (X_pow_sub_one_dvd_setMaskPoly_spectrumStandardSet_sub_prod S)
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos M) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hsM, NeZero.ne M⟩)
  rw [show (Polynomial.cyclotomic s ℤ ∣ setMaskPoly (spectrumStandardSet M S) ↔
      Polynomial.cyclotomic s ℤ ∣ ∏ p ∈ M.primeFactors,
        ∏ α ∈ (Finset.Icc 1 (M.factorization p)).filter (fun α ↦ p ^ α ∈ S),
          (Polynomial.cyclotomic p ℤ).comp (X ^ (primeCofactor M p * p ^ (α - 1)))) from
    ⟨fun h ↦ by simpa using dvd_sub h hdiff, fun h ↦ by simpa using dvd_add hdiff h⟩,
    cyclotomic_dvd_finset_prod_iff hs_pos]
  simp_rw [cyclotomic_dvd_finset_prod_iff hs_pos]
  refine ⟨fun ⟨p, hpM, α, hα, hdvd⟩ ↦ ?_, fun ⟨p, hps, hmemS⟩ ↦ ?_⟩
  · rcases Finset.mem_filter.mp hα with ⟨hαI, hmemS⟩
    have hα1 := (Finset.mem_Icc.mp hαI).1
    have hfac := (cyclotomic_dvd_primeCofactor_fiber_iff (Nat.prime_of_mem_primeFactors hpM)
      hα1 hsM hs1.le).mp hdvd
    exact ⟨p, by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (by lia),
      hfac ▸ hmemS⟩
  · have hfac_pos : 1 ≤ s.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    exact ⟨p, Nat.primeFactors_mono hsM (NeZero.ne M) hps, s.factorization p,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hfac_pos,
        (Nat.factorization_le_iff_dvd hs_pos.ne' (NeZero.ne M)).mpr hsM p⟩, hmemS⟩,
      (cyclotomic_dvd_primeCofactor_fiber_iff (Nat.prime_of_mem_primeFactors hps)
        hfac_pos hsM hs1.le).mpr rfl⟩

/-- Cyclotomic divisibility characterization for `standardSet A`: for $s \mid M$ with $1 < s$,
$\Phi_s(X) \mid A^\flat(X)$ in $\mathbb{Z}[X]$ if and only if there exists a prime factor
$p \mid s$ such that $p^{v_p(s)} \in S_A$. -/
theorem cyclotomic_dvd_setMaskPoly_standardSet_iff [NeZero M] (A : Finset (ZMod M))
    {s : ℕ} (hsM : s ∣ M) (hs1 : 1 < s) :
    Polynomial.cyclotomic s ℤ ∣ setMaskPoly (standardSet A) ↔
      ∃ p ∈ s.primeFactors, p ^ s.factorization p ∈ primePowCyclotomicDivisors A :=
  cyclotomic_dvd_setMaskPoly_spectrumStandardSet_iff (primePowCyclotomicDivisors A) hsM hs1

private lemma primePowCyclotomicDivisors_spectrumStandardSet_eq_inter [NeZero M] (S : Finset ℕ) :
    primePowCyclotomicDivisors (spectrumStandardSet M S) = S ∩ M.divisors.filter IsPrimePow := by
  ext s; simp only [mem_primePowCyclotomicDivisors_iff, Finset.mem_inter, Finset.mem_filter,
    Nat.mem_divisors]
  refine ⟨fun ⟨hsM, hsP, hdvd⟩ ↦ ?_, fun ⟨hsS, ⟨hsM, _⟩, hsP⟩ ↦ ⟨hsM, hsP, ?_⟩⟩
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hsP
    rcases (cyclotomic_dvd_setMaskPoly_spectrumStandardSet_iff S hsM
      (one_lt_pow₀ hp.one_lt hk.ne')).mp hdvd with ⟨q, hqs, hqS⟩
    rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.mem_singleton] at hqs; subst hqs
    rw [hp.factorization_pow, Finsupp.single_eq_same] at hqS; exact ⟨hqS, ⟨hsM, NeZero.ne M⟩, hsP⟩
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hsP
    exact (cyclotomic_dvd_setMaskPoly_spectrumStandardSet_iff S hsM
      (one_lt_pow₀ hp.one_lt hk.ne')).mpr ⟨p,
        by rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.mem_singleton],
        by rwa [hp.factorization_pow, Finsupp.single_eq_same]⟩

/-- When $S \subseteq \mathcal{P}_M$, `spectrumStandardSet M S` has exact prime-power cyclotomic
spectrum $S$. -/
theorem primePowCyclotomicDivisors_spectrumStandardSet [NeZero M] {S : Finset ℕ}
    (hS : S ⊆ M.divisors.filter IsPrimePow) :
    primePowCyclotomicDivisors (spectrumStandardSet M S) = S := by
  rw [primePowCyclotomicDivisors_spectrumStandardSet_eq_inter, Finset.inter_eq_left.mpr hS]

/-- The standard tiling set $A^\flat$ preserves the prime-power cyclotomic spectrum:
$S_{A^\flat} = S_A$. -/
@[simp, grind =]
theorem primePowCyclotomicDivisors_standardSet [NeZero M] (A : Finset (ZMod M)) :
    primePowCyclotomicDivisors (standardSet A) = primePowCyclotomicDivisors A :=
  primePowCyclotomicDivisors_spectrumStandardSet (primePowCyclotomicDivisors_subset_filter A)

@[simp, grind =]
theorem primeExponents_standardSet [NeZero M] (A : Finset (ZMod M)) (p : ℕ) :
    primeExponents (standardSet A) p = primeExponents A p := by
  rw [primeExponents_def, primeExponents_def, primePowCyclotomicDivisors_standardSet]

@[simp, grind =]
theorem standardSet_standardSet [NeZero M] (A : Finset (ZMod M)) :
    standardSet (standardSet A) = standardSet A := by
  rw [standardSet_def, primePowCyclotomicDivisors_standardSet, ← standardSet_def]

@[simp]
theorem satisfiesT1_spectrumStandardSet [NeZero M] (S : Finset ℕ) :
    SatisfiesT1 (spectrumStandardSet M S) := by
  rw [satisfiesT1_iff_nat, primePowCyclotomicDivisors_spectrumStandardSet_eq_inter,
    card_spectrumStandardSet_eq_prod_inter]

private lemma mem_primeFactors_and_pow_factorization_of_mem_coprime_prod {T : Finset ℕ}
    (hPP : ∀ t ∈ T, IsPrimePow t) (hcop : (T : Set ℕ).Pairwise Nat.Coprime) {t₀ : ℕ}
    (ht₀ : t₀ ∈ T) :
    ∃ p ∈ (∏ t ∈ T, t).primeFactors, p ^ (∏ t ∈ T, t).factorization p = t₀ := by
  classical
  obtain ⟨p, α, hp, hα, rfl⟩ := (isPrimePow_nat_iff t₀).mp (hPP t₀ ht₀)
  set R := ∏ t ∈ T.erase (p ^ α), t
  have hR_ne : R ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t ht ↦ (hPP t (Finset.mem_of_mem_erase ht)).ne_zero
  have hnot_dvd_R : ¬ p ∣ R := hp.coprime_iff_not_dvd.mp
    ((Nat.coprime_pow_left_iff hα p R).mp (Nat.Coprime.prod_right fun t ht ↦
      hcop ht₀ (Finset.mem_of_mem_erase ht) fun h ↦ (Finset.mem_erase.mp ht).1 h.symm))
  have hfac : (∏ t ∈ T, t).factorization p = α := by
    rw [← Finset.mul_prod_erase T (fun t ↦ t) ht₀,
      Nat.factorization_mul (pow_ne_zero α hp.ne_zero) hR_ne, add_apply,
      hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnot_dvd_R, add_zero]
  exact ⟨p, by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (by lia),
    by rw [hfac]⟩

@[simp]
theorem satisfiesT2_spectrumStandardSet [NeZero M] (S : Finset ℕ) :
    SatisfiesT2 (spectrumStandardSet M S) := by
  rw [satisfiesT2_iff]; intro T hT hcop ⟨t₀, ht₀⟩
  rcases dvd_and_one_lt_prod_of_subset_primePowCyclotomicDivisors hT hcop ht₀ with ⟨hsM, hs1⟩
  rw [cyclotomic_dvd_setMaskPoly_spectrumStandardSet_iff S hsM hs1]
  obtain ⟨p, hps, hpow⟩ := mem_primeFactors_and_pow_factorization_of_mem_coprime_prod
    (fun t ht ↦ (mem_primePowCyclotomicDivisors_iff.mp (hT ht)).2.1) hcop ht₀
  have ht₀_inter : t₀ ∈ S ∩ M.divisors.filter IsPrimePow := by
    rw [← primePowCyclotomicDivisors_spectrumStandardSet_eq_inter]; exact hT ht₀
  exact ⟨p, hps, hpow ▸ (Finset.mem_inter.mp ht₀_inter).1⟩

/-- Every standard tiling set `standardSet A` satisfies `(T1)`. -/
@[simp]
theorem satisfiesT1_standardSet [NeZero M] (A : Finset (ZMod M)) :
    SatisfiesT1 (standardSet A) := satisfiesT1_spectrumStandardSet _

/-- Every standard tiling set `standardSet A` satisfies `(T2)`. -/
@[simp]
theorem satisfiesT2_standardSet [NeZero M] (A : Finset (ZMod M)) :
    SatisfiesT2 (standardSet A) := satisfiesT2_spectrumStandardSet _

/-- **Coven–Meyerowitz `(T1) ∧ (T2)` sufficiency**: if $A \subseteq \mathbb{Z}/M\mathbb{Z}$
($M \ne 0$) satisfies both `SatisfiesT1 A` and `SatisfiesT2 A`, then $A$ tiles
$\mathbb{Z}/M\mathbb{Z}$ with `complementStandardSet A`. -/
theorem isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2 [NeZero M]
    {A : Finset (ZMod M)} (hT1 : SatisfiesT1 A) (hT2 : SatisfiesT2 A) :
    IsTiling A (complementStandardSet A) := by
  rw [isTiling_iff_card_and_cyclotomic_dvd]
  refine ⟨?_, fun s hs hs1 ↦ ?_⟩
  · exact_mod_cast (by
      push_cast; rw [satisfiesT1_iff.mp hT1, complementStandardSet_def,
        natCast_card_spectrumStandardSet Finset.sdiff_subset,
        ← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (primePowCyclotomicDivisors_subset_filter A),
        prod_eval_one_primePowDivisors_std] :
        ((A.card * (complementStandardSet A).card : ℕ) : ℤ) = (M : ℤ))
  · have hsM := Nat.dvd_of_mem_divisors hs
    have hs_pos := Nat.pos_of_mem_divisors hs
    have hs_gt : 1 < s := lt_of_le_of_ne hs_pos hs1.symm
    by_cases hall : ∀ p ∈ s.primeFactors, p ^ s.factorization p ∈ primePowCyclotomicDivisors A
    · refine dvd_mul_of_dvd_left ?_ _
      let T : Finset ℕ := s.primeFactors.image fun p ↦ p ^ s.factorization p
      have hT_sub : T ⊆ primePowCyclotomicDivisors A := fun _ ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩; exact hall p hp
      have hT_cop : (T : Set ℕ).Pairwise Nat.Coprime := fun _ ht₁ _ ht₂ hne ↦ by
        rcases Finset.mem_image.mp ht₁ with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨p₂, hp₂, rfl⟩
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁)
          (Nat.prime_of_mem_primeFactors hp₂)).mpr fun h ↦ hne (by subst h; rfl)).pow _ _
      have hprod_T : ∏ t ∈ T, t = s := by
        rw [Finset.prod_image]
        · simpa [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hs_pos.ne'
        · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_coe] at hp₁ hp₂
          have h1 := Finsupp.mem_support_iff.mp (Nat.support_factorization s ▸ hp₁)
          have h2 := Finsupp.mem_support_iff.mp (Nat.support_factorization s ▸ hp₂)
          simpa [(Nat.prime_of_mem_primeFactors hp₁).pow_minFac h1,
            (Nat.prime_of_mem_primeFactors hp₂).pow_minFac h2] using congrArg Nat.minFac heq
      simpa [hprod_T] using
        satisfiesT2_iff.mp hT2 T hT_sub hT_cop ((Nat.nonempty_primeFactors.mpr hs_gt).image _)
    · push Not at hall; rcases hall with ⟨p, hps, hnotA⟩
      have hfac_ne := Finsupp.mem_support_iff.mp (Nat.support_factorization s ▸ hps)
      refine dvd_mul_of_dvd_right ?_ _
      rw [complementStandardSet_def, cyclotomic_dvd_setMaskPoly_spectrumStandardSet_iff _ hsM hs_gt]
      exact ⟨p, hps, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨(Nat.ordProj_dvd s p).trans hsM, NeZero.ne M⟩,
          (Nat.prime_of_mem_primeFactors hps).isPrimePow.pow hfac_ne⟩, hnotA⟩⟩

end StandardSetSpectrumAndT2

/-! ### Replacement Characterization of `(T2)` and `(T2)`-Equivalence -/

section ReplacementAndT2Equivalence

variable {M : ℕ}

theorem IsTiling.divSet_standardSet_inter_eq_iff_isTiling_standardSet_left [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) :
    divSet (standardSet A) ∩ divSet B = {M} ↔ IsTiling (standardSet A) B := by
  have hcard : (standardSet A).card * B.card = M := by rw [h.card_standardSet, h.card_mul_card]
  rw [isTiling_iff_card_mul_and_divSet_inter, and_iff_right hcard]

/-- Replacement characterization of `(T2)` (right tile): if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$,
then $A^\flat \oplus B = \mathbb{Z}/M\mathbb{Z}$ if and only if `SatisfiesT2 B`. -/
theorem IsTiling.isTiling_standardSet_left_iff_satisfiesT2_right [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) :
    IsTiling (standardSet A) B ↔ SatisfiesT2 B := by
  refine ⟨fun hflat ↦ ?_, fun hT2B ↦ ?_⟩
  · rw [satisfiesT2_iff]; intro T hT hcop ⟨t₀, ht₀⟩
    rcases dvd_and_one_lt_prod_of_subset_primePowCyclotomicDivisors hT hcop ht₀ with ⟨hsM, hs1⟩
    refine (hflat.cyclotomic_dvd_or hsM hs1.ne').resolve_left fun hdvdA ↦ ?_
    rcases (cyclotomic_dvd_setMaskPoly_standardSet_iff A hsM hs1).mp hdvdA with ⟨p, hps, hpA⟩
    have hp_prime := Nat.prime_of_mem_primeFactors hps
    obtain ⟨t₁, ht₁, hp_dvd_t₁⟩ :=
      Prime.exists_mem_finset_dvd hp_prime.prime (Nat.dvd_of_mem_primeFactors hps)
    obtain ⟨q, k, hq, hk, rfl⟩ :=
      (isPrimePow_nat_iff t₁).mp (mem_primePowCyclotomicDivisors_iff.mp (hT ht₁)).2.1
    have hqp : p = q :=
      ((hq.dvd_iff_eq hp_prime.ne_one).mp (hp_prime.dvd_of_dvd_pow hp_dvd_t₁)).symm
    subst hqp
    obtain ⟨p', hp's, hpow_eq⟩ := mem_primeFactors_and_pow_factorization_of_mem_coprime_prod
      (fun t ht ↦ (mem_primePowCyclotomicDivisors_iff.mp (hT ht)).2.1) hcop ht₁
    have hp'_ne : (∏ t ∈ T, t).factorization p' ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero] at hpow_eq; exact (one_lt_pow₀ hp_prime.one_lt hk.ne').ne hpow_eq
    have hp'_eq : p' = p := by
      simpa [(Nat.prime_of_mem_primeFactors hp's).pow_minFac hp'_ne,
        hp_prime.pow_minFac hk.ne'] using congrArg Nat.minFac hpow_eq
    subst hp'_eq
    exact Finset.disjoint_left.mp h.disjoint_primePowCyclotomicDivisors (hpow_eq ▸ hpA) (hT ht₁)
  · have htil :=
      isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2 h.satisfiesT1_right hT2B
    rwa [h.symm.complementStandardSet_eq, isTiling_comm] at htil

/-- Divisor-exclusion replacement characterization of `(T2)` (right tile). -/
theorem IsTiling.divSet_standardSet_inter_eq_iff_satisfiesT2_right [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) :
    divSet (standardSet A) ∩ divSet B = {M} ↔ SatisfiesT2 B :=
  h.divSet_standardSet_inter_eq_iff_isTiling_standardSet_left.trans
    h.isTiling_standardSet_left_iff_satisfiesT2_right

/-- **Replacement Characterization of `(T2)`** (right tile): for any cyclic tiling
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$),
(1) $\mathrm{Div}_M(A^\flat) \cap \mathrm{Div}_M(B) = \{M\}$,
(2) $A^\flat \oplus B = \mathbb{Z}/M\mathbb{Z}$, and
(3) `SatisfiesT2 B` are equivalent (`List.TFAE`). -/
theorem IsTiling.satisfiesT2_right_tfae [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B) :
    [divSet (standardSet A) ∩ divSet B = {M}, IsTiling (standardSet A) B, SatisfiesT2 B].TFAE := by
  refine List.tfae_of_forall (b := SatisfiesT2 B) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  exacts [h.divSet_standardSet_inter_eq_iff_satisfiesT2_right,
    h.isTiling_standardSet_left_iff_satisfiesT2_right, Iff.rfl]

theorem IsTiling.divSet_inter_standardSet_eq_iff_isTiling_standardSet_right [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) :
    divSet A ∩ divSet (standardSet B) = {M} ↔ IsTiling A (standardSet B) := by
  rw [Finset.inter_comm, isTiling_comm]
  exact h.symm.divSet_standardSet_inter_eq_iff_isTiling_standardSet_left

/-- Replacement characterization of `(T2)` (left tile): if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$,
then $A \oplus B^\flat = \mathbb{Z}/M\mathbb{Z}$ if and only if `SatisfiesT2 A`. -/
theorem IsTiling.isTiling_standardSet_right_iff_satisfiesT2_left [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) :
    IsTiling A (standardSet B) ↔ SatisfiesT2 A := by
  rw [isTiling_comm]; exact h.symm.isTiling_standardSet_left_iff_satisfiesT2_right

theorem IsTiling.divSet_inter_standardSet_eq_iff_satisfiesT2_left [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) :
    divSet A ∩ divSet (standardSet B) = {M} ↔ SatisfiesT2 A := by
  rw [Finset.inter_comm]; exact h.symm.divSet_standardSet_inter_eq_iff_satisfiesT2_right

/-- **Replacement Characterization of `(T2)`** (left tile): for any cyclic tiling
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$),
(1) $\mathrm{Div}_M(A) \cap \mathrm{Div}_M(B^\flat) = \{M\}$,
(2) $A \oplus B^\flat = \mathbb{Z}/M\mathbb{Z}$, and
(3) `SatisfiesT2 A` are equivalent (`List.TFAE`). -/
theorem IsTiling.satisfiesT2_left_tfae [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B) :
    [divSet A ∩ divSet (standardSet B) = {M}, IsTiling A (standardSet B), SatisfiesT2 A].TFAE := by
  refine List.tfae_of_forall (b := SatisfiesT2 A) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  exacts [h.divSet_inter_standardSet_eq_iff_satisfiesT2_left,
    h.isTiling_standardSet_right_iff_satisfiesT2_left, Iff.rfl]

/-- Two subsets $A, A' \subseteq \mathbb{Z}/M\mathbb{Z}$ are `(T2)`-equivalent with respect to a
shared complement $B$ if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$,
$A' \oplus B = \mathbb{Z}/M\mathbb{Z}$, and `SatisfiesT2 A ↔ SatisfiesT2 A'`. -/
def IsT2Equivalent (A A' B : Finset (ZMod M)) : Prop :=
  IsTiling A B ∧ IsTiling A' B ∧ (SatisfiesT2 A ↔ SatisfiesT2 A')

theorem isT2Equivalent_def (A A' B : Finset (ZMod M)) :
    IsT2Equivalent A A' B = (IsTiling A B ∧ IsTiling A' B ∧ (SatisfiesT2 A ↔ SatisfiesT2 A')) := rfl

@[grind =]
theorem isT2Equivalent_iff {A A' B : Finset (ZMod M)} :
    IsT2Equivalent A A' B ↔ IsTiling A B ∧ IsTiling A' B ∧ (SatisfiesT2 A ↔ SatisfiesT2 A') :=
  Iff.rfl

/-- Reflexivity of `IsT2Equivalent` for any cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$. -/
theorem IsTiling.isT2Equivalent_refl {A B : Finset (ZMod M)} (h : IsTiling A B) :
    IsT2Equivalent A A B := ⟨h, h, Iff.rfl⟩

/-- Symmetry of `IsT2Equivalent` in $(A, A')$ for fixed complement $B$. -/
theorem IsT2Equivalent.symm {A A' B : Finset (ZMod M)} (h : IsT2Equivalent A A' B) :
    IsT2Equivalent A' A B := ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Symmetry equivalence for `IsT2Equivalent` in $(A, A')$. -/
theorem isT2Equivalent_comm {A A' B : Finset (ZMod M)} :
    IsT2Equivalent A A' B ↔ IsT2Equivalent A' A B := ⟨IsT2Equivalent.symm, IsT2Equivalent.symm⟩

/-- Transitivity of `IsT2Equivalent` in $(A_1, A_2, A_3)$ for fixed complement $B$. -/
theorem IsT2Equivalent.trans {A₁ A₂ A₃ B : Finset (ZMod M)}
    (h₁₂ : IsT2Equivalent A₁ A₂ B) (h₂₃ : IsT2Equivalent A₂ A₃ B) :
    IsT2Equivalent A₁ A₃ B := ⟨h₁₂.1, h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩

/-- Translation invariance of `IsT2Equivalent` under independent shifts of $A$, $A'$, and $B$. -/
theorem IsT2Equivalent.vadd [NeZero M] {A A' B : Finset (ZMod M)}
    (h : IsT2Equivalent A A' B) (t₁ t₂ t₃ : ZMod M) :
    IsT2Equivalent (t₁ +ᵥ A) (t₂ +ᵥ A') (t₃ +ᵥ B) :=
  ⟨(h.1.vadd_left t₁).vadd_right t₃, (h.2.1.vadd_left t₂).vadd_right t₃, by simpa using h.2.2⟩

/-- One-sided standard-replacement `(T2)` criterion: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$,
$A^\flat \oplus B = \mathbb{Z}/M\mathbb{Z}$, and `SatisfiesT2 (standardSet A) → SatisfiesT2 A`,
then both $A$ and $B$ satisfy `(T2)`. -/
theorem IsTiling.satisfiesT2_and_satisfiesT2_of_standardSet [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) (hflat : IsTiling (standardSet A) B)
    (himp : SatisfiesT2 (standardSet A) → SatisfiesT2 A) : SatisfiesT2 A ∧ SatisfiesT2 B :=
  ⟨himp (satisfiesT2_standardSet A), h.isTiling_standardSet_left_iff_satisfiesT2_right.mp hflat⟩

/-- **Standard-Replacement `(T2)` Criterion**: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ is
`(T2)`-equivalent to $A^\flat \oplus B = \mathbb{Z}/M\mathbb{Z}$, then both $A$ and $B$ satisfy
`(T2)`. -/
theorem IsT2Equivalent.satisfiesT2_of_standardSet [NeZero M] {A B : Finset (ZMod M)}
    (h : IsT2Equivalent A (standardSet A) B) : SatisfiesT2 A ∧ SatisfiesT2 B :=
  h.1.satisfiesT2_and_satisfiesT2_of_standardSet h.2.1 h.2.2.mpr

end ReplacementAndT2Equivalence

/-! ### Non-Containment of Standard Divisors -/

section NonContainmentWitnesses

private def twoPrimeCoordMk (p q c_p c_q : ℕ) : ZMod (p ^ 2 * q) :=
  (c_p : ZMod (p ^ 2 * q)) * (primeCofactor (p ^ 2 * q) p : ZMod (p ^ 2 * q)) +
    (c_q : ZMod (p ^ 2 * q)) * (primeCofactor (p ^ 2 * q) q : ZMod (p ^ 2 * q))

private def nonContainmentTileA (p q : ℕ) : Finset (ZMod (p ^ 2 * q)) :=
  (Finset.range q ×ˢ Finset.range p).image fun ij ↦ twoPrimeCoordMk p q (ij.1 + ij.2 * p) ij.1

private def nonContainmentTileB (p q : ℕ) : Finset (ZMod (p ^ 2 * q)) :=
  (Finset.range p).image fun j ↦ twoPrimeCoordMk p q j 0

private lemma add_mul_lt_sq {p q i j : ℕ} (hqp : q < p) (hi : i < q) (hj : j < p) :
    i + j * p < p ^ 2 :=
  calc i + j * p < p + j * p := Nat.add_lt_add_right (hi.trans hqp) _
    _ = (j + 1) * p := by ring
    _ ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)

private lemma primeFactors_sq_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p ^ 2 * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul (pow_ne_zero 2 hp.ne_zero) hq.ne_zero,
    Nat.primeFactors_pow p (by decide : 2 ≠ 0), hp.primeFactors, hq.primeFactors]; ext r; simp

private lemma factorization_sq_mul_first {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p ^ 2 * q).factorization p = 2 := by
  rw [Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hq.ne_zero, add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, hq.factorization,
    Finsupp.single_eq_of_ne hpq, add_zero]

private lemma factorization_sq_mul_second {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p ^ 2 * q).factorization q = 1 := by
  rw [Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hq.ne_zero, add_apply,
    hp.factorization_pow, Finsupp.single_eq_of_ne hpq.symm, hq.factorization,
    Finsupp.single_eq_same, zero_add]

private lemma arrayCoord_twoPrimeCoordMk {p q c_p c_q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hcp : c_p < p ^ 2) (hcq : c_q < q) :
    arrayCoord (twoPrimeCoordMk p q c_p c_q) p = c_p ∧
      arrayCoord (twoPrimeCoordMk p q c_p c_q) q = c_q := by
  let c : ℕ → ℕ := fun r ↦ if r = p then c_p else if r = q then c_q else 0
  have hlt : ∀ r ∈ (p ^ 2 * q).primeFactors, c r < r ^ (p ^ 2 * q).factorization r := fun r hr ↦ by
    rcases Finset.mem_insert.mp (primeFactors_sq_mul hp hq ▸ hr) with rfl | hr'
    · simpa [c, factorization_sq_mul_first hp hq hpq] using hcp
    · rw [Finset.mem_singleton.mp hr']
      simpa [c, hpq.symm, factorization_sq_mul_second hp hq hpq] using hcq
  have hsum : (∑ r ∈ (p ^ 2 * q).primeFactors,
      (c r : ZMod (p ^ 2 * q)) * (primeCofactor (p ^ 2 * q) r : ZMod (p ^ 2 * q))) =
        twoPrimeCoordMk p q c_p c_q := by
    rw [primeFactors_sq_mul hp hq, Finset.sum_pair hpq]; simp [c, hpq.symm, twoPrimeCoordMk]
  have hp_mem : p ∈ (p ^ 2 * q).primeFactors := by rw [primeFactors_sq_mul hp hq]; simp
  have hq_mem : q ∈ (p ^ 2 * q).primeFactors := by rw [primeFactors_sq_mul hp hq]; simp
  exact ⟨(eq_arrayCoord_of_sum_mul_primeCofactor hlt hsum hp_mem).symm.trans (by simp [c]),
    (eq_arrayCoord_of_sum_mul_primeCofactor hlt hsum hq_mem).symm.trans (by simp [c, hpq.symm])⟩

private lemma nonContainmentTiles_isTiling_and_tileB_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) [NeZero (p ^ 2 * q)] :
    IsTiling (nonContainmentTileA p q) (nonContainmentTileB p q) ∧
      nonContainmentTileB p q = spectrumStandardSet (p ^ 2 * q) {p} := by
  have hpq : p ≠ q := hqp.ne'
  have hp2_gt : p < p ^ 2 := by simpa using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
  have hfac_p := factorization_sq_mul_first hp hq hpq
  have hfac_q := factorization_sq_mul_second hp hq hpq
  have hp_sub_PP : ({p} : Finset ℕ) ⊆ (p ^ 2 * q).divisors.filter IsPrimePow :=
    Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨p * q, by ring⟩, NeZero.ne _⟩, hp.isPrimePow⟩)
  have hcardB : (nonContainmentTileB p q).card = p := by
    rw [nonContainmentTileB, Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq; dsimp only at heq; rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    rw [← (arrayCoord_twoPrimeCoordMk hp hq hpq (hj₁.trans hp2_gt) hq.pos).1, heq,
      (arrayCoord_twoPrimeCoordMk hp hq hpq (hj₂.trans hp2_gt) hq.pos).1]
  have hcardA : (nonContainmentTileA p q).card = q * p := by
    rw [nonContainmentTileA, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
      Finset.card_range]
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h₁ h₂
    dsimp only at h₁ h₂ heq
    rcases arrayCoord_twoPrimeCoordMk hp hq hpq (add_mul_lt_sq hqp h₁.1 h₁.2) h₁.1 with ⟨hp₁, hq₁⟩
    rcases arrayCoord_twoPrimeCoordMk hp hq hpq (add_mul_lt_sq hqp h₂.1 h₂.2) h₂.1 with ⟨hp₂, hq₂⟩
    have hi : i₁ = i₂ := by rw [← hq₁, heq, hq₂]
    subst hi; exact Prod.ext rfl
      (Nat.eq_of_mul_eq_mul_right hp.pos (Nat.add_left_cancel (by rw [← hp₁, heq, hp₂])))
  refine ⟨?_, Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_) ?_⟩
  · rw [isTiling_iff_isComplement]
    change Function.Bijective (fun u : ↥(nonContainmentTileA p q : Set (ZMod (p ^ 2 * q))) ×
      ↥(nonContainmentTileB p q : Set (ZMod (p ^ 2 * q))) ↦ u.1.val + u.2.val)
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp only [Fintype.card_prod, Finset.coe_sort_coe, Fintype.card_coe, ZMod.card,
      hcardA, hcardB]; ring⟩
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ hsum; dsimp only at hsum
    rcases Finset.mem_image.mp ha₁ with ⟨⟨i₁, j₁⟩, hij₁, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨⟨i₂, j₂⟩, hij₂, rfl⟩
    rcases Finset.mem_image.mp hb₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨k₂, hk₂, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij₁ hij₂
    rw [Finset.mem_range] at hk₁ hk₂; dsimp only at hij₁ hij₂ hsum
    rcases arrayCoord_twoPrimeCoordMk hp hq hpq
      (add_mul_lt_sq hqp hij₁.1 hij₁.2) hij₁.1 with ⟨hap₁, haq₁⟩
    rcases arrayCoord_twoPrimeCoordMk hp hq hpq
      (add_mul_lt_sq hqp hij₂.1 hij₂.2) hij₂.1 with ⟨hap₂, haq₂⟩
    rcases arrayCoord_twoPrimeCoordMk hp hq hpq (hk₁.trans hp2_gt) hq.pos with ⟨hbp₁, hbq₁⟩
    rcases arrayCoord_twoPrimeCoordMk hp hq hpq (hk₂.trans hp2_gt) hq.pos with ⟨hbp₂, hbq₂⟩
    have hsum_q := congrArg (fun z ↦ arrayCoord z q) hsum
    rw [arrayCoord_add_eq_mod, arrayCoord_add_eq_mod, hfac_q, pow_one, haq₁, hbq₁, haq₂, hbq₂,
      add_zero, add_zero, Nat.mod_eq_of_lt hij₁.1, Nat.mod_eq_of_lt hij₂.1] at hsum_q
    subst hsum_q
    have hmod1 := arrayCoord_add_mod
      (twoPrimeCoordMk p q (i₁ + j₁ * p) i₁) (twoPrimeCoordMk p q k₁ 0) p
    have hmod2 := arrayCoord_add_mod
      (twoPrimeCoordMk p q (i₁ + j₂ * p) i₁) (twoPrimeCoordMk p q k₂ 0) p
    rw [hfac_p, hap₁, hbp₁] at hmod1; rw [hfac_p, hap₂, hbp₂, ← hsum] at hmod2
    have hmod_p := hmod1.symm.trans hmod2; rw [add_assoc, add_assoc] at hmod_p
    have hmod_jp := Nat.ModEq.add_left_cancel' i₁ hmod_p
    have hmod_k : k₁ ≡ k₂ [MOD p] := by
      simpa [Nat.ModEq, Nat.mul_add_mod] using hmod_jp.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
    rw [Nat.ModEq, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hmod_k; subst hmod_k
    have hmod_j := Nat.ModEq.add_right_cancel' k₁ hmod_jp
    have hj_lt₁ : j₁ * p < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hij₁.2 hp.pos
    have hj_lt₂ : j₂ * p < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hij₂.2 hp.pos
    rw [Nat.ModEq, Nat.mod_eq_of_lt hj_lt₁, Nat.mod_eq_of_lt hj_lt₂] at hmod_j
    have hj_eq := Nat.eq_of_mul_eq_mul_right hp.pos hmod_j; subst hj_eq; rfl
  · rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩; rw [Finset.mem_range] at hj
    rcases arrayCoord_twoPrimeCoordMk hp hq hpq (hj.trans hp2_gt) hq.pos with ⟨hcp, hcq⟩
    rw [mem_spectrumStandardSet_iff]; intro r hr α hα hnot
    rw [primeFactors_sq_mul hp hq, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · rw [hfac_p] at hα; rcases Finset.mem_Icc.mp hα with ⟨_, _⟩; interval_cases α
      · exact absurd (by simp : r ^ 1 ∈ ({r} : Finset ℕ)) hnot
      · rw [arrayDigit_def, hcp, pow_one, Nat.div_eq_of_lt hj, Nat.zero_mod]
    · rw [hfac_q] at hα; rcases Finset.mem_Icc.mp hα with ⟨_, _⟩; interval_cases α
      rw [arrayDigit_def, hcq, pow_zero, Nat.div_one, Nat.zero_mod]
  · rw [card_spectrumStandardSet hp_sub_PP, Finset.prod_singleton, hp.minFac_eq, hcardB]

private lemma nonContainmentTiles_spec {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    [NeZero (p ^ 2 * q)] :
    IsTiling (nonContainmentTileA p q) (nonContainmentTileB p q) ∧
      SatisfiesT2 (nonContainmentTileA p q) ∧ SatisfiesT2 (nonContainmentTileB p q) ∧
      p ∈ divSet (standardSet (nonContainmentTileA p q)) ∧
      p ∉ divSet (nonContainmentTileA p q) := by
  have hpq : p ≠ q := hqp.ne'
  have hp2_gt : p < p ^ 2 := by simpa using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
  have hfac_p := factorization_sq_mul_first hp hq hpq
  have hfac_q := factorization_sq_mul_second hp hq hpq
  have hp_sub_PP : ({p} : Finset ℕ) ⊆ (p ^ 2 * q).divisors.filter IsPrimePow :=
    Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨p * q, by ring⟩, NeZero.ne _⟩, hp.isPrimePow⟩)
  rcases nonContainmentTiles_isTiling_and_tileB_eq hp hq hqp with ⟨htil, hB_eq_std⟩
  have hSB : primePowCyclotomicDivisors (nonContainmentTileB p q) = {p} :=
    hB_eq_std ▸ primePowCyclotomicDivisors_spectrumStandardSet hp_sub_PP
  have hB_std : standardSet (nonContainmentTileB p q) = nonContainmentTileB p q := by
    rw [standardSet_def, hSB, ← hB_eq_std]
  have hSA_eq := htil.symm.primePowCyclotomicDivisors_right_eq_sdiff
  refine ⟨htil, htil.isTiling_standardSet_right_iff_satisfiesT2_left.mp (hB_std.symm ▸ htil),
    hB_eq_std ▸ satisfiesT2_spectrumStandardSet {p}, ?_, ?_⟩
  · rw [mem_divSet_standardSet_iff]; refine ⟨⟨p * q, by ring⟩, fun r hr ↦ ?_⟩
    rw [primeFactors_sq_mul hp hq, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · right; rw [hp.factorization_self, mem_primeExponents_iff_mem_primePowCyclotomicDivisors,
        hfac_p, hSA_eq, hSB, Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors,
        Finset.mem_singleton]
      exact ⟨by decide, le_rfl, ⟨⟨⟨q, rfl⟩, NeZero.ne _⟩, hp.isPrimePow.pow (by decide)⟩,
        hp2_gt.ne'⟩
    · right; rw [hp.factorization, Finsupp.single_eq_of_ne hpq.symm, zero_add,
        mem_primeExponents_iff_mem_primePowCyclotomicDivisors, hfac_q, pow_one, hSA_eq, hSB,
        Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      exact ⟨le_rfl, le_rfl, ⟨⟨⟨p ^ 2, by ring⟩, NeZero.ne _⟩, hq.isPrimePow⟩, hpq.symm⟩
  · rw [mem_divSet_iff]; rintro ⟨a₁, ha₁, a₂, ha₂, hgcd⟩
    rcases Finset.mem_image.mp ha₁ with ⟨⟨i₁, j₁⟩, hij₁, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨⟨i₂, j₂⟩, hij₂, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij₁ hij₂
    dsimp only at hij₁ hij₂ hgcd
    rcases arrayCoord_twoPrimeCoordMk hp hq hpq
      (add_mul_lt_sq hqp hij₁.1 hij₁.2) hij₁.1 with ⟨hap₁, haq₁⟩
    rcases arrayCoord_twoPrimeCoordMk hp hq hpq
      (add_mul_lt_sq hqp hij₂.1 hij₂.2) hij₂.1 with ⟨hap₂, haq₂⟩
    by_cases hi : i₁ = i₂
    · have hfac := factorization_gcd_val_sub_of_arrayCoord_eq hq (by rw [haq₁, haq₂, hi] :
        arrayCoord (twoPrimeCoordMk p q (i₁ + j₁ * p) i₁) q =
          arrayCoord (twoPrimeCoordMk p q (i₂ + j₂ * p) i₂) q)
      rw [hgcd, hp.factorization, Finsupp.single_eq_of_ne hpq.symm, hfac_q] at hfac; lia
    · have hdig₁ : arrayDigit (twoPrimeCoordMk p q (i₁ + j₁ * p) i₁) p 0 = i₁ := by
        rw [arrayDigit_def, hap₁, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (hij₁.1.trans hqp)]
      have hdig₂ : arrayDigit (twoPrimeCoordMk p q (i₂ + j₂ * p) i₂) p 0 = i₂ := by
        rw [arrayDigit_def, hap₂, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (hij₂.1.trans hqp)]
      have hfac0 := (factorization_gcd_val_sub_eq_iff hp (by lia : 0 < (p ^ 2 * q).factorization p)
        (x := twoPrimeCoordMk p q (i₁ + j₁ * p) i₁)
        (x' := twoPrimeCoordMk p q (i₂ + j₂ * p) i₂)).mpr
          ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), by rwa [hdig₁, hdig₂]⟩
      rw [hgcd, hp.factorization_self] at hfac0; exact Nat.one_ne_zero hfac0

/-- **General non-containment of standard divisors**: for any primes $p, q$ with $q < p$, there
exist finite subsets $A, B \subseteq \mathbb{Z}/(p^2 q)\mathbb{Z}$ forming a cyclic tiling
$A \oplus B = \mathbb{Z}/(p^2 q)\mathbb{Z}$ such that both $A$ and $B$ satisfy `(T2)`, yet
$p \in \mathrm{Div}_{p^2 q}(A^\flat) \setminus \mathrm{Div}_{p^2 q}(A)$, so
$\mathrm{Div}_{p^2 q}(A^\flat) \not\subseteq \mathrm{Div}_{p^2 q}(A)$. -/
theorem exists_isTiling_and_not_divSet_standardSet_subset {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) [NeZero (p ^ 2 * q)] :
    ∃ A B : Finset (ZMod (p ^ 2 * q)), IsTiling A B ∧ SatisfiesT2 A ∧ SatisfiesT2 B ∧
      p ∈ divSet (standardSet A) ∧ p ∉ divSet A ∧ ¬ divSet (standardSet A) ⊆ divSet A := by
  rcases nonContainmentTiles_spec hp hq hqp with ⟨htil, hT2A, hT2B, hp_mem, hp_notMem⟩
  exact ⟨nonContainmentTileA p q, nonContainmentTileB p q, htil, hT2A, hT2B, hp_mem, hp_notMem,
    fun hsub ↦ hp_notMem (hsub hp_mem)⟩

/-- **Concrete witness on `ZMod 18`** ($M = 18 = 3^2 \cdot 2$): the subsets
$A = \{0, 5, 6, 11, 12, 17\}$ and $B = \{0, 2, 4\}$ satisfy $A \oplus B =
\mathbb{Z}/18\mathbb{Z}$, `SatisfiesT2 A`, `SatisfiesT2 B`, and
$3 \in \mathrm{Div}_{18}(A^\flat) \setminus \mathrm{Div}_{18}(A)$, so
$\mathrm{Div}_{18}(A^\flat) \not\subseteq \mathrm{Div}_{18}(A)$. -/
theorem isTiling_and_not_divSet_standardSet_subset_zmod_eighteen :
    let A : Finset (ZMod 18) := {0, 5, 6, 11, 12, 17}
    let B : Finset (ZMod 18) := {0, 2, 4}
    IsTiling A B ∧ SatisfiesT2 A ∧ SatisfiesT2 B ∧
      3 ∈ divSet (standardSet A) ∧ 3 ∉ divSet A ∧ ¬ divSet (standardSet A) ⊆ divSet A := by
  have hmk : ∀ a b : ℕ, twoPrimeCoordMk 3 2 a b = (a : ZMod 18) * 2 + (b : ZMod 18) * 9 :=
    fun a b ↦ by
      have hM3 : primeCofactor (3 ^ 2 * 2) 3 = 2 := by
        rw [primeCofactor_def, factorization_sq_mul_first Nat.prime_three Nat.prime_two (by decide)]
        rfl
      have hM2 : primeCofactor (3 ^ 2 * 2) 2 = 9 := by
        rw [primeCofactor_def,
          factorization_sq_mul_second Nat.prime_three Nat.prime_two (by decide)]
        rfl
      change (a : ZMod 18) * (primeCofactor (3 ^ 2 * 2) 3 : ZMod 18) +
        (b : ZMod 18) * (primeCofactor (3 ^ 2 * 2) 2 : ZMod 18) = _
      rw [hM3, hM2]; rfl
  have hA_eq : nonContainmentTileA 3 2 = ({0, 5, 6, 11, 12, 17} : Finset (ZMod 18)) := by
    simp only [nonContainmentTileA, hmk]; decide
  have hB_eq : nonContainmentTileB 3 2 = ({0, 2, 4} : Finset (ZMod 18)) := by
    simp only [nonContainmentTileB, hmk]; decide
  rcases nonContainmentTiles_spec Nat.prime_three Nat.prime_two (by decide : 2 < 3) with
    ⟨htil, hT2A, hT2B, h3_mem, h3_notMem⟩
  rw [hA_eq, hB_eq] at htil; rw [hA_eq] at hT2A h3_mem h3_notMem; rw [hB_eq] at hT2B
  exact ⟨htil, hT2A, hT2B, h3_mem, h3_notMem, fun hsub ↦ h3_notMem (hsub h3_mem)⟩

/-- Positive `[Nontrivial]` witness for `IsT2Equivalent` on `ZMod 18` with `A ≠ A'`. -/
theorem exists_isT2Equivalent_ne_zmod_eighteen :
    ∃ A A' B : Finset (ZMod 18), A ≠ A' ∧ IsT2Equivalent A A' B := by
  let A : Finset (ZMod 18) := {0, 5, 6, 11, 12, 17}
  let B : Finset (ZMod 18) := {0, 2, 4}
  rcases isTiling_and_not_divSet_standardSet_subset_zmod_eighteen with
    ⟨htil, hT2A, hT2B, _, _, hnot_sub⟩
  exact ⟨A, standardSet A, B, fun heq ↦ hnot_sub (heq ▸ Finset.Subset.rfl),
    ⟨htil, htil.isTiling_standardSet_left_iff_satisfiesT2_right.mpr hT2B,
      ⟨fun _ ↦ satisfiesT2_standardSet A, fun _ ↦ hT2A⟩⟩⟩

/-- Negative `[Nontrivial]` witness for `IsT2Equivalent` on `ZMod 6`. -/
theorem exists_not_isT2Equivalent_zmod_six :
    ∃ A A' B : Finset (ZMod 6), IsTiling A B ∧ ¬ IsT2Equivalent A A' B := by
  obtain ⟨A, B, _, _, htil, _, _⟩ := isTiling_pair_zmod_six
  obtain ⟨A', _, _, hnot_til⟩ := exists_not_satisfiesT1_and_not_isTiling_zmod_six
  exact ⟨A, A', B, htil, fun heqv ↦ hnot_til B heqv.2.1⟩

end NonContainmentWitnesses

end ZMod
