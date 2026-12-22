module

public import PaperLib.NumberTheory.ExponentialSum.MonicEuler
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import PaperLib.NumberTheory.ExponentialSum.KummerCount
import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.MulChar.LiftNorm

/-!
# Weil's Multiplicative Character Sum Bound for General Polynomials over Finite Fields

This module proves Weil's square-root cancellation bound for polynomial multiplicative character
sums over an arbitrary finite field $F$ (Iwaniec–Kowalski, *Analytic Number Theory*, Theorem 11.23)
under standard Lean axioms:

1. **Signed resultant evaluation and Chinese remainder polynomiality**:
   `ExponentialSum.polyLocalVal` defines $\nu_\pi(h) = (-1)^{\deg \pi \cdot \deg h}
   N_{(F[X]/(\pi))/F}(\overline{h})$, which is multiplicative on monic polynomials, evaluates at
   $X - x$ to $\pi(x)$, agrees on monic $q$ with $N_{(F[X]/(q))/F}(\overline{\pi})$ by Sylvester
   resultant symmetry, and vanishes when $\pi$ is irreducible and $\pi \mid h$. Euclidean division
   modulo $R = \prod_{\pi \in S_1}\pi$ and the Chinese remainder bijection show all coefficients of
   `monicLSeries (polyCharWeight S₁ ψ)` in degrees $n \ge \deg R$ vanish.
2. **Kummer $L$-series factorization and Weil's general $e$-th power bound**:
   equating the formal Euler product of $K = F(X)[Y]/(Y^d - f_2)$ with the twisted monic $L$-series
   and applying the curve Riemann Hypothesis yields $\bigl\|\sum_{x \in F} \chi(f(x))\bigr\| \le
   (\deg f - 1)\sqrt{|F|}$ whenever $f$ is not an $\mathrm{ord}(\chi)$-th power over an
   algebraically closed extension of $F$.
3. **Quadratic character specialization and sharpness witnesses**:
   for `ringChar F ≠ 2`, `FiniteField.orderOf_quadraticChar` proves $\mathrm{ord}(\chi_2) = 2$ and
   `FiniteField.abs_sum_quadraticChar_eval_le` gives $\bigl|\sum_{x \in F} \chi_2(f(x))\bigr| \le
   (\deg f - 1)\sqrt{|F|}$ whenever $f$ is not a square in $\overline{F}[X]$, with concrete
   non-vacuity and sharpness counterexamples over $\mathbb{Z}/3\mathbb{Z}$.

## Main declarations

- `ExponentialSum.polyLocalVal`, `ExponentialSum.polyCharWeight`,
  `ExponentialSum.coeff_monicLSeries_polyCharWeight_eq_zero`,
  `ExponentialSum.norm_sum_mulChar_prod_pow_le`
- `ExponentialSum.two_le_and_one_le_natDegree_of_not_exists_pow`,
  `ExponentialSum.norm_sum_mulChar_eval_le_of_orderOf_eq_isAlgClosed`,
  `ExponentialSum.norm_sum_mulChar_eval_le_of_isAlgClosed`,
  `ExponentialSum.norm_sum_mulChar_eval_le_of_orderOf_eq`,
  `ExponentialSum.norm_sum_mulChar_eval_le`, `ExponentialSum.norm_sum_mulChar_eval_le_natSub`
- `FiniteField.orderOf_quadraticChar`, `FiniteField.abs_sum_quadraticChar_eval_le`,
  `FiniteField.abs_sum_quadraticChar_eval_le_sub_one`,
  `FiniteField.abs_sum_quadraticChar_cubic_zmod_three`,
  `FiniteField.abs_sum_quadraticChar_X_sq_zmod_three`,
  `FiniteField.abs_sum_quadraticChar_two_mul_X_sq_zmod_three`

## References

* Zijie Gu, *A Generalization of Diophantine Tuples*, arXiv:2508.18550 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace ExponentialSum

/-! ### 1. Signed resultant local evaluation and Chinese remainder polynomiality -/

section LocalValAndWeight

variable {F : Type*} [Field F]

/-- Signed algebra norm $\nu_\pi(h) = (-1)^{\deg \pi \cdot \deg h} N_{(F[X]/(\pi))/F}(\overline{h})$
of $h \in F[X]$ in `AdjoinRoot π`. -/
noncomputable def polyLocalVal (π h : F[X]) : F :=
  (-1 : F) ^ (π.natDegree * h.natDegree) * Algebra.norm F (AdjoinRoot.mk π h)

lemma polyLocalVal_def (π h : F[X]) :
    polyLocalVal π h =
      (-1 : F) ^ (π.natDegree * h.natDegree) * Algebra.norm F (AdjoinRoot.mk π h) := rfl

@[simp, grind =]
theorem polyLocalVal_one (π : F[X]) : polyLocalVal π 1 = 1 := by simp [polyLocalVal_def]

/-- Multiplicativity of `ExponentialSum.polyLocalVal` on monic polynomials. -/
theorem polyLocalVal_mul (π : F[X]) {h₁ h₂ : F[X]} (hh₁ : h₁.Monic) (hh₂ : h₂.Monic) :
    polyLocalVal π (h₁ * h₂) = polyLocalVal π h₁ * polyLocalVal π h₂ := by
  rw [polyLocalVal_def, polyLocalVal_def, polyLocalVal_def, hh₁.natDegree_mul hh₂,
    mul_add, pow_add, map_mul, map_mul]; ring

/-- On linear factors $X - C(x)$, `polyLocalVal π (X - C x)` evaluates to `π.eval x` for monic
$\pi \in F[X]$. -/
@[simp, grind =]
theorem polyLocalVal_X_sub_C {π : F[X]} (hπm : π.Monic) (x : F) :
    polyLocalVal π (X - C x) = π.eval x := by
  have hmk : AdjoinRoot.mk π (X - C x) =
      algebraMap F (AdjoinRoot π) (-1) * (AdjoinRoot.of π x - AdjoinRoot.root π) := by
    rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_neg, map_one]; ring
  have hnorm_neg : Algebra.norm F (algebraMap F (AdjoinRoot π) (-1)) = (-1 : F) ^ π.natDegree := by
    rw [Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' hπm).basis, Fintype.card_fin,
      AdjoinRoot.powerBasis'_dim]
  rw [polyLocalVal_def, natDegree_X_sub_C, mul_one, hmk, map_mul, hnorm_neg,
    AdjoinRoot.norm_algebraMap_sub_root hπm x, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- Resultant symmetry: for monic $\pi, q \in F[X]$, `Algebra.norm F (AdjoinRoot.mk q π)` equals
`polyLocalVal π q`. -/
theorem norm_adjoinRoot_eq_polyLocalVal {π q : F[X]} (hπm : π.Monic) (hqm : q.Monic) :
    Algebra.norm F (AdjoinRoot.mk q π) = polyLocalVal π q := by
  rw [AdjoinRoot.norm_mk_eq_resultant hqm, Polynomial.resultant_comm, mul_comm q.natDegree,
    ← AdjoinRoot.norm_mk_eq_resultant hπm, ← polyLocalVal_def]

/-- If $\pi \in F[X]$ is irreducible and divides $h$, then `polyLocalVal π h = 0`. -/
theorem polyLocalVal_eq_zero_of_dvd {π h : F[X]} (hπi : Irreducible π) (hdvd : π ∣ h) :
    polyLocalVal π h = 0 := by
  have _ : Fact (Irreducible π) := ⟨hπi⟩
  have _ : FiniteDimensional F (AdjoinRoot π) := (AdjoinRoot.powerBasis hπi.ne_zero).finite
  rw [polyLocalVal_def, AdjoinRoot.mk_eq_zero.mpr hdvd, Algebra.norm_zero, mul_zero]

/-- Multiplicative-character polynomial weight $w(h) = \prod_{\pi \in S} \psi_\pi(\nu_\pi(h))$
associated to a finite set $S \subseteq F[X]$ and character family $\psi$. -/
noncomputable def polyCharWeight (S : Finset F[X]) (ψ : F[X] → MulChar F ℂ) (h : F[X]) : ℂ :=
  ∏ π ∈ S, ψ π (polyLocalVal π h)

lemma polyCharWeight_def (S : Finset F[X]) (ψ : F[X] → MulChar F ℂ) (h : F[X]) :
    polyCharWeight S ψ h = ∏ π ∈ S, ψ π (polyLocalVal π h) := rfl

@[simp, grind =]
theorem polyCharWeight_one (S : Finset F[X]) (ψ : F[X] → MulChar F ℂ) :
    polyCharWeight S ψ 1 = 1 := by simp [polyCharWeight_def]

/-- Multiplicativity of `ExponentialSum.polyCharWeight` on monic polynomials. -/
theorem polyCharWeight_mul (S : Finset F[X]) (ψ : F[X] → MulChar F ℂ) {h₁ h₂ : F[X]}
    (hh₁ : h₁.Monic) (hh₂ : h₂.Monic) :
    polyCharWeight S ψ (h₁ * h₂) = polyCharWeight S ψ h₁ * polyCharWeight S ψ h₂ := by
  simp_rw [polyCharWeight_def, polyLocalVal_mul _ hh₁ hh₂, map_mul]; exact prod_mul_distrib

/-- Evaluation of `ExponentialSum.polyCharWeight` on $X - C(x)$ when all $\pi \in S$ are monic. -/
theorem polyCharWeight_X_sub_C {S : Finset F[X]} (hS : ∀ π ∈ S, π.Monic)
    (ψ : F[X] → MulChar F ℂ) (x : F) :
    polyCharWeight S ψ (X - C x) = ∏ π ∈ S, ψ π (π.eval x) :=
  prod_congr rfl fun π hπ ↦ by rw [polyLocalVal_X_sub_C (hS π hπ) x]

/-- At any $q \in S$ with `Irreducible q`, `polyCharWeight S ψ q = 0`. -/
theorem polyCharWeight_eq_zero_of_mem {S : Finset F[X]} {q : F[X]} (hqS : q ∈ S)
    (hqi : Irreducible q) (ψ : F[X] → MulChar F ℂ) : polyCharWeight S ψ q = 0 :=
  prod_eq_zero hqS (by rw [polyLocalVal_eq_zero_of_dvd hqi dvd_rfl, MulChar.map_zero])

private noncomputable def lowPoly (r : ℕ) (c : Fin r → F) : F[X] :=
  ∑ i : Fin r, C (c i) * X ^ (i : ℕ)

private lemma coeff_lowPoly {r : ℕ} (c : Fin r → F) (k : ℕ) :
    (lowPoly r c).coeff k = if hk : k < r then c ⟨k, hk⟩ else 0 := by
  simp only [lowPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [sum_eq_single ⟨k, hk⟩ (fun j _ hj ↦ by simp [show k ≠ j.val from fun e ↦ hj
      (Fin.ext e.symm)])
      (fun h ↦ absurd (mem_univ _) h)]; simp
  · exact sum_eq_zero fun j _ ↦ by simp [show k ≠ j.val by omega]

private lemma degree_lowPoly_lt {r : ℕ} (c : Fin r → F) {R : F[X]} (hRm : R.Monic)
    (hRdeg : R.natDegree = r) : (lowPoly r c).degree < R.degree := by
  rw [degree_eq_natDegree hRm.ne_zero, hRdeg]
  by_cases h0 : lowPoly r c = 0
  · rw [h0, degree_zero]; exact WithBot.bot_lt_coe r
  · rw [degree_eq_natDegree h0, Nat.cast_lt]; by_contra hge
    exact leadingCoeff_ne_zero.mpr h0 (by
      rw [leadingCoeff, coeff_lowPoly]; simp [not_lt.mpr (not_lt.mp hge)])

private lemma lowPoly_coeff_modByMonic {R : F[X]} {r : ℕ} (hRm : R.Monic)
    (hRdeg : R.natDegree = r) (h : F[X]) :
    lowPoly r (fun i : Fin r ↦ (h %ₘ R).coeff i.val) = h %ₘ R := by
  have hlt : (h %ₘ R).degree < (r : WithBot ℕ) := by
    rw [← hRdeg, ← degree_eq_natDegree hRm.ne_zero]; exact degree_modByMonic_lt h hRm
  ext k; rw [coeff_lowPoly]; split_ifs with hk
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hlt.trans_le (by exact_mod_cast not_lt.mp hk))).symm

variable [Fintype F]

private lemma sum_monicPolys_divMod {R : F[X]} (hRm : R.Monic) {n : ℕ} (hn : R.natDegree ≤ n)
    (w : F[X] → ℂ) :
    (∑ h ∈ monicPolys F n, w h) =
      ∑ q₀ ∈ monicPolys F (n - R.natDegree), ∑ c : Fin R.natDegree → F,
        w (q₀ * R + lowPoly R.natDegree c) := by
  classical
  set r := R.natDegree; rw [← sum_product']
  refine (sum_nbij' (fun p : F[X] × (Fin r → F) ↦ p.1 * R + lowPoly r p.2)
    (fun h ↦ (h /ₘ R, fun i ↦ (h %ₘ R).coeff i.val)) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · rintro ⟨q₀, c⟩ hp
    obtain ⟨hq₀m, hq₀d⟩ := mem_monicPolys.mp (mem_product.mp hp).1
    have hqR_m : (q₀ * R).Monic := hq₀m.mul hRm
    have hqR_d : (q₀ * R).natDegree = n := by rw [hq₀m.natDegree_mul hRm, hq₀d]; omega
    have hlt : (lowPoly r c).degree < (q₀ * R).degree :=
      (degree_lowPoly_lt c hRm rfl).trans_le (by
        rw [degree_eq_natDegree hRm.ne_zero, degree_eq_natDegree hqR_m.ne_zero, hqR_d]
        exact_mod_cast hn)
    exact mem_monicPolys.mpr ⟨hqR_m.add_of_left hlt,
      (natDegree_add_eq_left_of_degree_lt hlt).trans hqR_d⟩
  · intro h hh
    obtain ⟨hhm, hhd⟩ := mem_monicPolys.mp hh
    have hlt_h : (h %ₘ R).degree < h.degree := (degree_modByMonic_lt h hRm).trans_le (by
      rw [degree_eq_natDegree hRm.ne_zero, degree_eq_natDegree hhm.ne_zero, hhd]; exact_mod_cast hn)
    have hsub_eq : R * (h /ₘ R) = h - h %ₘ R := eq_sub_of_add_eq' (modByMonic_add_div h R)
    have hqm : (h /ₘ R).Monic := by
      have hlc := (hsub_eq ▸ hhm.sub_of_left hlt_h : (R * (h /ₘ R)).Monic).leadingCoeff
      rwa [leadingCoeff_mul, hRm.leadingCoeff, one_mul] at hlc
    have hqd : (h /ₘ R).natDegree = n - r := by
      have hd : (R * (h /ₘ R)).natDegree = n := by
        rw [hsub_eq, sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by rwa [degree_neg]), hhd]
      rw [hRm.natDegree_mul hqm] at hd; omega
    exact mem_product.mpr ⟨mem_monicPolys.mpr ⟨hqm, hqd⟩, mem_univ _⟩
  · rintro ⟨q₀, c⟩ _
    have hlt := degree_lowPoly_lt c hRm rfl
    have hrew : q₀ * R + lowPoly r c = R * q₀ + lowPoly r c := by ring
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · rw [hrew, hRm.divByMonic_mul_add, (divByMonic_eq_zero_iff hRm).mpr hlt, add_zero]
    · dsimp only
      rw [hrew, hRm.modByMonic_mul_add, (modByMonic_eq_self_iff hRm).mpr hlt,
        coeff_lowPoly, dite_eq_left i.isLt]
  · intro h _; rw [lowPoly_coeff_modByMonic hRm rfl h, mul_comm, add_comm]
    exact modByMonic_add_div h R

/-- **Chinese remainder vanishing of high-degree monic sums**: if $S_1 \subseteq F[X]$ consists of
monic irreducibles, $R = \prod_{\pi \in S_1} \pi$, and $\psi_\pi \ne 1$ for some $\pi \in S_1$, then
`[X^n] monicLSeries (polyCharWeight S₁ ψ) = 0` for all $n \ge \deg R$. -/
theorem coeff_monicLSeries_polyCharWeight_eq_zero {S₁ : Finset F[X]}
    (hS₁ : ∀ π ∈ S₁, π.Monic ∧ Irreducible π) {ψ : F[X] → MulChar F ℂ}
    (hψ : ∃ π ∈ S₁, ψ π ≠ 1) {n : ℕ} (hn : (∏ π ∈ S₁, π).natDegree ≤ n) :
    PowerSeries.coeff n (monicLSeries (polyCharWeight S₁ ψ)) = 0 := by
  classical
  set R : F[X] := ∏ π ∈ S₁, π
  have hRm : R.Monic := monic_prod_of_monic S₁ _ fun π hπ ↦ (hS₁ π hπ).1
  set r := R.natDegree
  have hr_sum : r = ∑ π ∈ S₁, π.natDegree := natDegree_prod_of_monic S₁ _ fun π hπ ↦ (hS₁ π hπ).1
  rw [coeff_monicLSeries, sum_monicPolys_divMod hRm hn]
  refine sum_eq_zero fun q₀ hq₀ ↦ ?_
  obtain ⟨hq₀m, hq₀d⟩ := mem_monicPolys.mp hq₀
  let _ : ∀ π : S₁, Fact (Irreducible π.val) := fun π ↦ ⟨(hS₁ π.val π.property).2⟩
  let _ : ∀ π : S₁, FiniteDimensional F (AdjoinRoot π.val) :=
    fun π ↦ (AdjoinRoot.powerBasis (hS₁ π.val π.property).1.ne_zero).finite
  let _ : ∀ π : S₁, Finite (AdjoinRoot π.val) := fun _ ↦ Module.finite_of_finite F
  let _ : ∀ π : S₁, Fintype (AdjoinRoot π.val) := fun π ↦ Fintype.ofFinite (AdjoinRoot π.val)
  let crtMap : (Fin r → F) → (∀ π : S₁, AdjoinRoot π.val) :=
    fun c π ↦ AdjoinRoot.mk π.val (lowPoly r c)
  have hcrt_inj : Function.Injective crtMap := fun c₁ c₂ heq ↦ by
    set P : F[X] := lowPoly r (c₁ - c₂)
    have hP_sub : P = lowPoly r c₁ - lowPoly r c₂ := by
      simp only [P, lowPoly, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib]
    have hR_dvd : R ∣ P := Finset.prod_dvd_of_coprime
      (fun p hp q hq hpq ↦ (hS₁ p hp).2.coprime_iff_not_dvd.mpr fun hd ↦
        hpq (eq_of_monic_of_associated (hS₁ p hp).1 (hS₁ q hq).1
          ((hS₁ p hp).2.associated_of_dvd (hS₁ q hq).2 hd)))
      fun p hp ↦ by
        rw [← AdjoinRoot.mk_eq_zero, hP_sub, map_sub, sub_eq_zero]; exact congrFun heq ⟨p, hp⟩
    have hP0 : P = 0 := by
      by_contra hne
      have hdeg_le := natDegree_le_of_dvd hR_dvd hne
      have hdeg_lt := degree_lowPoly_lt (c₁ - c₂) hRm rfl
      rw [degree_eq_natDegree hne, degree_eq_natDegree hRm.ne_zero, Nat.cast_lt] at hdeg_lt; omega
    ext i
    have hi := congrArg (fun g : F[X] ↦ g.coeff i.val) hP0
    rw [coeff_lowPoly, dite_eq_left i.isLt, coeff_zero] at hi; exact sub_eq_zero.mp hi
  have hcard_eq : Fintype.card (Fin r → F) = Fintype.card (∀ π : S₁, AdjoinRoot π.val) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
    have hcard_ar : ∀ π : S₁, Fintype.card (AdjoinRoot π.val) = Fintype.card F ^ π.val.natDegree :=
      fun π ↦ by
        rw [Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot π.val),
          (AdjoinRoot.powerBasis (hS₁ π.val π.property).1.ne_zero).finrank,
          AdjoinRoot.powerBasis_dim (hS₁ π.val π.property).1.ne_zero]
    rw [Finset.prod_congr rfl fun π _ ↦ hcard_ar π,
      prod_coe_sort S₁ (fun π ↦ Fintype.card F ^ π.natDegree),
      Finset.prod_pow_eq_pow_sum, hr_sum]
  let crtEquiv : (Fin r → F) ≃ (∀ π : S₁, AdjoinRoot π.val) :=
    Equiv.ofBijective crtMap ((Fintype.bijective_iff_injective_and_card crtMap).mpr
      ⟨hcrt_inj, hcard_eq⟩)
  have hterm : ∀ c : Fin r → F, polyCharWeight S₁ ψ (q₀ * R + lowPoly r c) =
      (∏ π ∈ S₁, ψ π ((-1 : F) ^ (π.natDegree * n))) *
        ∏ π : S₁, MulChar.liftNorm (AdjoinRoot π.val) (ψ π.val) (crtEquiv c π) := fun c ↦ by
    have hqR_m : (q₀ * R).Monic := hq₀m.mul hRm
    have hqR_d : (q₀ * R).natDegree = n := by rw [hq₀m.natDegree_mul hRm, hq₀d]; omega
    have hlt : (lowPoly r c).degree < (q₀ * R).degree :=
      (degree_lowPoly_lt c hRm rfl).trans_le (by
        rw [degree_eq_natDegree hRm.ne_zero, degree_eq_natDegree hqR_m.ne_zero, hqR_d]
        exact_mod_cast hn)
    have hdeg_c : (q₀ * R + lowPoly r c).natDegree = n :=
      (natDegree_add_eq_left_of_degree_lt hlt).trans hqR_d
    rw [polyCharWeight_def, ← prod_coe_sort S₁, ← prod_coe_sort S₁, ← prod_mul_distrib]
    refine prod_congr rfl fun π _ ↦ ?_
    have hR0 : AdjoinRoot.mk π.val R = 0 :=
      AdjoinRoot.mk_eq_zero.mpr (dvd_prod_of_mem (fun x ↦ x) π.property)
    have hmk_eq : AdjoinRoot.mk π.val (q₀ * R + lowPoly r c) = crtEquiv c π := by
      change AdjoinRoot.mk π.val (q₀ * R + lowPoly r c) = AdjoinRoot.mk π.val (lowPoly r c)
      rw [map_add, map_mul, hR0, mul_zero, zero_add]
    rw [polyLocalVal_def, hdeg_c, hmk_eq, map_mul, MulChar.liftNorm_apply]
  rw [sum_congr rfl fun c _ ↦ hterm c, ← mul_sum, Equiv.sum_comp crtEquiv
      (fun z : ∀ π : S₁, AdjoinRoot π.val ↦
        ∏ π : S₁, MulChar.liftNorm (AdjoinRoot π.val) (ψ π.val) (z π)),
    ← Fintype.prod_sum]
  obtain ⟨π₀, hπ₀, hψ₀⟩ := hψ
  rw [prod_eq_zero (mem_univ (⟨π₀, hπ₀⟩ : S₁))
    (MulChar.sum_eq_zero_of_ne_one (MulChar.liftNorm_eq_one_iff.not.mpr hψ₀)), mul_zero]

end LocalValAndWeight

/-! ### 2. Kummer cover of `F(X)` for $\prod_{\pi \in S_1} \pi^{c_\pi}$ and core bound -/

section KummerFieldHelpers

private lemma map_zetaSeries_complex_eq_seqZeta {F L : Type*} [Field F] [Finite F] [Field L]
    [Algebra F L] (hL : IsFunctionField F L) :
    PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F L) =
      PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum F L n : ℂ)) := by
  rw [show PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F L) =
      PowerSeries.map (Rat.castHom ℂ) (PowerSeries.map (Int.castRingHom ℚ) (zetaSeries F L)) by
        ext k; simp, map_zetaSeries_eq_seqZeta hL, ZMod.map_ratCast_seqZeta]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by simp

private lemma prod_eulerFactor_complex_eq_seqZeta {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (hpos : ∀ i ∈ S, 0 < deg i) :
    (∏ i ∈ S, PowerSeries.eulerFactor ℂ (deg i)) =
      PowerSeries.seqZeta (fun n ↦ ∑ i ∈ S, if deg i ∣ n then (deg i : ℂ) else 0) := by
  rw [PowerSeries.seqZeta_sum]; refine prod_congr rfl fun i hi ↦ ?_
  rw [← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ (deg i)) =
      PowerSeries.eulerFactor ℂ (deg i) by ext k; simp [PowerSeries.coeff_eulerFactor],
    PowerSeries.eulerFactor_eq_seqZeta (hpos i hi), ZMod.map_ratCast_seqZeta]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by split_ifs <;> simp

private lemma placeDegreeDivSum_split {F L : Type*} [Field F] [Finite F] [Field L] [Algebra F L]
    [DecidableEq (Place F L)] (hL : IsFunctionField F L) (S : Finset (Place F L)) {n : ℕ}
    (hn : 0 < n) :
    (placeDegreeDivSum F L n : ℂ) =
      (∑ P ∈ S, if P.degree ∣ n then (P.degree : ℂ) else 0) +
        ∑ P ∈ (Place.finite_setOf_degree_le hL n).toFinset.filter (· ∉ S),
          if P.degree ∣ n then (P.degree : ℂ) else 0 := by
  have hsupp : (Function.support fun P : Place F L ↦ if P.degree ∣ n then P.degree else 0) ⊆
      ((Place.finite_setOf_degree_le hL n).toFinset : Set (Place F L)) := fun P hP ↦ by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
    exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hP.1)
  rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_zero]; rw [← sum_filter_add_sum_filter_not _ (· ∈ S)]
  congr 1; exact sum_subset (fun _ hP ↦ (mem_filter.mp hP).2) fun P hP hnot ↦ by
    by_cases hdvd : P.degree ∣ n
    · exact absurd (mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hP⟩) hnot
    · simp [hdvd]

private lemma ord_adicOfIrreducible_prod_pow {F : Type*} [Field F] [DecidableEq F[X]]
    {S₁ : Finset F[X]} (hS₁ : ∀ π ∈ S₁, π.Monic ∧ Irreducible π) (c : F[X] → ℕ)
    {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q) :
    (Place.adicOfIrreducible hqi).ord (algebraMap F[X] (RatFunc F) (∏ π ∈ S₁, π ^ c π)) =
      if q ∈ S₁ then (c q : ℤ) else 0 := by
  induction S₁ using Finset.induction with
  | empty => simp
  | insert p T hpT ih =>
    have hpm := (hS₁ p (mem_insert_self p T)).1; have hpi := (hS₁ p (mem_insert_self p T)).2
    have hTm : (∏ π ∈ T, π ^ c π).Monic :=
      monic_prod_of_monic T _ fun π hπ ↦ (hS₁ π (mem_insert_of_mem hπ)).1.pow _
    rw [prod_insert hpT, map_mul, map_pow,
      (Place.adicOfIrreducible hqi).ord_mul
        (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hpm.ne_zero))
        (RatFunc.algebraMap_ne_zero hTm.ne_zero),
      (Place.adicOfIrreducible hqi).ord_pow,
      Place.ord_adicOfIrreducible_algebraMap_irreducible hqi hpi,
      ih (fun π hπ ↦ hS₁ π (mem_insert_of_mem hπ))]
    have hass_iff : Associated q p ↔ q = p :=
      ⟨eq_of_monic_of_associated hqm hpm, fun h ↦ h ▸ Associated.refl q⟩
    by_cases hqp : q = p
    · subst hqp; simp [hpT]
    · simp [hqp, mt hass_iff.mp hqp, mem_insert]

private lemma norm_residue_prod_pow_adicOfIrreducible {F : Type*} [Field F] {S₁ : Finset F[X]}
    (hS₁ : ∀ π ∈ S₁, π.Monic ∧ Irreducible π) (c : F[X] → ℕ)
    {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q)
    (hmem : algebraMap F[X] (RatFunc F) (∏ π ∈ S₁, π ^ c π) ∈
      (Place.adicOfIrreducible hqi).integers) :
    Algebra.norm F (IsLocalRing.residue (Place.adicOfIrreducible hqi).integers ⟨_, hmem⟩) =
      ∏ π ∈ S₁, (polyLocalVal π q) ^ c π := by
  revert hmem; rw [Place.adicOfIrreducible_def hqi]; intro hmem
  set P := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
  rw [show IsLocalRing.residue P.integers ⟨_, hmem⟩ =
      algebraMap F[X] P.ResidueField (∏ π ∈ S₁, π ^ c π) by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk F
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm,
    Algebra.norm_eq_of_algEquiv]
  change Algebra.norm F (AdjoinRoot.mk q (∏ π ∈ S₁, π ^ c π)) = _
  rw [map_prod, map_prod]
  exact prod_congr rfl fun π hπ ↦ by
    rw [map_pow, map_pow, norm_adjoinRoot_eq_polyLocalVal (hS₁ π hπ).1 hqm]

private lemma kummer_fibre_good_place {F : Type*} [Field F] [Finite F]
    {η : MulChar F ℂ} {S₁ : Finset F[X]}
    (hS₁ : ∀ π ∈ S₁, π.Monic ∧ Irreducible π) {c : F[X] → ℕ} (hc_pos : ∀ π ∈ S₁, 1 ≤ c π)
    [Fact (Irreducible
      (X ^ orderOf η - C (algebraMap F[X] (RatFunc F) (∏ π ∈ S₁, π ^ c π)) : (RatFunc F)[X]))]
    {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q) (hqS : q ∉ S₁) {n : ℕ} (hn : 0 < n) :
    let d := orderOf η
    let uK := algebraMap F[X] (RatFunc F) (∏ π ∈ S₁, π ^ c π)
    let K := AdjoinRoot (X ^ d - C uK : (RatFunc F)[X])
    let _ : FiniteDimensional (RatFunc F) K :=
      (AdjoinRoot.powerBasis (monic_X_pow_sub_C uK (orderOf_mulChar_pos η).ne').ne_zero).finite
    let P := Place.adicOfIrreducible hqi
    (∑ Q ∈ (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset,
      if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
      (if q.natDegree ∣ n then (q.natDegree : ℂ) else 0) +
        ∑ j ∈ Ico 1 d,
          if q.natDegree ∣ n then
            (q.natDegree : ℂ) *
              (polyCharWeight S₁ (fun π ↦ (η ^ c π) ^ j) q) ^ (n / q.natDegree) else 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  intro d uK K _ P
  have hd_pos := orderOf_mulChar_pos η; have hd_dvd := orderOf_mulChar_dvd_card_sub_one η
  have hmonK : (X ^ d - C uK : (RatFunc F)[X]).Monic := monic_X_pow_sub_C uK hd_pos.ne'
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
  have hq_pos : 0 < q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
  set fib := (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
  by_cases hqn : q.natDegree ∣ n
  · simp only [hqn, ↓reduceIte]
    set k := n / q.natDegree
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
    have hk_mul : q.natDegree * k = n := Nat.mul_div_cancel' hqn
    have hterm : ∀ Q ∈ fib, (if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
        (q.natDegree : ℂ) * if Place.relativeDegree F (RatFunc F) Q ∣ k then
          (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0 := fun Q hQ ↦ by
      have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
      have hQdeg : Q.degree = q.natDegree * Place.relativeDegree F (RatFunc F) Q := by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q, hQr, hP_deg]
      have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree F (RatFunc F) Q ∣ k := by
        rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hq_pos.ne']
      by_cases hdiv : Place.relativeDegree F (RatFunc F) Q ∣ k
      · rw [ite_eq_left (hdvd_iff.mpr hdiv), ite_eq_left hdiv, hQdeg, Nat.cast_mul]
      · rw [ite_eq_right (mt hdvd_iff.mp hdiv), ite_eq_right hdiv, mul_zero]
    rw [sum_congr rfl hterm, ← mul_sum]
    have hf₂_mon : (∏ π ∈ S₁, π ^ c π).Monic :=
      monic_prod_of_monic S₁ _ fun π hπ ↦ (hS₁ π hπ).1.pow _
    have hu_ord0 : P.ord uK = 0 := by
      rw [show uK = algebraMap F[X] (RatFunc F) (∏ π ∈ S₁, π ^ c π) from rfl,
        ord_adicOfIrreducible_prod_pow hS₁ c hqm hqi, ite_eq_right hqS]
    have hu_mem : uK ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨uK, hu_mem⟩
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
      have hpos := (P.mem_maximalIdeal_iff_ord_pos (RatFunc.algebraMap_ne_zero hf₂_mon.ne_zero)).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp h0)
      change 0 < P.ord uK at hpos; omega
    set y : K := AdjoinRoot.root (X ^ d - C uK : (RatFunc F)[X])
    have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
    set φ : P.integers[X] := X ^ d - C ⟨uK, hu_mem⟩
    have hφ_min : φ.map (algebraMap P.integers (RatFunc F)) = minpoly (RatFunc F) y := by
      rw [(minpoly.eq_of_irreducible_of_monic Fact.out
        (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _) hmonK).symm]
      simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
    have _ := P.finiteDimensional_residueField hF
    have _ : Finite P.ResidueField := Module.finite_of_finite F
    have hdL : (d : P.ResidueField) ≠ 0 := by
      rw [← map_natCast (algebraMap F P.ResidueField)]
      exact (_root_.map_ne_zero _).mpr (natCast_ne_zero_of_dvd_card_sub_one hd_dvd)
    have hsep := separable_X_pow_sub_C c₀ hdL hc₀_ne
    have hmonP : (X ^ d - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hd_pos.ne'
    let _ : DecidableEq P.ResidueField := Classical.decEq _
    set Sfac := (UniqueFactorizationMonoid.normalizedFactors
      (X ^ d - C c₀ : P.ResidueField[X])).toFinset
    have hprod_fac : ∏ γ : Sfac, (γ : P.ResidueField[X]) =
        φ.map (IsLocalRing.residue P.integers) := by
      rw [show φ.map (IsLocalRing.residue P.integers) = X ^ d - C c₀ by simp [φ, c₀],
        show (∏ γ : Sfac, (γ : P.ResidueField[X])) = ∏ γ ∈ Sfac, γ from
          prod_coe_sort Sfac (fun γ ↦ γ),
        prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
          ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmonP.ne_zero).mp
            hsep.squarefree),
        Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero,
        hmonP.normalize_eq_self]
    obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F) (k' := F)
      hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val)
      (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
        (Multiset.mem_toFinset.mp i.property)).2.1)
      (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
        (Multiset.mem_toFinset.mp i.property)).1)
      Subtype.val_injective hprod_fac
    have hsum_fib : (∑ Q ∈ fib, if Place.relativeDegree F (RatFunc F) Q ∣ k then
        (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) =
        ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
      (Finset.sum_bij (fun γ hγ ↦ (e ⟨γ, hγ⟩).val)
        (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨γ, hγ⟩).property)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
        (fun Q hQ ↦ ⟨(e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).val,
          (e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).property, by simp⟩)
        fun γ hγ ↦ by rw [he ⟨γ, hγ⟩]).symm
    rw [hsum_fib, sum_natDegree_factors_X_pow_sub_C η hc₀_ne hk_pos, mul_add, mul_one, mul_sum]
    congr 1; refine sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j ≠ 0 := by have := (mem_Ico.mp hj).1; omega
    have hmatch : (η ^ j) (Algebra.norm F c₀) = polyCharWeight S₁ (fun π ↦ (η ^ c π) ^ j) q := by
      rw [norm_residue_prod_pow_adicOfIrreducible hS₁ c hqm hqi hu_mem, polyCharWeight_def,
        map_prod]
      refine prod_congr rfl fun π hπ ↦ ?_
      have hc_ne : c π ≠ 0 := by have := hc_pos π hπ; omega
      rw [MulChar.pow_apply' η hj_ne, map_pow, ← MulChar.pow_apply' η hc_ne,
        ← MulChar.pow_apply' (η ^ c π) hj_ne]
    rw [hmatch]
  · simp only [hqn, ↓reduceIte, sum_const_zero, add_zero]
    refine sum_eq_zero fun Q hQ ↦ ?_
    have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
    have hnd : ¬ Q.degree ∣ n := fun hdvd ↦ hqn <| by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q, hQr, hP_deg] at hdvd
      exact (dvd_mul_right _ _).trans hdvd
    simp [hnd]

end KummerFieldHelpers

section KummerPolyCore

variable {F : Type*} [Field F] [Fintype F]

private lemma irreducible_and_exact_adjoinRoot_prod_pow {S₁ : Finset F[X]}
    (hS₁ : ∀ π ∈ S₁, π.Monic ∧ Irreducible π) {c : F[X] → ℕ} {d : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ Fintype.card F - 1)
    (hnot_all : ∀ p : ℕ, p.Prime → p ∣ d → ∃ π ∈ S₁, ¬ p ∣ c π) :
    let u := algebraMap F[X] (RatFunc F) (∏ π ∈ S₁, π ^ c π)
    ∃ h_irr : Irreducible (X ^ d - C u : (RatFunc F)[X]),
      let _ : Fact (Irreducible (X ^ d - C u : (RatFunc F)[X])) := ⟨h_irr⟩
      IsIntegrallyClosedIn F (AdjoinRoot (X ^ d - C u : (RatFunc F)[X])) := by
  classical
  intro u
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd
  have hirr : Irreducible (X ^ d - C u : (RatFunc F)[X]) :=
    TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot
      (hζ.map_of_injective (algebraMap F (RatFunc F)).injective) fun ℓ hℓ hℓd z hz ↦ by
      obtain ⟨π, hπ, hndvd⟩ := hnot_all ℓ hℓ hℓd
      have hord : (Place.adicOfIrreducible (hS₁ π hπ).2).ord u = (c π : ℤ) := by
        rw [ord_adicOfIrreducible_prod_pow hS₁ c (hS₁ π hπ).1 (hS₁ π hπ).2, ite_eq_left hπ]
      exact hndvd (Int.ofNat_dvd.mp ⟨(Place.adicOfIrreducible (hS₁ π hπ).2).ord z, by
        rw [← hord, ← hz, Place.ord_pow]⟩)
  refine ⟨hirr, ?_⟩
  let _ : Fact (Irreducible (X ^ d - C u : (RatFunc F)[X])) := ⟨hirr⟩
  let K := AdjoinRoot (X ^ d - C u : (RatFunc F)[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : (RatFunc F)[X])
  have hmon : (X ^ d - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have hy_pow : y ^ d = algebraMap (RatFunc F) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : (RatFunc F)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc F) K = d := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun z hz ↦ ?_
  let k' := F⟮z⟯; let E := constantCompositum (RatFunc F) k' K
  let _ : FiniteDimensional F k' := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  have _ : Finite k' := Module.finite_of_finite F
  let _ : Algebra.IsSeparable F k' := inferInstance
  let _ : Algebra k' E := constantCompositumAlgebra (RatFunc F) k' K
  have _ : IsScalarTower F k' E := isScalarTower_base_constantCompositum F (RatFunc F) k' K
  have _ : IsScalarTower k' E K := isScalarTower_constantCompositum (RatFunc F) k' K
  have hcomp : constantCompositum (RatFunc F) k' E = ⊤ :=
    (constantCompositum_eq_top_iff (RatFunc F) k' K E).mpr rfl
  let _ : FiniteDimensional (RatFunc F) E :=
    finiteDimensional_of_constantCompositum_eq_top (k := F) hcomp
  let _ : FiniteDimensional E K := FiniteDimensional.right (RatFunc F) E K
  have hK_gen : E⟮y⟯ = ⊤ := top_unique fun w _ ↦
    (IntermediateField.adjoin_le_iff.mpr fun v hv ↦ by
      simp only [Set.mem_singleton_iff] at hv; subst hv
      exact IntermediateField.mem_adjoin_simple_self E y :
        (RatFunc F)⟮y⟯ ≤ (E⟮y⟯).restrictScalars _) (by rw [hgen]; trivial)
  have hζE : IsPrimitiveRoot (algebraMap (RatFunc F) E (algebraMap F (RatFunc F) ζ)) d :=
    (hζ.map_of_injective (algebraMap F (RatFunc F)).injective).map_of_injective
      (algebraMap (RatFunc F) E).injective
  have hy_powE : y ^ d = algebraMap E K (algebraMap (RatFunc F) E u) := by
    rw [hy_pow, ← IsScalarTower.algebraMap_apply (RatFunc F) E K]
  obtain ⟨w, _, hw_pow⟩ := TauCeti.exists_pow_finrank_eq_algebraMap hζE hy_powE hK_gen
  set m := Module.finrank E K; set r := Module.finrank (RatFunc F) E
  have hrm : r * m = d := (Module.finrank_mul_finrank (RatFunc F) E K).trans hfin
  rw [show d / m = r by rw [← hrm, Nat.mul_div_cancel _ Module.finrank_pos]] at hw_pow
  have hr1 : r = 1 := by
    by_contra hrne1
    obtain ⟨ℓ, hℓ, hℓr⟩ := Nat.exists_prime_and_dvd hrne1
    obtain ⟨π, hπ, hndvd⟩ := hnot_all ℓ hℓ (hℓr.trans ⟨m, hrm.symm⟩)
    set P := Place.adicOfIrreducible (hS₁ π hπ).2
    have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
    obtain ⟨Q_F, hQF⟩ :=
      Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := E) hF hF.finite_extension P
    let Q : Place k' E := Place.constantsEquiv F k' E Q_F
    have he1 : Q_F.ramificationIdx (RatFunc F) = 1 := by
      simpa only [Q, Place.ramificationIdx_def, Place.valuation_constantsEquiv] using
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := F) hcomp Q
    have hord_eq : Q_F.ord (algebraMap (RatFunc F) E u) = (c π : ℤ) := by
      have h := Place.ord_algebraMap_restrict (k := F) (k' := F) (F := RatFunc F) (F' := E) Q_F u
      change Q_F.restrict F (RatFunc F) = P at hQF
      rw [he1, hQF, Nat.cast_one, one_mul,
        ord_adicOfIrreducible_prod_pow hS₁ c (hS₁ π hπ).1 (hS₁ π hπ).2, ite_eq_left hπ] at h
      exact h
    exact hndvd (Int.ofNat_dvd.mp ((Int.ofNat_dvd.mpr hℓr).trans
      ⟨Q_F.ord w, by rw [← hord_eq, ← hw_pow, Q_F.ord_pow]⟩))
  have hzE : z ∈ E := algebraMap_mem_constantCompositum (RatFunc F) k' K
    ⟨z, IntermediateField.mem_adjoin_simple_self F z⟩
  rw [IntermediateField.finrank_eq_one_iff.mp hr1, IntermediateField.mem_bot] at hzE
  obtain ⟨f, hf⟩ := hzE
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp (hf ▸ hz.isIntegral))
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply F (RatFunc F) K, ha, hf]⟩

private lemma kummer_prod_pow_trace_eq {η : MulChar F ℂ} {S₁ : Finset F[X]}
    (hS₁ : ∀ π ∈ S₁, π.Monic ∧ Irreducible π) {c : F[X] → ℕ} (hc_pos : ∀ π ∈ S₁, 1 ≤ c π)
    [Fact (Irreducible
      (X ^ orderOf η - C (algebraMap F[X] (RatFunc F) (∏ π ∈ S₁, π ^ c π)) : (RatFunc F)[X]))]
    [DecidableEq (Place F (RatFunc F))]
    [DecidableEq (Place F
      (AdjoinRoot (X ^ orderOf η - C (algebraMap F[X] (RatFunc F) (∏ π ∈ S₁, π ^ c π)) :
        (RatFunc F)[X])))]
    (S_F : Finset (Place F (RatFunc F)))
    (hSF_eq : S_F = insert (Place.infty F)
      (S₁.attach.image fun π ↦ Place.adicOfIrreducible (hS₁ π.val π.property).2))
    {n : ℕ} (hn : 0 < n) :
    let d := orderOf η
    let uK := algebraMap F[X] (RatFunc F) (∏ π ∈ S₁, π ^ c π)
    let K := AdjoinRoot (X ^ d - C uK : (RatFunc F)[X])
    let _ : FiniteDimensional (RatFunc F) K :=
      (AdjoinRoot.powerBasis (monic_X_pow_sub_C uK (orderOf_mulChar_pos η).ne').ne_zero).finite
    let S_K : Finset (Place F K) := S_F.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
    (placeDegreeDivSum F K n : ℂ) + (∑ P ∈ S_F, if P.degree ∣ n then (P.degree : ℂ) else 0) =
      (placeDegreeDivSum F (RatFunc F) n : ℂ) +
        (∑ Q ∈ S_K, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
        ∑ j ∈ Ico 1 d, monicTraceSum (polyCharWeight S₁ (fun π ↦ (η ^ c π) ^ j)) n := by
  classical
  intro d uK K _ S_K
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  have hmem_SF_adic : ∀ {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q),
      Place.adicOfIrreducible hqi ∈ S_F ↔ q ∈ S₁ := fun {q} hqm hqi ↦ by
    rw [hSF_eq]; simp only [mem_insert, mem_image, mem_attach, true_and, Subtype.exists]
    refine ⟨?_, fun hq ↦ Or.inr ⟨q, hq, rfl⟩⟩; rintro (hinf | ⟨p, hp, hpeq⟩)
    · exact absurd hinf (Place.adicOfIrreducible_ne_infty hqi)
    · exact eq_of_monic_of_associated (hS₁ p hp).1 hqm
        ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff (hS₁ p hp).2 hqi).mp hpeq) ▸ hp
  set G := monicIrredsLe F n \ S₁
  let emb : {q // q ∈ G} → Place F (RatFunc F) := fun q ↦
    Place.adicOfIrreducible (mem_monicIrredsLe.mp (mem_sdiff.mp q.property).1).2.1
  have hemb_inj : Function.Injective emb := fun q₁ q₂ h ↦ Subtype.ext <|
    eq_of_monic_of_associated (mem_monicIrredsLe.mp (mem_sdiff.mp q₁.property).1).1
      (mem_monicIrredsLe.mp (mem_sdiff.mp q₂.property).1).1
      ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp h)
  set T_F := (Place.finite_setOf_degree_le hF n).toFinset.filter (· ∉ S_F)
  have hTF_img : T_F = univ.image emb := by
    ext P; simp only [T_F, mem_filter, Set.Finite.mem_toFinset, mem_image, mem_univ, true_and,
      Subtype.exists, G, mem_sdiff, mem_monicIrredsLe]
    constructor
    · rintro ⟨hdeg, hnot⟩
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hqi, rfl⟩
      · exact absurd (hSF_eq ▸ mem_insert_self _ _) hnot
      · set q₀ := C q.leadingCoeff⁻¹ * q
        have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hqi.ne_zero
        have hq₀m : q₀.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
        have hu : IsUnit (C q.leadingCoeff⁻¹ : F[X]) :=
          isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
        have hass : Associated q₀ q := associated_unit_mul_left q _ hu
        have hq₀i : Irreducible q₀ := hass.symm.irreducible hqi
        have hPeq : Place.adicOfIrreducible hq₀i = Place.adicOfIrreducible hqi :=
          (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq₀i hqi).mpr hass
        exact ⟨q₀, ⟨⟨hq₀m, hq₀i, by
          rw [← Place.degree_adicOfIrreducible hq₀i, hPeq]; exact hdeg⟩,
          mt (hmem_SF_adic hq₀m hq₀i).mpr (hPeq.symm ▸ hnot)⟩, hPeq⟩
    · rintro ⟨q, ⟨⟨hqm, hqi, hqle⟩, hqS⟩, rfl⟩
      exact ⟨by change (Place.adicOfIrreducible hqi).degree ≤ n
                rwa [Place.degree_adicOfIrreducible hqi], mt (hmem_SF_adic hqm hqi).mp hqS⟩
  let fib : Place F (RatFunc F) → Finset (Place F K) := fun P ↦
    (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
  have hmem_fib : ∀ {P : Place F (RatFunc F)} {Q : Place F K},
      Q ∈ fib P ↔ Q.restrict F (RatFunc F) = P := fun {P Q} ↦ Set.Finite.mem_toFinset _
  set T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ S_K)
  have hTK_sum : (∑ Q ∈ T_K, if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
      ∑ P ∈ T_F, ∑ Q ∈ fib P, if Q.degree ∣ n then (Q.degree : ℂ) else 0 := by
    rw [← sum_biUnion fun P₁ _ P₂ _ hne ↦ Finset.disjoint_left.mpr fun Q h₁ h₂ ↦
      hne ((hmem_fib.mp h₁).symm.trans (hmem_fib.mp h₂))]
    have hsub₁ : T_K.filter (·.degree ∣ n) ⊆
        (T_F.biUnion fib).filter (·.degree ∣ n) := fun Q hQ ↦ by
      obtain ⟨hQT, hdvd⟩ := mem_filter.mp hQ; obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQT
      have hPnot : Q.restrict F (RatFunc F) ∉ S_F := fun hP ↦
        hQnot (mem_biUnion.mpr ⟨_, hP, hmem_fib.mpr rfl⟩)
      have hPdeg : (Q.restrict F (RatFunc F)).degree ≤ n :=
        (Place.degree_restrict_le F (RatFunc F) Q).trans ((Set.Finite.mem_toFinset _).mp hQdeg)
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_, mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr hPdeg, hPnot⟩, hmem_fib.mpr rfl⟩, hdvd⟩
    have hsub₂ : (T_F.biUnion fib).filter (·.degree ∣ n) ⊆
        T_K.filter (·.degree ∣ n) := fun Q hQ ↦ by
      obtain ⟨hQb, hdvd⟩ := mem_filter.mp hQ; obtain ⟨P, hPT, hQf⟩ := mem_biUnion.mp hQb
      have hQr : Q.restrict F (RatFunc F) = P := hmem_fib.mp hQf
      have hQnot : Q ∉ S_K := fun hSK ↦ by
        obtain ⟨P', hP', hQr'⟩ := mem_biUnion.mp hSK
        exact (mem_filter.mp hPT).2 (hQr ▸ (Set.Finite.mem_toFinset _).mp hQr' ▸ hP')
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
        (Nat.le_of_dvd hn hdvd), hQnot⟩, hdvd⟩
    simp_rw [← sum_filter]; rw [Subset.antisymm hsub₁ hsub₂]
  have hTF_sum : (∑ P ∈ T_F, if P.degree ∣ n then (P.degree : ℂ) else 0) =
      ∑ q ∈ G, if q.natDegree ∣ n then (q.natDegree : ℂ) else 0 := by
    rw [hTF_img, sum_image fun _ _ _ _ h ↦ hemb_inj h,
      ← sum_coe_sort G (fun q ↦ if q.natDegree ∣ n then (q.natDegree : ℂ) else 0)]
    exact sum_congr rfl fun q _ ↦ by dsimp [emb]; rw [Place.degree_adicOfIrreducible]
  have hTK_eval : (∑ P ∈ T_F, ∑ Q ∈ fib P, if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
      (∑ q ∈ G, if q.natDegree ∣ n then (q.natDegree : ℂ) else 0) +
        ∑ j ∈ Ico 1 d, monicTraceSum (polyCharWeight S₁ (fun π ↦ (η ^ c π) ^ j)) n := by
    have h1 : (∑ P ∈ T_F, ∑ Q ∈ fib P, if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
        (∑ q : G, if q.val.natDegree ∣ n then (q.val.natDegree : ℂ) else 0) +
          ∑ j ∈ Ico 1 d, ∑ q : G, if q.val.natDegree ∣ n then
            (q.val.natDegree : ℂ) *
              polyCharWeight S₁ (fun π ↦ (η ^ c π) ^ j) q.val ^ (n / q.val.natDegree) else 0 := by
      rw [hTF_img, sum_image fun _ _ _ _ h ↦ hemb_inj h, ← sum_comm, ← sum_add_distrib]
      exact sum_congr rfl fun q _ ↦ kummer_fibre_good_place hS₁ hc_pos
        (mem_monicIrredsLe.mp (mem_sdiff.mp q.property).1).1
        (mem_monicIrredsLe.mp (mem_sdiff.mp q.property).1).2.1 (mem_sdiff.mp q.property).2 hn
    rw [h1, sum_coe_sort G (fun q ↦ if q.natDegree ∣ n then (q.natDegree : ℂ) else 0)]
    congr 1; refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_coe_sort G (fun q ↦ if q.natDegree ∣ n then
      (q.natDegree : ℂ) *
        polyCharWeight S₁ (fun π ↦ (η ^ c π) ^ j) q ^ (n / q.natDegree) else 0),
      monicTraceSum_def]
    refine sum_subset sdiff_subset fun q hq hnot ↦ ?_
    have hqS : q ∈ S₁ := by_contra fun hns ↦ hnot (mem_sdiff.mpr ⟨hq, hns⟩)
    obtain ⟨_, hqi, _⟩ := mem_monicIrredsLe.mp hq
    have hq_pos := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
    by_cases hqn : q.natDegree ∣ n
    · rw [ite_eq_left hqn, polyCharWeight_eq_zero_of_mem hqS hqi,
        zero_pow (Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos).ne', mul_zero]
    · simp [hqn]
  rw [placeDegreeDivSum_split hK S_K hn, placeDegreeDivSum_split hF S_F hn, hTK_sum, hTK_eval,
    hTF_sum]; ring

private lemma coe_trunc_monicLSeries_polyCharWeight_eq {S₁ : Finset F[X]} (hS₁_ne : S₁.Nonempty)
    (hS₁ : ∀ π ∈ S₁, π.Monic ∧ Irreducible π) {ψ : F[X] → MulChar F ℂ}
    (hψ : ∃ π ∈ S₁, ψ π ≠ 1) :
    ((PowerSeries.trunc (((∏ π ∈ S₁, π).natDegree - 1) + 1)
        (monicLSeries (polyCharWeight S₁ ψ)) : ℂ[X]) : PowerSeries ℂ) =
      monicLSeries (polyCharWeight S₁ ψ) := by
  obtain ⟨π₀, hπ₀⟩ := hS₁_ne
  have hr_pos : 0 < (∏ π ∈ S₁, π).natDegree := by
    rw [natDegree_prod_of_monic S₁ _ fun π hπ ↦ (hS₁ π hπ).1]
    exact lt_of_lt_of_le
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS₁ π₀ hπ₀).2))
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) hπ₀)
  ext n; rw [coeff_coe, PowerSeries.coeff_trunc]; split_ifs with hlt
  · rfl
  · exact (coeff_monicLSeries_polyCharWeight_eq_zero hS₁ hψ (by omega)).symm

/-- **Core Kummer curve-RH bound on coprime-exponent monic products**: given $\eta$ of order
$d \ge 2$, a nonempty set $S_1 \subseteq F[X]$ of monic irreducibles, and positive exponents
$c : F[X] \to \mathbb{N}$ such that no prime divisor of $d$ divides every $c(\pi)$ ($\pi \in S_1$),
we have $\bigl\|\sum_{x \in F} \eta\bigl(\prod_{\pi \in S_1} \pi(x)^{c(\pi)}\bigr)\bigr\| \le
\bigl(\deg(\prod_{\pi \in S_1} \pi) - 1\bigr)\sqrt{|F|}$. -/
theorem norm_sum_mulChar_prod_pow_le {η : MulChar F ℂ} (hd_ge2 : 2 ≤ orderOf η)
    {S₁ : Finset F[X]} (hS₁_ne : S₁.Nonempty) (hS₁ : ∀ π ∈ S₁, π.Monic ∧ Irreducible π)
    {c : F[X] → ℕ} (hc_pos : ∀ π ∈ S₁, 1 ≤ c π)
    (hnot_all : ∀ p : ℕ, p.Prime → p ∣ orderOf η → ∃ π ∈ S₁, ¬ p ∣ c π) :
    ‖∑ x : F, η ((∏ π ∈ S₁, π ^ c π).eval x)‖ ≤
      (((∏ π ∈ S₁, π).natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  set d := orderOf η; have hd_pos : 0 < d := by omega
  have hd_dvd := orderOf_mulChar_dvd_card_sub_one η
  set f₂ : F[X] := ∏ π ∈ S₁, π ^ c π; set uK : RatFunc F := algebraMap F[X] (RatFunc F) f₂
  obtain ⟨hirr, hexK⟩ := irreducible_and_exact_adjoinRoot_prod_pow hS₁ hd_pos hd_dvd hnot_all
  let _ : Fact (Irreducible (X ^ d - C uK : (RatFunc F)[X])) := ⟨hirr⟩
  let K := AdjoinRoot (X ^ d - C uK : (RatFunc F)[X])
  have hmonK : (X ^ d - C uK : (RatFunc F)[X]).Monic := monic_X_pow_sub_C uK hd_pos.ne'
  let _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmonK.ne_zero).finite
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  set S_F : Finset (Place F (RatFunc F)) :=
    insert (Place.infty F) (S₁.attach.image fun π ↦ Place.adicOfIrreducible
        (hS₁ π.val π.property).2)
  set S_K : Finset (Place F K) :=
    S_F.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
  have hSF_pos : ∀ P ∈ S_F, 0 < P.degree := fun P _ ↦ P.one_le_degree_of_isFunctionField hF
  have hSK_pos : ∀ Q ∈ S_K, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  let ψFam : ℕ → F[X] → MulChar F ℂ := fun j π ↦ (η ^ c π) ^ j
  have hψ_ne_one : ∀ j ∈ Ico 1 d, ∃ π ∈ S₁, ψFam j π ≠ 1 := fun j hj ↦ by
    obtain ⟨hj1, hjd⟩ := mem_Ico.mp hj
    set r₀ := Nat.gcd d j; have hr₀_pos : 0 < r₀ := Nat.gcd_pos_of_pos_left j hd_pos
    have hdr_ne1 : d / r₀ ≠ 1 := fun h1 ↦ by
      have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d j)
      have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left d j); rw [h1, one_mul] at hmul; omega
    obtain ⟨ℓ, hℓ, hℓ_dr⟩ := Nat.exists_prime_and_dvd hdr_ne1
    obtain ⟨π, hπ, hndvd⟩ :=
      hnot_all ℓ hℓ (hℓ_dr.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d j)))
    refine ⟨π, hπ, fun h1 ↦ hndvd ?_⟩
    change ((η ^ c π) ^ j) = 1 at h1; rw [← pow_mul] at h1
    have hdiv_dvd : d / r₀ ∣ c π * (j / r₀) := (Nat.mul_dvd_mul_iff_left hr₀_pos).mp (by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d j), ← mul_assoc, mul_comm r₀ (c π), mul_assoc,
        Nat.mul_div_cancel' (Nat.gcd_dvd_right d j)]
      exact orderOf_dvd_of_pow_eq_one h1)
    exact hℓ_dr.trans ((Nat.coprime_div_gcd_div_gcd hr₀_pos).dvd_of_dvd_mul_right hdiv_dvd)
  have hZ_rel :
      PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
          (∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) =
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F)) *
          (∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree) *
          ∏ j ∈ Ico 1 d, monicLSeries (polyCharWeight S₁ (ψFam j)) := by
    rw [map_zetaSeries_complex_eq_seqZeta hK, map_zetaSeries_complex_eq_seqZeta hF,
      prod_eulerFactor_complex_eq_seqZeta S_F Place.degree hSF_pos,
      prod_eulerFactor_complex_eq_seqZeta S_K Place.degree hSK_pos]
    simp_rw [monicLSeries_eq_seqZeta (polyCharWeight_one S₁ _)
      (fun _ _ h₁ h₂ ↦ polyCharWeight_mul S₁ _ h₁ h₂)]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply,
      ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr fun n hn ↦
      kummer_prod_pow_trace_eq hS₁ hc_pos S_F rfl (Nat.pos_of_ne_zero hn)
  set D := (∏ π ∈ S₁, π).natDegree - 1
  have hLK_coe : (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) := by
    rw [show (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries F K) by
        rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hexK)]; ext k; simp,
      clearedZetaSeries_def]; simp
  have hLF_coe : (1 : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F)) := by
    have h1 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (clearedZetaSeries_ratFunc (k := F))
    rw [map_one, clearedZetaSeries_def] at h1; simpa using h1.symm
  have hpoly_ps :
      (((zetaPolynomial F K).map (Int.castRingHom ℂ) *
          ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      (((∏ P ∈ S_F, (1 - (X : ℂ[X]) ^ P.degree)) *
          ∏ j ∈ Ico 1 d, PowerSeries.trunc (D + 1) (monicLSeries (polyCharWeight S₁ (ψFam j))) :
            ℂ[X]) : PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply, coe_X]
    rw [prod_congr rfl fun j hj ↦
      coe_trunc_monicLSeries_polyCharWeight_eq hS₁_ne hS₁ (hψ_ne_one j hj), hLK_coe]
    calc _ = (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
            (PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
              (∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree)) *
            (∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) *
            (∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree)) := by
              rw [show (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
                  (PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
                    (∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree)) *
                  (∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) =
                (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
                  PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
                  ((∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) *
                    ∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) by ring,
                PowerSeries.prod_eulerFactor_mul_prod ℂ S_F Place.degree hSF_pos, mul_one]
      _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
            PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F))) *
          ((∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree) *
            (∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree))) *
          (∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) *
          (∏ j ∈ Ico 1 d, monicLSeries (polyCharWeight S₁ (ψFam j))) := by rw [hZ_rel]; ring
      _ = _ := by
            rw [← hLF_coe, PowerSeries.prod_eulerFactor_mul_prod ℂ S_K Place.degree hSK_pos,
              one_mul, one_mul]
  set P₁ := PowerSeries.trunc (D + 1) (monicLSeries (polyCharWeight S₁ (ψFam 1)))
  have hP₁_dvd : P₁ ∣ (zetaPolynomial F K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) := by
    rw [coe_injective ℂ hpoly_ps]
    exact (dvd_prod_of_mem
      (fun j ↦ PowerSeries.trunc (D + 1) (monicLSeries (polyCharWeight S₁ (ψFam j))))
      (mem_Ico.mpr ⟨le_rfl, hd_ge2⟩)).mul_left _
  have hcoe₁ := coe_trunc_monicLSeries_polyCharWeight_eq hS₁_ne hS₁
    (hψ_ne_one 1 (mem_Ico.mpr ⟨le_rfl, hd_ge2⟩))
  have hP₁_c0 : P₁.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hcoe₁
    rwa [coeff_coe, coeff_zero_monicLSeries, polyCharWeight_one] at h
  have hP₁_c1 : P₁.coeff 1 = ∑ x : F, η (f₂.eval x) := by
    have h := congrArg (PowerSeries.coeff 1) hcoe₁
    rw [coeff_coe, coeff_monicLSeries, monicPolys_one,
      sum_image fun _ _ _ _ heq ↦ by simpa using congrArg (fun g : F[X] ↦ g.coeff 0) heq] at h
    refine h.trans (sum_congr rfl fun x _ ↦ ?_)
    rw [polyCharWeight_X_sub_C (fun π hπ ↦ (hS₁ π hπ).1), eval_prod, map_prod]
    refine prod_congr rfl fun π hπ ↦ ?_
    have hc_ne : c π ≠ 0 := by have := hc_pos π hπ; omega
    change ((η ^ c π) ^ 1) (π.eval x) = η ((π ^ c π).eval x)
    rw [pow_one, eval_pow, map_pow, MulChar.pow_apply' η hc_ne]
  rw [← hP₁_c1]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg _) hP₁_c0
    (Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ D)) fun ω _ hω_eval ↦ ?_
  obtain ⟨R_q, hR_q⟩ := hP₁_dvd
  have hev : ((zetaPolynomial F K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
    rw [hR_q, eval_mul, hω_eval, zero_mul]
  rcases mul_eq_zero.mp (by rwa [eval_mul] at hev) with hLK0 | hbad0
  · have haev : aeval ω⁻¹ (zetaPolynomial F K) = 0 := by rw [aeval_def, ← eval_map]; exact hLK0
    have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hK hexK haev
    rw [norm_inv, inv_inj, Nat.card_eq_fintype_card] at hnorm; exact hnorm.le
  · rw [eval_prod, prod_eq_zero_iff] at hbad0; obtain ⟨Q, hQ, hQ0⟩ := hbad0
    simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at hQ0
    have h1 : ‖ω⁻¹‖ ^ Q.degree = 1 := by rw [← norm_pow, hQ0.symm, norm_one]
    have hnorm_inv : ‖ω⁻¹‖ = 1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_one₀ (norm_nonneg _) hlt (hSK_pos Q hQ).ne').ne h1
      · exact (one_lt_pow₀ hgt (hSK_pos Q hQ).ne').ne' h1
    rw [norm_inv, inv_eq_one] at hnorm_inv
    exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))

end KummerPolyCore

/-! ### 3. General $e$-th power Weil bound over any algebraically closed extension -/

section GeneralWeilBound

private lemma norm_mulChar_le_one {F : Type*} [Field F] [Finite F] (χ : MulChar F ℂ) (x : F) :
    ‖χ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero, norm_zero]; exact zero_le_one
  · have hd_pos := orderOf_mulChar_pos χ
    have hpow : (χ x) ^ orderOf χ = 1 := by
      rw [← MulChar.pow_apply' χ hd_pos.ne', pow_orderOf_eq_one,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
    have hn : ‖χ x‖ ^ orderOf χ = 1 := by rw [← norm_pow, hpow, norm_one]
    by_contra hgt; push Not at hgt; exact (one_lt_pow₀ hgt hd_pos.ne').ne' hn

private lemma exists_monic_irred_factorization {F : Type*} [Field F] {f : F[X]} (hf_ne : f ≠ 0) :
    ∃ (S : Finset F[X]) (m : F[X] → ℕ),
      (∀ π ∈ S, π.Monic ∧ Irreducible π ∧ 1 ≤ m π) ∧
      f = C f.leadingCoeff * (∏ π ∈ S, π ^ m π) ∧
      f.natDegree = ∑ π ∈ S, m π * π.natDegree := by
  classical
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  set nf := UniqueFactorizationMonoid.normalizedFactors f; set S : Finset F[X] := nf.toFinset
  let m : F[X] → ℕ := fun π ↦ nf.count π
  have hS_mem : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ 1 ≤ m π := fun π hπ ↦ by
    have hnf := Multiset.mem_toFinset.mp hπ
    obtain ⟨hirr, hmon, _⟩ := (Polynomial.mem_normalizedFactors_iff hf_ne).mp hnf
    exact ⟨hmon, hirr, Multiset.count_pos.mpr hnf⟩
  have hprod_S : ∏ π ∈ S, π ^ m π = nf.prod := by
    conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq nf]
    rw [Multiset.prod_sum]
    exact prod_congr rfl fun π _ ↦ by rw [Multiset.prod_nsmul, Multiset.prod_singleton]
  have hprod_mon : (∏ π ∈ S, π ^ m π).Monic :=
    monic_prod_of_monic S _ fun π hπ ↦ (hS_mem π hπ).1.pow _
  have hf₀_mon : (C f.leadingCoeff⁻¹ * f).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hu : IsUnit (C f.leadingCoeff⁻¹ : F[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
  have heq := eq_of_monic_of_associated hprod_mon hf₀_mon
    ((Associated.of_eq hprod_S).trans
      ((UniqueFactorizationMonoid.prod_normalizedFactors hf_ne).trans
        (associated_unit_mul_left f _ hu).symm))
  have hf_fac : f = C f.leadingCoeff * ∏ π ∈ S, π ^ m π := by
    rw [heq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
  refine ⟨S, m, hS_mem, hf_fac, ?_⟩
  conv_lhs => rw [hf_fac]
  rw [natDegree_C_mul hlc, natDegree_prod_of_monic S _ fun π hπ ↦ (hS_mem π hπ).1.pow _]
  exact sum_congr rfl fun π hπ ↦ (hS_mem π hπ).1.natDegree_pow (m π)

/-- If $f \in F[X]$ is not an $e$-th power in $K[X]$ for an algebraically closed extension $K / F$
and $e = \mathrm{orderOf}(\chi)$, then automatically $2 \le e$, $\chi \ne 1$, $f \ne 0$, and
$1 \le \deg f$. -/
theorem two_le_and_one_le_natDegree_of_not_exists_pow {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] [IsAlgClosed K] {χ : MulChar F ℂ} {e : ℕ} (he : orderOf χ = e)
    {f : F[X]} (hf : ¬ ∃ g : K[X], f.map (algebraMap F K) = g ^ e) :
    2 ≤ e ∧ χ ≠ 1 ∧ f ≠ 0 ∧ 1 ≤ f.natDegree := by
  have he_pos : 0 < e := he ▸ orderOf_mulChar_pos χ
  have he_ge2 : 2 ≤ e := by
    by_contra hlt; exact hf ⟨f.map (algebraMap F K), by rw [show e = 1 by omega, pow_one]⟩
  have hχ_ne : χ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at he; omega
  have hf_ne : f ≠ 0 := fun h0 ↦ hf ⟨0, by rw [h0, Polynomial.map_zero, zero_pow he_pos.ne']⟩
  refine ⟨he_ge2, hχ_ne, hf_ne, ?_⟩; by_contra hlt
  have hd0 : f.natDegree = 0 := by omega
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K (f.coeff 0)) he_pos
  refine hf ⟨C b, ?_⟩; conv_lhs => rw [eq_C_of_natDegree_eq_zero hd0]
  rw [map_C, ← C_pow, hb]

/-- **Weil's multiplicative character sum bound (general algebraically closed extension, explicit
order)**: for a finite field $F$, an algebraically closed extension $K / F$, a multiplicative
character $\chi : F \to \mathbb{C}$ of order $e$, and $f \in F[X]$ not an $e$-th power in $K[X]$,
$\bigl\|\sum_{x \in F} \chi(f(x))\bigr\| \le (\deg f - 1)\sqrt{|F|}$. -/
theorem norm_sum_mulChar_eval_le_of_orderOf_eq_isAlgClosed {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] [IsAlgClosed K] {χ : MulChar F ℂ} {e : ℕ} (he : orderOf χ = e)
    {f : F[X]} (hf : ¬ ∃ g : K[X], f.map (algebraMap F K) = g ^ e) :
    ‖∑ x : F, χ (f.eval x)‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  obtain ⟨he_ge2, _, hf_ne, hf_deg⟩ := two_le_and_one_le_natDegree_of_not_exists_pow he hf
  have he_pos : 0 < e := by omega
  obtain ⟨S, m, hS_mem, hf_fac, hf_deg_sum⟩ := exists_monic_irred_factorization hf_ne
  have hex_ndvd : ∃ π ∈ S, ¬ e ∣ m π := by
    by_contra hall; push Not at hall
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K f.leadingCoeff) he_pos
    refine hf ⟨C b * ∏ π ∈ S, (π.map (algebraMap F K)) ^ (m π / e), ?_⟩
    rw [mul_pow, ← C_pow, hb, ← Finset.prod_pow,
      prod_congr rfl fun π hπ ↦ by rw [← pow_mul, Nat.div_mul_cancel (hall π hπ)]]
    conv_lhs => rw [hf_fac]
    simp [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow]
  set S₁ := S.filter (fun π ↦ ¬ e ∣ m π); set S₀ := S.filter (fun π ↦ e ∣ m π)
  have hS₁_ne : S₁.Nonempty :=
    let ⟨π, hπS, hnd⟩ := hex_ndvd; ⟨π, mem_filter.mpr ⟨hπS, hnd⟩⟩
  have hS₁ : ∀ π ∈ S₁, π.Monic ∧ Irreducible π := fun π hπ ↦
    ⟨(hS_mem π (mem_filter.mp hπ).1).1, (hS_mem π (mem_filter.mp hπ).1).2.1⟩
  set g := Nat.gcd e (S₁.gcd m)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ he_pos
  have hg_e : g ∣ e := Nat.gcd_dvd_left _ _
  have hg_m : ∀ π ∈ S₁, g ∣ m π := fun π hπ ↦
    (Nat.gcd_dvd_right e (S₁.gcd m)).trans (Finset.gcd_dvd hπ)
  set d := e / g; set η : MulChar F ℂ := χ ^ g
  have hη_ord : orderOf η = d := by rw [orderOf_pow_of_dvd hg_pos.ne' (he.symm ▸ hg_e), he]
  have hd_ge2 : 2 ≤ d := by
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd he_pos hg_e) hg_pos
    have hd_ne1 : d ≠ 1 := fun h1 ↦ by
      obtain ⟨π, hπ⟩ := hS₁_ne; have hmul := Nat.mul_div_cancel' hg_e
      rw [show e / g = 1 from h1, mul_one] at hmul; exact (mem_filter.mp hπ).2 (hmul ▸ hg_m π hπ)
    omega
  let c : F[X] → ℕ := fun π ↦ m π / g
  have hc_mul : ∀ π ∈ S₁, g * c π = m π := fun π hπ ↦ Nat.mul_div_cancel' (hg_m π hπ)
  have hc_pos : ∀ π ∈ S₁, 1 ≤ c π := fun π hπ ↦
    Nat.div_pos (Nat.le_of_dvd (hS_mem π (mem_filter.mp hπ).1).2.2 (hg_m π hπ)) hg_pos
  have hnot_all : ∀ p : ℕ, p.Prime → p ∣ orderOf η → ∃ π ∈ S₁, ¬ p ∣ c π := fun p hp hpd ↦ by
    by_contra hall; push Not at hall
    have hgp_e : g * p ∣ e := by
      rw [hη_ord] at hpd
      exact (Nat.mul_dvd_mul_left g hpd).trans ⟨1, by rw [mul_one, Nat.mul_div_cancel' hg_e]⟩
    have hgp_g : g * p ∣ g := Nat.dvd_gcd hgp_e (Finset.dvd_gcd fun π hπ ↦ by
      rw [← hc_mul π hπ]; exact Nat.mul_dvd_mul_left g (hall π hπ))
    exact hp.not_dvd_one ((Nat.mul_dvd_mul_iff_left hg_pos).mp (by rwa [mul_one]))
  set f₂ : F[X] := ∏ π ∈ S₁, π ^ c π
  set f₁ : F[X] := ∏ π ∈ S₁, π ^ m π; set f₀ : F[X] := ∏ π ∈ S₀, π ^ m π
  set R₁ : F[X] := ∏ π ∈ S₁, π; set R₀ : F[X] := ∏ π ∈ S₀, π
  have hR₀_mon : R₀.Monic := monic_prod_of_monic S₀ _ fun π hπ ↦ (hS_mem π (mem_filter.mp hπ).1).1
  have hf_split : f = C f.leadingCoeff * f₁ * f₀ := by
    conv_lhs => rw [hf_fac]
    rw [← prod_filter_mul_prod_filter_not S (fun π ↦ ¬ e ∣ m π), ← mul_assoc]
    simp only [not_not]; rfl
  have hη_f₂ : ∀ x : F, η (f₂.eval x) = χ (f₁.eval x) := fun x ↦ by
    rw [MulChar.pow_apply' χ hg_pos.ne', ← map_pow, ← eval_pow, ← Finset.prod_pow]
    congr 2; exact prod_congr rfl fun π hπ ↦ by rw [← pow_mul, mul_comm (c π) g, hc_mul π hπ]
  have hcore := norm_sum_mulChar_prod_pow_le (hη_ord ▸ hd_ge2) hS₁_ne hS₁ hc_pos hnot_all
  have hsum_decomp : (∑ x : F, χ (f.eval x)) =
      χ f.leadingCoeff * (∑ x : F, η (f₂.eval x)) +
        ∑ x : F, χ f.leadingCoeff * η (f₂.eval x) * (χ (f₀.eval x) - 1) := by
    rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun x _ ↦ ?_
    conv_lhs => rw [hf_split]
    rw [eval_mul, eval_mul, eval_C, map_mul, map_mul, ← hη_f₂ x]; ring
  have herr_le : ‖∑ x : F, χ f.leadingCoeff * η (f₂.eval x) * (χ (f₀.eval x) - 1)‖ ≤
      (R₀.natDegree : ℝ) := by
    have hpt : ∀ x : F, ‖χ f.leadingCoeff * η (f₂.eval x) * (χ (f₀.eval x) - 1)‖ ≤
        if R₀.eval x = 0 then 1 else 0 := fun x ↦ by
      by_cases hx0 : R₀.eval x = 0
      · rw [ite_eq_left hx0]; rw [eval_prod, prod_eq_zero_iff] at hx0
        obtain ⟨π, hπ, hπx⟩ := hx0
        have hf₀_x : f₀.eval x = 0 := by
          rw [eval_prod]; exact prod_eq_zero hπ (by
            rw [eval_pow, hπx, zero_pow (by have := (hS_mem π (mem_filter.mp hπ).1).2.2; omega)])
        rw [hf₀_x, MulChar.map_zero, zero_sub, norm_mul, norm_mul, norm_neg, norm_one, mul_one]
        simpa using mul_le_mul (norm_mulChar_le_one χ _) (norm_mulChar_le_one η _)
          (norm_nonneg _) zero_le_one
      · rw [ite_eq_right hx0]
        have hf₀_one : χ (f₀.eval x) = 1 := by
          rw [eval_prod, map_prod]; refine prod_eq_one fun π hπ ↦ ?_
          have hπ_ne : π.eval x ≠ 0 := fun h0 ↦ hx0 (by rw [eval_prod]; exact prod_eq_zero hπ h0)
          obtain ⟨k, hk⟩ := (mem_filter.mp hπ).2
          have hpow1 : χ ^ e = 1 := he ▸ pow_orderOf_eq_one χ
          rw [eval_pow, hk, pow_mul, map_pow, map_pow, ← MulChar.pow_apply' χ he_pos.ne',
            hpow1, MulChar.one_apply (isUnit_iff_ne_zero.mpr hπ_ne), one_pow]
        rw [hf₀_one, sub_self, mul_zero, norm_zero]
    calc ‖∑ x : F, χ f.leadingCoeff * η (f₂.eval x) * (χ (f₀.eval x) - 1)‖
        ≤ ∑ x : F, if R₀.eval x = 0 then (1 : ℝ) else 0 :=
          (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ hpt x)
      _ = ((univ.filter fun x : F ↦ R₀.eval x = 0).card : ℝ) := by simp
      _ ≤ (R₀.natDegree : ℝ) := by
          exact_mod_cast (card_le_card fun x hx ↦ by
            rw [Multiset.mem_toFinset, mem_roots hR₀_mon.ne_zero]; exact (mem_filter.mp hx).2).trans
            ((Multiset.toFinset_card_le _).trans (card_roots' R₀))
  have hdeg_R₁_pos : 1 ≤ R₁.natDegree := by
    obtain ⟨π₀, hπ₀⟩ := hS₁_ne
    rw [natDegree_prod_of_monic S₁ _ fun π hπ ↦ (hS₁ π hπ).1]
    exact lt_of_lt_of_le
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS₁ π₀ hπ₀).2))
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) hπ₀)
  have hdeg_sum : R₁.natDegree + R₀.natDegree ≤ f.natDegree := by
    rw [hf_deg_sum, ← sum_filter_add_sum_filter_not S (fun π ↦ ¬ e ∣ m π)]; simp only [not_not]
    rw [natDegree_prod_of_monic S₁ _ fun π hπ ↦ (hS₁ π hπ).1,
      natDegree_prod_of_monic S₀ _ fun π hπ ↦ (hS_mem π (mem_filter.mp hπ).1).1]
    exact add_le_add
      (sum_le_sum fun π hπ ↦ Nat.le_mul_of_pos_left _ (hS_mem π (mem_filter.mp hπ).1).2.2)
      (sum_le_sum fun π hπ ↦ Nat.le_mul_of_pos_left _ (hS_mem π (mem_filter.mp hπ).1).2.2)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))
  rw [hsum_decomp, show ((f.natDegree : ℝ) - 1) = ((f.natDegree - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub hf_deg]; simp]
  calc ‖χ f.leadingCoeff * (∑ x : F, η (f₂.eval x)) +
          ∑ x : F, χ f.leadingCoeff * η (f₂.eval x) * (χ (f₀.eval x) - 1)‖
      ≤ ‖χ f.leadingCoeff‖ * ‖∑ x : F, η (f₂.eval x)‖ +
          ‖∑ x : F, χ f.leadingCoeff * η (f₂.eval x) * (χ (f₀.eval x) - 1)‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 1 * (((R₁.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F)) + (R₀.natDegree : ℝ) :=
        add_le_add (mul_le_mul (norm_mulChar_le_one χ _) hcore (norm_nonneg _) zero_le_one) herr_le
    _ ≤ ((R₁.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) +
          (R₀.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
        rw [one_mul]; gcongr; simpa using mul_le_mul_of_nonneg_left hsqrt_ge1 (Nat.cast_nonneg _)
    _ = (((R₁.natDegree - 1) + R₀.natDegree : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
        push_cast; ring
    _ ≤ ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (R₁.natDegree - 1) +
          R₀.natDegree ≤ f.natDegree - 1)) (Real.sqrt_nonneg _)

/-- **Weil's multiplicative character sum bound over any algebraically closed extension**: if
$f \in F[X]$ is not an `orderOf χ`-th power in $K[X]$ for an algebraically closed extension $K / F$,
then $\bigl\|\sum_{x \in F} \chi(f(x))\bigr\| \le (\deg f - 1)\sqrt{|F|}$. -/
theorem norm_sum_mulChar_eval_le_of_isAlgClosed {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] [IsAlgClosed K] {χ : MulChar F ℂ} {f : F[X]}
    (hf : ¬ ∃ g : K[X], f.map (algebraMap F K) = g ^ orderOf χ) :
    ‖∑ x : F, χ (f.eval x)‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) :=
  norm_sum_mulChar_eval_le_of_orderOf_eq_isAlgClosed rfl hf

/-- **Weil's multiplicative character sum bound (explicit character order $e$)**: if
$\mathrm{orderOf}(\chi) = e$ and $f \in F[X]$ is not an $e$-th power in $(\overline{F})[X]$, then
$\bigl\|\sum_{x \in F} \chi(f(x))\bigr\| \le (\deg f - 1)\sqrt{|F|}$. -/
theorem norm_sum_mulChar_eval_le_of_orderOf_eq {F : Type*} [Field F] [Fintype F]
    {χ : MulChar F ℂ} {e : ℕ} (he : orderOf χ = e) {f : F[X]}
    (hf : ¬ ∃ g : (AlgebraicClosure F)[X],
      f.map (algebraMap F (AlgebraicClosure F)) = g ^ e) :
    ‖∑ x : F, χ (f.eval x)‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) :=
  norm_sum_mulChar_eval_le_of_orderOf_eq_isAlgClosed he hf

/-- **Weil's multiplicative character sum bound**: if $f \in F[X]$ is not an `orderOf χ`-th power
in $(\overline{F})[X]$, then
$\bigl\|\sum_{x \in F} \chi(f(x))\bigr\| \le (\deg f - 1)\sqrt{|F|}$. -/
theorem norm_sum_mulChar_eval_le {F : Type*} [Field F] [Fintype F]
    {χ : MulChar F ℂ} {f : F[X]}
    (hf : ¬ ∃ g : (AlgebraicClosure F)[X],
      f.map (algebraMap F (AlgebraicClosure F)) = g ^ orderOf χ) :
    ‖∑ x : F, χ (f.eval x)‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) :=
  norm_sum_mulChar_eval_le_of_orderOf_eq rfl hf

/-- Natural-subtraction form of `ExponentialSum.norm_sum_mulChar_eval_le`: since `hf` implies
$1 \le \deg f$, `((f.natDegree - 1 : ℕ) : ℝ)` coincides with `(f.natDegree : ℝ) - 1`. -/
theorem norm_sum_mulChar_eval_le_natSub {F : Type*} [Field F] [Fintype F]
    {χ : MulChar F ℂ} {f : F[X]}
    (hf : ¬ ∃ g : (AlgebraicClosure F)[X],
      f.map (algebraMap F (AlgebraicClosure F)) = g ^ orderOf χ) :
    ‖∑ x : F, χ (f.eval x)‖ ≤ ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  have hf_deg := (two_le_and_one_le_natDegree_of_not_exists_pow rfl hf).2.2.2
  rw [Nat.cast_sub hf_deg, Nat.cast_one]; exact norm_sum_mulChar_eval_le hf

end GeneralWeilBound

end ExponentialSum

/-! ### 4. Real-valued `quadraticChar` specialization and sharpness witnesses -/

namespace FiniteField

section QuadraticCharBound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over a finite field $F$ of odd characteristic (`ringChar F ≠ 2`), the quadratic character
`quadraticChar F` has exact multiplicative order $2$. -/
theorem orderOf_quadraticChar (hchar : ringChar F ≠ 2) : orderOf (quadraticChar F) = 2 := by
  have hdvd : orderOf (quadraticChar F) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (quadraticChar_isQuadratic F).sq_eq_one
  have := Nat.pos_of_dvd_of_pos hdvd two_pos; have := Nat.le_of_dvd two_pos hdvd
  have := orderOf_eq_one_iff.not.mpr (quadraticChar_ne_one hchar); omega

/-- **Weil's quadratic character polynomial sum bound (`ℝ`-cast form)**: for a finite field $F$
with `ringChar F ≠ 2` and $f \in F[X]$ not a square in $(\overline{F})[X]$,
$\bigl|\sum_{x \in F} \chi_2(f(x))\bigr| \le (\deg f - 1)\sqrt{|F|}$. -/
theorem abs_sum_quadraticChar_eval_le (hchar : ringChar F ≠ 2) {f : F[X]}
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F)))) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  let χ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ_ne : χ ≠ 1 := by
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar
    intro h1; have hev := DFunLike.congr_fun h1 (u : F)
    rw [MulChar.ringHomComp_apply, hu, MulChar.one_apply u.isUnit] at hev; norm_num at hev
  have hχ_ord : orderOf χ = 2 := by
    have hdvd : orderOf χ ∣ 2 :=
      orderOf_dvd_of_pow_eq_one ((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)).sq_eq_one
    have := Nat.pos_of_dvd_of_pos hdvd two_pos; have := Nat.le_of_dvd two_pos hdvd
    have := orderOf_eq_one_iff.not.mpr hχ_ne; omega
  have hf_pow : ¬ ∃ g : (AlgebraicClosure F)[X],
      f.map (algebraMap F (AlgebraicClosure F)) = g ^ orderOf χ := by
    rw [hχ_ord]; rintro ⟨g, hg⟩; exact hf ⟨g, by rwa [sq] at hg⟩
  have hcast : (∑ x : F, χ (f.eval x)) =
      ((∑ x : F, (quadraticChar F (f.eval x) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hcast]
  exact ExponentialSum.norm_sum_mulChar_eval_le_natSub hf_pow

/-- Real-subtraction variant of `FiniteField.abs_sum_quadraticChar_eval_le` with
`((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F)`. -/
theorem abs_sum_quadraticChar_eval_le_sub_one (hchar : ringChar F ≠ 2) {f : F[X]}
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F)))) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  have hf_deg : 1 ≤ f.natDegree := by
    by_contra hlt; have hd0 : f.natDegree = 0 := by omega
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap F (AlgebraicClosure F) (f.coeff 0)) two_pos
    exact hf ⟨C b, by rw [eq_C_of_natDegree_eq_zero hd0, map_C, ← C_mul, ← sq, hb]⟩
  rw [← Nat.cast_one, ← Nat.cast_sub hf_deg]
  exact abs_sum_quadraticChar_eval_le hchar hf

end QuadraticCharBound

section SharpnessWitnesses

/-- **Non-vacuity witness over `ZMod 3` (`f = X ^ 3 - X + 1`)**: $X^3 - X + 1$ is not a square in
$(\overline{\mathbb{F}_3})[X]$, its quadratic character sum over $\mathbb{Z}/3\mathbb{Z}$ equals
$3$, and $3 \le (3 - 1)\sqrt{3}$. -/
theorem abs_sum_quadraticChar_cubic_zmod_three :
    let f : (ZMod 3)[X] := X ^ 3 - X + 1
    ringChar (ZMod 3) ≠ 2 ∧
      ¬ IsSquare (f.map (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3)))) ∧
      |∑ x : ZMod 3, (quadraticChar (ZMod 3) (f.eval x) : ℝ)| = 3 ∧
      |∑ x : ZMod 3, (quadraticChar (ZMod 3) (f.eval x) : ℝ)| ≤
        ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card (ZMod 3)) := by
  intro f
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  set fK := f.map (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3)))
  have hfK_deg : fK.natDegree = 3 := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      dsimp [fK, f]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
        Polynomial.map_one, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
      split_ifs <;> first | omega | simp)
    (by
      dsimp [fK, f]
      simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
        Polynomial.map_one, coeff_X_pow, coeff_X, coeff_one])
  have hnsq : ¬ IsSquare fK := fun ⟨g, hg⟩ ↦ by
    have hg0 : g ≠ 0 := fun h0 ↦ by rw [hg, h0, mul_zero, natDegree_zero] at hfK_deg; omega
    have hd := congrArg natDegree hg; rw [hfK_deg, natDegree_mul hg0 hg0] at hd; omega
  have hsum_int : (∑ x : ZMod 3, quadraticChar (ZMod 3) (x ^ 3 - x + 1)) = 3 := by decide
  have habs : |∑ x : ZMod 3, (quadraticChar (ZMod 3) (f.eval x) : ℝ)| = 3 := by
    have hrew : (∑ x : ZMod 3, (quadraticChar (ZMod 3) (f.eval x) : ℝ)) =
        ((∑ x : ZMod 3, quadraticChar (ZMod 3) (x ^ 3 - x + 1) : ℤ) : ℝ) := by
      push_cast; exact sum_congr rfl fun x _ ↦ by dsimp [f]; simp
    rw [hrew, hsum_int]; norm_num
  exact ⟨hchar, hnsq, habs, abs_sum_quadraticChar_eval_le hchar hnsq⟩

/-- **Sharpness counterexample (`f = X ^ 2 : (ZMod 3)[X]`)**: when $f$ is a square in
$(\mathbb{Z}/3\mathbb{Z})[X]$, the quadratic character sum has absolute value $2 > (2 - 1)\sqrt{3}$,
violating Weil's bound. -/
theorem abs_sum_quadraticChar_X_sq_zmod_three :
    let f : (ZMod 3)[X] := X ^ 2
    IsSquare f ∧
      |∑ x : ZMod 3, (quadraticChar (ZMod 3) (f.eval x) : ℝ)| = 2 ∧
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card (ZMod 3)) <
        |∑ x : ZMod 3, (quadraticChar (ZMod 3) (f.eval x) : ℝ)| := by
  intro f
  have hsum_int : (∑ x : ZMod 3, quadraticChar (ZMod 3) (x ^ 2)) = 2 := by decide
  have habs : |∑ x : ZMod 3, (quadraticChar (ZMod 3) (f.eval x) : ℝ)| = 2 := by
    have hrew : (∑ x : ZMod 3, (quadraticChar (ZMod 3) (f.eval x) : ℝ)) =
        ((∑ x : ZMod 3, quadraticChar (ZMod 3) (x ^ 2) : ℤ) : ℝ) := by
      push_cast; exact sum_congr rfl fun x _ ↦ by dsimp [f]; simp
    rw [hrew, hsum_int]; norm_num
  refine ⟨⟨X, by dsimp [f]; rw [sq]⟩, habs, ?_⟩
  rw [habs, show f.natDegree = 2 from natDegree_X_pow 2, ZMod.card 3]; norm_num
  calc Real.sqrt 3 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- **Necessity of testing $e$-th powers over `AlgebraicClosure F` rather than `F[X]`**:
$f = 2 X^2 \in (\mathbb{Z}/3\mathbb{Z})[X]$ is *not* a square in $(\mathbb{Z}/3\mathbb{Z})[X]$
(since $2$ is a non-square mod $3$), yet *is* a square in $(\overline{\mathbb{F}_3})[X]$, and its
quadratic character sum has absolute value $2 > (2 - 1)\sqrt{3}$. -/
theorem abs_sum_quadraticChar_two_mul_X_sq_zmod_three :
    let f : (ZMod 3)[X] := C 2 * X ^ 2
    ¬ IsSquare f ∧
      IsSquare (f.map (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3)))) ∧
      |∑ x : ZMod 3, (quadraticChar (ZMod 3) (f.eval x) : ℝ)| = 2 ∧
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card (ZMod 3)) <
        |∑ x : ZMod 3, (quadraticChar (ZMod 3) (f.eval x) : ℝ)| := by
  intro f
  have h2_nsq : ¬ IsSquare (2 : ZMod 3) := by decide
  have hnsq_F : ¬ IsSquare f := fun ⟨g, hg⟩ ↦ h2_nsq ⟨g.leadingCoeff, by
    have hlc := congrArg leadingCoeff hg
    rwa [show f.leadingCoeff = 2 by simp [f], leadingCoeff_mul] at hlc⟩
  have hsq_bar : IsSquare (f.map (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3)))) := by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3)) 2) two_pos
    refine ⟨C b * X, ?_⟩
    simp only [f, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
    rw [show (C b * X) * (C b * X) = C (b ^ 2) * X ^ 2 by rw [sq, C_mul]; ring, hb]
  have hsum_int : (∑ x : ZMod 3, quadraticChar (ZMod 3) (2 * x ^ 2)) = -2 := by decide
  have habs : |∑ x : ZMod 3, (quadraticChar (ZMod 3) (f.eval x) : ℝ)| = 2 := by
    have hrew : (∑ x : ZMod 3, (quadraticChar (ZMod 3) (f.eval x) : ℝ)) =
        ((∑ x : ZMod 3, quadraticChar (ZMod 3) (2 * x ^ 2) : ℤ) : ℝ) := by
      push_cast; exact sum_congr rfl fun x _ ↦ by dsimp [f]; simp
    rw [hrew, hsum_int]; norm_num
  have h2_ne : (2 : ZMod 3) ≠ 0 := by decide
  refine ⟨hnsq_F, hsq_bar, habs, ?_⟩
  rw [habs, show f.natDegree = 2 by rw [natDegree_C_mul h2_ne, natDegree_X_pow], ZMod.card 3]
  norm_num
  calc Real.sqrt 3 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)

end SharpnessWitnesses

end FiniteField
