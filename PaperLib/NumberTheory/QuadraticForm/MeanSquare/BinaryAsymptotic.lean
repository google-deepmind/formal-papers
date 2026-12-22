module

public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Defs
public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.AmbiguousCount
public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.Defs
public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.RankinConvolution
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumberTheory.QuadraticForm.GaussComposition
import PaperLib.NumberTheory.QuadraticForm.MeanSquare.ConductorDescent
import PaperLib.NumberTheory.QuadraticForm.MeanSquare.EllipseLattice
import PaperLib.NumberTheory.QuadraticForm.MeanSquare.IdealReprBijection
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.PicEquivalence

/-!
# Unconditional Binary Mean-Square Asymptotic (W. Müller's Theorem for `m = 2`)

This module proves W. Müller's binary mean-square asymptotic theorem unconditionally under standard
Lean axioms, combining class-wise ellipse lattice-point counting, Picard-character orthogonality,
the global Rankin–Selberg convolution identity, hyperbola asymptotics, and prime-by-prime conductor
descent.

## Main declarations

* `ModularForm.isBigO_summatory_picCharCoeff_one_sub`: linear-plus-`O(√x)` summatory asymptotic
  for the trivial Picard-character ideal-norm arithmetic function `picCharCoeff (-q) hq4 1`.
* `ModularForm.isBigO_summatory_picCharCoeff_of_ne_one`: `O(√x)` cancellation bound for the
  summatory function of `picCharCoeff (-q) hq4 χ` whenever `χ ≠ 1`.
* `ModularForm.isBigO_sum_reprCount_sq_coprime_conductor`: coprime-to-conductor mean-square
  asymptotic `∑_{1 ≤ n ≤ x, gcd(n, c) = 1} r_f(n)^2 = mullerPartialConst q M * x * log x + O(x)`.
* `ModularForm.isBigO_sum_reprCount_sq_coprime_partial`: partial-coprime mean-square asymptotic
  for every nonzero `M` with `M.primeFactors ⊆ (-q).conductorPart.primeFactors`, proved by
  induction on `q` and the missing conductor primes.
* `ModularForm.isBigO_sum_gramReprCount_sq_binary`: unconditional proof of W. Müller's binary
  mean-square theorem (`m = 2`) for every primitive even positive-definite symmetric integer Gram
  matrix `Q : Matrix (Fin 2) (Fin 2) ℤ`.

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

public section

open Finset Filter Asymptotics NumberField IsDedekindDomain
open TauCeti.BinaryQuadraticForm TauCeti.QuadraticOrder TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace ModularForm

open TauCeti

/-! ### Part 1: Class-Wise Ideal Counts and Character-Weighted Summatory Bounds -/

private noncomputable def idealCountInClass (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (g : Pic (numberFieldOrder D hD)) (n : ℕ) : ℕ :=
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let O := numberFieldOrder D hD
  #(@Finset.filter _ (fun J : (Ideal (𝓞 K))⁰ ↦
      ∃ hJ : (J : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus,
        O.picClass ⟨(J : Ideal (𝓞 K)), hJ⟩ = g)
    (Classical.decPred _) (Ideal.absNormFiber (𝓞 K) n))

private theorem idealCountInClass_eq_zero_of_not_coprime {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (g : Pic (numberFieldOrder D hD)) {n : ℕ}
    (hcop : ¬ n.Coprime D.conductorPart) :
    idealCountInClass D hD g n = 0 := by
  dsimp only [idealCountInClass]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro J hJ
  obtain ⟨hJf, hJmem, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hJ
  have hnorm : Ideal.absNorm (J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) = n :=
    Ideal.mem_absNormFiber.mp hJf
  have hcop' : n.Coprime D.conductorPart := by
    rw [← hnorm]
    exact (mem_integralIdealsPrimeTo_conductorModulus_iff_coprime hD J).mp hJmem
  exact hcop hcop'

private theorem prime_dvd_finset_prod_id {q : ℕ} (hq : q.Prime) {s : Finset ℕ}
    (h : q ∣ ∏ p ∈ s, p) : ∃ p ∈ s, q ∣ p := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty] at h; exact absurd h hq.not_dvd_one
  | cons a s ha ih =>
    rw [Finset.prod_cons] at h
    rcases hq.dvd_mul.mp h with hqa | hqs
    · exact ⟨a, Finset.mem_cons_self a s, hqa⟩
    · obtain ⟨p, hp, hqp⟩ := ih hqs
      exact ⟨p, Finset.mem_cons_of_mem hp, hqp⟩

private theorem squarefree_prod_primeFactors (c : ℕ) :
    Squarefree (∏ p ∈ c.primeFactors, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq2
  have hq_dvd : q ∣ ∏ p ∈ c.primeFactors, p := dvd_trans (dvd_mul_right q q) hq2
  obtain ⟨p, hp, hqp_dvd⟩ := prime_dvd_finset_prod_id hq hq_dvd
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp_dvd
  subst heq
  have hsplit : ∏ r ∈ c.primeFactors, r = q * ∏ r ∈ c.primeFactors.erase q, r :=
    (Finset.mul_prod_erase c.primeFactors id hp).symm
  rw [hsplit] at hq2
  have hq_dvd_rest : q ∣ ∏ r ∈ c.primeFactors.erase q, r :=
    (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2
  obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod_id hq hq_dvd_rest
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
  exact (Finset.ne_of_mem_erase hr) ((Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr).symm

private theorem primeFactors_prod_primeFactors (c : ℕ) :
    (∏ p ∈ c.primeFactors, p).primeFactors = c.primeFactors := by
  have hpos : ∀ p ∈ c.primeFactors, p ≠ 0 := fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod0 : ∏ p ∈ c.primeFactors, p ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod_id hq hdvd
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hp)).mp hqp
    exact heq ▸ hp
  · intro hq
    exact ⟨Nat.prime_of_mem_primeFactors hq, Finset.dvd_prod_of_mem _ hq, hprod0⟩

private theorem coprime_iff_of_primeFactors_eq {a b n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hpf : a.primeFactors = b.primeFactors) : n.Coprime a ↔ n.Coprime b := by
  have h : ∀ {u v : ℕ}, u ≠ 0 → v ≠ 0 → u.primeFactors ⊆ v.primeFactors →
      n.Coprime v → n.Coprime u := by
    intro u v hu hv hsub hcop
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpn : p ∣ n := dvd_trans hpdvd (Nat.gcd_dvd_left n u)
    have hpu : p ∣ u := dvd_trans hpdvd (Nat.gcd_dvd_right n u)
    have hpv : p ∣ v :=
      Nat.dvd_of_mem_primeFactors (hsub (Nat.mem_primeFactors.mpr ⟨hp, hpu, hu⟩))
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn hpv)
  exact ⟨h hb ha hpf.symm.subset, h ha hb hpf.subset⟩

private theorem isBigO_sum_idealCountInClass_sub {q : ℕ} [NeZero q]
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1) [Fact (¬ IsSquare (-(q : ℤ)))]
    (g : Pic (numberFieldOrder (-(q : ℤ)) hq4)) :
    let D : ℤ := -(q : ℤ)
    let γ : ℝ :=
      (1 / (orderUnitCount D : ℝ)) *
        (∏ p ∈ D.conductorPart.primeFactors, (1 - 1 / (p : ℝ))) *
        (2 * Real.pi / Real.sqrt (q : ℝ))
    (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (idealCountInClass D hq4 g n : ℝ)) - γ * x)
      =O[Filter.atTop] Real.sqrt := by
  set D : ℤ := -(q : ℤ)
  set c : ℕ := D.conductorPart
  set γ : ℝ :=
    (1 / (orderUnitCount D : ℝ)) *
      (∏ p ∈ c.primeFactors, (1 - 1 / (p : ℝ))) *
      (2 * Real.pi / Real.sqrt (q : ℝ))
  have hD0 : D ≠ 0 := by have := NeZero.pos q; omega
  have hDneg : D < 0 := by have := NeZero.pos q; omega
  have hc0 : c ≠ 0 := Int.conductorPart_ne_zero (Int.isQuadraticDiscr_iff.mpr hq4) hD0
  obtain ⟨cls, hcls⟩ := posDefProperClassToPic_surjective q hq4 g⁻¹
  refine Quotient.inductionOn cls (fun fsub hcls ↦ ?_) hcls
  set f : TauCeti.BinaryQuadraticForm ℤ := fsub.val
  have hpos : f ∈ posDef q := fsub.property.1
  have hprimMem : f ∈ primitiveForms D := fsub.property.2
  have hfD : f.discrim = D := (mem_posDef.mp hpos).1
  have ha : 0 < f.a := (mem_posDef.mp hpos).2
  have hprim : f.IsPrimitive := (mem_primitiveForms D f).mp hprimMem |>.2
  have hpic_f : picClass D hq4 ⟨f, (mem_primitiveForms D f).mpr ⟨hfD, hprim⟩⟩ = g⁻¹ := by
    rw [← posDefProperClassToPic_mk q hq4 fsub]
    exact hcls
  set Mc : ℕ := ∏ p ∈ c.primeFactors, p
  have hMc0 : Mc ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have : NeZero Mc := ⟨hMc0⟩
  have hMc_sf : Squarefree Mc := squarefree_prod_primeFactors c
  have hMc_pf : Mc.primeFactors = c.primeFactors := primeFactors_prod_primeFactors c
  have hcop_iff : ∀ n : ℕ, n.Coprime c ↔ n.Coprime Mc :=
    fun n ↦ coprime_iff_of_primeFactors_eq hc0 hMc0 hMc_pf.symm
  have hcond : ∀ p ∈ Mc.primeFactors,
      (p : ℤ) ^ 2 ∣ f.discrim ∧
        ((f.discrim / (p : ℤ) ^ 2) % 4 = 0 ∨ (f.discrim / (p : ℤ) ^ 2) % 4 = 1) := by
    intro p hp
    have hpc : p ∣ f.discrim.conductorPart := by
      rw [hfD]
      exact Nat.dvd_of_mem_primeFactors (hMc_pf ▸ hp)
    exact sq_dvd_discrim_and_ediv_emod_four_of_dvd_conductorPart (hfD ▸ hD0) hpc
  have hcard_zmod := card_zmod_coprime_eval_of_dvd_conductor hprim hMc_sf hcond
  have hdensity :
      ((#{v : ZMod Mc × ZMod Mc | Nat.Coprime (f.eval v.1.val v.2.val).natAbs Mc} : ℝ) /
        (Mc : ℝ) ^ 2) = ∏ p ∈ c.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [hcard_zmod, hMc_pf]
    have hMc_cast : (Mc : ℝ) = ∏ p ∈ c.primeFactors, (p : ℝ) := by
      simp only [Mc, Nat.cast_prod]
    rw [hMc_cast, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hp1 : 1 ≤ p := hp_prime.one_le
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
    field_simp [hp_ne]
  have hsum_eq : ∀ x : ℝ,
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime Mc), (f.reprCount n : ℝ)) =
        (orderUnitCount D : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (idealCountInClass D hq4 g n : ℝ) := by
    intro x
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    split_ifs with hcop
    · have hcop_c : n.Coprime c := (hcop_iff n).mpr hcop
      have hrep := reprCount_eq_orderUnitCount_mul_card_ideals hq4 ha hfD hprim hn1 hcop_c
      have hinv : (picClass D hq4 ⟨f, (mem_primitiveForms D f).mpr ⟨hfD, hprim⟩⟩)⁻¹ = g := by
        rw [hpic_f, inv_inv]
      have hcount :
          #(@Finset.filter _ (fun J : (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))⁰ ↦
            ∃ hJ : (J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) ∈
              integralIdealsPrimeTo (numberFieldOrder D hq4).conductorModulus,
              (numberFieldOrder D hq4).picClass ⟨(J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
                hJ⟩ = (picClass D hq4 ⟨f, (mem_primitiveForms D f).mpr ⟨hfD, hprim⟩⟩)⁻¹)
            (Classical.decPred _)
            (Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) n)) =
            idealCountInClass D hq4 g n := by
        dsimp only [idealCountInClass]
        congr 1
        refine @Finset.filter_congr _ _ _ (Classical.decPred _) (Classical.decPred _) _ fun J _ ↦ ?_
        simp only [hinv]
      rw [hrep, hcount, Nat.cast_mul]
    · have hncop_c : ¬ n.Coprime c := fun h ↦ hcop ((hcop_iff n).mp h)
      rw [idealCountInClass_eq_zero_of_not_coprime hq4 g hncop_c]
      simp
  have hell := isBigO_sum_reprCount_coprime_sub ha (hfD ▸ hDneg) (M := Mc)
  have hw_pos : (0 : ℝ) < (orderUnitCount D : ℝ) := by
    have : 2 ≤ orderUnitCount D := two_le_orderUnitCount D
    positivity
  have hscaled := hell.const_mul_left (1 / (orderUnitCount D : ℝ))
  refine hscaled.congr (fun x ↦ ?_) (fun _ ↦ rfl)
  rw [hsum_eq x, hdensity, hfD, neg_neg, Int.cast_natCast]
  have hw_ne : (orderUnitCount D : ℝ) ≠ 0 := hw_pos.ne'
  dsimp only [D, c] at hw_ne ⊢
  field_simp [hw_ne]

private theorem picCharCoeff_eq_sum_idealCountInClass {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] [Fintype (Pic (numberFieldOrder D hD))]
    (χ : Pic (numberFieldOrder D hD) →* ℂˣ) (n : ℕ) :
    picCharCoeff D hD χ n =
      ∑ g : Pic (numberFieldOrder D hD),
        ((χ g : ℂˣ) : ℂ) * (idealCountInClass D hD g n : ℂ) := by
  classical
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let O := numberFieldOrder D hD
  rw [picCharCoeff_apply]
  have hrhs : ∀ g : Pic O,
      ((χ g : ℂˣ) : ℂ) * (idealCountInClass D hD g n : ℂ) =
        ∑ J ∈ (Ideal.absNormFiber (𝓞 K) n).filter (fun J : (Ideal (𝓞 K))⁰ ↦
          ∃ hJ : (J : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus,
            O.picClass ⟨(J : Ideal (𝓞 K)), hJ⟩ = g),
          @dite ℂ ((J : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus)
            (Classical.dec _) (fun hJ ↦ ((χ (O.picClass ⟨(J : Ideal (𝓞 K)), hJ⟩) : ℂˣ) : ℂ))
            (fun _ ↦ 0) := by
    intro g
    have hcard :
        (idealCountInClass D hD g n : ℂ) =
          (#((Ideal.absNormFiber (𝓞 K) n).filter (fun J : (Ideal (𝓞 K))⁰ ↦
            ∃ hJ : (J : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus,
              O.picClass ⟨(J : Ideal (𝓞 K)), hJ⟩ = g)) : ℂ) := by
      dsimp only [idealCountInClass]
      congr 2
      ext J
      simp only [Finset.mem_filter]
      rfl
    rw [hcard, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    obtain ⟨hJmem, hJg⟩ := (Finset.mem_filter.mp hJ).2
    rw [dite_eq_left_of_eq_true (eq_true hJmem), hJg]
  rw [Finset.sum_congr rfl fun g _ ↦ hrhs g]
  rw [← Finset.sum_biUnion]
  · refine (Finset.sum_subset ?_ ?_).symm
    · intro J hJ
      obtain ⟨g, _, hJg⟩ := Finset.mem_biUnion.mp hJ
      exact (Finset.mem_filter.mp hJg).1
    · intro J hJ hnot
      split_ifs with hJmem
      · exfalso
        refine hnot (Finset.mem_biUnion.mpr ⟨O.picClass ⟨(J : Ideal (𝓞 K)), hJmem⟩,
          Finset.mem_univ _, Finset.mem_filter.mpr ⟨hJ, hJmem, rfl⟩⟩)
      · rfl
  · intro g₁ _ g₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro J hJ₁ hJ₂
    obtain ⟨h₁, hg₁⟩ := (Finset.mem_filter.mp hJ₁).2
    obtain ⟨h₂, hg₂⟩ := (Finset.mem_filter.mp hJ₂).2
    exact hne (hg₁.symm.trans hg₂)

private theorem isBigO_summatory_picCharCoeff_sub {q : ℕ} [NeZero q]
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1) [Fact (¬ IsSquare (-(q : ℤ)))]
    [Fintype (Pic (numberFieldOrder (-(q : ℤ)) hq4))]
    (χ : Pic (numberFieldOrder (-(q : ℤ)) hq4) →* ℂˣ) :
    let D : ℤ := -(q : ℤ)
    let γ : ℝ :=
      (1 / (orderUnitCount D : ℝ)) *
        (∏ p ∈ D.conductorPart.primeFactors, (1 - 1 / (p : ℝ))) *
        (2 * Real.pi / Real.sqrt (q : ℝ))
    (fun x : ℝ ↦
        PaperLib.ArithmeticFunction.summatory (picCharCoeff D hq4 χ) x -
          (∑ g : Pic (numberFieldOrder D hq4), ((χ g : ℂˣ) : ℂ)) * (γ : ℂ) * (x : ℂ))
      =O[Filter.atTop] Real.sqrt := by
  let D : ℤ := -(q : ℤ)
  let O := numberFieldOrder D hq4
  let γ : ℝ :=
    (1 / (orderUnitCount D : ℝ)) *
      (∏ p ∈ D.conductorPart.primeFactors, (1 - 1 / (p : ℝ))) *
      (2 * Real.pi / Real.sqrt (q : ℝ))
  have hterm : ∀ g : Pic O,
      (fun x : ℝ ↦ ((χ g : ℂˣ) : ℂ) *
        (((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (idealCountInClass D hq4 g n : ℝ)) - γ * x : ℝ) : ℂ))
        =O[Filter.atTop] Real.sqrt := by
    intro g
    have hreal := isBigO_sum_idealCountInClass_sub hq4 g
    have hc : (fun x : ℝ ↦
        (((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (idealCountInClass D hq4 g n : ℝ)) - γ * x : ℝ) : ℂ))
        =O[Filter.atTop] Real.sqrt := by
      rw [Asymptotics.isBigO_iff] at hreal ⊢
      obtain ⟨C, hC⟩ := hreal
      exact ⟨C, hC.mono fun x hx ↦ by simpa only [Complex.norm_real] using hx⟩
    exact hc.const_mul_left ((χ g : ℂˣ) : ℂ)
  have hsum := Asymptotics.IsBigO.sum fun g (_ : g ∈ (Finset.univ : Finset (Pic O))) ↦ hterm g
  refine hsum.congr (fun x ↦ ?_) (fun _ ↦ rfl)
  rw [Finset.sum_apply, PaperLib.ArithmeticFunction.summatory_apply]
  rw [Finset.sum_congr rfl fun n _ ↦ picCharCoeff_eq_sum_idealCountInClass hq4 χ n]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  dsimp only [D, γ]
  push_cast
  ring

/-- Trivial-character summatory asymptotic: `summatory (picCharCoeff (-q) hq4 1) x = α x + O(√x)`
where `α = h * (1 / w) * (∏_{p ∣ c} (1 - 1 / p)) * (2 π / √q)`. -/
theorem isBigO_summatory_picCharCoeff_one_sub {q : ℕ} [NeZero q]
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1) [Fact (¬ IsSquare (-(q : ℤ)))] :
    let D : ℤ := -(q : ℤ)
    let O := TauCeti.QuadraticOrder.numberFieldOrder D hq4
    let α : ℝ :=
      (Nat.card (TauCeti.GlobalNumberFields.Pic O) : ℝ) /
        (TauCeti.BinaryQuadraticForm.orderUnitCount D : ℝ) *
        (∏ p ∈ D.conductorPart.primeFactors, (1 - 1 / (p : ℝ))) *
        (2 * Real.pi / Real.sqrt (q : ℝ))
    (fun x : ℝ ↦
        PaperLib.ArithmeticFunction.summatory (picCharCoeff D hq4 1) x - (α : ℂ) * (x : ℂ))
      =O[Filter.atTop] Real.sqrt := by
  let : Fintype (Pic (numberFieldOrder (-(q : ℤ)) hq4)) := Fintype.ofFinite _
  refine (isBigO_summatory_picCharCoeff_sub hq4 1).congr (fun x ↦ ?_) (fun _ ↦ rfl)
  have hsum_one :
      (∑ g : Pic (numberFieldOrder (-(q : ℤ)) hq4), (((1 : Pic _ →* ℂˣ) g : ℂˣ) : ℂ)) =
        (Nat.card (Pic (numberFieldOrder (-(q : ℤ)) hq4)) : ℂ) := by
    rw [Nat.card_eq_fintype_card]
    simp only [MonoidHom.one_apply, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  rw [hsum_one]
  push_cast
  ring

/-- Non-trivial Picard character summatory cancellation: `summatory (picCharCoeff (-q) hq4 χ) x =
O(√x)` whenever `χ ≠ 1`. -/
theorem isBigO_summatory_picCharCoeff_of_ne_one {q : ℕ} [NeZero q]
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1) [Fact (¬ IsSquare (-(q : ℤ)))]
    {χ : TauCeti.GlobalNumberFields.Pic
      (TauCeti.QuadraticOrder.numberFieldOrder (-(q : ℤ)) hq4) →* ℂˣ}
    (hχ : χ ≠ 1) :
    (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory (picCharCoeff (-(q : ℤ)) hq4 χ) x)
      =O[Filter.atTop] Real.sqrt := by
  let : Fintype (Pic (numberFieldOrder (-(q : ℤ)) hq4)) := Fintype.ofFinite _
  have hsum_zero : (∑ g : Pic (numberFieldOrder (-(q : ℤ)) hq4), ((χ g : ℂˣ) : ℂ)) = 0 := by
    have hex : ∃ g₀, χ g₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hχ (MonoidHom.ext hall)
    obtain ⟨g₀, hg₀⟩ := hex
    have hmul : ((χ g₀ : ℂˣ) : ℂ) *
        (∑ g : Pic (numberFieldOrder (-(q : ℤ)) hq4), ((χ g : ℂˣ) : ℂ)) =
        ∑ g : Pic (numberFieldOrder (-(q : ℤ)) hq4), ((χ g : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (Equiv.mulLeft g₀) (fun _ ↦ by simp only [Finset.mem_univ])
        fun g _ ↦ ?_
      change ((χ g₀ : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ) = ((χ (g₀ * g) : ℂˣ) : ℂ)
      rw [map_mul, Units.val_mul]
    have hsub : (((χ g₀ : ℂˣ) : ℂ) - 1) *
        (∑ g : Pic (numberFieldOrder (-(q : ℤ)) hq4), ((χ g : ℂˣ) : ℂ)) = 0 := by
      linear_combination hmul
    have hne : ((χ g₀ : ℂˣ) : ℂ) - 1 ≠ 0 := by
      intro h0
      exact hg₀ (Units.ext (sub_eq_zero.mp h0))
    exact (mul_eq_zero.mp hsub).resolve_left hne
  refine (isBigO_summatory_picCharCoeff_sub hq4 χ).congr (fun x ↦ ?_) (fun _ ↦ rfl)
  rw [hsum_zero]
  ring

private theorem isBigO_summatory_picTrivialCoeff_sub {q : ℕ} [NeZero q]
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1) [Fact (¬ IsSquare (-(q : ℤ)))] :
    let D : ℤ := -(q : ℤ)
    let O := numberFieldOrder D hq4
    let α : ℝ :=
      (Nat.card (Pic O) : ℝ) / (orderUnitCount D : ℝ) *
        (∏ p ∈ D.conductorPart.primeFactors, (1 - 1 / (p : ℝ))) *
        (2 * Real.pi / Real.sqrt (q : ℝ))
    (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory (picTrivialCoeff D hq4) x - α * x)
      =O[Filter.atTop] Real.sqrt := by
  have hc := isBigO_summatory_picCharCoeff_one_sub hq4
  rw [Asymptotics.isBigO_iff] at hc ⊢
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun x hx ↦ ?_⟩
  have hcast :
      PaperLib.ArithmeticFunction.summatory (picCharCoeff (-(q : ℤ)) hq4 1) x =
        ((PaperLib.ArithmeticFunction.summatory (picTrivialCoeff (-(q : ℤ)) hq4) x : ℝ) : ℂ) := by
    simp only [PaperLib.ArithmeticFunction.summatory_apply, picCharCoeff_one, Complex.ofReal_sum]
  rw [hcast, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real] at hx
  exact hx

/-! ### Part 2: Character Orthogonality and Coprime-to-Conductor Mean Square -/

private theorem card_char_twoTorsion_eq_ambiguous {q : ℕ} [NeZero q]
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1)
    [Fintype (Pic (numberFieldOrder (-(q : ℤ)) hq4) →* ℂˣ)]
    [DecidableEq (Pic (numberFieldOrder (-(q : ℤ)) hq4) →* ℂˣ)] :
    #(Finset.univ.filter
      (fun χ : Pic (numberFieldOrder (-(q : ℤ)) hq4) →* ℂˣ ↦ χ ^ 2 = 1)) =
      #(TauCeti.ambiguousReducedForms q) := by
  have : Fact ((-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1) := ⟨hq4⟩
  let O := numberFieldOrder (-(q : ℤ)) hq4
  have hexp_ne : Monoid.exponent (Pic O) ≠ 0 :=
    Monoid.exponent_ne_zero_of_finite
  have : NeZero ((Monoid.exponent (Pic O) : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hexp_ne⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Pic O) ℂ
  let eKer :
      MonoidHom.ker (powMonoidHom 2 : (Pic O →* ℂˣ) →* (Pic O →* ℂˣ)) ≃
        MonoidHom.ker (powMonoidHom 2 : Pic O →* Pic O) :=
    Equiv.subtypeEquiv e.toEquiv fun χ ↦ by
      simp only [MonoidHom.mem_ker, powMonoidHom_apply]
      change χ ^ 2 = 1 ↔ (e χ) ^ 2 = 1
      rw [← map_pow, MulEquiv.map_eq_one_iff]
  let eAmb := eKer.trans (picTwoTorsionEquivAmbiguous q)
  have hcard1 :
      #(Finset.univ.filter
        (fun χ : Pic (numberFieldOrder (-(q : ℤ)) hq4) →* ℂˣ ↦ χ ^ 2 = 1)) =
        Nat.card (MonoidHom.ker (powMonoidHom 2 : (Pic O →* ℂˣ) →* (Pic O →* ℂˣ))) := by
    let : Fintype ↥(powMonoidHom 2 : (Pic O →* ℂˣ) →* (Pic O →* ℂˣ)).ker := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  have hcard2 :
      Nat.card (MonoidHom.ker (powMonoidHom 2 : (Pic O →* ℂˣ) →* (Pic O →* ℂˣ))) =
        #(TauCeti.ambiguousReducedForms q) := by
    rw [Nat.card_congr eAmb, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hcard1.trans hcard2

/-- Coprime-to-conductor mean-square asymptotic for primitive positive-definite binary quadratic
forms: summing `f.reprCount n ^ 2` over `1 ≤ n ≤ ⌊x⌋₊` with `n.Coprime (-q).conductorPart` yields
`mullerPartialConst q M * x * log x + O(x)` for any `M` with `M.primeFactors = c.primeFactors`. -/
theorem isBigO_sum_reprCount_sq_coprime_conductor {q : ℕ} [NeZero q]
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1)
    {f : TauCeti.BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hfD : f.discrim = -(q : ℤ))
    (hprim : f.IsPrimitive) {M : ℕ}
    (hM : M.primeFactors = (-(q : ℤ)).conductorPart.primeFactors) :
    (fun x : ℝ ↦
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime (-(q : ℤ)).conductorPart),
            (f.reprCount n : ℝ) ^ 2) -
          mullerPartialConst q M * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  classical
  set D : ℤ := -(q : ℤ)
  have hnsq : ¬ IsSquare D := by
    rintro ⟨r, hr⟩
    have hq_pos : 0 < q := NeZero.pos q
    have hr2 : 0 ≤ r * r := mul_self_nonneg r
    linarith [show -(q : ℤ) < 0 by omega]
  have : Fact (¬ IsSquare D) := ⟨hnsq⟩
  have : Fact (D % 4 = 0 ∨ D % 4 = 1) := ⟨hq4⟩
  set O := numberFieldOrder D hq4
  have : Fintype (Pic O) := Fintype.ofFinite _
  have hexp_ne : Monoid.exponent (Pic O) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : NeZero ((Monoid.exponent (Pic O) : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hexp_ne⟩
  set c : ℕ := D.conductorPart
  set C₀ : Finset ℕ := c.primeFactors
  set R₀ : Finset ℕ := D.fundamentalDiscrPart.natAbs.primeFactors \ C₀
  have hCR : Disjoint C₀ R₀ := Finset.disjoint_sdiff
  have hP : ∀ p ∈ C₀ ∪ R₀, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1
  set w : ℝ := (orderUnitCount D : ℝ)
  set h : ℝ := (Nat.card (Pic O) : ℝ)
  have hw_pos : 0 < w := by
    have : 2 ≤ orderUnitCount D := two_le_orderUnitCount D
    positivity
  have hh_pos : 0 < h := by
    have : 0 < Nat.card (Pic O) := Nat.card_pos
    positivity
  set α : ℝ :=
    h / w * (∏ p ∈ C₀, (1 - 1 / (p : ℝ))) * (2 * Real.pi / Real.sqrt (q : ℝ))
  set H : ℝ :=
    (6 / Real.pi ^ 2 : ℝ) * (∏ p ∈ C₀, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
      (∏ p ∈ R₀, (1 + 1 / (p : ℝ))⁻¹)
  set g₀ : Pic O := (picClass D hq4 ⟨f, (mem_primitiveForms D f).mpr ⟨hfD, hprim⟩⟩)⁻¹
  -- Step 1: Fourier inversion formula for `f.reprCount n` when `n ≥ 1` and `n.Coprime c`.
  have hrepr_fourier : ∀ n : ℕ, 1 ≤ n → n.Coprime c →
      ((f.reprCount n : ℝ) : ℂ) =
        ((w / h : ℝ) : ℂ) *
          ∑ χ : Pic O →* ℂˣ, (((χ g₀)⁻¹ : ℂˣ) : ℂ) * picCharCoeff D hq4 χ n := by
    intro n hn hcop
    have hinv := CommGroup.sum_inv_smul_sum_smul (G := Pic O) (M := ℂ)
      (fun g ↦ (idealCountInClass D hq4 g n : ℂ)) g₀
    have hsum_eq :
        (∑ χ : Pic O →* ℂˣ, (((χ g₀)⁻¹ : ℂˣ) : ℂ) * picCharCoeff D hq4 χ n) =
          (h : ℂ) * (idealCountInClass D hq4 g₀ n : ℂ) := by
      have h1 : (∑ χ : Pic O →* ℂˣ, (((χ g₀)⁻¹ : ℂˣ) : ℂ) *
          ∑ g : Pic O, ((χ g : ℂˣ) : ℂ) * (idealCountInClass D hq4 g n : ℂ)) =
          (Nat.card (Pic O) : ℂ) * (idealCountInClass D hq4 g₀ n : ℂ) := by
        simpa only [smul_eq_mul] using hinv
      simp_rw [picCharCoeff_eq_sum_idealCountInClass hq4]
      simpa [h] using h1
    have hrep := reprCount_eq_orderUnitCount_mul_card_ideals hq4 ha hfD hprim hn hcop
    have hcount :
        #(@Finset.filter _ (fun J : (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))⁰ ↦
          ∃ hJ : (J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) ∈
            integralIdealsPrimeTo O.conductorModulus,
            O.picClass ⟨(J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))), hJ⟩ = g₀)
          (Classical.decPred _)
          (Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) n)) =
          idealCountInClass D hq4 g₀ n := rfl
    rw [hsum_eq, hrep, hcount, Nat.cast_mul, Complex.ofReal_mul]
    have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
    push_cast [w, D]
    field_simp [hh_ne]
  -- Step 2: Expand the mean-square sum over pairs `(χ, ψ)` of Picard characters.
  have hsq_expand : ∀ x : ℝ,
      ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime c), (f.reprCount n : ℝ) ^ 2 : ℝ) : ℂ) =
        (((w / h : ℝ) ^ 2 : ℝ) : ℂ) *
          ∑ p ∈ (Finset.univ : Finset (Pic O →* ℂˣ)) ×ˢ (Finset.univ : Finset (Pic O →* ℂˣ)),
            (((p.1 g₀)⁻¹ : ℂˣ) : ℂ) * (((p.2 g₀)⁻¹ : ℂˣ) : ℂ) *
              PaperLib.ArithmeticFunction.summatory
                ((picCharCoeff D hq4 p.1).pmul (picCharCoeff D hq4 p.2)) x := by
    intro x
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hinner : ∀ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime c),
        ((f.reprCount n : ℂ) ^ 2) =
          (((w / h : ℝ) : ℂ) ^ 2) *
            ∑ p ∈ (Finset.univ : Finset (Pic O →* ℂˣ)) ×ˢ (Finset.univ : Finset (Pic O →* ℂˣ)),
              (((p.1 g₀)⁻¹ : ℂˣ) : ℂ) * (((p.2 g₀)⁻¹ : ℂˣ) : ℂ) *
                ((picCharCoeff D hq4 p.1).pmul (picCharCoeff D hq4 p.2) n) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hcop : n.Coprime c := (Finset.mem_filter.mp hn).2
      have hf := hrepr_fourier n hn1 hcop
      rw [Complex.ofReal_natCast] at hf
      rw [hf, mul_pow, sq (∑ χ : Pic O →* ℂˣ, _), Finset.sum_mul_sum, Finset.sum_product]
      congr 1
      refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
      simp only [ArithmeticFunction.pmul_apply]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_sum, PaperLib.ArithmeticFunction.summatory_apply]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hcop
    · rfl
    · rw [ArithmeticFunction.pmul_apply,
        picCharCoeff_eq_zero_of_not_coprime hq4 p.1 hcop, zero_mul]
  -- Step 3: Pairwise asymptotic for each `(χ, ψ)`.
  have htriv :
      (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory (picTrivialCoeff D hq4) x - α * x)
        =O[atTop] Real.sqrt := isBigO_summatory_picTrivialCoeff_sub hq4
  have hpair : ∀ p : (Pic O →* ℂˣ) × (Pic O →* ℂˣ),
      (fun x : ℝ ↦
          (((p.1 g₀)⁻¹ : ℂˣ) : ℂ) * (((p.2 g₀)⁻¹ : ℂˣ) : ℂ) *
            PaperLib.ArithmeticFunction.summatory
              ((picCharCoeff D hq4 p.1).pmul (picCharCoeff D hq4 p.2)) x -
          (if p.1 * p.2⁻¹ = 1 ∧ p.1 * p.2 = 1 then
              (((α ^ 2 * H : ℝ) : ℂ) * (x : ℂ) * (Real.log x : ℂ))
            else 0))
        =O[atTop] (fun x : ℝ ↦ x) := by
    rintro ⟨χ, ψ⟩
    dsimp only
    obtain ⟨ε, hε1, hconv⟩ := picCharCoeff_pmul_eq_convolution hq4 χ ψ
    by_cases hmain : χ * ψ⁻¹ = 1 ∧ χ * ψ = 1
    · simp only [hmain, and_self, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hmain
      have hχψ : χ = ψ := mul_inv_eq_one.mp h1
      have hχ2 : χ ^ 2 = 1 := by rw [sq]; rwa [← hχψ] at h2
      have hcoeff_one : (((χ g₀)⁻¹ : ℂˣ) : ℂ) * (((ψ g₀)⁻¹ : ℂˣ) : ℂ) = 1 := by
        rw [← hχψ, ← Units.val_mul, ← mul_inv, ← sq, ← MonoidHom.pow_apply, hχ2,
          MonoidHom.one_apply, inv_one, Units.val_one]
      have hε_eq : ε = fun _ ↦ 1 := funext (hε1 h2)
      have hF := isBigO_summatory_mul_sub_of_linear_linear
        (a₁ := picTrivialCoeff D hq4)
        (f := picCharCoeff D hq4 (χ * ψ⁻¹)) (g := picCharCoeff D hq4 (χ * ψ))
        (α := α)
        (picTrivialCoeff_nonneg hq4) htriv
        (norm_picCharCoeff_le hq4 _) (norm_picCharCoeff_le hq4 _)
        (by rw [h1]; exact isBigO_summatory_picCharCoeff_one_sub hq4)
        (by rw [h2]; exact isBigO_summatory_picCharCoeff_one_sub hq4)
      have hcorr := isBigO_summatory_mul_corr_sub hF
        (exists_bound_sum_norm_sqMob_mul_ramFin_div C₀ R₀ (fun _ ↦ 1))
        (exists_bound_sum_norm_sqMob_mul_ramFin_mul_log_div C₀ R₀ (fun _ ↦ 1))
        (isBigO_sum_sqMob_mul_ramFin_one_div_sub hCR hP)
      refine hcorr.congr (fun x ↦ ?_) (fun _ ↦ rfl)
      rw [hcoeff_one, one_mul, hconv, hε_eq]
      dsimp only [C₀, R₀, H]
      push_cast
      ring
    · simp only [hmain, ↓reduceIte]
      have hF : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory
          (picCharCoeff D hq4 (χ * ψ⁻¹) * picCharCoeff D hq4 (χ * ψ)) x)
          =O[atTop] (fun x : ℝ ↦ x) := by
        by_cases h1 : χ * ψ⁻¹ = 1
        · have h2 : χ * ψ ≠ 1 := fun h ↦ hmain ⟨h1, h⟩
          exact isBigO_summatory_mul_of_sqrt_right (a₁ := picTrivialCoeff D hq4)
            (α := α) (β := (α : ℂ))
            (picTrivialCoeff_nonneg hq4) htriv
            (norm_picCharCoeff_le hq4 _) (norm_picCharCoeff_le hq4 _)
            (by rw [h1]; exact isBigO_summatory_picCharCoeff_one_sub hq4)
            (isBigO_summatory_picCharCoeff_of_ne_one hq4 h2)
        · by_cases h2 : χ * ψ = 1
          · exact isBigO_summatory_mul_of_sqrt_left (a₁ := picTrivialCoeff D hq4)
              (α := α) (β := (α : ℂ))
              (picTrivialCoeff_nonneg hq4) htriv
              (norm_picCharCoeff_le hq4 _) (norm_picCharCoeff_le hq4 _)
              (isBigO_summatory_picCharCoeff_of_ne_one hq4 h1)
              (by rw [h2]; exact isBigO_summatory_picCharCoeff_one_sub hq4)
          · exact isBigO_summatory_mul_of_sqrt_left (a₁ := picTrivialCoeff D hq4)
              (α := α) (β := 0)
              (picTrivialCoeff_nonneg hq4) htriv
              (norm_picCharCoeff_le hq4 _) (norm_picCharCoeff_le hq4 _)
              (isBigO_summatory_picCharCoeff_of_ne_one hq4 h1)
              ((isBigO_summatory_picCharCoeff_of_ne_one hq4 h2).congr
                (fun x ↦ by ring) (fun _ ↦ rfl))
      have hcorr := isBigO_summatory_mul_corr_of_isBigO hF
        (exists_bound_sum_norm_sqMob_mul_ramFin_div C₀ R₀ ε)
      have hscaled := hcorr.const_mul_left ((((χ g₀)⁻¹ : ℂˣ) : ℂ) * (((ψ g₀)⁻¹ : ℂˣ) : ℂ))
      refine hscaled.congr (fun x ↦ ?_) (fun _ ↦ rfl)
      rw [hconv, sub_zero]
  -- Step 4: Sum over all pairs `(χ, ψ)` and identify the leading constant.
  have hsum_bigO :=
    (Asymptotics.IsBigO.sum fun p (_ : p ∈ Finset.univ ×ˢ Finset.univ) ↦ hpair p).const_mul_left
      (((w / h : ℝ) ^ 2 : ℝ) : ℂ)
  have hcount_pairs :
      #((Finset.univ ×ˢ Finset.univ : Finset ((Pic O →* ℂˣ) × (Pic O →* ℂˣ))).filter
        (fun p ↦ p.1 * p.2⁻¹ = 1 ∧ p.1 * p.2 = 1)) =
      #(TauCeti.ambiguousReducedForms q) := by
    have hbij :
        #((Finset.univ ×ˢ Finset.univ : Finset ((Pic O →* ℂˣ) × (Pic O →* ℂˣ))).filter
          (fun p ↦ p.1 * p.2⁻¹ = 1 ∧ p.1 * p.2 = 1)) =
        #(Finset.univ.filter (fun χ : Pic O →* ℂˣ ↦ χ ^ 2 = 1)) := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
        have heq : p.1 = p.2 := mul_inv_eq_one.mp h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← heq] at h2; rwa [sq]⟩
      · intro p₁ hp₁ p₂ hp₂ heq1
        have h1 : p₁.1 = p₁.2 := mul_inv_eq_one.mp (Finset.mem_filter.mp hp₁).2.1
        have h2 : p₂.1 = p₂.2 := mul_inv_eq_one.mp (Finset.mem_filter.mp hp₂).2.1
        exact Prod.ext heq1 (h1.symm.trans (heq1.trans h2))
      · intro χ hχ
        have hχ2 : χ ^ 2 = 1 := (Finset.mem_filter.mp hχ).2
        refine ⟨(χ, χ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_inv_cancel χ, ?_⟩, rfl⟩
        rwa [← sq]
    rw [hbij]
    exact card_char_twoTorsion_eq_ambiguous hq4
  have hconst_eq :
      (w / h) ^ 2 * (#(TauCeti.ambiguousReducedForms q) : ℝ) * (α ^ 2 * H) =
        mullerPartialConst q M := by
    rw [mullerPartialConst_coprime_conductor (NeZero.ne q) hq4 hM]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    have hsq_q : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
    have hprod_C :
        (∏ p ∈ C₀, (1 - 1 / (p : ℝ))) ^ 2 * (∏ p ∈ C₀, (1 - 1 / (p : ℝ) ^ 2)⁻¹) =
          ∏ p ∈ C₀, (1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    dsimp only [α, H]
    calc
      (w / h) ^ 2 * (#(TauCeti.ambiguousReducedForms q) : ℝ) *
          ((h / w * (∏ p ∈ C₀, (1 - 1 / (p : ℝ))) * (2 * Real.pi / Real.sqrt (q : ℝ))) ^ 2 *
            ((6 / Real.pi ^ 2) * (∏ p ∈ C₀, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
              (∏ p ∈ R₀, (1 + 1 / (p : ℝ))⁻¹)))
          = ((w / h) ^ 2 * (h / w) ^ 2) *
            (#(TauCeti.ambiguousReducedForms q) : ℝ) *
            ((2 * Real.pi / Real.sqrt (q : ℝ)) ^ 2 * (6 / Real.pi ^ 2)) *
            ((∏ p ∈ C₀, (1 - 1 / (p : ℝ))) ^ 2 * (∏ p ∈ C₀, (1 - 1 / (p : ℝ) ^ 2)⁻¹)) *
            (∏ p ∈ R₀, (1 + 1 / (p : ℝ))⁻¹) := by ring
      _ = 1 * (#(TauCeti.ambiguousReducedForms q) : ℝ) * (24 / (q : ℝ)) *
            (∏ p ∈ C₀, (1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
            (∏ p ∈ R₀, (1 + 1 / (p : ℝ))⁻¹) := by
          rw [hprod_C]
          have hwh : (w / h) ^ 2 * (h / w) ^ 2 = 1 := by
            field_simp [hw_pos.ne', hh_pos.ne']
          have h24 : (2 * Real.pi / Real.sqrt (q : ℝ)) ^ 2 * (6 / Real.pi ^ 2) = 24 / (q : ℝ) := by
            rw [div_pow, hsq_q]
            field_simp [hpi, hq_pos.ne']
            ring
          rw [hwh, h24]
      _ = 24 * (#(TauCeti.ambiguousReducedForms q) : ℝ) / (q : ℝ) *
            (∏ p ∈ C₀, (1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
            (∏ p ∈ R₀, (1 + 1 / (p : ℝ))⁻¹) := by ring
  -- Step 5: Project the `ℂ`-valued `IsBigO` back to `ℝ`.
  have hc_final : (fun x : ℝ ↦
      (((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime c), (f.reprCount n : ℝ) ^ 2) -
        mullerPartialConst q M * x * Real.log x : ℝ) : ℂ)) =O[atTop] (fun x : ℝ ↦ x) := by
    refine hsum_bigO.congr (fun x ↦ ?_) (fun _ ↦ rfl)
    rw [Finset.sum_apply, Finset.sum_sub_distrib, mul_sub, ← hsq_expand x, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, hcount_pairs, ← hconst_eq]
    push_cast
    ring
  rw [Asymptotics.isBigO_iff] at hc_final ⊢
  obtain ⟨C, hC⟩ := hc_final
  exact ⟨C, hC.mono fun x hx ↦ by simpa only [Complex.norm_real] using hx⟩

/-! ### Part 3: Conductor-Descent Induction and Binary Gram Matrix Theorem -/

private theorem sum_reprCount_sq_filter_dvd_eq {f g : TauCeti.BinaryQuadraticForm ℤ} {p M : ℕ}
    (hp : p.Prime) (hpM : ¬ p ∣ M)
    (hrep_p : ∀ m : ℕ, ¬ p ∣ m → f.reprCount (p * m) = 0)
    (hrep_p2 : ∀ m : ℕ, f.reprCount (p ^ 2 * m) = g.reprCount m) (x : ℝ) :
    (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime M ∧ p ∣ n), (f.reprCount n : ℝ) ^ 2) =
      ∑ m ∈ (Finset.Icc 1 ⌊x / (p : ℝ) ^ 2⌋₊).filter (fun m ↦ m.Coprime M),
        (g.reprCount m : ℝ) ^ 2 := by
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  have hp2_rpos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hcop_pM : p.Coprime M := hp.coprime_iff_not_dvd.mpr hpM
  have hcop_p2M : (p ^ 2).Coprime M := hcop_pM.pow_left 2
  -- First discard terms with `p ∣ n` and `¬ p ^ 2 ∣ n`, where `f.reprCount n = 0`.
  have hdrop :
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime M ∧ p ∣ n), (f.reprCount n : ℝ) ^ 2) =
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime M ∧ p ^ 2 ∣ n),
          (f.reprCount n : ℝ) ^ 2 := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro n hn
      obtain ⟨hIcc, hcop, hp2⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hIcc, hcop, dvd_trans (dvd_pow_self p (by decide)) hp2⟩
    · intro n hn hnot
      obtain ⟨hIcc, hcop, hpn⟩ := Finset.mem_filter.mp hn
      have hnp2 : ¬ p ^ 2 ∣ n := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hIcc, hcop, h⟩)
      obtain ⟨m, rfl⟩ := hpn
      have hpm : ¬ p ∣ m := fun hm ↦ hnp2 (by rw [sq]; exact mul_dvd_mul_left p hm)
      rw [hrep_p m hpm]
      simp
  rw [hdrop]
  -- Reindex `n = p ^ 2 * m`.
  refine (Finset.sum_nbij (fun m ↦ p ^ 2 * m) ?_ ?_ ?_ ?_).symm
  · intro m hm
    obtain ⟨hIcc, hcop⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmle⟩ := Finset.mem_Icc.mp hIcc
    have hx_nn : 0 ≤ x := by
      by_contra hlt
      push Not at hlt
      have hdiv_lt : x / (p : ℝ) ^ 2 < 0 := div_neg_of_neg_of_pos hlt hp2_rpos
      have hfl0 : ⌊x / (p : ℝ) ^ 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    have hm_le_real : (m : ℝ) ≤ x / (p : ℝ) ^ 2 :=
      (Nat.cast_le.mpr hmle).trans (Nat.floor_le (div_nonneg hx_nn hp2_rpos.le))
    have hmul_le : ((p ^ 2 * m : ℕ) : ℝ) ≤ x := by
      rw [Nat.cast_mul, Nat.cast_pow]
      exact (le_div_iff₀' hp2_rpos).mp hm_le_real
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, Nat.le_floor hmul_le⟩,
      hcop_p2M.mul_left hcop, dvd_mul_right _ _⟩
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hp2_pos h
  · intro n hn
    obtain ⟨hIcc, hcop, hp2⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnle⟩ := Finset.mem_Icc.mp hIcc
    obtain ⟨m, rfl⟩ := hp2
    have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      subst this; simp at hn1
    have hx_nn : 0 ≤ x := by
      by_contra hlt
      push Not at hlt
      have hfl0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    have hmul_le : ((p ^ 2 * m : ℕ) : ℝ) ≤ x :=
      (Nat.cast_le.mpr hnle).trans (Nat.floor_le hx_nn)
    have hm_le : (m : ℝ) ≤ x / (p : ℝ) ^ 2 := by
      rw [le_div_iff₀' hp2_rpos]
      simpa [Nat.cast_mul, Nat.cast_pow] using hmul_le
    refine ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm1, Nat.le_floor hm_le⟩,
        (Nat.coprime_mul_iff_left.mp hcop).2⟩, rfl⟩
  · intro m _
    rw [hrep_p2 m]

/-- Partial-coprime mean-square asymptotic for primitive positive-definite binary quadratic forms:
for any nonzero `M` with `M.primeFactors ⊆ (-q).conductorPart.primeFactors`,
`∑_{1 ≤ n ≤ ⌊x⌋₊, gcd(n, M) = 1} r_f(n)^2 = mullerPartialConst q M * x * log x + O(x)`. -/
theorem isBigO_sum_reprCount_sq_coprime_partial {q : ℕ} [NeZero q]
    (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1)
    {f : TauCeti.BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hfD : f.discrim = -(q : ℤ))
    (hprim : f.IsPrimitive) {M : ℕ} (hM0 : M ≠ 0)
    (hM : M.primeFactors ⊆ (-(q : ℤ)).conductorPart.primeFactors) :
    (fun x : ℝ ↦
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime M), (f.reprCount n : ℝ) ^ 2) -
          mullerPartialConst q M * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  clear ‹NeZero q›
  induction q using Nat.strong_induction_on generalizing f M with
  | ind q ih_q =>
    have : NeZero q := ⟨hq0⟩
    have hD0 : (-(q : ℤ)) ≠ 0 := by omega
    have hDneg : f.discrim < 0 := by have := NeZero.pos q; omega
    have hc0 : (-(q : ℤ)).conductorPart ≠ 0 :=
      Int.conductorPart_ne_zero (Int.isQuadraticDiscr_iff.mpr hq4) hD0
    generalize hk : #((-(q : ℤ)).conductorPart.primeFactors \ M.primeFactors) = k
    induction k generalizing M with
    | zero =>
      have hdiff_empty : (-(q : ℤ)).conductorPart.primeFactors \ M.primeFactors = ∅ :=
        Finset.card_eq_zero.mp hk
      have hpf_eq : M.primeFactors = (-(q : ℤ)).conductorPart.primeFactors :=
        Finset.Subset.antisymm hM (Finset.sdiff_eq_empty_iff_subset.mp hdiff_empty)
      have hcop_iff : ∀ n : ℕ, n.Coprime M ↔ n.Coprime (-(q : ℤ)).conductorPart :=
        fun n ↦ coprime_iff_of_primeFactors_eq hM0 hc0 hpf_eq
      refine (isBigO_sum_reprCount_sq_coprime_conductor hq4 ha hfD hprim hpf_eq).congr
        (fun x ↦ ?_) (fun _ ↦ rfl)
      congr 2
      exact Finset.filter_congr fun n _ ↦ (hcop_iff n).symm
    | succ k ih_k =>
      have hne : ((-(q : ℤ)).conductorPart.primeFactors \ M.primeFactors).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨p, hp_mem⟩ := hne
      obtain ⟨hp_c, hp_notM⟩ := Finset.mem_sdiff.mp hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_c
      have hpc : p ∣ (-(q : ℤ)).conductorPart := Nat.dvd_of_mem_primeFactors hp_c
      have hpM : ¬ p ∣ M := fun hdvd ↦ hp_notM (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hM0⟩)
      -- Branch (a): `¬ p ∣ n`, i.e., `n.Coprime (p * M)`.
      have hpM0 : p * M ≠ 0 := mul_ne_zero hp.ne_zero hM0
      have hpf_pM : (p * M).primeFactors = insert p M.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hM0, hp.primeFactors, Finset.singleton_union]
      have hsub_pM : (p * M).primeFactors ⊆ (-(q : ℤ)).conductorPart.primeFactors := by
        rw [hpf_pM]
        exact Finset.insert_subset hp_c hM
      have hk_pM : #((-(q : ℤ)).conductorPart.primeFactors \ (p * M).primeFactors) = k := by
        have hsdiff :
            (-(q : ℤ)).conductorPart.primeFactors \ (p * M).primeFactors =
              ((-(q : ℤ)).conductorPart.primeFactors \ M.primeFactors).erase p := by
          rw [hpf_pM, Finset.sdiff_insert]
        rw [hsdiff, Finset.card_erase_of_mem hp_mem, hk]
        omega
      have hpartA := ih_k hpM0 hsub_pM hk_pM
      -- Branch (b): `p ∣ n`, descend to discriminant `-(q / p ^ 2)`.
      have hcd := sq_dvd_discrim_and_ediv_emod_four_of_dvd_conductorPart (hfD ▸ hD0) (hfD ▸ hpc)
      obtain ⟨g, hga, hgD, hgprim, hrep_p, hrep_p2⟩ :=
        exists_conductor_descent ha hDneg hprim hp hcd.1 hcd.2
      have hp2_dvd_q : p ^ 2 ∣ q := by
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ (-(q : ℤ)) := by simpa [hfD] using hcd.1
        exact Int.natCast_dvd_natCast.mp (dvd_neg.mp h1)
      set q' : ℕ := q / p ^ 2
      have hqq' : q = p ^ 2 * q' := (Nat.mul_div_cancel' hp2_dvd_q).symm
      have hq'0 : q' ≠ 0 := by intro h0; rw [h0, mul_zero] at hqq'; exact hq0 hqq'
      have hq'_lt : q' < q := by
        have hp2_gt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
        nlinarith [Nat.pos_of_ne_zero hq'0]
      have hgD' : g.discrim = -(q' : ℤ) := by
        rw [hgD, hfD, hqq', Nat.cast_mul, Nat.cast_pow, ← mul_neg,
          Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero))]
      have hq'4 : (-(q' : ℤ)) % 4 = 0 ∨ (-(q' : ℤ)) % 4 = 1 := by
        rw [← hgD', hgD]
        exact hcd.2
      have hM_sub_q' : M.primeFactors ⊆ (-(q' : ℤ)).conductorPart.primeFactors := by
        have hc_eq : (-(q : ℤ)).conductorPart = p * (-(q' : ℤ)).conductorPart := by
          have hmul_D : (-(q : ℤ)) = (p : ℤ) ^ 2 * (-(q' : ℤ)) := by
            rw [hqq']; push_cast; ring
          rw [hmul_D, Int.conductorPart_sq_mul (Int.isQuadraticDiscr_iff.mpr hq'4)
            (by omega) hp.pos]
        intro r hr
        have hrc : r ∈ (-(q : ℤ)).conductorPart.primeFactors := hM hr
        have hne_rp : r ≠ p := fun h ↦ hp_notM (h ▸ hr)
        have hc'0 : (-(q' : ℤ)).conductorPart ≠ 0 :=
          Int.conductorPart_ne_zero (Int.isQuadraticDiscr_iff.mpr hq'4) (by omega)
        rw [hc_eq, Nat.primeFactors_mul hp.ne_zero hc'0, hp.primeFactors,
          Finset.singleton_union] at hrc
        exact (Finset.mem_insert.mp hrc).resolve_left hne_rp
      have hdesc_raw := ih_q q' hq'_lt hq'4 hga hgD' hgprim hM0 hM_sub_q' hq'0
      have hp_pos : 0 < p := hp.pos
      have hp2_rpos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      have htend : Tendsto (fun x : ℝ ↦ x / (p : ℝ) ^ 2) atTop atTop :=
        Filter.Tendsto.atTop_div_const hp2_rpos tendsto_id
      have hdesc_comp :
          (fun x : ℝ ↦
              (∑ m ∈ (Finset.Icc 1 ⌊x / (p : ℝ) ^ 2⌋₊).filter (fun m ↦ m.Coprime M),
                  (g.reprCount m : ℝ) ^ 2) -
                mullerPartialConst q' M * (x / (p : ℝ) ^ 2) * Real.log (x / (p : ℝ) ^ 2))
            =O[atTop] (fun x : ℝ ↦ x) := by
        have h1 := hdesc_raw.comp_tendsto htend
        have h2 : (fun x : ℝ ↦ x / (p : ℝ) ^ 2) =O[atTop] (fun x : ℝ ↦ x) := by
          simpa only [div_eq_inv_mul] using
            (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) atTop).const_mul_left ((p : ℝ) ^ 2)⁻¹
        exact h1.trans h2
      have hlog_err :
          (fun x : ℝ ↦
              mullerPartialConst q' M * (x / (p : ℝ) ^ 2) * Real.log (x / (p : ℝ) ^ 2) -
                (1 / (p : ℝ) ^ 2) * mullerPartialConst q' M * x * Real.log x)
            =O[atTop] (fun x : ℝ ↦ x) := by
        have hlin : (fun x : ℝ ↦
            (-(1 / (p : ℝ) ^ 2 * mullerPartialConst q' M * Real.log ((p : ℝ) ^ 2))) * x)
            =O[atTop] (fun x : ℝ ↦ x) :=
          (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) atTop).const_mul_left _
        refine hlin.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        rw [Real.log_div (by linarith) hp2_rpos.ne']
        ring
      have hpartB :
          (fun x : ℝ ↦
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime M ∧ p ∣ n),
                  (f.reprCount n : ℝ) ^ 2) -
                (1 / (p : ℝ) ^ 2) * mullerPartialConst q' M * x * Real.log x)
            =O[atTop] (fun x : ℝ ↦ x) := by
        refine (hdesc_comp.add hlog_err).congr (fun x ↦ ?_) (fun _ ↦ rfl)
        rw [sum_reprCount_sq_filter_dvd_eq hp hpM hrep_p hrep_p2 x]
        ring
      -- Combine (a) and (b) via `mullerPartialConst_recurrence`.
      refine (hpartA.add hpartB).congr (fun x ↦ ?_) (fun _ ↦ rfl)
      have hsplit :
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime M), (f.reprCount n : ℝ) ^ 2) =
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime (p * M)),
                (f.reprCount n : ℝ) ^ 2) +
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime M ∧ p ∣ n),
                (f.reprCount n : ℝ) ^ 2) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime M)) (fun n ↦ ¬ p ∣ n)]
        congr 1
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext n
          simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
          have hcp : n.Coprime p ↔ ¬ p ∣ n := by
            rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          tauto
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext n
          simp only [Finset.mem_filter, not_not]
          tauto
      rw [hsplit, mullerPartialConst_recurrence hq0 hq4 hp hpc hpM]
      ring

/-- Unconditional proof of W. Müller's binary mean-square theorem (`m = 2`): for every primitive
even positive-definite symmetric integer Gram matrix `Q : Matrix (Fin 2) (Fin 2) ℤ`,
`∑_{1 ≤ n ≤ ⌊x⌋₊} r_Q(n)^2 = mullerBinaryConst Q.det.natAbs * x * log x + O(x)`. -/
theorem isBigO_sum_gramReprCount_sq_binary {Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : IsPrimitiveEvenPosDefGram Q) :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (gramReprCount Q n : ℝ) ^ 2) -
        mullerBinaryConst Q.det.natAbs * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  let f : TauCeti.BinaryQuadraticForm ℤ := ⟨Q 0 0 / 2, Q 0 1, Q 1 1 / 2⟩
  have hQeven : IsEvenPosDefGram Q := hQ.isEvenPosDefGram
  have hfQ : f.evenGram = Q := by
    have h00 : 2 * (Q 0 0 / 2) = Q 0 0 := by
      obtain ⟨k, hk⟩ := hQeven.even_diag 0
      omega
    have h11 : 2 * (Q 1 1 / 2) = Q 1 1 := by
      obtain ⟨k, hk⟩ := hQeven.even_diag 1
      omega
    have h10 : Q 1 0 = Q 0 1 := (hQeven.isSymm.apply 1 0).symm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, evenGram_zero_zero, evenGram_zero_one, evenGram_one_zero, evenGram_one_one,
        h00, h11, h10]
  obtain ⟨ha, hDneg, hprim⟩ := isPrimitiveEvenPosDefGram_evenGram.mp (hfQ ▸ hQ)
  set q : ℕ := (-f.discrim).natAbs
  have hq_pos : 0 < q := by
    have : 0 < -f.discrim := by omega
    exact Int.natAbs_pos.mpr (by omega)
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hfD : f.discrim = -(q : ℤ) := by
    have : (q : ℤ) = -f.discrim := Int.natAbs_of_nonneg (by omega)
    omega
  have hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1 := by
    rw [← hfD, discrim_def, _root_.discrim]
    have hmod : (f.b ^ 2 - 4 * f.a * f.c) % 4 = (f.b % 4 * (f.b % 4)) % 4 := by
      rw [sq, Int.sub_emod, Int.mul_assoc, Int.mul_emod_right, sub_zero, Int.emod_emod,
        Int.mul_emod]
    rw [hmod]
    have : f.b % 4 = 0 ∨ f.b % 4 = 1 ∨ f.b % 4 = 2 ∨ f.b % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hdet : Q.det.natAbs = q := by
    rw [← hfQ, det_evenGram]
  have hmain := isBigO_sum_reprCount_sq_coprime_partial hq4 ha hfD hprim (M := 1) one_ne_zero
    (by simp)
  refine hmain.congr (fun x ↦ ?_) (fun _ ↦ rfl)
  rw [hdet, mullerPartialConst_one (NeZero.ne q)]
  congr 1
  have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime 1) = Finset.Icc 1 ⌊x⌋₊ := by
    simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← hfQ, gramReprCount_evenGram ha hDneg n]

end ModularForm
