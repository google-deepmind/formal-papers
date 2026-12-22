/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.Sidon

import Mathlib.FieldTheory.Finite.GaloisField
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes

/-!
# Bose's Modular Sidon Construction and the Extremal Sidon Asymptotic

This module develops Bose's affine finite-field construction of dense modular Sidon sets and the
classical asymptotic $f_2(N) \sim \sqrt{N}$ for the maximum cardinality of a Sidon subset of
$\{1, \dots, N\}$, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Bose's modular Sidon construction**: for every prime $p$ (including $p = 2$), taking a
   generator $\theta$ of the cyclic unit group $(\mathbb{F}_{p^2})^\times$ and forming the discrete
   logarithms $g(a) \in \{1, \dots, p^2 - 1\}$ of $\theta + a$ ($a \in \mathbb{F}_p$) yields a
   $p$-element subset of $\{1, \dots, p^2 - 1\}$ whose unordered pairwise sums are pairwise
   distinct modulo $p^2 - 1$, hence an additive Sidon set both in $\mathbb{Z}/(p^2 - 1)\mathbb{Z}$
   and in $\mathbb{N}$.
2. **Extremal Sidon cardinality and shifted interval bounds**: the computable extremal function
   `PaperLib.Finset.maxSidonCard N` ($f_2(N)$) on $\{1, \dots, N\}$, boundary values, monotonicity,
   attainment, and translation reduction showing any Sidon set inside an integer or natural-number
   interval $(m, m + N]$ has size at most `PaperLib.Finset.maxSidonCard N`.
3. **Asymptotic formula $f_2(N) \sim \sqrt{N}$**: combining the rational Prime Number Theorem from
   `PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes` (producing primes in
   $(c u, u]$ for every $c \in (0, 1)$) with Bose's construction for the lower bound and the
   Erdős–Turán bound from `PaperLib.Combinatorics.Additive.Sidon` for the upper bound establishes
   `PaperLib.Finset.tendsto_maxSidonCard_div_sqrt`.

## Main definitions

* `PaperLib.Finset.boseSidon`: Bose's canonical $p$-element modular Sidon subset of
  `Finset.Icc 1 (p ^ 2 - 1)`.
* `PaperLib.Finset.maxSidonCard`: maximum cardinality $f_2(N)$ of an additive Sidon subset of
  `Finset.Icc 1 N`.

## Main results

* `PaperLib.Nat.exists_boseSidon_seq`, `PaperLib.Finset.exists_isAddSidon_mod_sq_sub_one`,
  `PaperLib.Finset.boseSidon_subset_Icc`, `PaperLib.Finset.card_boseSidon`,
  `PaperLib.Finset.modEq_add_imp_of_mem_boseSidon`,
  `PaperLib.Finset.isAddSidon_boseSidon_zmod`, `PaperLib.Finset.isAddSidon_boseSidon`:
  Bose's modular Sidon construction modulo $p^2 - 1$ for every prime $p$.
* `PaperLib.Finset.maxSidonCard_def`, `PaperLib.Finset.maxSidonCard_zero`,
  `PaperLib.Finset.maxSidonCard_one`, `PaperLib.Finset.maxSidonCard_two`,
  `PaperLib.Finset.maxSidonCard_mono`, `PaperLib.Finset.card_le_maxSidonCard`,
  `PaperLib.Finset.exists_isAddSidon_subset_Icc_card_eq`,
  `PaperLib.Finset.boseSidon_card_le_maxSidonCard`,
  `PaperLib.Finset.card_le_maxSidonCard_of_subset_Icc_int`,
  `PaperLib.Finset.card_le_maxSidonCard_of_subset_Icc_nat`: extremal Sidon cardinality $f_2(N)$ and
  shifted interval bounds.
* `PaperLib.Nat.exists_prime_mul_lt_le`,
  `PaperLib.Finset.maxSidonCard_lt_sqrt_add_rpow_quarter_add_one`,
  `PaperLib.Finset.tendsto_maxSidonCard_div_sqrt`: multiplicative short-interval prime existence
  from the Prime Number Theorem and the asymptotic $f_2(N) / \sqrt{N} \to 1$.

## References

* R. C. Bose, *An affine analogue of Singer's theorem*, J. Indian Math. Soc. (N.S.) **6** (1942),
  1–15.
* P. Erdős and P. Turán, *On a problem of Sidon in additive number theory, and on some related
  problems*, J. London Math. Soc. **s1-16** (1941), no. 4, 212–215,
  `doi:10.1112/jlms/s1-16.4.212`.
* J. Cilleruelo, *Combinatorial problems in finite fields and Sidon sets*, Combinatorica **32**
  (2012), no. 5, 497–511, `doi:10.1007/s00493-012-2819-4`.
* T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  `doi:10.1007/978-3-662-28579-4`.
* Yuchen Ding, Jie Wang, *Note on unique representation bases*, arXiv:2602.07743 (2026) (source
  licensed under CC BY 4.0).

## Tags

additive combinatorics, bose construction, sidon sets, extremal combinatorics, prime number theorem
-/

public section

open Filter Finset
open scoped Topology

namespace PaperLib

/-! ### 1. Bose's modular Sidon construction -/

section BoseConstruction

private lemma orderOf_zmod_galoisTwo {p : ℕ} [Fact p.Prime] (θ : (GaloisField p 2)ˣ)
    (hgen : ∀ u : (GaloisField p 2)ˣ, u ∈ Subgroup.zpowers θ) :
    orderOf θ = p ^ 2 - 1 := by
  have htop : Subgroup.zpowers θ = ⊤ := (Subgroup.eq_top_iff' _).mpr hgen
  rw [orderOf_eq_card_of_zpowers_eq_top htop, Nat.card_units, GaloisField.card p 2 two_ne_zero]

private lemma generator_notMem_range_algebraMap {p : ℕ} [Fact p.Prime]
    (θ : (GaloisField p 2)ˣ) (hord : orderOf θ = p ^ 2 - 1) :
    (θ : GaloisField p 2) ∉ Set.range (algebraMap (ZMod p) (GaloisField p 2)) := by
  rintro ⟨a, ha⟩
  have ha0 : a ≠ 0 := by
    intro h0
    subst h0
    rw [map_zero] at ha
    exact θ.ne_zero ha.symm
  have ha_pow : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hθ_pow : θ ^ (p - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, ← ha, ← map_pow, ha_pow, map_one]
  have hdvd : orderOf θ ∣ p - 1 := orderOf_dvd_of_pow_eq_one hθ_pow
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp2
  have hle : p ^ 2 - 1 ≤ p - 1 := hord ▸ Nat.le_of_dvd hpos hdvd
  have hsq : 1 ≤ p ^ 2 := by nlinarith
  zify [hsq, show 1 ≤ p by omega] at hle
  nlinarith

private lemma zmod_linear_indep_gen {p : ℕ} [Fact p.Prime] {u₀ : GaloisField p 2}
    (hu₀ : u₀ ∉ Set.range (algebraMap (ZMod p) (GaloisField p 2)))
    {α β : ZMod p} (h : algebraMap (ZMod p) (GaloisField p 2) α * u₀ +
      algebraMap (ZMod p) (GaloisField p 2) β = 0) :
    α = 0 ∧ β = 0 := by
  have hα : α = 0 := by
    by_contra hne
    exfalso
    apply hu₀
    refine ⟨-β * α⁻¹, ?_⟩
    rw [map_mul, map_neg, map_inv₀]
    have halg : algebraMap (ZMod p) (GaloisField p 2) α ≠ 0 := by
      intro hz
      exact hne ((algebraMap (ZMod p) (GaloisField p 2)).injective (hz.trans (map_zero _).symm))
    apply mul_left_cancel₀ halg
    calc
      algebraMap (ZMod p) (GaloisField p 2) α *
          (-algebraMap (ZMod p) (GaloisField p 2) β * (algebraMap (ZMod p) (GaloisField p 2) α)⁻¹) =
          -(algebraMap (ZMod p) (GaloisField p 2) β *
            (algebraMap (ZMod p) (GaloisField p 2) α *
              (algebraMap (ZMod p) (GaloisField p 2) α)⁻¹)) := by
            ring
      _ = -algebraMap (ZMod p) (GaloisField p 2) β := by rw [mul_inv_cancel₀ halg, mul_one]
      _ = algebraMap (ZMod p) (GaloisField p 2) α * u₀ := (eq_neg_of_add_eq_zero_left h).symm
  refine ⟨hα, ?_⟩
  subst hα
  rw [map_zero, zero_mul, zero_add] at h
  exact (algebraMap (ZMod p) (GaloisField p 2)).injective (h.trans (map_zero _).symm)

private lemma exists_pow_succ_eq_of_generator {p : ℕ} [Fact p.Prime] (θ : (GaloisField p 2)ˣ)
    (hgen : ∀ u : (GaloisField p 2)ˣ, u ∈ Subgroup.zpowers θ) (u : (GaloisField p 2)ˣ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ^ 2 - 1 ∧ θ ^ k = u := by
  have hord := orderOf_zmod_galoisTwo θ hgen
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq : 1 ≤ p ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  obtain ⟨n, (hn : θ ^ n = u)⟩ := mem_powers_iff_mem_zpowers.mpr (hgen u)
  let r : ℕ := n % (p ^ 2 - 1)
  have hr_lt : r < p ^ 2 - 1 := Nat.mod_lt n hq
  have hr_pow : θ ^ r = u := by
    dsimp only [r]
    rw [← hord, pow_mod_orderOf, hn]
  by_cases hr0 : r = 0
  · refine ⟨p ^ 2 - 1, hq, le_rfl, ?_⟩
    rw [← hord, pow_orderOf_eq_one, ← hr_pow, hr0, pow_zero]
  · exact ⟨r, Nat.pos_of_ne_zero hr0, hr_lt.le, hr_pow⟩

private lemma pow_eq_of_modEq_sq_sub_one {p : ℕ} [Fact p.Prime] (θ : (GaloisField p 2)ˣ)
    (hord : orderOf θ = p ^ 2 - 1) {m n : ℕ} (hmod : m ≡ n [MOD p ^ 2 - 1]) :
    θ ^ m = θ ^ n :=
  pow_eq_pow_iff_modEq.mpr (hord ▸ hmod)

namespace Nat

private lemma exists_boseSidon_seq_aux (p : ℕ) [Fact p.Prime] :
    ∃ g : Fin p → ℕ, (∀ i, 1 ≤ g i ∧ g i ≤ p ^ 2 - 1) ∧
      ∀ i j k l : Fin p, i ≤ j → k ≤ l →
        g i + g j ≡ g k + g l [MOD p ^ 2 - 1] → i = k ∧ j = l := by
  classical
  -- Step 1: Choose a generator `θ` of `(GaloisField p 2)ˣ` and lift `θ + i` to exponents in
  -- `{1, ..., p ^ 2 - 1}`.
  obtain ⟨θ, hgen⟩ := IsCyclic.exists_generator (α := (GaloisField p 2)ˣ)
  have hord := orderOf_zmod_galoisTwo θ hgen
  have hu₀ : (θ : GaloisField p 2) ∉ Set.range (algebraMap (ZMod p) (GaloisField p 2)) :=
    generator_notMem_range_algebraMap θ hord
  let x : Fin p → (GaloisField p 2)ˣ := fun i ↦
    Units.mk0 ((θ : GaloisField p 2) + algebraMap (ZMod p) (GaloisField p 2) (i : ZMod p))
      fun h0 ↦ hu₀ ⟨-(i : ZMod p), by
        rw [map_neg]
        exact (eq_neg_of_add_eq_zero_left h0).symm⟩
  have hpow : ∀ i : Fin p, ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ^ 2 - 1 ∧ θ ^ k = x i :=
    fun i ↦ exists_pow_succ_eq_of_generator θ hgen (x i)
  let g : Fin p → ℕ := fun i ↦ (hpow i).choose
  refine ⟨g, fun i ↦ ⟨(hpow i).choose_spec.1, (hpow i).choose_spec.2.1⟩,
    fun i j k l hij hkl hmod ↦ ?_⟩
  -- Step 2: Convert sum congruence mod `p ^ 2 - 1` into product equality in `GaloisField p 2`.
  have hθpow : θ ^ (g i + g j) = θ ^ (g k + g l) := pow_eq_of_modEq_sq_sub_one θ hord hmod
  have hx_mul : x i * x j = x k * x l := by
    have hi := (hpow i).choose_spec.2.2
    have hj := (hpow j).choose_spec.2.2
    have hk := (hpow k).choose_spec.2.2
    have hl := (hpow l).choose_spec.2.2
    rw [← hi, ← hj, ← hk, ← hl, ← pow_add, ← pow_add, hθpow]
  have hK : ((θ : GaloisField p 2) + algebraMap (ZMod p) (GaloisField p 2) (i : ZMod p)) *
        ((θ : GaloisField p 2) + algebraMap (ZMod p) (GaloisField p 2) (j : ZMod p)) =
      ((θ : GaloisField p 2) + algebraMap (ZMod p) (GaloisField p 2) (k : ZMod p)) *
        ((θ : GaloisField p 2) + algebraMap (ZMod p) (GaloisField p 2) (l : ZMod p)) := by
    simpa [x] using congrArg Units.val hx_mul
  -- Step 3: Compare coefficients over the `ZMod p`-basis `{1, θ}` and solve the quadratic pair.
  let u₀ : GaloisField p 2 := θ
  let a : ZMod p := (i : ZMod p)
  let b : ZMod p := (j : ZMod p)
  let c : ZMod p := (k : ZMod p)
  let d : ZMod p := (l : ZMod p)
  have hlin : algebraMap (ZMod p) (GaloisField p 2) (a + b - (c + d)) * u₀ +
      algebraMap (ZMod p) (GaloisField p 2) (a * b - c * d) = 0 := by
    simp only [map_sub, map_add, map_mul]
    linear_combination hK
  obtain ⟨hsum0, hprod0⟩ := zmod_linear_indep_gen hu₀ hlin
  have hsum : a + b = c + d := sub_eq_zero.mp hsum0
  have hprod : a * b = c * d := sub_eq_zero.mp hprod0
  have hfac : (a - c) * (a - d) = 0 := by
    calc
      (a - c) * (a - d) = a ^ 2 - (c + d) * a + c * d := by ring
      _ = a ^ 2 - (a + b) * a + a * b := by rw [← hsum, ← hprod]
      _ = 0 := by ring
  have hfin_eq : ∀ {r s : Fin p}, (r : ZMod p) = (s : ZMod p) → r = s := by
    intro r s hrs
    have hval := congrArg ZMod.val hrs
    rw [ZMod.val_natCast_of_lt r.isLt, ZMod.val_natCast_of_lt s.isLt] at hval
    exact Fin.ext hval
  rcases _root_.mul_eq_zero.mp hfac with hac0 | had0
  · have hac : a = c := sub_eq_zero.mp hac0
    have hbd : b = d := by linear_combination hsum - hac
    exact ⟨hfin_eq hac, hfin_eq hbd⟩
  · have had : a = d := sub_eq_zero.mp had0
    have hbc : b = c := by linear_combination hsum - had
    have hil : i = l := hfin_eq had
    have hjk : j = k := hfin_eq hbc
    subst hil; subst hjk
    exact ⟨le_antisymm hij hkl, le_antisymm hkl hij⟩

/-- **Bose's modular Sidon theorem**: for every prime $p$ (including $p = 2$), there exists a
sequence $g : \mathrm{Fin}\, p \to \mathbb{N}$ taking values in $\{1, \dots, p^2 - 1\}$ such that
all unordered pairwise sums $g(i) + g(j)$ ($i \le j$) lie in distinct residue classes modulo
$p^2 - 1$. -/
theorem exists_boseSidon_seq {p : ℕ} (hp : p.Prime) :
    ∃ g : Fin p → ℕ, (∀ i, 1 ≤ g i ∧ g i ≤ p ^ 2 - 1) ∧
      ∀ i j k l : Fin p, i ≤ j → k ≤ l →
        g i + g j ≡ g k + g l [MOD p ^ 2 - 1] → i = k ∧ j = l :=
  @exists_boseSidon_seq_aux p ⟨hp⟩

end Nat

namespace Finset

/-- **Bose's modular Sidon set (finset existence)**: for every prime $p$, there exists a subset
$S \subseteq \{1, \dots, p^2 - 1\}$ of cardinality $p$ whose pairwise sums are distinct modulo
$p^2 - 1$. -/
theorem exists_isAddSidon_mod_sq_sub_one {p : ℕ} (hp : p.Prime) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 (p ^ 2 - 1) ∧ #S = p ∧
      ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
        a + b ≡ c + d [MOD p ^ 2 - 1] → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨g, hbnd, hdistinct⟩ := Nat.exists_boseSidon_seq hp
  have hinj : Function.Injective g := by
    intro i j hij
    rcases le_total i j with hle | hle
    · have hmod : g i + g i ≡ g i + g j [MOD p ^ 2 - 1] := by rw [hij]
      exact (hdistinct i i i j le_rfl hle hmod).2
    · have hmod : g j + g i ≡ g j + g j [MOD p ^ 2 - 1] := by rw [hij]
      exact (hdistinct j i j j hle le_rfl hmod).2
  refine ⟨univ.image g, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact mem_Icc.mpr (hbnd i)
  · rw [card_image_of_injective _ hinj, card_fin]
  · intro a ha b hb c hc d hd hmod
    rcases mem_image.mp ha with ⟨i, _, rfl⟩
    rcases mem_image.mp hb with ⟨j, _, rfl⟩
    rcases mem_image.mp hc with ⟨k, _, rfl⟩
    rcases mem_image.mp hd with ⟨l, _, rfl⟩
    rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
    · obtain ⟨rfl, rfl⟩ := hdistinct i j k l hij hkl hmod
      exact Or.inl ⟨rfl, rfl⟩
    · have hmod' : g i + g j ≡ g l + g k [MOD p ^ 2 - 1] := by simpa [add_comm] using hmod
      obtain ⟨rfl, rfl⟩ := hdistinct i j l k hij hlk hmod'
      exact Or.inr ⟨rfl, rfl⟩
    · have hmod' : g j + g i ≡ g k + g l [MOD p ^ 2 - 1] := by simpa [add_comm] using hmod
      obtain ⟨rfl, rfl⟩ := hdistinct j i k l hji hkl hmod'
      exact Or.inr ⟨rfl, rfl⟩
    · have hmod' : g j + g i ≡ g l + g k [MOD p ^ 2 - 1] := by simpa [add_comm] using hmod
      obtain ⟨rfl, rfl⟩ := hdistinct j i l k hji hlk hmod'
      exact Or.inl ⟨rfl, rfl⟩

/-- Bose's canonical $p$-element modular Sidon set in `{1, ..., p ^ 2 - 1}` for a prime $p$. -/
@[expose] noncomputable def boseSidon (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (exists_isAddSidon_mod_sq_sub_one (Fact.out : p.Prime)).choose

/-- Bose's set `PaperLib.Finset.boseSidon p` is contained in `{1, ..., p ^ 2 - 1}`. -/
theorem boseSidon_subset_Icc (p : ℕ) [Fact p.Prime] :
    boseSidon p ⊆ Icc 1 (p ^ 2 - 1) :=
  (exists_isAddSidon_mod_sq_sub_one (Fact.out : p.Prime)).choose_spec.1

/-- Bose's set `PaperLib.Finset.boseSidon p` has cardinality `p`. -/
@[simp]
theorem card_boseSidon (p : ℕ) [Fact p.Prime] : #(boseSidon p) = p :=
  (exists_isAddSidon_mod_sq_sub_one (Fact.out : p.Prime)).choose_spec.2.1

/-- Unordered pairwise sums of elements in `PaperLib.Finset.boseSidon p` are distinct modulo
`p ^ 2 - 1`. -/
theorem modEq_add_imp_of_mem_boseSidon {p : ℕ} [Fact p.Prime]
    {a b c d : ℕ} (ha : a ∈ boseSidon p) (hb : b ∈ boseSidon p)
    (hc : c ∈ boseSidon p) (hd : d ∈ boseSidon p) (hmod : a + b ≡ c + d [MOD p ^ 2 - 1]) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  (exists_isAddSidon_mod_sq_sub_one (Fact.out : p.Prime)).choose_spec.2.2 ha hb hc hd hmod

/-- The image of `PaperLib.Finset.boseSidon p` in `ZMod (p ^ 2 - 1)` is an additive Sidon set. -/
theorem isAddSidon_boseSidon_zmod (p : ℕ) [Fact p.Prime] :
    Set.IsAddSidon
      (((boseSidon p).image (Nat.cast : ℕ → ZMod (p ^ 2 - 1)) :
        Finset (ZMod (p ^ 2 - 1))) : Set (ZMod (p ^ 2 - 1))) := by
  intro x hx y hy z hz w hw hsum
  simp only [mem_coe, mem_image] at hx hy hz hw
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  rcases hz with ⟨c, hc, rfl⟩
  rcases hw with ⟨d, hd, rfl⟩
  have hmod : a + b ≡ c + d [MOD p ^ 2 - 1] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Nat.cast_add] using hsum
  rcases modEq_add_imp_of_mem_boseSidon ha hb hc hd hmod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Bose's set `PaperLib.Finset.boseSidon p` is an additive Sidon set in `ℕ`. -/
theorem isAddSidon_boseSidon (p : ℕ) [Fact p.Prime] :
    Set.IsAddSidon (boseSidon p : Set ℕ) := by
  intro a ha b hb c hc d hd hsum
  exact modEq_add_imp_of_mem_boseSidon ha hb hc hd (by rw [hsum])

-- Explicit Bose-type modular Sidon witnesses for `p = 2` (`ZMod 3`) and `p = 3` (`ZMod 8`).
example : Set.IsAddSidon (({(1 : ZMod 3), 2} : Finset (ZMod 3)) : Set (ZMod 3)) := by
  decide

example : Set.IsAddSidon (({(1 : ZMod 8), 2, 4} : Finset (ZMod 8)) : Set (ZMod 8)) := by
  decide

end Finset

end BoseConstruction

/-! ### 2. Extremal Sidon cardinality and shifted interval bounds -/

namespace Finset

/-- The maximum cardinality $f_2(N)$ of an additive Sidon subset of `{1, ..., N}`. -/
@[expose] def maxSidonCard (N : ℕ) : ℕ :=
  ((Icc 1 N).powerset.filter fun S : Finset ℕ ↦ Set.IsAddSidon (S : Set ℕ)).sup card

/-- Definitional equality unfolding `PaperLib.Finset.maxSidonCard N`. -/
theorem maxSidonCard_def (N : ℕ) :
    maxSidonCard N =
      ((Icc 1 N).powerset.filter fun S : Finset ℕ ↦ Set.IsAddSidon (S : Set ℕ)).sup card :=
  rfl

/-- At $N = 0$, the interval `{1, ..., 0}` is empty, so `PaperLib.Finset.maxSidonCard 0 = 0`. -/
@[simp, grind =]
theorem maxSidonCard_zero : maxSidonCard 0 = 0 := by
  simp [maxSidonCard_def]

/-- Any Sidon subset `S ⊆ Finset.Icc 1 N` has cardinality at most
`PaperLib.Finset.maxSidonCard N`. -/
theorem card_le_maxSidonCard {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hSid : Set.IsAddSidon (S : Set ℕ)) : #S ≤ maxSidonCard N := by
  rw [maxSidonCard_def]
  exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr hS, hSid⟩)

/-- Every interval `{1, ..., N}` admits an additive Sidon subset achieving cardinality
`PaperLib.Finset.maxSidonCard N`. -/
theorem exists_isAddSidon_subset_Icc_card_eq (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ Set.IsAddSidon (S : Set ℕ) ∧ #S = maxSidonCard N := by
  classical
  let F := (Icc 1 N).powerset.filter fun S : Finset ℕ ↦ Set.IsAddSidon (S : Set ℕ)
  have hFne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨S, hSF, hmax⟩ := exists_mem_eq_sup F hFne card
  rw [mem_filter, mem_powerset] at hSF
  exact ⟨S, hSF.1, hSF.2, hmax.symm⟩

/-- At $N = 1$, `PaperLib.Finset.maxSidonCard 1 = 1`. -/
@[simp, grind =]
theorem maxSidonCard_one : maxSidonCard 1 = 1 := by
  apply le_antisymm
  · obtain ⟨S, hS, _, hcard⟩ := exists_isAddSidon_subset_Icc_card_eq 1
    rw [← hcard]
    exact (card_le_card hS).trans_eq (by decide)
  · exact card_le_maxSidonCard (S := {1}) (by decide) (by simp)

/-- At $N = 2$, `PaperLib.Finset.maxSidonCard 2 = 2`. -/
theorem maxSidonCard_two : maxSidonCard 2 = 2 := by
  apply le_antisymm
  · obtain ⟨S, hS, _, hcard⟩ := exists_isAddSidon_subset_Icc_card_eq 2
    rw [← hcard]
    exact (card_le_card hS).trans_eq (by decide)
  · refine card_le_maxSidonCard (S := {1, 2}) (by decide) ?_
    decide

/-- `PaperLib.Finset.maxSidonCard` is monotone in $N$. -/
@[gcongr]
theorem maxSidonCard_mono {M N : ℕ} (hMN : M ≤ N) : maxSidonCard M ≤ maxSidonCard N := by
  obtain ⟨S, hS, hSid, hcard⟩ := exists_isAddSidon_subset_Icc_card_eq M
  rw [← hcard]
  exact card_le_maxSidonCard (hS.trans (Icc_subset_Icc_right hMN)) hSid

/-- Bose's construction implies `p ≤ PaperLib.Finset.maxSidonCard (p ^ 2 - 1)` for every
prime `p`. -/
theorem boseSidon_card_le_maxSidonCard (p : ℕ) [Fact p.Prime] :
    p ≤ maxSidonCard (p ^ 2 - 1) := by
  nth_rw 1 [← card_boseSidon p]
  exact card_le_maxSidonCard (boseSidon_subset_Icc p) (isAddSidon_boseSidon p)

/-- Translation invariance bound in `ℤ`: every finite additive Sidon subset
`S ⊆ Icc (m + 1) (m + N)` of `ℤ` has cardinality at most `PaperLib.Finset.maxSidonCard N`. -/
theorem card_le_maxSidonCard_of_subset_Icc_int {S : Finset ℤ} {m : ℤ} {N : ℕ}
    (hS : S ⊆ Icc (m + 1) (m + N)) (hSid : Set.IsAddSidon (S : Set ℤ)) :
    #S ≤ maxSidonCard N := by
  let f : ℤ → ℕ := fun x ↦ (x - m).toNat
  have hf_mem : ∀ x ∈ S, 1 ≤ x - m ∧ x - m ≤ N := by
    intro x hx
    have hIcc := mem_Icc.mp (hS hx)
    omega
  have hf_eq : ∀ x ∈ S, ((f x : ℕ) : ℤ) = x - m :=
    fun x hx ↦ Int.toNat_of_nonneg (by have hx_mem := hf_mem x hx; omega)
  have hinj : (S : Set ℤ).InjOn f := by
    intro x hx y hy hxy
    have hx' := hf_eq x hx
    have hy' := hf_eq y hy
    omega
  have hsub : S.image f ⊆ Icc 1 N := by
    intro y hy
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx' := hf_mem x hx
    have hfeq := hf_eq x hx
    rw [mem_Icc]
    omega
  have hSid' : Set.IsAddSidon ((S.image f : Finset ℕ) : Set ℕ) := by
    intro u hu v hv w hw z hz huvwz
    simp only [mem_coe, mem_image] at hu hv hw hz
    rcases hu with ⟨a, ha, rfl⟩
    rcases hv with ⟨b, hb, rfl⟩
    rcases hw with ⟨c, hc, rfl⟩
    rcases hz with ⟨d, hd, rfl⟩
    have haeq := hf_eq a ha
    have hbeq := hf_eq b hb
    have hceq := hf_eq c hc
    have hdeq := hf_eq d hd
    have hsumZ : a + b = c + d := by
      have hcast : ((f a + f b : ℕ) : ℤ) = ((f c + f d : ℕ) : ℤ) := congrArg Nat.cast huvwz
      push_cast at hcast
      omega
    rcases hSid ha hb hc hd hsumZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  rw [← card_image_of_injOn hinj]
  exact card_le_maxSidonCard hsub hSid'

/-- Translation invariance bound in `ℕ`: every finite additive Sidon subset
`S ⊆ Icc (m + 1) (m + N)` of `ℕ` has cardinality at most `PaperLib.Finset.maxSidonCard N`. -/
theorem card_le_maxSidonCard_of_subset_Icc_nat {S : Finset ℕ} {m N : ℕ}
    (hS : S ⊆ Icc (m + 1) (m + N)) (hSid : Set.IsAddSidon (S : Set ℕ)) :
    #S ≤ maxSidonCard N := by
  let S' : Finset ℤ := S.image (Nat.cast : ℕ → ℤ)
  have hS' : S' ⊆ Icc ((m : ℤ) + 1) ((m : ℤ) + N) := by
    intro z hz
    rcases mem_image.mp hz with ⟨a, ha, rfl⟩
    have haI := mem_Icc.mp (hS ha)
    rw [mem_Icc]
    omega
  have hSid' : Set.IsAddSidon (S' : Set ℤ) := by
    intro a ha b hb c hc d hd habcd
    simp only [S', mem_coe, mem_image] at ha hb hc hd
    rcases ha with ⟨a₀, ha₀, rfl⟩
    rcases hb with ⟨b₀, hb₀, rfl⟩
    rcases hc with ⟨c₀, hc₀, rfl⟩
    rcases hd with ⟨d₀, hd₀, rfl⟩
    have hnat : a₀ + b₀ = c₀ + d₀ := Int.natCast_inj.mp (by push_cast; exact habcd)
    rcases hSid ha₀ hb₀ hc₀ hd₀ hnat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hcard : #S' = #S := card_image_of_injective _ Nat.cast_injective
  rw [← hcard]
  exact card_le_maxSidonCard_of_subset_Icc_int hS' hSid'

end Finset

/-! ### 3. Prime interval existence and asymptotic formula `f_2(N) ~ √N` -/

namespace Nat

private lemma tendsto_log_div_log_mul_left {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ Real.log u / Real.log (c * u)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun u : ℝ ↦ Real.log c * (Real.log u)⁻¹ + 1)
      atTop (𝓝 (Real.log c * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
  have hu0 : u ≠ 0 := by linarith
  have hlogu : Real.log u ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul hc.ne' hu0]
  field_simp [hlogu]

/-- **Multiplicative short-interval prime existence**: for every $c \in (0, 1)$, all sufficiently
large real numbers $u$ admit a prime $p$ satisfying $c u < p \le u$. -/
theorem exists_prime_mul_lt_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᶠ u : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ c * u < (p : ℝ) ∧ (p : ℝ) ≤ u := by
  -- Step 1: Apply the rational PNT at `u` and `c * u` to get `π(⌊u⌋) - π(⌊c * u⌋) > 0`
  -- eventually.
  have hPNT := _root_.Nat.tendsto_primeCounting_floor_div_div_log
  have hPNTc :
      Tendsto (fun u : ℝ ↦ (_root_.Nat.primeCounting ⌊c * u⌋₊ : ℝ) / ((c * u) / Real.log (c * u)))
        atTop (𝓝 1) :=
    hPNT.comp (tendsto_id.const_mul_atTop hc0)
  have hc_term : Tendsto (fun u : ℝ ↦ (_root_.Nat.primeCounting ⌊c * u⌋₊ : ℝ) / (u / Real.log u))
      atTop (𝓝 c) := by
    have hprod := (hPNTc.mul (tendsto_log_div_log_mul_left hc0)).const_mul c
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with u hu
    have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
    have hcu2 : 2 ≤ c * u := by
      have h := (le_max_right (2 : ℝ) (2 / c)).trans hu
      have hmul := mul_le_mul_of_nonneg_left h hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at hmul
    have hu0 : u ≠ 0 := by linarith
    have hlogu : Real.log u ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogcu : Real.log (c * u) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hc0.ne', hu0, hlogu, hlogcu]
  have hdiff : Tendsto
      (fun u : ℝ ↦ ((_root_.Nat.primeCounting ⌊u⌋₊ : ℝ) -
        (_root_.Nat.primeCounting ⌊c * u⌋₊ : ℝ)) / (u / Real.log u)) atTop (𝓝 (1 - c)) := by
    have hsub := hPNT.sub hc_term
    exact hsub.congr fun u ↦ (sub_div _ _ _).symm
  have hpos_lim : 0 < 1 - c := sub_pos.mpr hc1
  have hdiff_pos : ∀ᶠ u : ℝ in atTop,
      0 < ((_root_.Nat.primeCounting ⌊u⌋₊ : ℝ) - (_root_.Nat.primeCounting ⌊c * u⌋₊ : ℝ)) /
        (u / Real.log u) :=
    hdiff.eventually (Ioi_mem_nhds hpos_lim)
  -- Step 2: Extract a prime `p ∈ (⌊c * u⌋, ⌊u⌋]` and convert floor bounds to `c * u < p ≤ u`.
  filter_upwards [eventually_ge_atTop (max 2 (2 / c)), hdiff_pos] with u hu hquo
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have hcu_nn : 0 ≤ c * u := mul_nonneg hc0.le (by linarith)
  have hdiv_pos : 0 < u / Real.log u := _root_.div_pos (by linarith) (Real.log_pos (by linarith))
  have hnum_pos :
      (0 : ℝ) < (_root_.Nat.primeCounting ⌊u⌋₊ : ℝ) - (_root_.Nat.primeCounting ⌊c * u⌋₊ : ℝ) :=
    (div_pos_iff_of_pos_right hdiv_pos).mp hquo
  have hle_pi : _root_.Nat.primeCounting ⌊c * u⌋₊ < _root_.Nat.primeCounting ⌊u⌋₊ := by
    have : (_root_.Nat.primeCounting ⌊c * u⌋₊ : ℝ) < (_root_.Nat.primeCounting ⌊u⌋₊ : ℝ) := by
      linarith
    exact_mod_cast this
  have hsub_cu : u = c * u + (1 - c) * u := by ring
  have hcard : 0 < ((Ioc ⌊c * u⌋₊ ⌊u⌋₊).filter _root_.Nat.Prime).card := by
    have hle_fl : ⌊c * u⌋₊ ≤ ⌊u⌋₊ := _root_.Nat.floor_le_floor (by nlinarith)
    rw [_root_.Nat.card_primes_Ioc_eq_primeCounting_sub hle_fl]
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  have hmem : p ∈ (Ioc ⌊c * u⌋₊ ⌊c * u + (1 - c) * u⌋₊).filter _root_.Nat.Prime := by
    rwa [← hsub_cu]
  obtain ⟨hprime, hgt, hle⟩ := (_root_.Nat.mem_primes_Ioc_floor_iff hcu_nn (by nlinarith)).mp hmem
  exact ⟨p, hprime, hgt, by linarith⟩

end Nat

namespace Finset

/-- Upper Erdős–Turán bound on `PaperLib.Finset.maxSidonCard N` for `N ≥ 1`. -/
theorem maxSidonCard_lt_sqrt_add_rpow_quarter_add_one {N : ℕ} (hN : 1 ≤ N) :
    (maxSidonCard N : ℝ) < Real.sqrt (N + 1) + ((N : ℝ) + 1) ^ (1 / 4 : ℝ) + 1 := by
  obtain ⟨S, hS, hSid, hcard⟩ := exists_isAddSidon_subset_Icc_card_eq N
  have hrange : S ⊆ range (N + 1) := by
    intro x hx
    rw [mem_range]
    have hx' := mem_Icc.mp (hS hx)
    omega
  have hbound := card_lt_sqrt_add_rpow_quarter_add_one (N := N + 1) (by omega) hrange hSid
  simpa [hcard] using hbound

private lemma tendsto_natCast_sqrt_atTop : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈max b 0 ^ 2⌉₊, fun N hN ↦ ?_⟩
  have hsq : max b 0 ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  calc
    b ≤ max b 0 := le_max_left _ _
    _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
    _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hsq

private lemma tendsto_erdosTuran_bound_div_sqrt :
    Tendsto (fun N : ℕ ↦
      (Real.sqrt ((N : ℝ) + 1) + ((N : ℝ) + 1) ^ (1 / 4 : ℝ) + 1) / Real.sqrt N)
      atTop (𝓝 1) := by
  have hsqrt1 : Tendsto (fun N : ℕ ↦ Real.sqrt (1 + 1 / (N : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using h1.sqrt
  have hrpow : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (1 / 4 : ℝ) / Real.sqrt N)
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun N : ℕ ↦ (1 + 1 / (N : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun N : ℕ ↦ 1 + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa using hnum.div_atTop tendsto_natCast_atTop_atTop
    have hfourth : Tendsto (fun N : ℕ ↦ ((1 + 1 / (N : ℝ)) / (N : ℝ)) ^ (1 / 4 : ℝ))
        atTop (𝓝 0) := by
      have hp : ((0 : ℝ) < 1 / 4) := by norm_num
      have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr hp.le)
      have hcomp : Tendsto (fun N : ℕ ↦ ((1 + 1 / (N : ℝ)) / (N : ℝ)) ^ (1 / 4 : ℝ))
          atTop (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) := hcont.tendsto.comp hbase
      rwa [Real.zero_rpow hp.ne'] at hcomp
    refine hfourth.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h1 : (1 + 1 / (N : ℝ)) / (N : ℝ) = ((N : ℝ) + 1) / (N : ℝ) ^ 2 := by
      field_simp [hNpos.ne']
    rw [h1, Real.div_rpow (by positivity) (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hNpos.le]
    norm_num
  have hinv_sqrt : Tendsto (fun N : ℕ ↦ 1 / Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_sqrt_atTop
  have hsum := (hsqrt1.add hrpow).add hinv_sqrt
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hratio : Real.sqrt ((N : ℝ) + 1) / Real.sqrt N = Real.sqrt (1 + 1 / (N : ℝ)) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hNpos.ne']
  rw [add_div, add_div, hratio]

/-- **Asymptotic formula for maximal Sidon sets**: `maxSidonCard N / √N → 1` as `N → ∞`. -/
theorem tendsto_maxSidonCard_div_sqrt :
    Tendsto (fun N : ℕ ↦ (maxSidonCard N : ℝ) / Real.sqrt N) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Step 1: Set `δ = min (ε / 2) (1 / 2)` so `(1 - δ) √N < p ≤ √N` holds eventually.
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hc0 : 0 < 1 - δ := by linarith
  have hc1 : 1 - δ < 1 := by linarith
  have hprimes_sqrt : ∀ᶠ N : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ (1 - δ) * Real.sqrt N < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt N :=
    tendsto_natCast_sqrt_atTop.eventually (Nat.exists_prime_mul_lt_le hc0 hc1)
  -- Step 2: Combine Bose's lower bound with the normalized Erdős–Turán upper bound.
  have hupper_lt : ∀ᶠ N : ℕ in atTop,
      (Real.sqrt ((N : ℝ) + 1) + ((N : ℝ) + 1) ^ (1 / 4 : ℝ) + 1) / Real.sqrt N < 1 + ε :=
    tendsto_erdosTuran_bound_div_sqrt.eventually (gt_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop 1, hprimes_sqrt, hupper_lt] with N hN ⟨p, hp, hplo, hphi⟩ hup
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hp_sq_le : p ^ 2 ≤ N := by
    have hsq : ((p : ℝ) ^ 2) ≤ (Real.sqrt N) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg p) hphi 2
    rw [Real.sq_sqrt hNpos.le] at hsq
    exact_mod_cast hsq
  have hIcc : p ^ 2 - 1 ≤ N := (Nat.sub_le _ 1).trans hp_sq_le
  have hcard_ge : p ≤ maxSidonCard N :=
    (@boseSidon_card_le_maxSidonCard p ⟨hp⟩).trans (maxSidonCard_mono hIcc)
  have hlo : 1 - ε < (maxSidonCard N : ℝ) / Real.sqrt N := by
    have h1 : 1 - δ < (p : ℝ) / Real.sqrt N := (lt_div_iff₀ hsqrt_pos).mpr hplo
    have h2 : (p : ℝ) / Real.sqrt N ≤ (maxSidonCard N : ℝ) / Real.sqrt N :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_ge) hsqrt_pos.le
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hhi : (maxSidonCard N : ℝ) / Real.sqrt N < 1 + ε := by
    have hlt := maxSidonCard_lt_sqrt_add_rpow_quarter_add_one hN
    exact ((div_lt_div_iff_of_pos_right hsqrt_pos).mpr hlt).trans hup
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Finset

end PaperLib
