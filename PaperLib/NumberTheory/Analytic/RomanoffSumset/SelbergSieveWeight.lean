module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.NumberTheory.Analytic.RomanoffSumset.SelbergSieve

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Quaternary Quadratic Solution Counts Modulo $p$ and Local Selberg Sieve Density

Prime-modulus solution counts for the diagonal quaternary quadratic congruence
$x_0^2 + x_1^2 - x_2^2 - x_3^2 \equiv m \pmod p$ (with $p \nmid 2m$) and the resulting local
Selberg sieve density bounds (re-exporting `PaperLib.NumberTheory.RomanoffSumset.SelbergSieve`):

1. **Exact total count** (`quatSolCountMod_eq`): for any odd prime $p \nmid m$,
   $N_p(m) = p(p^2 - 1)$.
2. **Coordinate-vanishing counts** (`quatSubSolCountMod_singleton_le_and_ge`,
   `quatSubSolCountMod_pair_le`): for $p \nmid 2m$, setting one coordinate to $0$ yields
   $p^2 - p \le N_p(m; \{j\}) \le p^2 + p$, and setting two distinct coordinates to $0$ yields
   $N_p(m; \{i, j\}) \le p + 1$ (via hyperbola factorization or stereographic parametrization of
   circles in $(\mathbb{Z}/p\mathbb{Z})^2$).
3. **Inclusion–exclusion and local density bounds**
   (`quatDivSolCountMod_eq_sum_nonempty_powerset`, `quatLocalDensity_bounds`): exact alternating
   sum over nonempty subsets of $\mathrm{Fin}\, 4$, and for every prime $p \ge 11$ with $p \nmid m$,
   $0 < g_p(m) < 1$ and $g_p(m) / (1 - g_p(m)) \ge 4 / p$.

## Main definitions

- `PaperLib.NumberTheory.RomanoffSumset.quatSolCountMod`
- `PaperLib.NumberTheory.RomanoffSumset.quatSubSolCountMod`
- `PaperLib.NumberTheory.RomanoffSumset.quatDivSolCountMod`
- `PaperLib.NumberTheory.RomanoffSumset.quatLocalDensity`

## Main results

- `PaperLib.NumberTheory.RomanoffSumset.quatSolCountMod_eq`
- `PaperLib.NumberTheory.RomanoffSumset.quatSubSolCountMod_singleton_le_and_ge`
- `PaperLib.NumberTheory.RomanoffSumset.quatSubSolCountMod_pair_le`
- `PaperLib.NumberTheory.RomanoffSumset.quatDivSolCountMod_eq_sum_nonempty_powerset`
- `PaperLib.NumberTheory.RomanoffSumset.quatLocalDensity_bounds`

## References

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, 2008.
- J. Friedlander and H. Iwaniec, *Opera de Cribro*, AMS Colloquium Publications **57**,
  Amer. Math. Soc., Providence, RI, 2010. DOI: `10.1090/coll/057`.
-/

public section

open Finset

namespace PaperLib.NumberTheory.RomanoffSumset

/-- Number of solutions $x \in (\mathbb{Z}/p\mathbb{Z})^4$ to
$x_0^2 + x_1^2 - x_2^2 - x_3^2 \equiv m \pmod p$ (and $0$ when $p = 0$). -/
@[expose] def quatSolCountMod (p : ℕ) (m : ℤ) : ℕ :=
  match p with
  | 0 => 0
  | p' + 1 =>
    ((Finset.univ : Finset (Fin 4 → ZMod (p' + 1))).filter
      fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = (m : ZMod (p' + 1))).card

/-- Number of solutions $x \in (\mathbb{Z}/p\mathbb{Z})^4$ to
$x_0^2 + x_1^2 - x_2^2 - x_3^2 \equiv m \pmod p$ with $x_j = 0$ for all $j \in I$. -/
@[expose] def quatSubSolCountMod (p : ℕ) (m : ℤ) (I : Finset (Fin 4)) : ℕ :=
  match p with
  | 0 => 0
  | p' + 1 =>
    ((Finset.univ : Finset (Fin 4 → ZMod (p' + 1))).filter
      fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = (m : ZMod (p' + 1)) ∧
        ∀ j ∈ I, x j = 0).card

/-- With no vanishing coordinates ($I = \emptyset$), `quatSubSolCountMod` equals
`quatSolCountMod`. -/
@[simp] theorem quatSubSolCountMod_empty (p : ℕ) (m : ℤ) :
    quatSubSolCountMod p m ∅ = quatSolCountMod p m := by
  cases p with
  | zero => rfl
  | succ p' => simp [quatSubSolCountMod, quatSolCountMod]

/-- Number of solutions $x \in (\mathbb{Z}/p\mathbb{Z})^4$ to
$x_0^2 + x_1^2 - x_2^2 - x_3^2 \equiv m \pmod p$ having at least one zero coordinate. -/
@[expose] def quatDivSolCountMod (p : ℕ) (m : ℤ) : ℕ :=
  match p with
  | 0 => 0
  | p' + 1 =>
    ((Finset.univ : Finset (Fin 4 → ZMod (p' + 1))).filter
      fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = (m : ZMod (p' + 1)) ∧
        ∃ j : Fin 4, x j = 0).card

/-- Local prime-modulus vanishing density for $x_0^2 + x_1^2 - x_2^2 - x_3^2 \equiv m \pmod p$. -/
@[expose] noncomputable def quatLocalDensity (p : ℕ) (m : ℤ) : ℝ :=
  (quatDivSolCountMod p m : ℝ) / (quatSolCountMod p m : ℝ)

/-- Definitional unfolding of `quatLocalDensity`. -/
theorem quatLocalDensity_def (p : ℕ) (m : ℤ) :
    quatLocalDensity p m = (quatDivSolCountMod p m : ℝ) / (quatSolCountMod p m : ℝ) := by rfl

private lemma quatSolCountMod_eq_zmod {p : ℕ} [NeZero p] (m : ℤ) :
    quatSolCountMod p m =
      ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
        fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = (m : ZMod p)).card := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne p) with ⟨p', rfl⟩; rfl

private lemma quatSubSolCountMod_eq_zmod {p : ℕ} [NeZero p] (m : ℤ) (I : Finset (Fin 4)) :
    quatSubSolCountMod p m I =
      ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
        fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = (m : ZMod p) ∧
          ∀ j ∈ I, x j = 0).card := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne p) with ⟨p', rfl⟩; rfl

private lemma quatDivSolCountMod_eq_zmod {p : ℕ} [NeZero p] (m : ℤ) :
    quatDivSolCountMod p m =
      ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
        fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = (m : ZMod p) ∧
          ∃ j : Fin 4, x j = 0).card := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne p) with ⟨p', rfl⟩; rfl

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have := (Fact.out : p.Prime).two_le; omega

private lemma card_mul_eq_nonzero {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun x ↦ x.1 * x.2 = c).card = p - 1 := by
  rw [← show ((Finset.univ : Finset (ZMod p)).erase 0).card = p - 1 by
    rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx; refine mem_erase.mpr ⟨fun h0 ↦ hc ?_, mem_univ _⟩
    have := (mem_filter.mp hx).2; rw [h0, zero_mul] at this; exact this.symm
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (mem_filter.mp hx₁).2; have h2 := (mem_filter.mp hx₂).2
    have hne : x₁.1 ≠ 0 := fun h0 ↦ hc (by rw [h0, zero_mul] at h1; exact h1.symm)
    exact Prod.ext heq (mul_left_cancel₀ hne (by rw [h1, ← h2, heq]))
  · intro u hu; have hu0 : u ≠ 0 := (mem_erase.mp hu).1
    exact ⟨(u, c / u), mem_filter.mpr ⟨mem_univ _, mul_div_cancel₀ c hu0⟩, rfl⟩

private lemma card_sq_eq_le_two {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ((Finset.univ : Finset (ZMod p)).filter fun y ↦ y ^ 2 = a).card ≤ 2 := by
  set S := (Finset.univ : Finset (ZMod p)).filter fun y ↦ y ^ 2 = a
  rcases S.eq_empty_or_nonempty with h | ⟨y₀, hy₀⟩
  · simp [h]
  · have hsub : S ⊆ {y₀, -y₀} := fun y hy ↦ by
      have h1 : y ^ 2 = y₀ ^ 2 := (mem_filter.mp hy).2.trans (mem_filter.mp hy₀).2.symm
      rcases mul_eq_zero.mp (show (y - y₀) * (y + y₀) = 0 by linear_combination h1) with h3 | h3
      · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp h3))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (eq_neg_of_add_eq_zero_left h3)))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma card_quad4_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p} (hc : c ≠ 0) :
    ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
      fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = c).card = p * (p ^ 2 - 1) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have hbij : ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
        fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = c).card =
      ((Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
        fun y ↦ y.1.1 * y.1.2 + y.2.1 * y.2.2 = c).card := by
    refine Finset.card_bij (fun x _ ↦ ((x 0 - x 2, x 0 + x 2), (x 1 - x 3, x 1 + x 3))) ?_ ?_ ?_
    · exact fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by linear_combination (mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ heq
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨⟨h02m, h02p⟩, ⟨h13m, h13p⟩⟩
      ext i; fin_cases i
      · exact mul_left_cancel₀ h2
          (by change 2 * x₁ 0 = 2 * x₂ 0; linear_combination h02m + h02p)
      · exact mul_left_cancel₀ h2
          (by change 2 * x₁ 1 = 2 * x₂ 1; linear_combination h13m + h13p)
      · exact mul_left_cancel₀ h2
          (by change 2 * x₁ 2 = 2 * x₂ 2; linear_combination h02p - h02m)
      · exact mul_left_cancel₀ h2
          (by change 2 * x₁ 3 = 2 * x₂ 3; linear_combination h13p - h13m)
    · intro y hy
      let x : Fin 4 → ZMod p :=
        ![(y.1.1 + y.1.2) / 2, (y.2.1 + y.2.2) / 2, (y.1.2 - y.1.1) / 2, (y.2.2 - y.2.1) / 2]
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have hyc := (mem_filter.mp hy).2
        have h1 : x 0 ^ 2 - x 2 ^ 2 = y.1.1 * y.1.2 := by dsimp [x]; field_simp [h2]; ring
        have h3 : x 1 ^ 2 - x 3 ^ 2 = y.2.1 * y.2.2 := by dsimp [x]; field_simp [h2]; ring
        linear_combination h1 + h3 + hyc
      · ext <;> dsimp [x] <;> field_simp [h2] <;> ring
  rw [hbij]
  set S := (Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
    fun y ↦ y.1.1 * y.1.2 + y.2.1 * y.2.2 = c
  rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun y ↦ y.1.1 = 0)]
  have hzero : (S.filter fun y ↦ y.1.1 = 0).card = p * (p - 1) := by
    rw [← show ((Finset.univ : Finset (ZMod p)) ×ˢ
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun z ↦ z.1 * z.2 = c)).card =
        p * (p - 1) by
      rw [Finset.card_product, Finset.card_univ, ZMod.card, card_mul_eq_nonzero hc]]
    refine Finset.card_bij (fun y _ ↦ (y.1.2, y.2)) ?_ ?_ ?_
    · intro y hy
      have hyS := (mem_filter.mp (mem_filter.mp hy).1).2
      rw [(mem_filter.mp hy).2, zero_mul, zero_add] at hyS
      exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hyS⟩⟩
    · intro y₁ hy₁ y₂ hy₂ heq; rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (Prod.ext ((mem_filter.mp hy₁).2.trans (mem_filter.mp hy₂).2.symm) h1) h2
    · exact fun z hz ↦ ⟨((0, z.1), z.2), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by
        simpa using (mem_filter.mp (mem_product.mp hz).2).2⟩, rfl⟩, rfl⟩
  have hnz : (S.filter fun y ↦ ¬ y.1.1 = 0).card = (p - 1) * p ^ 2 := by
    rw [← show (((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ
        (Finset.univ : Finset (ZMod p × ZMod p))).card = (p - 1) * p ^ 2 by
      rw [Finset.card_product, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ,
        Finset.card_univ, Fintype.card_prod, ZMod.card, sq]]
    refine Finset.card_bij (fun y _ ↦ (y.1.1, y.2))
      (fun y hy ↦ mem_product.mpr ⟨mem_erase.mpr ⟨(mem_filter.mp hy).2, mem_univ _⟩, mem_univ _⟩)
      ?_ ?_
    · intro y₁ hy₁ y₂ hy₂ heq; rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hne : y₁.1.1 ≠ 0 := (mem_filter.mp hy₁).2
      have hs1 := (mem_filter.mp (mem_filter.mp hy₁).1).2
      have hs2 := (mem_filter.mp (mem_filter.mp hy₂).1).2
      have hv : y₁.1.2 = y₂.1.2 := mul_left_cancel₀ hne (by
        rw [← h1, ← h2] at hs2; linear_combination hs1 - hs2)
      exact Prod.ext (Prod.ext h1 hv) h2
    · intro z hz; have hz0 : z.1 ≠ 0 := (mem_erase.mp (mem_product.mp hz).1).1
      exact ⟨((z.1, (c - z.2.1 * z.2.2) / z.1), z.2),
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [mul_div_cancel₀ _ hz0]; ring⟩, hz0⟩, rfl⟩
  rw [hzero, hnz]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  zify [hp1, show 1 ≤ p ^ 2 by nlinarith]; ring

/-- Exact solution count for $x_0^2 + x_1^2 - x_2^2 - x_3^2 \equiv m \pmod p$ when $p$ is an odd
prime not dividing $m$: `quatSolCountMod p m = p * (p ^ 2 - 1)`. -/
theorem quatSolCountMod_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {m : ℤ}
    (hm : ¬ ((p : ℤ) ∣ m)) :
    quatSolCountMod p m = p * (p ^ 2 - 1) := by
  have hne0 : NeZero p := ⟨hp.ne_zero⟩
  rw [quatSolCountMod_eq_zmod]
  exact @card_quad4_zmod p ⟨hp⟩ hp2 (m : ZMod p)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm)

private lemma card_quad3_zmod_bounds {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (c s : ZMod p) (hs : s = 1 ∨ s = -1) :
    p ^ 2 - p ≤
      ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        fun x ↦ x.1 ^ 2 - x.2.1 ^ 2 + s * x.2.2 ^ 2 = c).card ∧
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        fun x ↦ x.1 ^ 2 - x.2.1 ^ 2 + s * x.2.2 ^ 2 = c).card ≤ p ^ 2 + p := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have hbij : ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        fun x ↦ x.1 ^ 2 - x.2.1 ^ 2 + s * x.2.2 ^ 2 = c).card =
      ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        fun y ↦ y.1 * y.2.1 + s * y.2.2 ^ 2 = c).card := by
    refine Finset.card_bij (fun x _ ↦ (x.1 - x.2.1, x.1 + x.2.1, x.2.2))
      (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by linear_combination (mem_filter.mp hx).2⟩) ?_ ?_
    · intro x₁ _ x₂ _ heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hm, hp, hz⟩
      exact Prod.ext (mul_left_cancel₀ h2 (by linear_combination hm + hp))
        (Prod.ext (mul_left_cancel₀ h2 (by linear_combination hp - hm)) hz)
    · intro y hy
      refine ⟨((y.1 + y.2.1) / 2, (y.2.1 - y.1) / 2, y.2.2), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have hyc := (mem_filter.mp hy).2
        have hsq : ((y.1 + y.2.1) / 2) ^ 2 - ((y.2.1 - y.1) / 2) ^ 2 = y.1 * y.2.1 := by
          field_simp [h2]; ring
        linear_combination hsq + hyc
      · ext <;> dsimp <;> field_simp [h2] <;> ring
  rw [hbij]
  set S := (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
    fun y ↦ y.1 * y.2.1 + s * y.2.2 ^ 2 = c
  rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun y ↦ y.1 = 0)]
  have hnz : (S.filter fun y ↦ ¬ y.1 = 0).card = p ^ 2 - p := by
    rw [← show (((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ
        (Finset.univ : Finset (ZMod p))).card = p ^ 2 - p by
      rw [Finset.card_product, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      zify [hp1, show p ≤ p ^ 2 by nlinarith]; ring]
    refine Finset.card_bij (fun y _ ↦ (y.1, y.2.2))
      (fun y hy ↦ mem_product.mpr ⟨mem_erase.mpr ⟨(mem_filter.mp hy).2, mem_univ _⟩, mem_univ _⟩)
      ?_ ?_
    · intro y₁ hy₁ y₂ hy₂ heq; rcases Prod.mk.inj heq with ⟨h1, h3⟩
      have hne : y₁.1 ≠ 0 := (mem_filter.mp hy₁).2
      have hs1 := (mem_filter.mp (mem_filter.mp hy₁).1).2
      have hs2 := (mem_filter.mp (mem_filter.mp hy₂).1).2
      have hv : y₁.2.1 = y₂.2.1 := mul_left_cancel₀ hne (by
        rw [← h1, ← h3] at hs2; linear_combination hs1 - hs2)
      exact Prod.ext h1 (Prod.ext hv h3)
    · intro z hz; have hz0 : z.1 ≠ 0 := (mem_erase.mp (mem_product.mp hz).1).1
      exact ⟨(z.1, (c - s * z.2 ^ 2) / z.1, z.2),
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [mul_div_cancel₀ _ hz0]; ring⟩, hz0⟩, rfl⟩
  have hzero_le : (S.filter fun y ↦ y.1 = 0).card ≤ 2 * p := by
    have hs_inv : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hbij0 : (S.filter fun y ↦ y.1 = 0).card =
        ((Finset.univ : Finset (ZMod p)) ×ˢ
          ((Finset.univ : Finset (ZMod p)).filter fun z ↦ z ^ 2 = s * c)).card := by
      refine Finset.card_bij (fun y _ ↦ (y.2.1, y.2.2)) ?_ ?_ ?_
      · intro y hy
        have hyS := (mem_filter.mp (mem_filter.mp hy).1).2
        rw [(mem_filter.mp hy).2, zero_mul, zero_add] at hyS
        refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        calc y.2.2 ^ 2 = (s * s) * y.2.2 ^ 2 := by rw [hs_inv, one_mul]
          _ = s * (s * y.2.2 ^ 2) := by ring
          _ = s * c := by rw [hyS]
      · intro y₁ hy₁ y₂ hy₂ heq; rcases Prod.mk.inj heq with ⟨h1, h3⟩
        exact Prod.ext ((mem_filter.mp hy₁).2.trans (mem_filter.mp hy₂).2.symm) (Prod.ext h1 h3)
      · intro z hz; have hzc := (mem_filter.mp (mem_product.mp hz).2).2
        refine ⟨(0, z.1, z.2), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩, rfl⟩
        rw [zero_mul, zero_add, hzc, ← mul_assoc, hs_inv, one_mul]
    rw [hbij0, Finset.card_product, Finset.card_univ, ZMod.card]
    exact (Nat.mul_le_mul_left p (card_sq_eq_le_two (s * c))).trans (by rw [mul_comm])
  have hp1 : p ≤ p ^ 2 := by have := (Fact.out : p.Prime).one_lt; nlinarith
  omega

/-- Singleton zero-coordinate solution count bounds for odd prime $p$ and $p \nmid m$:
$p^2 - p \le N_p(m; \{j\}) \le p^2 + p$ for every $j \in \mathrm{Fin}\, 4$. -/
theorem quatSubSolCountMod_singleton_le_and_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {m : ℤ}
    (_hm : ¬ ((p : ℤ) ∣ m)) (j : Fin 4) :
    p ^ 2 - p ≤ quatSubSolCountMod p m {j} ∧ quatSubSolCountMod p m {j} ≤ p ^ 2 + p := by
  have hne0 : NeZero p := ⟨hp.ne_zero⟩
  rw [quatSubSolCountMod_eq_zmod]
  let c : ZMod p := (m : ZMod p)
  have hcard : ∀ (j₀ : Fin 4) (s : ZMod p) (_hs : s = 1 ∨ s = -1)
      (f : (Fin 4 → ZMod p) → ZMod p × ZMod p × ZMod p)
      (inv : ZMod p × ZMod p × ZMod p → Fin 4 → ZMod p),
      (∀ x, x j₀ = 0 → inv (f x) = x) → (∀ y, f (inv y) = y) → (∀ y, inv y j₀ = 0) →
      (∀ x, x j₀ = 0 →
        ((x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = c ↔
          (f x).1 ^ 2 - (f x).2.1 ^ 2 + s * (f x).2.2 ^ 2 = c)) →
      p ^ 2 - p ≤ ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
        fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = c ∧
          ∀ i ∈ ({j₀} : Finset (Fin 4)), x i = 0).card ∧
      ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
        fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = c ∧
          ∀ i ∈ ({j₀} : Finset (Fin 4)), x i = 0).card ≤ p ^ 2 + p := by
    intro j₀ s hs f inv hfi hif hj0 hiff
    rw [show ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
          fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = c ∧
            ∀ i ∈ ({j₀} : Finset (Fin 4)), x i = 0).card =
        ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
          fun y ↦ y.1 ^ 2 - y.2.1 ^ 2 + s * y.2.2 ^ 2 = c).card from
      Finset.card_bij (fun x _ ↦ f x)
        (fun x hx ↦ mem_filter.mpr ⟨mem_univ _,
          (hiff x ((mem_filter.mp hx).2.2 j₀ (mem_singleton_self j₀))).mp (mem_filter.mp hx).2.1⟩)
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by
          rw [← hfi x₁ ((mem_filter.mp hx₁).2.2 j₀ (mem_singleton_self j₀)),
            ← hfi x₂ ((mem_filter.mp hx₂).2.2 j₀ (mem_singleton_self j₀)), heq])
        (fun y hy ↦ ⟨inv y, mem_filter.mpr ⟨mem_univ _,
          (hiff (inv y) (hj0 y)).mpr (by rw [hif y]; exact (mem_filter.mp hy).2),
          fun i hi ↦ by rw [mem_singleton.mp hi]; exact hj0 y⟩, hif y⟩)]
    exact @card_quad3_zmod_bounds p ⟨hp⟩ hp2 c s hs
  fin_cases j
  · exact hcard 0 (-1) (Or.inr rfl) (fun x ↦ (x 1, x 2, x 3)) (fun y ↦ ![0, y.1, y.2.1, y.2.2])
      (fun x hx ↦ by ext i; fin_cases i <;> simp [hx]) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun x hx ↦ by simp only [hx]; constructor <;> intro h <;> linear_combination h)
  · exact hcard 1 (-1) (Or.inr rfl) (fun x ↦ (x 0, x 2, x 3)) (fun y ↦ ![y.1, 0, y.2.1, y.2.2])
      (fun x hx ↦ by ext i; fin_cases i <;> simp [hx]) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun x hx ↦ by simp only [hx]; constructor <;> intro h <;> linear_combination h)
  · exact hcard 2 1 (Or.inl rfl) (fun x ↦ (x 0, x 3, x 1)) (fun y ↦ ![y.1, y.2.2, 0, y.2.1])
      (fun x hx ↦ by ext i; fin_cases i <;> simp [hx]) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun x hx ↦ by simp only [hx]; constructor <;> intro h <;> linear_combination h)
  · exact hcard 3 1 (Or.inl rfl) (fun x ↦ (x 0, x 2, x 1)) (fun y ↦ ![y.1, y.2.2, y.2.1, 0])
      (fun x hx ↦ by ext i; fin_cases i <;> simp [hx]) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun x hx ↦ by simp only [hx]; constructor <;> intro h <;> linear_combination h)

private lemma card_hyperbola_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun x ↦ x.1 ^ 2 - x.2 ^ 2 = a).card ≤
      p + 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have hbij : ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun x ↦ x.1 ^ 2 - x.2 ^ 2 = a).card =
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun y ↦ y.1 * y.2 = a).card :=
    Finset.card_bij (fun x _ ↦ (x.1 - x.2, x.1 + x.2))
      (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by linear_combination (mem_filter.mp hx).2⟩)
      (fun x₁ _ x₂ _ heq ↦ by
        rcases Prod.mk.inj heq with ⟨hm, hp⟩
        exact Prod.ext (mul_left_cancel₀ h2 (by linear_combination hm + hp))
          (mul_left_cancel₀ h2 (by linear_combination hp - hm)))
      (fun y hy ↦ ⟨((y.1 + y.2) / 2, (y.2 - y.1) / 2),
        mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hy).2; field_simp [h2]; linear_combination 4 * this⟩,
        by ext <;> dsimp <;> field_simp [h2] <;> ring⟩)
  rw [hbij, card_mul_eq_nonzero ha]; omega

private lemma card_circle_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun x ↦ x.1 ^ 2 + x.2 ^ 2 = a).card ≤
      p + 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  set S := (Finset.univ : Finset (ZMod p × ZMod p)).filter fun x ↦ x.1 ^ 2 + x.2 ^ 2 = a
  rcases S.eq_empty_or_nonempty with h | ⟨⟨y₀, z₀⟩, h0⟩
  · simp [h]
  · have h0eq : y₀ ^ 2 + z₀ ^ 2 = a := (mem_filter.mp h0).2
    rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun x ↦ x.1 = y₀)]
    set S₁ := S.filter fun x ↦ x.1 = y₀; set S₂ := S.filter fun x ↦ ¬ x.1 = y₀
    let slope : ZMod p × ZMod p → ZMod p := fun x ↦ (x.2 - z₀) / (x.1 - y₀)
    have hline : ∀ x ∈ S₂,
        (1 + slope x ^ 2) * (x.1 - y₀) + 2 * (y₀ + slope x * z₀) = 0 ∧ 1 + slope x ^ 2 ≠ 0 := by
      intro x hx
      have hxeq := (mem_filter.mp (mem_filter.mp hx).1).2
      have hxne : x.1 - y₀ ≠ 0 := sub_ne_zero.mpr (mem_filter.mp hx).2
      have htz : x.2 - z₀ = slope x * (x.1 - y₀) := (div_mul_cancel₀ _ hxne).symm
      have hcomb : (x.1 - y₀) * ((1 + slope x ^ 2) * (x.1 - y₀) + 2 * (y₀ + slope x * z₀)) = 0 := by
        have h1 : (x.1 - y₀) * (x.1 + y₀) + (x.2 - z₀) * (x.2 + z₀) = 0 := by
          linear_combination hxeq - h0eq
        have h2' : x.2 + z₀ = 2 * z₀ + slope x * (x.1 - y₀) := by linear_combination htz
        rw [htz, h2'] at h1; linear_combination h1
      have hlin := (mul_eq_zero.mp hcomb).resolve_left hxne
      have hne0 : 1 + slope x ^ 2 ≠ 0 := fun h0s ↦ ha <| by
        rw [h0s, zero_mul, zero_add] at hlin
        have hy0 := (mul_eq_zero.mp hlin).resolve_left h2
        calc a = y₀ ^ 2 + z₀ ^ 2 := h0eq.symm
          _ = (y₀ + slope x * z₀) * (y₀ - slope x * z₀) + (1 + slope x ^ 2) * z₀ ^ 2 := by ring
          _ = 0 := by rw [hy0, h0s]; ring
      exact ⟨hlin, hne0⟩
    have hinj : Set.InjOn slope (↑S₂ : Set (ZMod p × ZMod p)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' := Finset.mem_coe.mp hx₁; have hx₂' := Finset.mem_coe.mp hx₂
      rcases hline x₁ hx₁' with ⟨h1, h1ne⟩; rcases hline x₂ hx₂' with ⟨h2', _⟩
      rw [heq] at h1 h1ne
      have hx_eq : x₁.1 = x₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp
        (show (1 + slope x₂ ^ 2) * (x₁.1 - x₂.1) = 0 by
          linear_combination h1 - h2')).resolve_left h1ne)
      have hz1 : x₁.2 - z₀ = slope x₁ * (x₁.1 - y₀) :=
        (div_mul_cancel₀ _ (sub_ne_zero.mpr (mem_filter.mp hx₁').2)).symm
      have hz2 : x₂.2 - z₀ = slope x₂ * (x₂.1 - y₀) :=
        (div_mul_cancel₀ _ (sub_ne_zero.mpr (mem_filter.mp hx₂').2)).symm
      rw [heq, hx_eq] at hz1
      exact Prod.ext hx_eq (by linear_combination hz1 - hz2)
    by_cases hz0 : z₀ = 0
    · have hsub1 : S₁ ⊆ {(y₀, 0)} := fun x hx ↦ by
        have hy : x.1 = y₀ := (mem_filter.mp hx).2
        have hsq : x.2 ^ 2 = 0 := by
          have := (mem_filter.mp (mem_filter.mp hx).1).2
          rw [hy] at this; rw [hz0] at h0eq; linear_combination this - h0eq
        exact mem_singleton.mpr (Prod.ext hy (sq_eq_zero_iff.mp hsq))
      have hS₁ : S₁.card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
      have hS₂ : S₂.card ≤ p := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_univ _).trans (by rw [ZMod.card])
      omega
    · have hsub1 : S₁ ⊆ {(y₀, z₀), (y₀, -z₀)} := fun x hx ↦ by
        have hy : x.1 = y₀ := (mem_filter.mp hx).2
        have hsq : (x.2 - z₀) * (x.2 + z₀) = 0 := by
          have := (mem_filter.mp (mem_filter.mp hx).1).2; rw [hy] at this
          linear_combination this - h0eq
        rcases mul_eq_zero.mp hsq with h3 | h3
        · exact mem_insert.mpr (Or.inl (Prod.ext hy (sub_eq_zero.mp h3)))
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr
            (Prod.ext hy (eq_neg_of_add_eq_zero_left h3))))
      have hS₁ : S₁.card ≤ 2 := (Finset.card_le_card hsub1).trans Finset.card_le_two
      have hS₂ : S₂.card ≤ p - 1 := by
        rw [← Finset.card_image_of_injOn hinj]
        have hsub : S₂.image slope ⊆ (Finset.univ : Finset (ZMod p)).erase (-y₀ / z₀) := by
          intro t ht; obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
          refine mem_erase.mpr ⟨fun htan ↦ ?_, mem_univ _⟩
          rcases hline x hx with ⟨hlin, hne0⟩
          have h0y : y₀ + slope x * z₀ = 0 := by rw [htan, div_mul_cancel₀ _ hz0]; ring
          rw [h0y, mul_zero, add_zero] at hlin
          exact (mem_filter.mp hx).2 (sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hne0))
        calc (S₂.image slope).card ≤ ((Finset.univ : Finset (ZMod p)).erase (-y₀ / z₀)).card :=
              Finset.card_le_card hsub
          _ = p - 1 := by rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le; omega

/-- Pair zero-coordinate solution count bound for odd prime $p$ and $p \nmid m$:
$N_p(m; \{i, j\}) \le p + 1$ for all distinct $i \ne j$ in $\mathrm{Fin}\, 4$. -/
theorem quatSubSolCountMod_pair_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {m : ℤ}
    (hm : ¬ ((p : ℤ) ∣ m)) {i j : Fin 4} (hij : i ≠ j) :
    quatSubSolCountMod p m {i, j} ≤ p + 1 := by
  have hlt : ∀ {a b : Fin 4}, a < b → quatSubSolCountMod p m {a, b} ≤ p + 1 := by
    intro a b hab
    have hne0 : NeZero p := ⟨hp.ne_zero⟩
    rw [quatSubSolCountMod_eq_zmod]
    let c : ZMod p := (m : ZMod p)
    have hc : c ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm
    have hred : ∀ (a₀ b₀ : Fin 4) (P : ZMod p × ZMod p → Prop) [DecidablePred P]
        (f : (Fin 4 → ZMod p) → ZMod p × ZMod p) (inv : ZMod p × ZMod p → Fin 4 → ZMod p),
        (∀ x, x a₀ = 0 → x b₀ = 0 → inv (f x) = x) → (∀ y, f (inv y) = y) →
        (∀ y, inv y a₀ = 0 ∧ inv y b₀ = 0) →
        (∀ x, x a₀ = 0 → x b₀ = 0 →
          ((x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = c ↔ P (f x))) →
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter P).card ≤ p + 1 →
        ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
          fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = c ∧
            ∀ k ∈ ({a₀, b₀} : Finset (Fin 4)), x k = 0).card ≤ p + 1 := by
      intro a₀ b₀ P _ f inv hfi hif hab0 hiff hbound
      rw [show ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
            fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = c ∧
              ∀ k ∈ ({a₀, b₀} : Finset (Fin 4)), x k = 0).card =
          ((Finset.univ : Finset (ZMod p × ZMod p)).filter P).card from
        Finset.card_bij (fun x _ ↦ f x)
          (fun x hx ↦ mem_filter.mpr ⟨mem_univ _,
            (hiff x ((mem_filter.mp hx).2.2 a₀ (by simp)) ((mem_filter.mp hx).2.2 b₀ (by simp))).mp
              (mem_filter.mp hx).2.1⟩)
          (fun x₁ hx₁ x₂ hx₂ heq ↦ by
            rw [← hfi x₁ ((mem_filter.mp hx₁).2.2 a₀ (by simp))
                ((mem_filter.mp hx₁).2.2 b₀ (by simp)),
              ← hfi x₂ ((mem_filter.mp hx₂).2.2 a₀ (by simp))
                ((mem_filter.mp hx₂).2.2 b₀ (by simp)),
              heq])
          (fun y hy ↦ ⟨inv y, mem_filter.mpr ⟨mem_univ _,
            (hiff (inv y) (hab0 y).1 (hab0 y).2).mpr (by rw [hif y]; exact (mem_filter.mp hy).2),
            fun k hk ↦ by rcases mem_insert.mp hk with rfl | hk'
                          · exact (hab0 y).1
                          · rw [mem_singleton.mp hk']; exact (hab0 y).2⟩, hif y⟩)]
      exact hbound
    fin_cases a <;> fin_cases b
    all_goals try exact absurd hab (by decide)
    · exact hred 0 1 (fun y ↦ y.1 ^ 2 + y.2 ^ 2 = -c) (fun x ↦ (x 2, x 3))
        (fun y ↦ ![0, 0, y.1, y.2])
        (fun x h0 h1 ↦ by ext k; fin_cases k <;> simp [h0, h1]) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
        (fun x h0 h1 ↦ by simp only [h0, h1]; constructor <;> intro h <;> linear_combination -h)
        (@card_circle_le p ⟨hp⟩ hp2 (-c) (neg_ne_zero.mpr hc))
    · exact hred 0 2 (fun y ↦ y.1 ^ 2 - y.2 ^ 2 = c) (fun x ↦ (x 1, x 3))
        (fun y ↦ ![0, y.1, 0, y.2])
        (fun x h0 h2 ↦ by ext k; fin_cases k <;> simp [h0, h2]) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
        (fun x h0 h2 ↦ by simp only [h0, h2]; constructor <;> intro h <;> linear_combination h)
        (@card_hyperbola_le p ⟨hp⟩ hp2 c hc)
    · exact hred 0 3 (fun y ↦ y.1 ^ 2 - y.2 ^ 2 = c) (fun x ↦ (x 1, x 2))
        (fun y ↦ ![0, y.1, y.2, 0])
        (fun x h0 h3 ↦ by ext k; fin_cases k <;> simp [h0, h3]) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
        (fun x h0 h3 ↦ by simp only [h0, h3]; constructor <;> intro h <;> linear_combination h)
        (@card_hyperbola_le p ⟨hp⟩ hp2 c hc)
    · exact hred 1 2 (fun y ↦ y.1 ^ 2 - y.2 ^ 2 = c) (fun x ↦ (x 0, x 3))
        (fun y ↦ ![y.1, 0, 0, y.2])
        (fun x h1 h2 ↦ by ext k; fin_cases k <;> simp [h1, h2]) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
        (fun x h1 h2 ↦ by simp only [h1, h2]; constructor <;> intro h <;> linear_combination h)
        (@card_hyperbola_le p ⟨hp⟩ hp2 c hc)
    · exact hred 1 3 (fun y ↦ y.1 ^ 2 - y.2 ^ 2 = c) (fun x ↦ (x 0, x 2))
        (fun y ↦ ![y.1, 0, y.2, 0])
        (fun x h1 h3 ↦ by ext k; fin_cases k <;> simp [h1, h3]) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
        (fun x h1 h3 ↦ by simp only [h1, h3]; constructor <;> intro h <;> linear_combination h)
        (@card_hyperbola_le p ⟨hp⟩ hp2 c hc)
    · exact hred 2 3 (fun y ↦ y.1 ^ 2 + y.2 ^ 2 = c) (fun x ↦ (x 0, x 1))
        (fun y ↦ ![y.1, y.2, 0, 0])
        (fun x h2 h3 ↦ by ext k; fin_cases k <;> simp [h2, h3]) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
        (fun x h2 h3 ↦ by simp only [h2, h3]; constructor <;> intro h <;> linear_combination h)
        (@card_circle_le p ⟨hp⟩ hp2 c hc)
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · rw [Finset.pair_comm]; exact hlt h

/-- Exact inclusion–exclusion identity expressing `quatDivSolCountMod p m` as an alternating sum
over all nonempty subsets $I \subseteq \mathrm{Fin}\, 4$. -/
theorem quatDivSolCountMod_eq_sum_nonempty_powerset (p : ℕ) (m : ℤ) :
    (quatDivSolCountMod p m : ℝ) =
      ∑ I ∈ (Finset.univ : Finset (Fin 4)).powerset.erase ∅,
        (-1 : ℝ) ^ (I.card - 1) * (quatSubSolCountMod p m I : ℝ) := by
  cases p with
  | zero => simp [quatDivSolCountMod, quatSubSolCountMod]
  | succ p' =>
    let U := (Finset.univ : Finset (Fin 4 → ZMod (p' + 1))).filter
      fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = (m : ZMod (p' + 1))
    have hsub_eq : ∀ I : Finset (Fin 4),
        (quatSubSolCountMod (p' + 1) m I : ℝ) =
          ∑ x ∈ U, if ∀ j ∈ I, x j = 0 then (1 : ℝ) else 0 := fun I ↦ by
      simp only [quatSubSolCountMod, U, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and]
    have hdiv_eq : (quatDivSolCountMod (p' + 1) m : ℝ) =
        ∑ x ∈ U, if ∃ j : Fin 4, x j = 0 then (1 : ℝ) else 0 := by
      simp only [quatDivSolCountMod, U, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and]
    rw [hdiv_eq]
    calc ∑ x ∈ U, (if ∃ j : Fin 4, x j = 0 then (1 : ℝ) else 0)
        = ∑ x ∈ U, ∑ I ∈ (Finset.univ : Finset (Fin 4)).powerset.erase ∅,
            if ∀ j ∈ I, x j = 0 then (-1 : ℝ) ^ (I.card - 1) else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            let Z := (Finset.univ : Finset (Fin 4)).filter fun j ↦ x j = 0
            have hfilt : ((Finset.univ : Finset (Fin 4)).powerset.erase ∅).filter
                (fun I ↦ ∀ j ∈ I, x j = 0) = Z.powerset.erase ∅ := by
              ext I; simp only [mem_filter, mem_erase, mem_powerset, subset_iff, mem_univ,
                true_and, Z]; tauto
            rw [← Finset.sum_filter, hfilt]
            by_cases hZ : Z.Nonempty
            · have hex : ∃ j : Fin 4, x j = 0 := by
                obtain ⟨j, hj⟩ := hZ; exact ⟨j, (mem_filter.mp hj).2⟩
              simp only [hex, ↓reduceIte]
              have hzero : ∑ I ∈ Z.powerset, (-1 : ℝ) ^ I.card = 0 := by
                have h1 : ∑ I ∈ Z.powerset, (∏ _j ∈ I, (-1 : ℝ)) = ∏ _j ∈ Z, (1 + (-1 : ℝ)) := by
                  simpa [add_comm] using
                    (Finset.prod_add (fun _ : Fin 4 ↦ (-1 : ℝ)) (fun _ : Fin 4 ↦ (1 : ℝ)) Z).symm
                rw [show ∏ _j ∈ Z, (1 + (-1 : ℝ)) = (0 : ℝ) ^ Z.card by simp,
                  zero_pow hZ.card_pos.ne'] at h1
                simpa using h1
              have hadd := Finset.add_sum_erase Z.powerset (fun I ↦ (-1 : ℝ) ^ I.card)
                (Finset.empty_mem_powerset Z)
              have hneg : ∑ I ∈ Z.powerset.erase ∅, (-1 : ℝ) ^ (I.card - 1) =
                  - ∑ I ∈ Z.powerset.erase ∅, (-1 : ℝ) ^ I.card := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun I hI ↦ ?_
                have hpos : 1 ≤ I.card := Finset.card_pos.mpr
                  (Finset.ne_empty_iff_nonempty.mp (mem_erase.mp hI).1)
                conv_rhs => rw [show I.card = (I.card - 1) + 1 by omega, pow_succ]
                ring
              simp only [card_empty, pow_zero] at hadd; linarith
            · have hZempty : Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hZ
              have hnex : ¬ ∃ j : Fin 4, x j = 0 := by
                rintro ⟨j, hj⟩
                have : j ∈ Z := mem_filter.mpr ⟨mem_univ j, hj⟩
                rw [hZempty] at this; exact notMem_empty j this
              simp [hnex, hZempty]
      _ = ∑ I ∈ (Finset.univ : Finset (Fin 4)).powerset.erase ∅,
            (-1 : ℝ) ^ (I.card - 1) * (quatSubSolCountMod (p' + 1) m I : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [hsub_eq I, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Local prime-modulus density bounds for all primes $p \ge 11$ with $p \nmid m$:
$0 < g_p(m) < 1$ and $g_p(m) / (1 - g_p(m)) \ge 4 / p$. -/
theorem quatLocalDensity_bounds {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) {m : ℤ}
    (hm : ¬ ((p : ℤ) ∣ m)) :
    0 < quatLocalDensity p m ∧ quatLocalDensity p m < 1 ∧
      4 / (p : ℝ) ≤ quatLocalDensity p m / (1 - quatLocalDensity p m) := by
  have hp2 : p ≠ 2 := by omega
  have hne0 : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
  have hS_R : (quatSolCountMod p m : ℝ) = (p : ℝ) * ((p : ℝ) ^ 2 - 1) := by
    rw [quatSolCountMod_eq hp hp2 hm, Nat.cast_mul, Nat.cast_sub (show 1 ≤ p ^ 2 by nlinarith)]
    push_cast; rfl
  have hS_pos : (0 : ℝ) < (quatSolCountMod p m : ℝ) := by rw [hS_R]; nlinarith
  let U := (Finset.univ : Finset (Fin 4 → ZMod p)).filter
    fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = (m : ZMod p)
  have hD_le : quatDivSolCountMod p m ≤ 4 * (p ^ 2 + p) := by
    rw [quatDivSolCountMod_eq_zmod]
    have hsub : (Finset.univ : Finset (Fin 4 → ZMod p)).filter
        (fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = (m : ZMod p) ∧
          ∃ j : Fin 4, x j = 0) ⊆
        (Finset.univ : Finset (Fin 4)).biUnion fun j ↦
          (Finset.univ : Finset (Fin 4 → ZMod p)).filter
            fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 = (m : ZMod p) ∧
              ∀ i ∈ ({j} : Finset (Fin 4)), x i = 0 := fun x hx ↦ by
      rcases (mem_filter.mp hx).2 with ⟨heq, j, hj⟩
      exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ x, heq,
        fun i hi ↦ by rw [mem_singleton.mp hi]; exact hj⟩⟩
    calc _ ≤ ∑ j : Fin 4, quatSubSolCountMod p m {j} := by
            simpa [quatSubSolCountMod_eq_zmod] using
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 4, (p ^ 2 + p) :=
            Finset.sum_le_sum fun j _ ↦ (quatSubSolCountMod_singleton_le_and_ge hp hp2 hm j).2
      _ = 4 * (p ^ 2 + p) := by simp
  have hD_ge : 4 * (p : ℝ) ^ 2 - 10 * (p : ℝ) - 6 ≤ (quatDivSolCountMod p m : ℝ) := by
    have hbonf : ∀ x ∈ U,
        (∑ j : Fin 4, if x j = 0 then (1 : ℝ) else 0) -
          (∑ P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
            if ∀ j ∈ P, x j = 0 then (1 : ℝ) else 0) ≤
          if ∃ j : Fin 4, x j = 0 then (1 : ℝ) else 0 := by
      intro x _
      let Z := (Finset.univ : Finset (Fin 4)).filter fun j ↦ x j = 0
      have h1 : (∑ j : Fin 4, if x j = 0 then (1 : ℝ) else 0) = (Z.card : ℝ) := by
        simp [Z]
      have h2 : (∑ P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
          if ∀ j ∈ P, x j = 0 then (1 : ℝ) else 0) = (Nat.choose Z.card 2 : ℝ) := by
        have hfilt : ((Finset.univ : Finset (Fin 4)).powersetCard 2).filter
            (fun P ↦ ∀ j ∈ P, x j = 0) = Z.powersetCard 2 := by
          ext P; simp only [mem_filter, mem_powersetCard, subset_iff, mem_univ, true_and, Z]; tauto
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_powersetCard]
      rw [h1, h2]
      have hZle : Z.card ≤ 4 := (Finset.card_le_univ Z).trans (by simp)
      by_cases h0 : Z.card = 0
      · have hnex : ¬ ∃ j : Fin 4, x j = 0 := by
          rintro ⟨j, hj⟩
          have : 0 < Z.card := Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩; omega
        simp [hnex, h0]
      · have hex : ∃ j : Fin 4, x j = 0 := by
          obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
          exact ⟨j, (mem_filter.mp hj).2⟩
        simp only [hex, ↓reduceIte]
        set k := Z.card; interval_cases k <;> norm_num [Nat.choose]
    have hsum_bonf := Finset.sum_le_sum hbonf
    rw [Finset.sum_sub_distrib] at hsum_bonf
    have hRHS : (∑ x ∈ U, if ∃ j : Fin 4, x j = 0 then (1 : ℝ) else 0) =
        (quatDivSolCountMod p m : ℝ) := by
      rw [quatDivSolCountMod_eq_zmod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext x; simp [U]
    have hS1 : (∑ x ∈ U, ∑ j : Fin 4, if x j = 0 then (1 : ℝ) else 0) =
        ∑ j : Fin 4, (quatSubSolCountMod p m {j} : ℝ) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [quatSubSolCountMod_eq_zmod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext x; simp [U]
    have hS2 : (∑ x ∈ U, ∑ P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
          if ∀ j ∈ P, x j = 0 then (1 : ℝ) else 0) =
        ∑ P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, (quatSubSolCountMod p m P : ℝ) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [quatSubSolCountMod_eq_zmod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext x; simp [U]
    rw [hRHS, hS1, hS2] at hsum_bonf
    have h1_ge : 4 * ((p : ℝ) ^ 2 - (p : ℝ)) ≤ ∑ j : Fin 4, (quatSubSolCountMod p m {j} : ℝ) := by
      calc 4 * ((p : ℝ) ^ 2 - (p : ℝ)) = ∑ _j : Fin 4, ((p : ℝ) ^ 2 - (p : ℝ)) := by simp; ring
        _ ≤ ∑ j : Fin 4, (quatSubSolCountMod p m {j} : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have hR : ((p ^ 2 - p : ℕ) : ℝ) ≤ (quatSubSolCountMod p m {j} : ℝ) := by
                exact_mod_cast (quatSubSolCountMod_singleton_le_and_ge hp hp2 hm j).1
              rw [Nat.cast_sub (show p ≤ p ^ 2 by nlinarith), Nat.cast_pow] at hR; exact hR
    have h2_le : ∑ P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        (quatSubSolCountMod p m P : ℝ) ≤ 6 * ((p : ℝ) + 1) := by
      calc _ ≤ ∑ _P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ((p : ℝ) + 1) :=
              Finset.sum_le_sum fun P hP ↦ by
                obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hP).2
                exact_mod_cast quatSubSolCountMod_pair_le hp hp2 hm hij
        _ = 6 * ((p : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
              norm_num [Nat.choose]; ring
    linarith
  have hD_pos : (0 : ℝ) < (quatDivSolCountMod p m : ℝ) := by nlinarith
  have hD_lt_S : (quatDivSolCountMod p m : ℝ) < (quatSolCountMod p m : ℝ) := by
    have hD_R : (quatDivSolCountMod p m : ℝ) ≤ 4 * ((p : ℝ) ^ 2 + (p : ℝ)) := by
      exact_mod_cast hD_le
    rw [hS_R]; nlinarith
  refine ⟨div_pos hD_pos hS_pos, (div_lt_one hS_pos).mpr hD_lt_S, ?_⟩
  have h1mg : 1 - quatLocalDensity p m =
      ((quatSolCountMod p m : ℝ) - (quatDivSolCountMod p m : ℝ)) / (quatSolCountMod p m : ℝ) := by
    dsimp [quatLocalDensity]; field_simp [hS_pos.ne']
  have hratio : quatLocalDensity p m / (1 - quatLocalDensity p m) =
      (quatDivSolCountMod p m : ℝ) /
        ((quatSolCountMod p m : ℝ) - (quatDivSolCountMod p m : ℝ)) := by
    rw [h1mg]; dsimp [quatLocalDensity]; field_simp [hS_pos.ne', (sub_pos.mpr hD_lt_S).ne']
  rw [hratio, div_le_div_iff₀ (by positivity) (sub_pos.mpr hD_lt_S), hS_R]
  nlinarith

end PaperLib.NumberTheory.RomanoffSumset
