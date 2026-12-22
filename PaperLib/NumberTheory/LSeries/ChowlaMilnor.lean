module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The Chowla–Milnor Conjecture, Odd Character Modulo 4, and Gun–Murty–Rath Equivalence

This module formalizes the canonical open-conjecture predicates `HurwitzZeta.ChowlaMilnorConjecture`
and `HurwitzZeta.ChowlaMilnorConjectureAt` following Mathlib's `RiemannHypothesis` pattern (`Prop`
predicates proved under standard Lean axioms), together with the primitive odd Dirichlet
character `DirichletCharacter.oddCharModFour` modulo $4$, the exact evaluations of the generator
space $V_q(4)$, and the Gun–Murty–Rath equivalence relating Chowla–Milnor at modulus $4$ to the
irrationality of $\zeta(2n+1)/\pi^{2n+1}$ and $L(2n, \chi_4)/\pi^{2n}$.

## Main declarations

- `HurwitzZeta.chowlaMilnorSet`, `HurwitzZeta.mem_chowlaMilnorSet_iff`,
  `HurwitzZeta.chowlaMilnorSpace`, `HurwitzZeta.mem_chowlaMilnorSpace`,
  `HurwitzZeta.ChowlaMilnorConjectureAt`, `HurwitzZeta.ChowlaMilnorConjecture`
- `HurwitzZeta.strictAntiOn_hurwitzZeta_re_Ioc`, `HurwitzZeta.chowlaMilnorConjectureAt_tfae`,
  `HurwitzZeta.chowlaMilnorConjectureAt_iff_finrank_eq_totient`
- `DirichletCharacter.oddCharModFour`, `DirichletCharacter.oddCharModFour_apply`,
  `DirichletCharacter.odd_oddCharModFour`, `DirichletCharacter.oddCharModFour_ne_one`,
  `DirichletCharacter.isPrimitive_oddCharModFour`, `DirichletCharacter.eq_oddCharModFour_of_odd`
- `HurwitzZeta.hurwitzZeta_one_fourth_add_three_fourths`,
  `HurwitzZeta.hurwitzZeta_one_fourth_sub_three_fourths`,
  `HurwitzZeta.hurwitzZeta_one_fourth_sub_three_fourths_odd`,
  `HurwitzZeta.chowlaMilnorConjectureAt_odd_four_iff`,
  `HurwitzZeta.forall_chowlaMilnorConjectureAt_odd_four_iff`,
  `HurwitzZeta.chowlaMilnorConjectureAt_even_four_iff`,
  `HurwitzZeta.irrational_riemannZeta_odd_div_pi_of_chowlaMilnor_four`
- `HurwitzZeta.chowlaMilnorSpace_four_finrank_pos`,
  `HurwitzZeta.chowlaMilnorSpace_four_finrank_le_two`,
  `HurwitzZeta.chowlaMilnorConjectureAt_two_two`, `HurwitzZeta.hurwitzZeta_one_half_two`,
  `HurwitzZeta.chowlaMilnorConjectureAt_two_four_iff`,
  `HurwitzZeta.chowlaMilnorSpace_two_four_nontrivial`,
  `HurwitzZeta.not_chowlaMilnorConjectureAt_zero_four`

## References

* Wilson J. Chen, Vincent Nguyen, *A series involving a product of four consecutive harmonic
  numbers*, arXiv:2507.19502 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Set
open scoped Nat

/-! ### 1. Chowla–Milnor generator set, subspace, and open conjecture predicates -/

namespace HurwitzZeta

/-- The set of Chowla–Milnor generators $\{\mathrm{Re}\,\zeta(q, m / n) : 1 \le m < n,\
\gcd(m, n) = 1\} \subseteq \mathbb{R}$. -/
def chowlaMilnorSet (q n : ℕ) : Set ℝ :=
  { (hurwitzZeta (((m : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re |
    (m : ℕ) (_ : 1 ≤ m ∧ m < n ∧ m.Coprime n) }

/-- Definitional unfolding of `HurwitzZeta.chowlaMilnorSet`. -/
theorem chowlaMilnorSet_def (q n : ℕ) :
    chowlaMilnorSet q n =
      { (hurwitzZeta (((m : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re |
        (m : ℕ) (_ : 1 ≤ m ∧ m < n ∧ m.Coprime n) } := rfl

/-- Membership characterization for `HurwitzZeta.chowlaMilnorSet`. -/
@[simp, grind =]
theorem mem_chowlaMilnorSet_iff {q n : ℕ} {x : ℝ} :
    x ∈ chowlaMilnorSet q n ↔
      ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ m.Coprime n ∧
        (hurwitzZeta (((m : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re = x := by
  simp only [chowlaMilnorSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨m, hm, hx⟩ ↦ ⟨m, hm.1, hm.2.1, hm.2.2, hx⟩,
    fun ⟨m, hm₁, hm₂, hcop, hx⟩ ↦ ⟨m, ⟨hm₁, hm₂, hcop⟩, hx⟩⟩

/-- The $\mathbb{Q}$-linear subspace $V_q(n) \subseteq \mathbb{R}$ spanned by the
Chowla–Milnor generators `chowlaMilnorSet q n`. -/
noncomputable def chowlaMilnorSpace (q n : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (chowlaMilnorSet q n)

/-- Definitional unfolding of `HurwitzZeta.chowlaMilnorSpace`. -/
theorem chowlaMilnorSpace_def (q n : ℕ) :
    chowlaMilnorSpace q n = Submodule.span ℚ (chowlaMilnorSet q n) := rfl

/-- Characterization of membership in `HurwitzZeta.chowlaMilnorSpace`. -/
theorem mem_chowlaMilnorSpace_iff {q n : ℕ} {x : ℝ} :
    x ∈ chowlaMilnorSpace q n ↔ x ∈ Submodule.span ℚ (chowlaMilnorSet q n) := Iff.rfl

/-- Every element of `chowlaMilnorSet q n` lies in `chowlaMilnorSpace q n`. -/
theorem mem_chowlaMilnorSpace {q n : ℕ} {x : ℝ} (hx : x ∈ chowlaMilnorSet q n) :
    x ∈ chowlaMilnorSpace q n :=
  Submodule.subset_span hx

/-- Each reduced-fraction Hurwitz zeta generator lies in `chowlaMilnorSpace q n`. -/
theorem coprime_mem_chowlaMilnorSpace {q n m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m < n)
    (hcop : m.Coprime n) :
    (hurwitzZeta (((m : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re ∈ chowlaMilnorSpace q n :=
  mem_chowlaMilnorSpace (mem_chowlaMilnorSet_iff.mpr ⟨m, hm₁, hm₂, hcop, rfl⟩)

/-- The **Chowla–Milnor conjecture** at parameters `(q, n)`: the $\varphi(n)$ real parts
$\mathrm{Re}\,\zeta(q, m / n)$ for $1 \le m < n$ with $\gcd(m, n) = 1$ are $\mathbb{Q}$-linearly
independent. -/
def ChowlaMilnorConjectureAt (q n : ℕ) : Prop :=
  LinearIndependent ℚ
    (fun m : {m : ℕ // 1 ≤ m ∧ m < n ∧ m.Coprime n} ↦
      (hurwitzZeta (((m.val : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re)

/-- Definitional unfolding of `HurwitzZeta.ChowlaMilnorConjectureAt`. -/
theorem chowlaMilnorConjectureAt_def (q n : ℕ) :
    ChowlaMilnorConjectureAt q n =
      LinearIndependent ℚ
        (fun m : {m : ℕ // 1 ≤ m ∧ m < n ∧ m.Coprime n} ↦
          (hurwitzZeta (((m.val : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re) := rfl

/-- Unfolding equivalence for `HurwitzZeta.ChowlaMilnorConjectureAt`. -/
theorem chowlaMilnorConjectureAt_iff (q n : ℕ) :
    ChowlaMilnorConjectureAt q n ↔
      LinearIndependent ℚ
        (fun m : {m : ℕ // 1 ≤ m ∧ m < n ∧ m.Coprime n} ↦
          (hurwitzZeta (((m.val : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re) := Iff.rfl

/-- The **Chowla–Milnor conjecture**: for every integer $q > 1$ and every integer $n > 2$,
the $\varphi(n)$ values $\zeta(q, m / n)$ ($1 \le m < n$, $\gcd(m, n) = 1$) are
$\mathbb{Q}$-linearly independent. -/
def ChowlaMilnorConjecture : Prop :=
  ∀ q n : ℕ, 1 < q → 2 < n → ChowlaMilnorConjectureAt q n

/-- Definitional unfolding of `HurwitzZeta.ChowlaMilnorConjecture`. -/
theorem chowlaMilnorConjecture_def :
    ChowlaMilnorConjecture =
      ∀ q n : ℕ, 1 < q → 2 < n → ChowlaMilnorConjectureAt q n := rfl

/-- Unfolding equivalence for `HurwitzZeta.ChowlaMilnorConjecture`. -/
theorem chowlaMilnorConjecture_iff :
    ChowlaMilnorConjecture ↔
      ∀ q n : ℕ, 1 < q → 2 < n → ChowlaMilnorConjectureAt q n := Iff.rfl

/-! ### 2. Strict antitonicity on `(0, 1]` and four-way `TFAE` equivalence -/

/-- For $q \ge 2$ and $a \in (0, 1]$, the real part $\mathrm{Re}\,\zeta(q, a)$ is given by the
convergent positive series $\sum_{k=0}^\infty (k + a)^{-q}$. -/
theorem hasSum_hurwitzZeta_re_of_Ioc {q : ℕ} (hq : 2 ≤ q) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + a) ^ q)
      (hurwitzZeta (a : UnitAddCircle) (q : ℂ)).re := by
  have hre : 1 < ((q : ℂ)).re := by exact_mod_cast (by omega : 1 < q)
  have hs := Complex.hasSum_re (hasSum_hurwitzZeta_of_one_lt_re ⟨ha.1.le, ha.2⟩ hre)
  refine hs.congr_fun fun k ↦ ?_
  have hcast : ((k : ℂ) + (a : ℂ)) ^ (q : ℂ) = ((((k : ℝ) + a) ^ q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.cpow_natCast, Complex.ofReal_pow]
  rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]

/-- For $q \ge 2$, the map $a \mapsto \mathrm{Re}\,\zeta(q, a)$ is strictly antitone on
$(0, 1]$. -/
theorem strictAntiOn_hurwitzZeta_re_Ioc {q : ℕ} (hq : 2 ≤ q) :
    StrictAntiOn (fun a : ℝ ↦ (hurwitzZeta (a : UnitAddCircle) (q : ℂ)).re) (Ioc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have ha_sum := hasSum_hurwitzZeta_re_of_Ioc hq ha
  have hb_sum := hasSum_hurwitzZeta_re_of_Ioc hq hb
  dsimp only
  rw [← ha_sum.tsum_eq, ← hb_sum.tsum_eq]
  have hle : ∀ k : ℕ, 1 / ((k : ℝ) + b) ^ q ≤ 1 / ((k : ℝ) + a) ^ q := fun k ↦ by
    have hpos : 0 < (k : ℝ) + a := by positivity [ha.1]
    have hpow : ((k : ℝ) + a) ^ q ≤ ((k : ℝ) + b) ^ q :=
      pow_le_pow_left₀ hpos.le (by linarith) q
    exact one_div_le_one_div_of_le (pow_pos hpos q) hpow
  have h0 : 1 / (((0 : ℕ) : ℝ) + b) ^ q < 1 / (((0 : ℕ) : ℝ) + a) ^ q := by
    have ha0 : 0 ≤ (((0 : ℕ) : ℝ) + a) := by simp only [CharP.cast_eq_zero, zero_add]; exact ha.1.le
    have hapos : 0 < (((0 : ℕ) : ℝ) + a) := by simp only [CharP.cast_eq_zero, zero_add]; exact ha.1
    exact one_div_lt_one_div_of_lt (pow_pos hapos q) (pow_lt_pow_left₀ (by linarith) ha0 (by omega))
  exact hb_sum.summable.tsum_lt_tsum hle h0 ha_sum.summable

/-- For $q \ge 2$ and $a \in (0, 1]$, $\mathrm{Re}\,\zeta(q, a) > 0$. -/
theorem hurwitzZeta_re_pos_of_Ioc {q : ℕ} (hq : 2 ≤ q) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    0 < (hurwitzZeta (a : UnitAddCircle) (q : ℂ)).re := by
  have hsum := hasSum_hurwitzZeta_re_of_Ioc hq ha
  rw [← hsum.tsum_eq]
  have h0 : 0 < 1 / (((0 : ℕ) : ℝ) + a) ^ q := by positivity [ha.1]
  exact lt_of_lt_of_le h0 (hsum.summable.le_tsum 0 fun k _ ↦ by positivity [ha.1])

private lemma rat_mem_Ioc_of_coprime {n m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m < n) :
    (m : ℝ) / n ∈ Ioc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hm₁ hm₂.le))
  exact ⟨div_pos (Nat.cast_pos.mpr hm₁) hn, (div_le_one hn).mpr (Nat.cast_le.mpr hm₂.le)⟩

/-- For $q \ge 2$ and any $n \in \mathbb{N}$, the map sending reduced residues $m$
($1 \le m < n$, $\gcd(m, n) = 1$) to $\mathrm{Re}\,\zeta(q, m / n)$ is injective. -/
theorem injective_hurwitzZeta_coprime {q n : ℕ} (hq : 2 ≤ q) :
    Function.Injective
      (fun m : {m : ℕ // 1 ≤ m ∧ m < n ∧ m.Coprime n} ↦
        (hurwitzZeta (((m.val : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re) := by
  have hlt_ne : ∀ {a b : {m : ℕ // 1 ≤ m ∧ m < n ∧ m.Coprime n}}, a.val < b.val →
      (hurwitzZeta (((b.val : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re <
        (hurwitzZeta (((a.val : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re := by
    intro a b hab
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      (le_trans a.property.1 a.property.2.1.le))
    exact strictAntiOn_hurwitzZeta_re_Ioc hq (rat_mem_Ioc_of_coprime a.property.1 a.property.2.1)
      (rat_mem_Ioc_of_coprime b.property.1 b.property.2.1)
        (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hn)
  intro m₁ m₂ heq
  rcases lt_trichotomy m₁.val m₂.val with hlt | heqm | hgt
  · exact False.elim ((hlt_ne hlt).ne heq.symm)
  · exact Subtype.ext heqm
  · exact False.elim ((hlt_ne hgt).ne heq)

private noncomputable def coprimeSubtypeEquivFilter (n : ℕ) (hn : 2 ≤ n) :
    {m : ℕ // 1 ≤ m ∧ m < n ∧ m.Coprime n} ≃ {m ∈ Finset.range n | n.Coprime m} where
  toFun m := ⟨m.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr m.property.2.1,
    m.property.2.2.symm⟩⟩
  invFun m :=
    have hm := Finset.mem_filter.mp m.property
    have hm0 : m.val ≠ 0 := by
      intro hm_eq
      rw [hm_eq, Nat.coprime_zero_right] at hm
      omega
    ⟨m.val, Nat.pos_of_ne_zero hm0, Finset.mem_range.mp hm.1, hm.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_filter_coprime_eq_totient (n : ℕ) :
    Fintype.card {m ∈ Finset.range n | n.Coprime m} = n.totient := by
  rw [Fintype.card_coe, ← Nat.totient_eq_card_coprime]

private lemma range_coprime_eq_chowlaMilnorSet (q n : ℕ) :
    Set.range
        (fun m : {m : ℕ // 1 ≤ m ∧ m < n ∧ m.Coprime n} ↦
          (hurwitzZeta (((m.val : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re) =
      chowlaMilnorSet q n := by
  ext x
  simp only [Set.mem_range, mem_chowlaMilnorSet_iff, Subtype.exists]
  exact ⟨fun ⟨m, hm, hx⟩ ↦ ⟨m, hm.1, hm.2.1, hm.2.2, hx⟩,
    fun ⟨m, hm₁, hm₂, hcop, hx⟩ ↦ ⟨m, ⟨hm₁, hm₂, hcop⟩, hx⟩⟩

/-- For $q \ge 2$ and $n \ge 2$, the generator set `chowlaMilnorSet q n` has cardinality
$\varphi(n)$. -/
theorem ncard_chowlaMilnorSet_eq_totient {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    (chowlaMilnorSet q n).ncard = n.totient := by
  let f : {m : ℕ // 1 ≤ m ∧ m < n ∧ m.Coprime n} → ℝ := fun m ↦
    (hurwitzZeta (((m.val : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re
  let e := (coprimeSubtypeEquivFilter n hn).symm
  have hrange : Set.range (f ∘ e) = chowlaMilnorSet q n := by
    rw [e.surjective.range_comp f]
    exact range_coprime_eq_chowlaMilnorSet q n
  have hinj : Function.Injective (f ∘ e) :=
    (injective_hurwitzZeta_coprime hq).comp e.injective
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    card_filter_coprime_eq_totient]

private lemma chowlaMilnorSet_eq_le_of_two_le {q n : ℕ} (hn : 2 ≤ n) :
    chowlaMilnorSet q n =
      { (hurwitzZeta (((m : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re |
        (m : ℕ) (_ : 1 ≤ m ∧ m ≤ n ∧ m.Coprime n) } := by
  ext x
  simp only [mem_chowlaMilnorSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨m, hm₁, hm₂, hcop, hx⟩ ↦ ⟨m, ⟨hm₁, hm₂.le, hcop⟩, hx⟩, ?_⟩
  rintro ⟨m, ⟨hm₁, hm₂, hcop⟩, hx⟩
  rcases hm₂.lt_or_eq with hlt | hm_eq
  · exact ⟨m, hm₁, hlt, hcop, hx⟩
  · rw [hm_eq, Nat.coprime_self] at hcop
    omega

/-- **Four-way equivalence for `ChowlaMilnorConjectureAt`** when $q \ge 2$ and $n > 2$:
indexed linear independence, set linear independence (with $m < n$ or $m \le n$), and
$\dim_{\mathbb{Q}} V_q(n) = \varphi(n)$ are equivalent. -/
theorem chowlaMilnorConjectureAt_tfae {q n : ℕ} (hq : 2 ≤ q) (hn : 2 < n) :
    List.TFAE
      [ChowlaMilnorConjectureAt q n,
       LinearIndependent ℚ (Subtype.val : chowlaMilnorSet q n → ℝ),
       LinearIndependent ℚ
         (Subtype.val :
           { (hurwitzZeta (((m : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re |
             (m : ℕ) (_ : 1 ≤ m ∧ m ≤ n ∧ m.Coprime n) } → ℝ),
       Module.finrank ℚ (chowlaMilnorSpace q n) = n.totient] := by
  let f : {m : ℕ // 1 ≤ m ∧ m < n ∧ m.Coprime n} → ℝ := fun m ↦
    (hurwitzZeta (((m.val : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re
  have h12 : ChowlaMilnorConjectureAt q n ↔
      LinearIndependent ℚ (Subtype.val : chowlaMilnorSet q n → ℝ) := by
    have hinj := injective_hurwitzZeta_coprime (n := n) hq
    let toSet : {m : ℕ // 1 ≤ m ∧ m < n ∧ m.Coprime n} → chowlaMilnorSet q n :=
      fun m ↦ ⟨f m, mem_chowlaMilnorSet_iff.mpr ⟨m.val, m.property.1, m.property.2.1,
        m.property.2.2,
        rfl⟩⟩
    have hbij : Function.Bijective toSet := by
      refine ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ ?_⟩
      obtain ⟨m, hm₁, hm₂, hcop, rfl⟩ := mem_chowlaMilnorSet_iff.mp hx
      exact ⟨⟨m, hm₁, hm₂, hcop⟩, rfl⟩
    let e := Equiv.ofBijective toSet hbij
    have hcomp : Subtype.val ∘ e = f := rfl
    rw [chowlaMilnorConjectureAt_iff]
    change LinearIndependent ℚ f ↔ _
    exact linearIndependent_equiv' (R := ℚ) e hcomp
  have h23 : LinearIndependent ℚ (Subtype.val : chowlaMilnorSet q n → ℝ) ↔
      LinearIndependent ℚ
        (Subtype.val :
          { (hurwitzZeta (((m : ℝ) / n : ℝ) : UnitAddCircle) (q : ℂ)).re |
            (m : ℕ) (_ : 1 ≤ m ∧ m ≤ n ∧ m.Coprime n) } → ℝ) := by
    rw [chowlaMilnorSet_eq_le_of_two_le (by omega : 2 ≤ n)]
  have h14 : ChowlaMilnorConjectureAt q n ↔
      Module.finrank ℚ (chowlaMilnorSpace q n) = n.totient := by
    let e := (coprimeSubtypeEquivFilter n (by omega : 2 ≤ n)).symm
    have hrange : Set.range (f ∘ e) = chowlaMilnorSet q n := by
      rw [e.surjective.range_comp f]
      exact range_coprime_eq_chowlaMilnorSet q n
    have heq : LinearIndependent ℚ f ↔ LinearIndependent ℚ (f ∘ e) :=
      (linearIndependent_equiv' (R := ℚ) e rfl).symm
    rw [chowlaMilnorConjectureAt_iff, heq, linearIndependent_iff_card_eq_finrank_span,
      card_filter_coprime_eq_totient, hrange]
    change n.totient = Module.finrank ℚ (Submodule.span ℚ (chowlaMilnorSet q n)) ↔
      Module.finrank ℚ (chowlaMilnorSpace q n) = n.totient
    rw [← chowlaMilnorSpace_def, eq_comm]
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 1 ↔ 4 := h14
  tfae_finish

/-- Equivalence between `ChowlaMilnorConjectureAt q n` and
`Module.finrank ℚ (chowlaMilnorSpace q n) = φ(n)` for $q \ge 2$ and $n > 2$. -/
theorem chowlaMilnorConjectureAt_iff_finrank_eq_totient {q n : ℕ} (hq : 2 ≤ q) (hn : 2 < n) :
    ChowlaMilnorConjectureAt q n ↔ Module.finrank ℚ (chowlaMilnorSpace q n) = n.totient :=
  (chowlaMilnorConjectureAt_tfae hq hn).out 1 4

/-- Equivalence between `ChowlaMilnorConjectureAt q n` and $\mathbb{Q}$-linear independence of
`chowlaMilnorSet q n` for $q \ge 2$ and $n > 2$. -/
theorem chowlaMilnorConjectureAt_iff_linearIndependent_set {q n : ℕ} (hq : 2 ≤ q) (hn : 2 < n) :
    ChowlaMilnorConjectureAt q n ↔
      LinearIndependent ℚ (Subtype.val : chowlaMilnorSet q n → ℝ) :=
  (chowlaMilnorConjectureAt_tfae hq hn).out 1 2

end HurwitzZeta

/-! ### 3. The primitive odd Dirichlet character modulo 4 -/

namespace DirichletCharacter

private lemma zmod_four_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

/-- The unique odd (quadratic, primitive) complex Dirichlet character modulo $4$, sending
$1 \mapsto 1$, $3 \mapsto -1$, and $0, 2 \mapsto 0$. -/
noncomputable def oddCharModFour : DirichletCharacter ℂ 4 where
  toFun x := if x = 1 then 1 else if x = 3 then -1 else 0
  map_one' := by simp
  map_mul' x y := by
    rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;>
      rcases zmod_four_cases y with rfl | rfl | rfl | rfl <;>
      simp [show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 3 by decide,
        show (2 : ZMod 4) ≠ 1 by decide, show (2 : ZMod 4) ≠ 3 by decide,
        show (3 : ZMod 4) ≠ 1 by decide, show (2 : ZMod 4) * 2 = 0 by decide,
        show (2 : ZMod 4) * 3 = 2 by decide, show (3 : ZMod 4) * 2 = 2 by decide,
        show (3 : ZMod 4) * 3 = 1 by decide]
  map_nonunit' x hx := by
    rcases zmod_four_cases x with rfl | rfl | rfl | rfl
    · simp [show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 3 by decide]
    · exact False.elim (hx isUnit_one)
    · simp [show (2 : ZMod 4) ≠ 1 by decide, show (2 : ZMod 4) ≠ 3 by decide]
    · exact False.elim (hx (by decide : IsUnit (3 : ZMod 4)))

/-- Definitional unfolding of `DirichletCharacter.oddCharModFour` on `ZMod 4`. -/
theorem oddCharModFour_def (x : ZMod 4) :
    oddCharModFour x = if x = 1 then 1 else if x = 3 then -1 else 0 := rfl

/-- Pointwise evaluation formula for `DirichletCharacter.oddCharModFour`. -/
theorem oddCharModFour_apply (x : ZMod 4) :
    oddCharModFour x = if x = 1 then 1 else if x = 3 then -1 else 0 := rfl

@[simp, grind =]
theorem oddCharModFour_zero : oddCharModFour 0 = 0 := by
  rw [oddCharModFour_def]; simp [show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 3 by decide]

@[simp, grind =]
theorem oddCharModFour_one : oddCharModFour 1 = 1 := map_one oddCharModFour

@[simp, grind =]
theorem oddCharModFour_two : oddCharModFour 2 = 0 := by
  rw [oddCharModFour_def]; simp [show (2 : ZMod 4) ≠ 1 by decide, show (2 : ZMod 4) ≠ 3 by decide]

@[simp, grind =]
theorem oddCharModFour_three : oddCharModFour 3 = -1 := by
  rw [oddCharModFour_def]; simp [show (3 : ZMod 4) ≠ 1 by decide]

/-- Identification of `oddCharModFour` with the complex lift of Mathlib's `ZMod.χ₄`. -/
theorem oddCharModFour_eq_chi4 (x : ZMod 4) : oddCharModFour x = (ZMod.χ₄ x : ℂ) := by
  rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> simp [show ZMod.χ₄ 0 = 0 by decide,
    show ZMod.χ₄ 1 = 1 by decide, show ZMod.χ₄ 2 = 0 by decide, show ZMod.χ₄ 3 = -1 by decide]

/-- `oddCharModFour` is an odd Dirichlet character (`oddCharModFour (-1) = -1`). -/
theorem odd_oddCharModFour : oddCharModFour.Odd := by
  rw [DirichletCharacter.Odd, show (-1 : ZMod 4) = 3 by decide, oddCharModFour_three]

/-- `oddCharModFour` is nonprincipal (`oddCharModFour ≠ 1`). -/
theorem oddCharModFour_ne_one : oddCharModFour ≠ 1 := by
  intro h
  have h1 := DFunLike.congr_fun h (-1)
  rw [odd_oddCharModFour, MulChar.one_apply isUnit_one.neg] at h1
  norm_num at h1

/-- `oddCharModFour` is a primitive Dirichlet character of conductor $4$. -/
theorem isPrimitive_oddCharModFour : oddCharModFour.IsPrimitive := by
  rw [isPrimitive_def]
  have hdvd : oddCharModFour.conductor ∣ 2 ^ 2 := by
    simpa only [show (2 ^ 2 : ℕ) = 4 by norm_num] using oddCharModFour.conductor_dvd_level
  obtain ⟨k, hk, hcond⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  interval_cases k
  · rw [pow_zero] at hcond
    exact False.elim (oddCharModFour_ne_one (eq_one_iff_conductor_eq_one.mpr hcond))
  · rw [pow_one] at hcond
    obtain ⟨hd2, ψ, hψ⟩ := hcond ▸ oddCharModFour.factorsThrough_conductor
    have h3 : oddCharModFour (3 : ZMod 4) = 1 := by
      have h3c : (3 : ZMod 4) = ((3 : ℤ) : ZMod 4) := rfl
      rw [hψ, h3c, changeLevel_eq_cast_of_dvd' ψ hd2 ⟨-1, 1, by norm_num⟩,
        show ((3 : ℤ) : ZMod 2) = 1 by decide, map_one]
    rw [oddCharModFour_three] at h3; norm_num at h3
  · exact hcond

/-- `oddCharModFour` is a quadratic (`{0, 1, -1}`-valued) Dirichlet character. -/
theorem isQuadratic_oddCharModFour : oddCharModFour.IsQuadratic := by
  intro x
  rcases zmod_four_cases x with rfl | rfl | rfl | rfl
  · left; exact oddCharModFour_zero
  · right; left; exact oddCharModFour_one
  · left; exact oddCharModFour_two
  · right; right; exact oddCharModFour_three

@[simp, grind =]
theorem oddCharModFour_inv : oddCharModFour⁻¹ = oddCharModFour :=
  isQuadratic_oddCharModFour.inv

/-- Every odd complex Dirichlet character modulo $4$ equals `oddCharModFour`. -/
theorem eq_oddCharModFour_of_odd {χ : DirichletCharacter ℂ 4} (hχ : χ.Odd) :
    χ = oddCharModFour := by
  apply MulChar.ext'; intro x
  rcases zmod_four_cases x with rfl | rfl | rfl | rfl
  · rw [χ.map_zero' (by decide), oddCharModFour_zero]
  · simp
  · rw [χ.map_nonunit (by decide : ¬ IsUnit (2 : ZMod 4)), oddCharModFour_two]
  · rw [oddCharModFour_three, show (3 : ZMod 4) = -1 by decide]; exact hχ

@[simp, grind =]
theorem odd_iff_eq_oddCharModFour (χ : DirichletCharacter ℂ 4) :
    χ.Odd ↔ χ = oddCharModFour :=
  ⟨eq_oddCharModFour_of_odd, fun h ↦ h ▸ odd_oddCharModFour⟩

/-- Every even complex Dirichlet character modulo $4$ is principal. -/
theorem eq_one_of_even_modFour {χ : DirichletCharacter ℂ 4} (hχ : χ.Even) : χ = 1 := by
  apply MulChar.ext'; intro x
  rcases zmod_four_cases x with rfl | rfl | rfl | rfl
  · rw [χ.map_zero' (by decide), (1 : DirichletCharacter ℂ 4).map_zero' (by decide)]
  · simp
  · rw [χ.map_nonunit (by decide : ¬ IsUnit (2 : ZMod 4)),
      (1 : DirichletCharacter ℂ 4).map_nonunit (by decide : ¬ IsUnit (2 : ZMod 4))]
  · rw [show (3 : ZMod 4) = -1 by decide, hχ, MulChar.one_apply isUnit_one.neg]

/-- Every complex Dirichlet character modulo $4$ is either `1` or `oddCharModFour`. -/
theorem eq_one_or_eq_oddCharModFour (χ : DirichletCharacter ℂ 4) :
    χ = 1 ∨ χ = oddCharModFour :=
  χ.even_or_odd.imp eq_one_of_even_modFour eq_oddCharModFour_of_odd

/-- Sine evaluation of `oddCharModFour` at natural integers:
$\chi_4(k) = \sin(\pi k / 2) = \sin(2 \pi (1/4) k)$. -/
theorem oddCharModFour_natCast_eq_sin (k : ℕ) :
    oddCharModFour (k : ZMod 4) = (Real.sin (2 * Real.pi * (1 / 4 : ℝ) * k) : ℂ) := by
  have hmod : (k : ZMod 4) = ((k % 4 : ℕ) : ZMod 4) := by rw [ZMod.natCast_mod]
  have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ) * k) =
      Real.sin (Real.pi * ((k % 4 : ℕ) : ℝ) / 2) := by
    have hdivR : (k : ℝ) = 4 * ((k / 4 : ℕ) : ℝ) + ((k % 4 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod k 4).symm
    have heq : 2 * Real.pi * (1 / 4 : ℝ) * k =
        Real.pi * ((k % 4 : ℕ) : ℝ) / 2 + ((k / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hdivR]; ring
    rw [heq, Real.sin_add_nat_mul_two_pi]
  rw [hmod, hsin]
  have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
  interval_cases h : k % 4
  · simp
  · simp [Real.sin_pi_div_two]
  · simp [show Real.pi * (2 : ℝ) / 2 = Real.pi by ring, Real.sin_pi]
  · have h3 : Real.sin (Real.pi * ((3 : ℕ) : ℝ) / 2) = -1 := by
      rw [show Real.pi * ((3 : ℕ) : ℝ) / 2 = Real.pi / 2 + Real.pi by push_cast; ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    rw [h3]; simp

end DirichletCharacter

/-! ### 4. Exact evaluations of `V_q(4)` generators -/

namespace HurwitzZeta

private lemma lfunction_modFour_eq (χ : DirichletCharacter ℂ 4) (s : ℂ) :
    χ.LFunction s =
      (4 : ℂ) ^ (-s) *
        (χ 1 * hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s +
          χ 3 * hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s) := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [DirichletCharacter.LFunction, ZMod.LFunction, huniv, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    χ.map_zero' (by decide), χ.map_nonunit (by decide : ¬ IsUnit (2 : ZMod 4)),
    zero_mul, zero_mul, zero_add, zero_add,
    show ZMod.toAddCircle (1 : ZMod 4) = ((1 / 4 : ℝ) : UnitAddCircle) by
      rw [show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) by norm_num, ZMod.toAddCircle_natCast]; norm_num,
    show ZMod.toAddCircle (3 : ZMod 4) = ((3 / 4 : ℝ) : UnitAddCircle) by
      rw [show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) by norm_num, ZMod.toAddCircle_natCast]; norm_num]
  norm_num

/-- Complex identity for the sum $\zeta(s, 1/4) + \zeta(s, 3/4)$ away from $s = 1$. -/
theorem hurwitzZeta_one_fourth_add_three_fourths_eq {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s + hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s =
      ((4 : ℂ) ^ s - (2 : ℂ) ^ s) * riemannZeta s := by
  have hL := lfunction_modFour_eq (1 : DirichletCharacter ℂ 4) s
  rw [map_one, MulChar.one_apply (by decide : IsUnit (3 : ZMod 4)), one_mul, one_mul] at hL
  have htriv := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 4) hs
  have hp4 : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow _ (by decide),
      Nat.prime_two.primeFactors]
  change (1 : DirichletCharacter ℂ 4).LFunction s = _ at htriv
  rw [hp4, Finset.prod_singleton] at htriv
  have hmul := congrArg ((4 : ℂ) ^ s * ·) (hL.symm.trans htriv)
  have h4s : (4 : ℂ) ^ s * (4 : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num), add_neg_cancel, Complex.cpow_zero]
  have h42s : (4 : ℂ) ^ s * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ s := by
    have h4eq : (2 : ℂ) ^ s * (2 : ℂ) ^ s = (4 : ℂ) ^ s := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        show (4 : ℂ) = (((2 : ℝ) * (2 : ℝ) : ℝ) : ℂ) by norm_num, Complex.ofReal_mul,
        ← Complex.ofReal_mul_cpow (by norm_num)]
    rw [← h4eq, mul_assoc, ← Complex.cpow_add _ _ (by norm_num), add_neg_cancel,
      Complex.cpow_zero, mul_one]
  calc
    hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s + hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s
        = (4 : ℂ) ^ s * ((4 : ℂ) ^ (-s) *
            (hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s +
              hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s)) := by rw [← mul_assoc, h4s, one_mul]
    _ = (4 : ℂ) ^ s * ((1 - (2 : ℂ) ^ (-s)) * riemannZeta s) := by simpa using hmul
    _ = ((4 : ℂ) ^ s - (2 : ℂ) ^ s) * riemannZeta s := by rw [← mul_assoc, mul_sub, mul_one, h42s]

/-- For $q \ge 2$, $\mathrm{Re}\,\zeta(q, 1/4) + \mathrm{Re}\,\zeta(q, 3/4) =
(4^q - 2^q)\,\mathrm{Re}\,\zeta(q)$. -/
theorem hurwitzZeta_one_fourth_add_three_fourths {q : ℕ} (hq : 2 ≤ q) :
    (hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) (q : ℂ)).re +
        (hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) (q : ℂ)).re =
      ((4 : ℝ) ^ q - (2 : ℝ) ^ q) * (riemannZeta (q : ℂ)).re := by
  have hq1 : (q : ℂ) ≠ 1 := fun h ↦ by have hq' : q = 1 := (by exact_mod_cast h); omega
  have h := congrArg Complex.re (hurwitzZeta_one_fourth_add_three_fourths_eq hq1)
  have h4 : (4 : ℂ) ^ (q : ℂ) = (((4 : ℝ) ^ q : ℝ) : ℂ) := by
    rw [Complex.cpow_natCast]; push_cast; rfl
  have h2 : (2 : ℂ) ^ (q : ℂ) = (((2 : ℝ) ^ q : ℝ) : ℂ) := by
    rw [Complex.cpow_natCast]; push_cast; rfl
  rwa [Complex.add_re, h4, h2, ← Complex.ofReal_sub, Complex.re_ofReal_mul] at h

/-- Global complex identity for the difference $\zeta(s, 1/4) - \zeta(s, 3/4) =
4^s L(s, \chi_4)$. -/
theorem hurwitzZeta_one_fourth_sub_three_fourths_eq (s : ℂ) :
    hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s - hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s =
      (4 : ℂ) ^ s * DirichletCharacter.oddCharModFour.LFunction s := by
  have hL := lfunction_modFour_eq DirichletCharacter.oddCharModFour s
  rw [DirichletCharacter.oddCharModFour_one, DirichletCharacter.oddCharModFour_three, one_mul,
    neg_one_mul, ← sub_eq_add_neg] at hL
  have h4s : (4 : ℂ) ^ s * (4 : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num), add_neg_cancel, Complex.cpow_zero]
  rw [hL, ← mul_assoc, h4s, one_mul]

/-- For $q \ge 2$, $\mathrm{Re}\,\zeta(q, 1/4) - \mathrm{Re}\,\zeta(q, 3/4) =
4^q\,\mathrm{Re}\,L(q, \chi_4)$. -/
theorem hurwitzZeta_one_fourth_sub_three_fourths {q : ℕ} (hq : 2 ≤ q) :
    (hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) (q : ℂ)).re -
        (hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) (q : ℂ)).re =
      (4 : ℝ) ^ q * (DirichletCharacter.oddCharModFour.LFunction (q : ℂ)).re := by
  have hre : 1 < ((q : ℂ)).re := by exact_mod_cast (by omega : 1 < q)
  have h1 := hasSum_hurwitzZeta_re_of_Ioc hq (by norm_num : (1 / 4 : ℝ) ∈ Ioc 0 1)
  have h3 := hasSum_hurwitzZeta_re_of_Ioc hq (by norm_num : (3 / 4 : ℝ) ∈ Ioc 0 1)
  have hsumb := ZMod.LSeriesSummable_of_one_lt_re DirichletCharacter.oddCharModFour hre
  have hL : DirichletCharacter.oddCharModFour.LFunction (q : ℂ) =
      ∑ j : ZMod 4, ∑' m : ℕ,
        LSeries.term (fun k : ℕ ↦ DirichletCharacter.oddCharModFour k) (q : ℂ) (j.val + 4 * m) := by
    rw [DirichletCharacter.oddCharModFour.LFunction_eq_LSeries hre, LSeries,
      Nat.sumByResidueClasses hsumb 4]
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hL
  have h40 : ((4 : ℕ) : ZMod 4) = 0 := by decide
  have ht0 : ∀ m : ℕ, LSeries.term (fun k : ℕ ↦ DirichletCharacter.oddCharModFour k) (q : ℂ)
      ((0 : ZMod 4).val + 4 * m) = 0 := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [ZMod.val_zero, zero_add, LSeries.term_of_ne_zero (by omega), Nat.cast_mul, h40,
        zero_mul, DirichletCharacter.oddCharModFour_zero, zero_div]
  have ht2 : ∀ m : ℕ, LSeries.term (fun k : ℕ ↦ DirichletCharacter.oddCharModFour k) (q : ℂ)
      ((2 : ZMod 4).val + 4 * m) = 0 := fun m ↦ by
    rw [show (2 : ZMod 4).val = 2 by rfl, LSeries.term_of_ne_zero (by omega), Nat.cast_add,
      Nat.cast_mul, h40, zero_mul, add_zero, show ((2 : ℕ) : ZMod 4) = 2 by rfl,
      DirichletCharacter.oddCharModFour_two, zero_div]
  have ha1 : ∀ m : ℕ, 1 / ((m : ℝ) + 1 / 4) ^ q = (4 : ℝ) ^ q * (1 / (1 + 4 * (m : ℝ)) ^ q) :=
    fun m ↦ by field_simp; rw [← mul_pow]; congr 1; ring
  have ha3 : ∀ m : ℕ, 1 / ((m : ℝ) + 3 / 4) ^ q = (4 : ℝ) ^ q * (1 / (3 + 4 * (m : ℝ)) ^ q) :=
    fun m ↦ by field_simp; rw [← mul_pow]; congr 1; ring
  have ht1 : ∀ m : ℕ, LSeries.term (fun k : ℕ ↦ DirichletCharacter.oddCharModFour k) (q : ℂ)
      ((1 : ZMod 4).val + 4 * m) = (((1 / (1 + 4 * (m : ℝ)) ^ q : ℝ)) : ℂ) := fun m ↦ by
    rw [show (1 : ZMod 4).val = 1 by rfl, LSeries.term_of_ne_zero (by omega), Nat.cast_add,
      Nat.cast_mul, h40, zero_mul, add_zero, show ((1 : ℕ) : ZMod 4) = 1 by rfl,
      DirichletCharacter.oddCharModFour_one, Complex.cpow_natCast]; push_cast; rfl
  have ht3 : ∀ m : ℕ, LSeries.term (fun k : ℕ ↦ DirichletCharacter.oddCharModFour k) (q : ℂ)
      ((3 : ZMod 4).val + 4 * m) = (((-(1 / (3 + 4 * (m : ℝ)) ^ q) : ℝ)) : ℂ) := fun m ↦ by
    rw [show (3 : ZMod 4).val = 3 by rfl, LSeries.term_of_ne_zero (by omega), Nat.cast_add,
      Nat.cast_mul, h40, zero_mul, add_zero, show ((3 : ℕ) : ZMod 4) = 3 by rfl,
      DirichletCharacter.oddCharModFour_three, Complex.cpow_natCast]; push_cast; ring
  simp only [ht0, ht2, ht1, ht3, tsum_zero, zero_add, tsum_neg, Complex.ofReal_neg] at hL
  have hLre := congrArg Complex.re hL
  rw [Complex.add_re, Complex.neg_re, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum,
    Complex.ofReal_re, Complex.ofReal_re, ← sub_eq_add_neg] at hLre
  rw [hLre, mul_sub, ← h1.tsum_eq, ← h3.tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
  simp only [← ha1, ← ha3]

/-- Identification of $L(s, \chi_4)$ with the sine zeta function $\mathrm{sinZeta}(1/4, s)$
on the convergence half-plane $\mathrm{Re}(s) > 1$. -/
theorem oddCharModFour_LFunction_eq_sinZeta {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.oddCharModFour.LFunction s = sinZeta ((1 / 4 : ℝ) : UnitAddCircle) s := by
  rw [DirichletCharacter.oddCharModFour.LFunction_eq_LSeries hs, LSeries,
    ← (hasSum_nat_sinZeta (1 / 4 : ℝ) hs).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs) _,
    DirichletCharacter.oddCharModFour_natCast_eq_sin]

/-- For every $n \ge 1$, $\mathrm{Re}\,\zeta(2n + 1, 1/4) - \mathrm{Re}\,\zeta(2n + 1, 3/4)$
is a nonzero rational multiple of $\pi^{2n + 1}$. -/
theorem hurwitzZeta_one_fourth_sub_three_fourths_odd {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℚ, c ≠ 0 ∧
      (hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) ((2 * n + 1 : ℕ) : ℂ)).re -
          (hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) ((2 * n + 1 : ℕ) : ℂ)).re =
        (c : ℝ) * Real.pi ^ (2 * n + 1) := by
  have hq : 2 ≤ 2 * n + 1 := by omega
  have hre : 1 < (((2 * n + 1 : ℕ) : ℂ)).re := by exact_mod_cast (by omega : 1 < 2 * n + 1)
  have hsin := sinZeta_two_mul_nat_add_one (k := n) (x := (1 / 4 : ℝ)) (by omega)
    (by norm_num : (1 / 4 : ℝ) ∈ Icc 0 1)
  have hL_sin : DirichletCharacter.oddCharModFour.LFunction ((2 * n + 1 : ℕ) : ℂ) =
      sinZeta ((1 / 4 : ℝ) : UnitAddCircle) (2 * n + 1) := by
    rw [oddCharModFour_LFunction_eq_sinZeta hre, show ((2 * n + 1 : ℕ) : ℂ) = 2 * (n : ℂ) + 1 by
      push_cast; rfl]
  let b : ℚ := (Polynomial.bernoulli (2 * n + 1)).eval (1 / 4 : ℚ)
  have hbern : ((Polynomial.bernoulli (2 * n + 1)).map (algebraMap ℚ ℂ)).eval ((1 / 4 : ℝ) : ℂ) =
      (b : ℂ) := by
    rw [show ((1 / 4 : ℝ) : ℂ) = algebraMap ℚ ℂ (1 / 4 : ℚ) by norm_num, Polynomial.eval_map,
      Polynomial.eval₂_at_apply]; rfl
  let c : ℚ := (4 : ℚ) ^ (2 * n + 1) *
    ((-1 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (2 * n + 1) / 2 / ((2 * n + 1)! : ℚ) * b)
  have hC : (((4 : ℝ) ^ (2 * n + 1) : ℝ) : ℂ) *
      ((-1 : ℂ) ^ (n + 1) * (2 * (Real.pi : ℂ)) ^ (2 * n + 1) / 2 /
        (((2 * n + 1)! : ℕ) : ℂ) * (b : ℂ)) = (((c : ℝ) * Real.pi ^ (2 * n + 1) : ℝ) : ℂ) := by
    simp only [c]; push_cast; ring
  have hreC := congrArg Complex.re hC; rw [Complex.re_ofReal_mul, Complex.ofReal_re] at hreC
  have hval : (hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) ((2 * n + 1 : ℕ) : ℂ)).re -
      (hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) ((2 * n + 1 : ℕ) : ℂ)).re =
      (c : ℝ) * Real.pi ^ (2 * n + 1) := by
    rw [hurwitzZeta_one_fourth_sub_three_fourths hq, hL_sin, hsin, hbern]; exact hreC
  have hpos : 0 < (hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) ((2 * n + 1 : ℕ) : ℂ)).re -
      (hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) ((2 * n + 1 : ℕ) : ℂ)).re :=
    sub_pos.mpr (strictAntiOn_hurwitzZeta_re_Ioc hq (by norm_num : (1 / 4 : ℝ) ∈ Ioc 0 1)
      (by norm_num : (3 / 4 : ℝ) ∈ Ioc 0 1) (by norm_num))
  exact ⟨c, fun hc0 ↦ by rw [hc0, Rat.cast_zero, zero_mul] at hval; linarith, hval⟩

/-- For every $n \ge 1$, $\mathrm{Re}\,\zeta(2n, 1/4) + \mathrm{Re}\,\zeta(2n, 3/4)$ is a nonzero
rational multiple of $\pi^{2n}$. -/
theorem hurwitzZeta_one_fourth_add_three_fourths_even {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℚ, c ≠ 0 ∧
      (hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) ((2 * n : ℕ) : ℂ)).re +
          (hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) ((2 * n : ℕ) : ℂ)).re =
        (c : ℝ) * Real.pi ^ (2 * n) := by
  have hq : 2 ≤ 2 * n := by omega
  let b : ℚ := (-1 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (2 * n - 1) * bernoulli (2 * n) / ((2 * n)! : ℚ)
  let c : ℚ := ((4 : ℚ) ^ (2 * n) - (2 : ℚ) ^ (2 * n)) * b
  have hzeta_re : (riemannZeta ((2 * n : ℕ) : ℂ)).re = (b : ℝ) * Real.pi ^ (2 * n) := by
    rw [show ((2 * n : ℕ) : ℂ) = 2 * (n : ℂ) by push_cast; rfl,
      riemannZeta_two_mul_nat (k := n) (by omega)]
    have hC : (-1 : ℂ) ^ (n + 1) * (2 : ℂ) ^ (2 * n - 1) * (Real.pi : ℂ) ^ (2 * n) *
        (bernoulli (2 * n) : ℂ) / (((2 * n)! : ℕ) : ℂ) =
        (((b : ℝ) * Real.pi ^ (2 * n) : ℝ) : ℂ) := by
      simp only [b]; push_cast; ring
    have hre := congrArg Complex.re hC; rwa [Complex.ofReal_re] at hre
  have hval : (hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) ((2 * n : ℕ) : ℂ)).re +
      (hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) ((2 * n : ℕ) : ℂ)).re =
      (c : ℝ) * Real.pi ^ (2 * n) := by
    rw [hurwitzZeta_one_fourth_add_three_fourths hq, hzeta_re]; simp only [c]; push_cast; ring
  have hpos : 0 < (hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) ((2 * n : ℕ) : ℂ)).re +
      (hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) ((2 * n : ℕ) : ℂ)).re :=
    add_pos (hurwitzZeta_re_pos_of_Ioc hq (by norm_num : (1 / 4 : ℝ) ∈ Ioc 0 1))
      (hurwitzZeta_re_pos_of_Ioc hq (by norm_num : (3 / 4 : ℝ) ∈ Ioc 0 1))
  exact ⟨c, fun hc0 ↦ by rw [hc0, Rat.cast_zero, zero_mul] at hval; linarith, hval⟩

/-! ### 5. The Gun–Murty–Rath proposition -/

private def zmodFourCoprimeSubtypeEquivFin2 :
    Fin 2 ≃ {m : ℕ // 1 ≤ m ∧ m < 4 ∧ m.Coprime 4} where
  toFun i := if i = 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
  invFun m := if m.val = 1 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv m := by
    rcases m with ⟨m, hm₁, hm₂, hcop⟩
    interval_cases m
    · rfl
    · exact False.elim ((by decide : ¬ (2 : ℕ).Coprime 4) hcop)
    · rfl

private lemma chowlaMilnorConjectureAt_four_iff_pair (q : ℕ) :
    ChowlaMilnorConjectureAt q 4 ↔
      LinearIndependent ℚ
        ![(hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) (q : ℂ)).re,
          (hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) (q : ℂ)).re] := by
  have hcomp :
      (fun m : {m : ℕ // 1 ≤ m ∧ m < 4 ∧ m.Coprime 4} ↦
          (hurwitzZeta (((m.val : ℝ) / 4 : ℝ) : UnitAddCircle) (q : ℂ)).re) ∘
        zmodFourCoprimeSubtypeEquivFin2 =
      ![(hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) (q : ℂ)).re,
        (hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) (q : ℂ)).re] := by
    ext i
    fin_cases i <;> simp [zmodFourCoprimeSubtypeEquivFin2, one_div]
  exact (linearIndependent_equiv' zmodFourCoprimeSubtypeEquivFin2 hcomp).symm

private lemma linearIndependent_pair_iff_sum_sub (x₁ x₃ : ℝ) :
    LinearIndependent ℚ ![x₁, x₃] ↔ LinearIndependent ℚ ![x₁ + x₃, x₁ - x₃] := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h g hg i
    have hg' : ∑ j : Fin 2, ![g 0 + g 1, g 0 - g 1] j • ![x₁, x₃] j = 0 := by
      rw [Fin.sum_univ_two] at hg ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def, Rat.cast_add,
        Rat.cast_sub] at hg ⊢
      linarith [hg]
    have h0 := h _ hg' 0; have h1 := h _ hg' 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    fin_cases i <;> assumption
  · intro h g hg i
    have hg' : ∑ j : Fin 2, ![(g 0 + g 1) / 2, (g 0 - g 1) / 2] j • ![x₁ + x₃, x₁ - x₃] j = 0 := by
      rw [Fin.sum_univ_two] at hg ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def, Rat.cast_div,
        Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] at hg ⊢
      linarith [hg]
    have h0 := h _ hg' 0; have h1 := h _ hg' 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    fin_cases i <;> assumption

private lemma linearIndependent_pair_iff_irrational_div_right {u v : ℝ} (hv : v ≠ 0) :
    LinearIndependent ℚ ![u, v] ↔ Irrational (u / v) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · rintro h ⟨r, hr⟩
    have hg : ∑ i : Fin 2, ![1, -r] i • ![u, v] i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def, Rat.cast_one, one_mul,
        Rat.cast_neg]
      have hru : (r : ℝ) * v = u := by rw [hr, div_mul_cancel₀ _ hv]
      linarith
    have h1 := h _ hg 0; norm_num at h1
  · intro hirr g hg i
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def] at hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      have hg0R : (g 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h0
      have hu : u / v = ((-g 1 / g 0 : ℚ) : ℝ) := by
        rw [Rat.cast_div, Rat.cast_neg, div_eq_div_iff hv hg0R]; linear_combination hg
      exact hirr.ne_rat (-g 1 / g 0) hu
    have hg1 : g 1 = 0 := by
      rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hg
      exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right hv)
    fin_cases i <;> assumption

private lemma linearIndependent_pair_iff_irrational_div_left {u v : ℝ} (hu : u ≠ 0) :
    LinearIndependent ℚ ![u, v] ↔ Irrational (v / u) := by
  have heq : ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] := by
    ext i; fin_cases i <;> rfl
  rw [← linearIndependent_equiv' (Equiv.swap (0 : Fin 2) 1) heq,
    linearIndependent_pair_iff_irrational_div_right hu]

private lemma irrational_ratCast_mul_iff {c : ℚ} (hc : c ≠ 0) (y : ℝ) :
    Irrational ((c : ℝ) * y) ↔ Irrational y :=
  ⟨Irrational.of_ratCast_mul c, fun hy ↦ hy.ratCast_mul hc⟩

/-- **Gun–Murty–Rath Proposition (odd-$q$ pointwise equivalence)**: for every $n \ge 1$, the
Chowla–Milnor conjecture at $(2n + 1, 4)$ holds if and only if
$\mathrm{Re}\,\zeta(2n + 1) / \pi^{2n + 1}$ is irrational. -/
theorem chowlaMilnorConjectureAt_odd_four_iff {n : ℕ} (hn : 1 ≤ n) :
    ChowlaMilnorConjectureAt (2 * n + 1) 4 ↔
      Irrational ((riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * n + 1)) := by
  have hq : 2 ≤ 2 * n + 1 := by omega
  obtain ⟨c, hc0, hsub⟩ := hurwitzZeta_one_fourth_sub_three_fourths_odd hn
  have hv_ne : (hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) ((2 * n + 1 : ℕ) : ℂ)).re -
      (hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) ((2 * n + 1 : ℕ) : ℂ)).re ≠ 0 := by
    rw [hsub]; exact mul_ne_zero (Rat.cast_ne_zero.mpr hc0) (pow_ne_zero _ Real.pi_ne_zero)
  rw [chowlaMilnorConjectureAt_four_iff_pair, linearIndependent_pair_iff_sum_sub,
    linearIndependent_pair_iff_irrational_div_right hv_ne,
    hurwitzZeta_one_fourth_add_three_fourths hq, hsub]
  let r : ℚ := ((4 : ℚ) ^ (2 * n + 1) - (2 : ℚ) ^ (2 * n + 1)) / c
  have hr0 : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr
    (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)).ne') hc0
  have hdiv : ((4 : ℝ) ^ (2 * n + 1) - (2 : ℝ) ^ (2 * n + 1)) *
        (riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re / ((c : ℝ) * Real.pi ^ (2 * n + 1)) =
      (r : ℝ) * ((riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * n + 1)) := by
    simp only [r, Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat]; ring
  rw [hdiv, irrational_ratCast_mul_iff hr0]

/-- **Gun–Murty–Rath Proposition (all odd $q \ge 3$)**: Chowla–Milnor at $(2n + 1, 4)$ for all
$n \ge 1$ is equivalent to irrationality of $\mathrm{Re}\,\zeta(2n + 1) / \pi^{2n + 1}$ for all
$n \ge 1$. -/
theorem forall_chowlaMilnorConjectureAt_odd_four_iff :
    (∀ n : ℕ, 1 ≤ n → ChowlaMilnorConjectureAt (2 * n + 1) 4) ↔
      (∀ n : ℕ, 1 ≤ n →
        Irrational ((riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * n + 1))) :=
  forall₂_congr fun _ hn ↦ chowlaMilnorConjectureAt_odd_four_iff hn

/-- **Gun–Murty–Rath Proposition (even-$q$ pointwise equivalence)**: for every $n \ge 1$, the
Chowla–Milnor conjecture at $(2n, 4)$ holds if and only if
$\mathrm{Re}\,L(2n, \chi_4) / \pi^{2n}$ is irrational. -/
theorem chowlaMilnorConjectureAt_even_four_iff {n : ℕ} (hn : 1 ≤ n) :
    ChowlaMilnorConjectureAt (2 * n) 4 ↔
      Irrational ((DirichletCharacter.oddCharModFour.LFunction ((2 * n : ℕ) : ℂ)).re /
        Real.pi ^ (2 * n)) := by
  have hq : 2 ≤ 2 * n := by omega
  obtain ⟨c, hc0, hadd⟩ := hurwitzZeta_one_fourth_add_three_fourths_even hn
  have hu_ne : (hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) ((2 * n : ℕ) : ℂ)).re +
      (hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) ((2 * n : ℕ) : ℂ)).re ≠ 0 := by
    rw [hadd]; exact mul_ne_zero (Rat.cast_ne_zero.mpr hc0) (pow_ne_zero _ Real.pi_ne_zero)
  rw [chowlaMilnorConjectureAt_four_iff_pair, linearIndependent_pair_iff_sum_sub,
    linearIndependent_pair_iff_irrational_div_left hu_ne, hadd,
    hurwitzZeta_one_fourth_sub_three_fourths hq]
  let r : ℚ := (4 : ℚ) ^ (2 * n) / c
  have hr0 : r ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num)) hc0
  have hdiv : (4 : ℝ) ^ (2 * n) *
        (DirichletCharacter.oddCharModFour.LFunction ((2 * n : ℕ) : ℂ)).re /
        ((c : ℝ) * Real.pi ^ (2 * n)) =
      (r : ℝ) * ((DirichletCharacter.oddCharModFour.LFunction ((2 * n : ℕ) : ℂ)).re /
        Real.pi ^ (2 * n)) := by
    simp only [r, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]; ring
  rw [hdiv, irrational_ratCast_mul_iff hr0]

/-- **Gun–Murty–Rath Corollary (full-$q$ implication)**: assuming the Chowla–Milnor conjecture at
modulus $4$ for all $q > 1$, $\mathrm{Re}\,\zeta(2n + 1) / \pi^{2n + 1}$ is irrational for every
$n \ge 1$. -/
theorem irrational_riemannZeta_odd_div_pi_of_chowlaMilnor_four :
    (∀ q : ℕ, 1 < q → ChowlaMilnorConjectureAt q 4) →
      ∀ n : ℕ, 1 ≤ n →
        Irrational ((riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * n + 1)) :=
  fun h n hn ↦ (chowlaMilnorConjectureAt_odd_four_iff hn).mp (h (2 * n + 1) (by omega))

/-- Assuming the full `ChowlaMilnorConjecture`, $\mathrm{Re}\,\zeta(2n + 1) / \pi^{2n + 1}$ is
irrational for every $n \ge 1$. -/
theorem irrational_riemannZeta_odd_div_pi_of_chowlaMilnor :
    ChowlaMilnorConjecture →
      ∀ n : ℕ, 1 ≤ n →
        Irrational ((riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re / Real.pi ^ (2 * n + 1)) :=
  fun h n hn ↦
    (chowlaMilnorConjectureAt_odd_four_iff hn).mp (h (2 * n + 1) 4 (by omega) (by norm_num))

/-! ### 6. Unconditional structural bounds and sharpness witnesses -/

private lemma range_fin2_eq_chowlaMilnorSet (q : ℕ) :
    Set.range
        ((fun m : {m : ℕ // 1 ≤ m ∧ m < 4 ∧ m.Coprime 4} ↦
            (hurwitzZeta (((m.val : ℝ) / 4 : ℝ) : UnitAddCircle) (q : ℂ)).re) ∘
          zmodFourCoprimeSubtypeEquivFin2) =
      chowlaMilnorSet q 4 := by
  rw [zmodFourCoprimeSubtypeEquivFin2.surjective.range_comp]
  exact range_coprime_eq_chowlaMilnorSet q 4

/-- For every $q \ge 2$, $V_q(4)$ has strictly positive $\mathbb{Q}$-dimension. -/
theorem chowlaMilnorSpace_four_finrank_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < Module.finrank ℚ (chowlaMilnorSpace q 4) := by
  let x₁ : ℝ := (hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) (q : ℂ)).re
  have hx₁_mem : x₁ ∈ chowlaMilnorSpace q 4 := by
    simpa [x₁] using coprime_mem_chowlaMilnorSpace (q := q) (n := 4) (m := 1)
      (by decide) (by decide) (by decide)
  have hx₁_pos : 0 < x₁ := hurwitzZeta_re_pos_of_Ioc hq (by norm_num : (1 / 4 : ℝ) ∈ Ioc 0 1)
  have hle_span : (Submodule.span ℚ {x₁}) ≤ chowlaMilnorSpace q 4 :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₁_mem)
  have hfin_four : Module.Finite ℚ (chowlaMilnorSpace q 4) := by
    rw [chowlaMilnorSpace_def, ← range_fin2_eq_chowlaMilnorSet q]
    exact Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have h1 : Module.finrank ℚ (Submodule.span ℚ {x₁}) = 1 := finrank_span_singleton hx₁_pos.ne'
  have hmono := Submodule.finrank_mono hle_span
  omega

/-- For every $q \in \mathbb{N}$, $\dim_{\mathbb{Q}} V_q(4) \le 2$. -/
theorem chowlaMilnorSpace_four_finrank_le_two (q : ℕ) :
    Module.finrank ℚ (chowlaMilnorSpace q 4) ≤ 2 := by
  rw [chowlaMilnorSpace_def, ← range_fin2_eq_chowlaMilnorSet q]
  exact (finrank_range_le_card _).trans_eq (Fintype.card_fin 2)

/-- Exact evaluation at $n = 2, q = 2$: $\zeta(2, 1/2) = 3\,\zeta(2)$. -/
theorem hurwitzZeta_one_half_two :
    hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) (2 : ℂ) = 3 * riemannZeta 2 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hL : (1 : DirichletCharacter ℂ 2).LFunction 2 =
      (2 : ℂ) ^ (-2 : ℂ) * hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) 2 := by
    rw [DirichletCharacter.LFunction, ZMod.LFunction, huniv, Finset.sum_insert (by decide),
      Finset.sum_singleton, (1 : DirichletCharacter ℂ 2).map_zero' (by decide), zero_mul, zero_add,
      map_one, one_mul, show ZMod.toAddCircle (1 : ZMod 2) = ((1 / 2 : ℝ) : UnitAddCircle) by
        rw [show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by norm_num, ZMod.toAddCircle_natCast]; norm_num]
    norm_num
  have htriv : (1 : DirichletCharacter ℂ 2).LFunction 2 =
      (1 - (2 : ℂ) ^ (-2 : ℂ)) * riemannZeta 2 := by
    simpa [Nat.prime_two.primeFactors] using
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 2) (s := 2) (by norm_num)
  have hpow : (2 : ℂ) ^ (2 : ℂ) * (2 : ℂ) ^ (-2 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num), add_neg_cancel, Complex.cpow_zero]
  have hmul := congrArg ((2 : ℂ) ^ (2 : ℂ) * ·) (hL.symm.trans htriv)
  rw [← mul_assoc, hpow, one_mul, ← mul_assoc,
    show (2 : ℂ) ^ (2 : ℂ) * (1 - (2 : ℂ) ^ (-2 : ℂ)) = 3 by rw [mul_sub, mul_one, hpow]; norm_num]
    at hmul
  exact hmul

/-- Real-part evaluation $\mathrm{Re}\,\zeta(2, 1/2) = \pi^2 / 2$. -/
theorem hurwitzZeta_one_half_two_re :
    (hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) (2 : ℂ)).re = Real.pi ^ 2 / 2 := by
  rw [hurwitzZeta_one_half_two, riemannZeta_two,
    show (3 : ℂ) * ((Real.pi : ℂ) ^ 2 / 6) = (((Real.pi ^ 2 / 2 : ℝ)) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/-- Unconditional base case at $q \ge 2, n = 2$ ($\varphi(2) = 1$):
`ChowlaMilnorConjectureAt q 2` holds unconditionally because $\mathrm{Re}\,\zeta(q, 1/2) > 0$. -/
theorem chowlaMilnorConjectureAt_of_two {q : ℕ} (hq : 2 ≤ q) :
    ChowlaMilnorConjectureAt q 2 := by
  let e : Unit ≃ {m : ℕ // 1 ≤ m ∧ m < 2 ∧ m.Coprime 2} :=
    { toFun := fun _ ↦ ⟨1, by decide⟩, invFun := fun _ ↦ (), left_inv := fun _ ↦ rfl,
      right_inv := fun m ↦ by
        rcases m with ⟨m, hm₁, hm₂, _⟩; obtain rfl : m = 1 := (by omega); rfl }
  have hne : (hurwitzZeta (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) (q : ℂ)).re ≠ 0 :=
    (hurwitzZeta_re_pos_of_Ioc hq (by norm_num : ((1 : ℝ) / 2 : ℝ) ∈ Ioc 0 1)).ne'
  rw [chowlaMilnorConjectureAt_iff, ← linearIndependent_equiv e, Fintype.linearIndependent_iff]
  intro g hg _
  have hg' : (g () : ℝ) * (hurwitzZeta (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) (q : ℂ)).re = 0 := by
    simpa [e, Rat.smul_def] using hg
  exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hg').resolve_right hne)

/-- Unconditional base case at $q = 2, n = 2$ ($\varphi(2) = 1$, where
$\zeta(2, 1/2) = 3\,\zeta(2) = \pi^2/2 \ne 0$). -/
theorem chowlaMilnorConjectureAt_two_two : ChowlaMilnorConjectureAt 2 2 :=
  chowlaMilnorConjectureAt_of_two le_rfl

/-- Non-trivial $q = 2$ Gun–Murty–Rath equivalence at $n = 4$: `ChowlaMilnorConjectureAt 2 4` is
equivalent to irrationality of Catalan's constant divided by $\pi^2$. -/
theorem chowlaMilnorConjectureAt_two_four_iff :
    ChowlaMilnorConjectureAt 2 4 ↔
      Irrational ((DirichletCharacter.oddCharModFour.LFunction (2 : ℂ)).re / Real.pi ^ 2) := by
  simpa using chowlaMilnorConjectureAt_even_four_iff (n := 1) le_rfl

/-- Unconditional $q = 2$ non-triviality at $n = 4$: $1 \le \dim_{\mathbb{Q}} V_2(4) \le 2$ and
both generators are strictly positive and distinct, $0 < \mathrm{Re}\,\zeta(2, 3/4) <
\mathrm{Re}\,\zeta(2, 1/4)$. -/
theorem chowlaMilnorSpace_two_four_nontrivial :
    0 < Module.finrank ℚ (chowlaMilnorSpace 2 4) ∧
      Module.finrank ℚ (chowlaMilnorSpace 2 4) ≤ 2 ∧
      0 < (hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) (2 : ℂ)).re ∧
      (hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) (2 : ℂ)).re <
        (hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) (2 : ℂ)).re :=
  ⟨chowlaMilnorSpace_four_finrank_pos le_rfl, chowlaMilnorSpace_four_finrank_le_two 2,
   hurwitzZeta_re_pos_of_Ioc le_rfl (by norm_num : (3 / 4 : ℝ) ∈ Ioc 0 1),
   strictAntiOn_hurwitzZeta_re_Ioc le_rfl
     (by norm_num : (1 / 4 : ℝ) ∈ Ioc 0 1) (by norm_num : (3 / 4 : ℝ) ∈ Ioc 0 1) (by norm_num)⟩

/-- Sharpness of the hypothesis $1 < q$: at $q = 0$, $\zeta(0, 1/4) + \zeta(0, 3/4) = 0$, so
`ChowlaMilnorConjectureAt 0 4` is false. -/
theorem not_chowlaMilnorConjectureAt_zero_four : ¬ ChowlaMilnorConjectureAt 0 4 := by
  have hL0 : (1 : DirichletCharacter ℂ 4).LFunction 0 = 0 := by
    have hev : Function.Even (1 : DirichletCharacter ℂ 4) := fun x ↦ by
      by_cases hx : IsUnit x
      · rw [MulChar.one_apply hx.neg, MulChar.one_apply hx]
      · rw [MulChar.map_nonunit _ (fun h ↦ hx (neg_neg x ▸ h.neg)), MulChar.map_nonunit _ hx]
    rw [DirichletCharacter.LFunction, ZMod.LFunction_apply_zero_of_even hev,
      (1 : DirichletCharacter ℂ 4).map_zero' (by decide), neg_zero, zero_div]
  have hsum := lfunction_modFour_eq (1 : DirichletCharacter ℂ 4) 0
  rw [hL0, neg_zero, cpow_zero, one_mul, map_one,
    MulChar.one_apply (by decide : IsUnit (3 : ZMod 4)), one_mul, one_mul] at hsum
  have hre : (hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) (0 : ℂ)).re +
      (hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) (0 : ℂ)).re = 0 := by
    simpa [Complex.add_re] using congrArg Complex.re hsum.symm
  intro hcm
  rw [chowlaMilnorConjectureAt_four_iff_pair, Fintype.linearIndependent_iff] at hcm
  have hg : ∑ i : Fin 2, (1 : ℚ) •
      ![(hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) ((0 : ℕ) : ℂ)).re,
        (hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) ((0 : ℕ) : ℂ)).re] i = 0 := by
    rw [Fin.sum_univ_two]; simpa [Rat.smul_def] using hre
  exact one_ne_zero (hcm (fun _ ↦ 1) hg 0)

/-- Sharpness at $n = 1$: the generator set `chowlaMilnorSet q 1` is empty, so
$\dim_{\mathbb{Q}} V_q(1) = 0 \ne \varphi(1) = 1$. -/
theorem finrank_chowlaMilnorSpace_one (q : ℕ) :
    Module.finrank ℚ (chowlaMilnorSpace q 1) = 0 := by
  have hset : chowlaMilnorSet q 1 = ∅ := by
    ext x; simp only [mem_chowlaMilnorSet_iff, Set.mem_empty_iff_false, iff_false, not_exists]
    intro m hm; omega
  rw [chowlaMilnorSpace_def, hset, Submodule.span_empty, finrank_bot]

end HurwitzZeta
