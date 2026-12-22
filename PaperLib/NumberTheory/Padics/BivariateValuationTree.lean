module

public import PaperLib.NumberTheory.Padics.UltrametricRoot
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace

import Mathlib.Tactic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Bivariate $p$-adic Valuation Trees and $\mathbb{Z}_p^2$ Root Correspondence

This module develops the $p$-adic valuation tree of a bivariate integer polynomial
$f \in \mathbb{Z}[X_0, X_1]$ over $\mathbb{N}^2$, $\mathbb{Z}^2$, $\mathbb{Z}_p^2$, and
$\mathbb{Q}_p^2$. Each vertex at level $l$ represents a residue class $(a, b) \bmod p^l$, splitting
into $p^2$ children when $p^l \mid f(a, b)$ (`BivariateLabel.nonterminal`) and terminating with
exact $p$-adic valuation $l - 1$ otherwise (`BivariateLabel.terminal (l - 1)`). Infinite
nonterminal branches correspond canonically via `PadicInt.appr` to zeros of $f$ in $\mathbb{Z}_p^2$,
and by compactness of $\mathbb{Z}_p \times \mathbb{Z}_p$ any polynomial without roots in
$\mathbb{Q}_p^2$ has uniformly bounded $p$-adic valuation on $\mathbb{Z}^2$.

## Main declarations

- `Padic.BivariateLabel`, `Padic.BivariateLabel.isNonterminal`: terminal and nonterminal vertex
  labels for bivariate $p$-adic valuation trees.
- `MvPolynomial.aeval_sub_dvd_of_dvd`, `MvPolynomial.eval_modEq_of_modEq`,
  `MvPolynomial.eval_int_modEq_of_modEq`, `MvPolynomial.eval_nat_modEq_of_modEq`: congruence
  and divisibility invariance for multivariate and bivariate integer polynomial evaluation.
- `Padic.bivariateTreeVertices`, `Padic.bivariateLabel`, `Padic.bivariateChild`,
  `Padic.lt_of_mem_bivariateTreeVertices`, `Padic.mem_bivariateTreeVertices_iff`,
  `Padic.mem_bivariateTreeVertices_two_add_iff`, `Padic.injOn_bivariateChild`,
  `Padic.card_bivariateChild_image`: recursive bivariate valuation tree, vertex labels, and
  combinatorial structure of level-$k$ children.
- `Padic.padicValInt_eval_eq_zero_of_not_dvd`, `Padic.padicValInt_eval_eq_of_dvd_of_not_dvd`,
  `Padic.enatVal_eval_eq_of_dvd_of_not_dvd`, `Padic.enatVal_aeval_eq_of_dvd_of_not_dvd`,
  `Padic.padicValInt_eval_eq_of_bivariateLabel_terminal`: exact valuation invariance across
  terminal congruence classes.
- `Padic.IsBivariateBranch`, `Padic.exists_padicRoot_of_isBivariateBranch`,
  `Padic.isBivariateBranchEquivPadicIntZeroSet`: infinite nonterminal branches and their
  canonical bijection with zeros in $\mathbb{Z}_p \times \mathbb{Z}_p$.
- `Padic.exists_bound_of_no_padic_root`: uniform valuation bound and finite tree termination when
  $f$ has no root in $\mathbb{Q}_p \times \mathbb{Q}_p$.
- `Padic.isBivariateBranch_sum_sq_two`, `Padic.bivariateLabel_sum_sq_two_terminal_one`,
  `Padic.not_exists_padic_root_sum_sq_add_one_two`,
  `Padic.padicValInt_eval_sum_sq_add_one_two_lt_three`: concrete $2$-adic witnesses on
  $X_0^2 + X_1^2$ and $X_0^2 + X_1^2 + 1$.

## References

* Shubham, *The 2-adic valuation of the general degree 2 polynomial in 2 variables*,
  arXiv:2203.02197 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-- Multivariate integer polynomial evaluation respects divisibility in any commutative ring: if
$d \mid x_i - y_i$ for every variable $i$, then
$d \mid \mathrm{aeval}\, x\, f - \mathrm{aeval}\, y\, f$. -/
theorem aeval_sub_dvd_of_dvd {σ R : Type*} [CommRing R] (f : MvPolynomial σ ℤ) {x y : σ → R}
    {d : R} (h : ∀ i, d ∣ x i - y i) : d ∣ aeval x f - aeval y f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simpa only [map_add, add_sub_add_comm] using dvd_add hp hq
  | mul_X p i hp =>
    have hrew : aeval x (p * X i) - aeval y (p * X i) =
        (aeval x p - aeval y p) * x i + aeval y p * (x i - y i) := by
      simp only [map_mul, aeval_X]; ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

/-- Multivariate integer polynomial evaluation preserves congruence modulo any
$m \in \mathbb{Z}$. -/
theorem eval_modEq_of_modEq {σ : Type*} (f : MvPolynomial σ ℤ) {x y : σ → ℤ} {m : ℤ}
    (h : ∀ i, x i ≡ y i [ZMOD m]) : f.eval x ≡ f.eval y [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  have hdvd : ∀ i, m ∣ y i - x i := fun i ↦ Int.modEq_iff_dvd.mp (h i)
  simpa using f.aeval_sub_dvd_of_dvd (R := ℤ) hdvd

/-- Bivariate integer polynomial evaluation preserves integer congruence modulo any
$m \in \mathbb{Z}$. -/
theorem eval_int_modEq_of_modEq (f : MvPolynomial (Fin 2) ℤ) {x₁ x₂ y₁ y₂ m : ℤ}
    (hx : x₁ ≡ x₂ [ZMOD m]) (hy : y₁ ≡ y₂ [ZMOD m]) :
    f.eval ![x₁, y₁] ≡ f.eval ![x₂, y₂] [ZMOD m] :=
  f.eval_modEq_of_modEq fun i ↦ by fin_cases i <;> assumption

/-- Bivariate integer polynomial evaluation preserves natural-number congruence modulo any
$m \in \mathbb{N}$. -/
theorem eval_nat_modEq_of_modEq (f : MvPolynomial (Fin 2) ℤ) {a₁ a₂ b₁ b₂ m : ℕ}
    (ha : a₁ ≡ a₂ [MOD m]) (hb : b₁ ≡ b₂ [MOD m]) :
    f.eval ![(a₁ : ℤ), (b₁ : ℤ)] ≡ f.eval ![(a₂ : ℤ), (b₂ : ℤ)] [ZMOD (m : ℤ)] :=
  f.eval_int_modEq_of_modEq (Int.natCast_modEq_iff.mpr ha) (Int.natCast_modEq_iff.mpr hb)

end MvPolynomial

namespace Padic

open Filter
open scoped Topology

/-- Label of a vertex in the $p$-adic valuation tree of a bivariate integer polynomial: either
`terminal val` (constant $p$-adic valuation `val`) or `nonterminal`. -/
inductive BivariateLabel where
  | terminal (val : ℕ)
  | nonterminal
  deriving DecidableEq, Repr

/-- Boolean predicate indicating whether a `BivariateLabel` is `.nonterminal`. -/
def BivariateLabel.isNonterminal : BivariateLabel → Bool
  | .terminal _ => false
  | .nonterminal => true

@[simp, grind =] theorem BivariateLabel.isNonterminal_terminal (v : ℕ) :
    (BivariateLabel.terminal v).isNonterminal = false := by rfl

@[simp, grind =] theorem BivariateLabel.isNonterminal_nonterminal :
    BivariateLabel.nonterminal.isNonterminal = true := by rfl

@[simp] theorem BivariateLabel.isNonterminal_eq_true_iff (l : BivariateLabel) :
    l.isNonterminal = true ↔ l = .nonterminal := by
  cases l <;> simp

@[simp] theorem BivariateLabel.isNonterminal_eq_false_iff (l : BivariateLabel) :
    l.isNonterminal = false ↔ ∃ v : ℕ, l = .terminal v := by
  cases l <;> simp

/-! ### Recursive bivariate valuation tree and structural properties -/

/-- Vertices at level `k` of the $p$-adic valuation tree of `f : MvPolynomial (Fin 2) ℤ`,
represented by canonical residue pairs `(a, b) ∈ ℕ × ℕ` modulo `p ^ k`. -/
noncomputable def bivariateTreeVertices (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) : ℕ → Set (ℕ × ℕ)
  | 0 => {(0, 0)}
  | k + 1 => {w | ∃ a b : ℕ, (a, b) ∈ bivariateTreeVertices f p k ∧
      (p : ℤ) ^ k ∣ f.eval ![(a : ℤ), (b : ℤ)] ∧
      ∃ i < p, ∃ j < p, w = (a + p ^ k * i, b + p ^ k * j)}

@[simp, grind =] theorem bivariateTreeVertices_zero (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) :
    bivariateTreeVertices f p 0 = {(0, 0)} := by rfl

@[simp, grind =] theorem bivariateTreeVertices_succ (f : MvPolynomial (Fin 2) ℤ) (p k : ℕ) :
    bivariateTreeVertices f p (k + 1) =
      {w | ∃ a b : ℕ, (a, b) ∈ bivariateTreeVertices f p k ∧
        (p : ℤ) ^ k ∣ f.eval ![(a : ℤ), (b : ℤ)] ∧
        ∃ i < p, ∃ j < p, w = (a + p ^ k * i, b + p ^ k * j)} := by rfl

/-- Label of the vertex `(a, b)` at level `l` in the $p$-adic valuation tree of `f`:
`.nonterminal` when `(p : ℤ) ^ l ∣ f.eval ![(a : ℤ), (b : ℤ)]`, and `.terminal (l - 1)`
otherwise. -/
noncomputable def bivariateLabel (f : MvPolynomial (Fin 2) ℤ) (p l a b : ℕ) : BivariateLabel :=
  if (p : ℤ) ^ l ∣ f.eval ![(a : ℤ), (b : ℤ)] then .nonterminal else .terminal (l - 1)

theorem bivariateLabel_def (f : MvPolynomial (Fin 2) ℤ) (p l a b : ℕ) :
    bivariateLabel f p l a b =
      if (p : ℤ) ^ l ∣ f.eval ![(a : ℤ), (b : ℤ)] then .nonterminal else .terminal (l - 1) := by
  rfl

@[simp, grind =] theorem bivariateLabel_eq_nonterminal_iff (f : MvPolynomial (Fin 2) ℤ)
    (p l a b : ℕ) :
    bivariateLabel f p l a b = .nonterminal ↔ (p : ℤ) ^ l ∣ f.eval ![(a : ℤ), (b : ℤ)] := by
  rw [bivariateLabel_def]
  split_ifs with h <;> simp [h]

@[simp, grind =] theorem bivariateLabel_eq_terminal_iff (f : MvPolynomial (Fin 2) ℤ)
    (p l a b v : ℕ) :
    bivariateLabel f p l a b = .terminal v ↔
      ¬ ((p : ℤ) ^ l ∣ f.eval ![(a : ℤ), (b : ℤ)]) ∧ v = l - 1 := by
  rw [bivariateLabel_def]
  split_ifs with h <;> simp [h, eq_comm]

/-- The `(i, j)`-th child of a level-`k` vertex `(a, b)` in a bivariate $p$-adic valuation tree. -/
def bivariateChild (p k a b i j : ℕ) : ℕ × ℕ :=
  (a + p ^ k * i, b + p ^ k * j)

@[simp, grind =] theorem bivariateChild_def (p k a b i j : ℕ) :
    bivariateChild p k a b i j = (a + p ^ k * i, b + p ^ k * j) := by rfl

private lemma add_pow_mul_lt {a i p k : ℕ} (ha : a < p ^ k) (hi : i < p) :
    a + p ^ k * i < p ^ (k + 1) := calc
  a + p ^ k * i < p ^ k + p ^ k * i := Nat.add_lt_add_right ha _
  _ = p ^ k * (i + 1) := by ring
  _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hi
  _ = p ^ (k + 1) := by ring

private lemma add_pow_mul_modEq_self (a p k i : ℕ) : a + p ^ k * i ≡ a [MOD p ^ k] := by
  rw [Nat.ModEq, Nat.add_mul_mod_self_left]

/-- Every vertex `(a, b)` at level `l` in the $p$-adic valuation tree satisfies `a < p ^ l` and
`b < p ^ l`. -/
theorem lt_of_mem_bivariateTreeVertices {f : MvPolynomial (Fin 2) ℤ} {p l a b : ℕ}
    (hab : (a, b) ∈ bivariateTreeVertices f p l) : a < p ^ l ∧ b < p ^ l := by
  induction l generalizing a b with
  | zero =>
    simp only [bivariateTreeVertices_zero, Set.mem_singleton_iff, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩
    simp
  | succ k ih =>
    rcases hab with ⟨a₀, b₀, hab₀, _, i, hi, j, hj, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rcases ih hab₀ with ⟨ha₀, hb₀⟩
    exact ⟨add_pow_mul_lt ha₀ hi, add_pow_mul_lt hb₀ hj⟩

/-- Membership characterization for `bivariateTreeVertices` at any level `l ≥ 1` when `1 ≤ p`:
`(a, b)` lies in level `l` if and only if `a < p ^ l`, `b < p ^ l`, and `(p : ℤ) ^ r` divides
`f.eval ![a, b]` for every intermediate level `1 ≤ r < l`. -/
theorem mem_bivariateTreeVertices_iff {f : MvPolynomial (Fin 2) ℤ} {p l a b : ℕ} (hp : 1 ≤ p)
    (hl : 1 ≤ l) :
    (a, b) ∈ bivariateTreeVertices f p l ↔
      a < p ^ l ∧ b < p ^ l ∧
        ∀ r : ℕ, 1 ≤ r → r < l → (p : ℤ) ^ r ∣ f.eval ![(a : ℤ), (b : ℤ)] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  induction m generalizing a b with
  | zero =>
    simp only [pow_one, bivariateTreeVertices_succ, bivariateTreeVertices_zero,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, pow_zero, one_dvd, true_and]
    constructor
    · rintro ⟨a₀, b₀, ⟨rfl, rfl⟩, i, hi, j, hj, rfl, rfl⟩
      refine ⟨by simpa using hi, by simpa using hj, fun r hr1 hrlt ↦ by omega⟩
    · rintro ⟨ha, hb, _⟩
      exact ⟨0, 0, ⟨rfl, rfl⟩, a, ha, b, hb, by simp, by simp⟩
  | succ k ih =>
    have ih' : ∀ {u v : ℕ}, (u, v) ∈ bivariateTreeVertices f p (k + 1) ↔
        u < p ^ (k + 1) ∧ v < p ^ (k + 1) ∧
          ∀ r : ℕ, 1 ≤ r → r < k + 1 → (p : ℤ) ^ r ∣ f.eval ![(u : ℤ), (v : ℤ)] :=
      fun {u v} ↦ ih (a := u) (b := v) (Nat.le_add_left 1 k)
    constructor
    · intro hab
      rcases lt_of_mem_bivariateTreeVertices hab with ⟨ha, hb⟩
      rcases hab with ⟨a₀, b₀, hab₀, hdvd_succ, i, hi, j, hj, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨ha, hb, fun r hr1 hrlt ↦ ?_⟩
      have hmod_r : a₀ + p ^ (k + 1) * i ≡ a₀ [MOD p ^ r] :=
        (add_pow_mul_modEq_self a₀ p (k + 1) i).of_dvd (pow_dvd_pow p (by omega))
      have hmod_r' : b₀ + p ^ (k + 1) * j ≡ b₀ [MOD p ^ r] :=
        (add_pow_mul_modEq_self b₀ p (k + 1) j).of_dvd (pow_dvd_pow p (by omega))
      have heval_mod := f.eval_nat_modEq_of_modEq hmod_r hmod_r'
      have hdvd₀ : (p : ℤ) ^ r ∣ f.eval ![(a₀ : ℤ), (b₀ : ℤ)] := by
        by_cases hreq : r = k + 1
        · simpa [hreq] using hdvd_succ
        · exact (ih'.mp hab₀).2.2 r hr1 (by omega)
      exact (Int.ModEq.dvd_iff heval_mod).mpr hdvd₀
    · rintro ⟨ha, hb, hdvd_all⟩
      have hpow_pos : 0 < p ^ (k + 1) := pow_pos hp (k + 1)
      let a₀ := a % p ^ (k + 1)
      let i := a / p ^ (k + 1)
      let b₀ := b % p ^ (k + 1)
      let j := b / p ^ (k + 1)
      have ha₀_lt : a₀ < p ^ (k + 1) := Nat.mod_lt a hpow_pos
      have hb₀_lt : b₀ < p ^ (k + 1) := Nat.mod_lt b hpow_pos
      have ha_eq : a = a₀ + p ^ (k + 1) * i := (Nat.mod_add_div a (p ^ (k + 1))).symm
      have hb_eq : b = b₀ + p ^ (k + 1) * j := (Nat.mod_add_div b (p ^ (k + 1))).symm
      have hi_lt : i < p := lt_of_not_ge fun hge ↦ Nat.not_lt_of_ge (calc
        p ^ (k + 2) = p ^ (k + 1) * p := by ring
        _ ≤ p ^ (k + 1) * i := Nat.mul_le_mul_left _ hge
        _ ≤ a := ha_eq ▸ Nat.le_add_left _ _) ha
      have hj_lt : j < p := lt_of_not_ge fun hge ↦ Nat.not_lt_of_ge (calc
        p ^ (k + 2) = p ^ (k + 1) * p := by ring
        _ ≤ p ^ (k + 1) * j := Nat.mul_le_mul_left _ hge
        _ ≤ b := hb_eq ▸ Nat.le_add_left _ _) hb
      have ha_mod : a ≡ a₀ [MOD p ^ (k + 1)] := by rw [ha_eq]; exact add_pow_mul_modEq_self _ _ _ _
      have hb_mod : b ≡ b₀ [MOD p ^ (k + 1)] := by rw [hb_eq]; exact add_pow_mul_modEq_self _ _ _ _
      have hdvd_k1 : (p : ℤ) ^ (k + 1) ∣ f.eval ![(a₀ : ℤ), (b₀ : ℤ)] := by
        have heval_mod := f.eval_nat_modEq_of_modEq ha_mod hb_mod
        exact (Int.ModEq.dvd_iff heval_mod).mp
          (hdvd_all (k + 1) (Nat.le_add_left 1 k) (Nat.lt_succ_self (k + 1)))
      have hab₀ : (a₀, b₀) ∈ bivariateTreeVertices f p (k + 1) := by
        refine ih'.mpr ⟨ha₀_lt, hb₀_lt, fun r _ hrlt ↦ ?_⟩
        exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hdvd_k1
      exact ⟨a₀, b₀, hab₀, hdvd_k1, i, hi_lt, j, hj_lt, Prod.ext ha_eq hb_eq⟩

/-- Simplified membership characterization at level `k + 2` when `1 ≤ p`: it suffices to check
bounds `a < p ^ (k + 2)`, `b < p ^ (k + 2)`, and `(p : ℤ) ^ (k + 1) ∣ f.eval ![a, b]`. -/
theorem mem_bivariateTreeVertices_two_add_iff {f : MvPolynomial (Fin 2) ℤ} {p k a b : ℕ}
    (hp : 1 ≤ p) :
    (a, b) ∈ bivariateTreeVertices f p (k + 2) ↔
      a < p ^ (k + 2) ∧ b < p ^ (k + 2) ∧ (p : ℤ) ^ (k + 1) ∣ f.eval ![(a : ℤ), (b : ℤ)] := by
  rw [mem_bivariateTreeVertices_iff hp (by omega)]
  constructor
  · rintro ⟨ha, hb, hdvd⟩
    exact ⟨ha, hb, hdvd (k + 1) (Nat.le_add_left 1 k) (Nat.lt_succ_self (k + 1))⟩
  · rintro ⟨ha, hb, hdvd⟩
    exact ⟨ha, hb, fun r _ hrlt ↦ dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hdvd⟩

/-- Every child `bivariateChild p k a b i j` (`i, j < p`) of a nonterminal level-`k` vertex
`(a, b)` lies in `bivariateTreeVertices f p (k + 1)`. -/
theorem mem_bivariateTreeVertices_succ_of_bivariateChild {f : MvPolynomial (Fin 2) ℤ}
    {p k a b i j : ℕ} (hab : (a, b) ∈ bivariateTreeVertices f p k)
    (hdvd : (p : ℤ) ^ k ∣ f.eval ![(a : ℤ), (b : ℤ)]) (hi : i < p) (hj : j < p) :
    bivariateChild p k a b i j ∈ bivariateTreeVertices f p (k + 1) :=
  ⟨a, b, hab, hdvd, i, hi, j, hj, by rfl⟩

/-- The `p ^ 2` child pairs `(a + p ^ k * i, b + p ^ k * j)` with `i, j < p` of any vertex `(a, b)`
are pairwise distinct whenever `1 ≤ p`. -/
theorem injOn_bivariateChild {p : ℕ} (hp : 1 ≤ p) (k a b : ℕ) :
    Set.InjOn (fun ij : ℕ × ℕ ↦ bivariateChild p k a b ij.1 ij.2)
      ↑(Finset.range p ×ˢ Finset.range p) := by
  intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
  simp only [bivariateChild_def, Prod.mk.injEq] at h
  have hp_pow : 0 < p ^ k := pow_pos hp k
  exact Prod.ext (Nat.mul_left_cancel hp_pow (Nat.add_left_cancel h.1))
    (Nat.mul_left_cancel hp_pow (Nat.add_left_cancel h.2))

/-- The finset of children of `(a, b)` at level `k` has cardinality `p ^ 2` whenever `1 ≤ p`. -/
theorem card_bivariateChild_image {p : ℕ} (hp : 1 ≤ p) (k a b : ℕ) :
    ((Finset.range p ×ˢ Finset.range p).image
      (fun ij : ℕ × ℕ ↦ bivariateChild p k a b ij.1 ij.2)).card = p ^ 2 := by
  rw [Finset.card_image_of_injOn (injOn_bivariateChild hp k a b), Finset.card_product,
    Finset.card_range, sq]

/-! ### Exact valuation across terminal congruence classes -/

/-- Exact valuation at level `n` on a terminal residue class: if `(p : ℤ) ^ n ∣ f(a, b)` and
`¬ ((p : ℤ) ^ (n + 1) ∣ f(a', b'))` with `(a', b') ≡ (a, b) [ZMOD p^n]`, then every `(x, y)`
congruent to `(a', b')` modulo `p^(n+1)` satisfies `f(x, y) ≠ 0` and
`padicValInt p (f(x, y)) = n`. -/
theorem padicValInt_eval_eq_of_dvd_of_not_dvd {p : ℕ} (hp : p.Prime)
    {f : MvPolynomial (Fin 2) ℤ} {n : ℕ} {a b a' b' x y : ℤ}
    (hdvd : (p : ℤ) ^ n ∣ f.eval ![a, b])
    (hndvd : ¬ ((p : ℤ) ^ (n + 1) ∣ f.eval ![a', b']))
    (ha' : a' ≡ a [ZMOD (p : ℤ) ^ n]) (hb' : b' ≡ b [ZMOD (p : ℤ) ^ n])
    (hx : x ≡ a' [ZMOD (p : ℤ) ^ (n + 1)]) (hy : y ≡ b' [ZMOD (p : ℤ) ^ (n + 1)]) :
    f.eval ![x, y] ≠ 0 ∧ padicValInt p (f.eval ![x, y]) = n := by
  have heval_succ : f.eval ![x, y] ≡ f.eval ![a', b'] [ZMOD (p : ℤ) ^ (n + 1)] :=
    f.eval_int_modEq_of_modEq hx hy
  have hndvd_xy : ¬ ((p : ℤ) ^ (n + 1) ∣ f.eval ![x, y]) := fun hdvd_xy ↦
    hndvd ((Int.ModEq.dvd_iff heval_succ).mp hdvd_xy)
  have hne : f.eval ![x, y] ≠ 0 := fun h0 ↦ hndvd_xy (h0 ▸ dvd_zero _)
  have hp_pow_dvd : (p : ℤ) ^ n ∣ (p : ℤ) ^ (n + 1) := ⟨p, by ring⟩
  have hx_a : x ≡ a [ZMOD (p : ℤ) ^ n] := (hx.of_dvd hp_pow_dvd).trans ha'
  have hy_b : y ≡ b [ZMOD (p : ℤ) ^ n] := (hy.of_dvd hp_pow_dvd).trans hb'
  have heval_n : f.eval ![x, y] ≡ f.eval ![a, b] [ZMOD (p : ℤ) ^ n] :=
    f.eval_int_modEq_of_modEq hx_a hy_b
  have hdvd_xy : (p : ℤ) ^ n ∣ f.eval ![x, y] :=
    (Int.ModEq.dvd_iff heval_n).mpr hdvd
  have hle : n ≤ padicValInt p (f.eval ![x, y]) :=
    ((padicValInt_dvd_iff_of_ne_one hp.ne_one n (f.eval ![x, y])).mp hdvd_xy).resolve_left hne
  have hlt : padicValInt p (f.eval ![x, y]) < n + 1 := lt_of_not_ge fun hge ↦
    hndvd_xy ((padicValInt_dvd_iff_of_ne_one hp.ne_one (n + 1) (f.eval ![x, y])).mpr (Or.inr hge))
  exact ⟨hne, by omega⟩

/-- Level-1 terminal valuation lemma: if `¬ ((p : ℤ) ∣ f(i₀, j₀))`, then every `(x, y)` congruent
to `(i₀, j₀)` modulo `p` satisfies `f(x, y) ≠ 0` and `padicValInt p (f(x, y)) = 0`. -/
theorem padicValInt_eval_eq_zero_of_not_dvd {p : ℕ} (hp : p.Prime)
    {f : MvPolynomial (Fin 2) ℤ} {i₀ j₀ x y : ℤ}
    (hndvd : ¬ ((p : ℤ) ∣ f.eval ![i₀, j₀]))
    (hx : x ≡ i₀ [ZMOD (p : ℤ)]) (hy : y ≡ j₀ [ZMOD (p : ℤ)]) :
    f.eval ![x, y] ≠ 0 ∧ padicValInt p (f.eval ![x, y]) = 0 :=
  padicValInt_eval_eq_of_dvd_of_not_dvd hp (n := 0) (a := i₀) (b := j₀)
    (by simp) (by simpa using hndvd) (Int.ModEq.refl _) (Int.ModEq.refl _)
    (by simpa using hx) (by simpa using hy)

/-- `PadicInt.enatVal` version of `padicValInt_eval_eq_of_dvd_of_not_dvd` for integer inputs. -/
theorem enatVal_eval_eq_of_dvd_of_not_dvd {p : ℕ} [hp : Fact p.Prime]
    {f : MvPolynomial (Fin 2) ℤ} {n : ℕ} {a b a' b' x y : ℤ}
    (hdvd : (p : ℤ) ^ n ∣ f.eval ![a, b])
    (hndvd : ¬ ((p : ℤ) ^ (n + 1) ∣ f.eval ![a', b']))
    (ha' : a' ≡ a [ZMOD (p : ℤ) ^ n]) (hb' : b' ≡ b [ZMOD (p : ℤ) ^ n])
    (hx : x ≡ a' [ZMOD (p : ℤ) ^ (n + 1)]) (hy : y ≡ b' [ZMOD (p : ℤ) ^ (n + 1)]) :
    PadicInt.enatVal ((f.eval ![x, y] : ℤ) : ℤ_[p]) = (n : ℕ∞) := by
  rcases padicValInt_eval_eq_of_dvd_of_not_dvd hp.out hdvd hndvd ha' hb' hx hy with ⟨hne, hval⟩
  rw [PadicInt.enatVal_intCast_eq_padicValInt hne, hval]

private lemma aeval_intCast_padicInt {p : ℕ} [Fact p.Prime] (f : MvPolynomial (Fin 2) ℤ)
    (u v : ℤ) :
    MvPolynomial.aeval ![(u : ℤ_[p]), (v : ℤ_[p])] f = ((f.eval ![u, v] : ℤ) : ℤ_[p]) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, Int.cast_add]
  | mul_X p i hp => fin_cases i <;> simp [hp]

private lemma coe_aeval_padicInt {p : ℕ} [Fact p.Prime] (f : MvPolynomial (Fin 2) ℤ)
    (x y : ℤ_[p]) :
    MvPolynomial.aeval ![(x : ℚ_[p]), (y : ℚ_[p])] f =
      ((MvPolynomial.aeval ![x, y] f : ℤ_[p]) : ℚ_[p]) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [PadicInt.coe_intCast]
  | add p q hp hq => simp only [map_add, hp, hq, PadicInt.coe_add]
  | mul_X p i hp => fin_cases i <;> simp [hp, PadicInt.coe_mul]

/-- `PadicInt.enatVal` version on arbitrary `p`-adic integers `(x, y) : ℤ_[p] × ℤ_[p]` lying in a
terminal residue disk `(a', b') + p^(n+1) ℤ_p²`. -/
theorem enatVal_aeval_eq_of_dvd_of_not_dvd {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) ℤ} {n : ℕ} {a b a' b' : ℤ} {x y : ℤ_[p]}
    (hdvd : (p : ℤ) ^ n ∣ f.eval ![a, b])
    (hndvd : ¬ ((p : ℤ) ^ (n + 1) ∣ f.eval ![a', b']))
    (ha' : a' ≡ a [ZMOD (p : ℤ) ^ n]) (hb' : b' ≡ b [ZMOD (p : ℤ) ^ n])
    (hx : (p : ℤ_[p]) ^ (n + 1) ∣ x - (a' : ℤ_[p]))
    (hy : (p : ℤ_[p]) ^ (n + 1) ∣ y - (b' : ℤ_[p])) :
    MvPolynomial.aeval ![x, y] f ≠ 0 ∧
      PadicInt.enatVal (MvPolynomial.aeval ![x, y] f) = (n : ℕ∞) := by
  have hdvd_sub_succ : (p : ℤ_[p]) ^ (n + 1) ∣
      MvPolynomial.aeval ![x, y] f - ((f.eval ![a', b'] : ℤ) : ℤ_[p]) := by
    rw [← aeval_intCast_padicInt f a' b']
    exact f.aeval_sub_dvd_of_dvd fun i ↦ by fin_cases i <;> assumption
  have hndvd_a'b' : ¬ ((p : ℤ_[p]) ^ (n + 1) ∣ ((f.eval ![a', b'] : ℤ) : ℤ_[p])) := by
    rwa [PadicInt.pow_p_dvd_int_iff]
  have hndvd_xy : ¬ ((p : ℤ_[p]) ^ (n + 1) ∣ MvPolynomial.aeval ![x, y] f) := fun hxy ↦
    hndvd_a'b' ((dvd_sub_right hxy).mp hdvd_sub_succ)
  have hne : MvPolynomial.aeval ![x, y] f ≠ 0 := fun h0 ↦ hndvd_xy (h0 ▸ dvd_zero _)
  have hp_pow_dvd : (p : ℤ_[p]) ^ n ∣ (p : ℤ_[p]) ^ (n + 1) := ⟨p, by ring⟩
  have hdiv_a'b' : (p : ℤ_[p]) ^ n ∣ ((f.eval ![a', b'] : ℤ) : ℤ_[p]) := by
    have heval_n : f.eval ![a', b'] ≡ f.eval ![a, b] [ZMOD (p : ℤ) ^ n] :=
      f.eval_int_modEq_of_modEq ha' hb'
    exact (PadicInt.pow_p_dvd_int_iff n (f.eval ![a', b'])).mpr
      ((Int.ModEq.dvd_iff heval_n).mpr hdvd)
  have hdvd_xy : (p : ℤ_[p]) ^ n ∣ MvPolynomial.aeval ![x, y] f :=
    (dvd_sub_left hdiv_a'b').mp (hp_pow_dvd.trans hdvd_sub_succ)
  have hle : (n : ℕ∞) ≤ PadicInt.enatVal (MvPolynomial.aeval ![x, y] f) :=
    (PadicInt.le_enatVal_iff_pow_dvd _ n).mpr hdvd_xy
  have hlt : PadicInt.enatVal (MvPolynomial.aeval ![x, y] f) < ((n + 1 : ℕ) : ℕ∞) := by
    rw [← not_le, PadicInt.le_enatVal_iff_pow_dvd]
    exact hndvd_xy
  have hnat : (PadicInt.enatVal (MvPolynomial.aeval ![x, y] f)).toNat = n := by
    have hne_top : PadicInt.enatVal (MvPolynomial.aeval ![x, y] f) ≠ ⊤ :=
      (PadicInt.enatVal_ne_top_iff _).mpr hne
    rw [← ENat.natCast_toNat hne_top] at hle hlt
    have hle' : n ≤ (PadicInt.enatVal (MvPolynomial.aeval ![x, y] f)).toNat := by
      exact_mod_cast hle
    have hlt' : (PadicInt.enatVal (MvPolynomial.aeval ![x, y] f)).toNat < n + 1 := by
      exact_mod_cast hlt
    omega
  refine ⟨hne, ?_⟩
  rw [← ENat.natCast_toNat ((PadicInt.enatVal_ne_top_iff _).mpr hne), hnat]

/-- Exact valuation theorem for any terminal vertex in `bivariateTreeVertices`: if `1 ≤ l`,
`(a, b) ∈ bivariateTreeVertices f p l`, and `bivariateLabel f p l a b = .terminal (l - 1)`, then
for all `x ≡ a [ZMOD p^l]` and `y ≡ b [ZMOD p^l]`, `f(x, y) ≠ 0` and
`padicValInt p (f(x, y)) = l - 1`. -/
theorem padicValInt_eval_eq_of_bivariateLabel_terminal {p : ℕ} (hp : p.Prime)
    {f : MvPolynomial (Fin 2) ℤ} {l a b : ℕ} (hl : 1 ≤ l)
    (hmem : (a, b) ∈ bivariateTreeVertices f p l)
    (hlab : bivariateLabel f p l a b = .terminal (l - 1))
    {x y : ℤ} (hx : x ≡ (a : ℤ) [ZMOD (p : ℤ) ^ l]) (hy : y ≡ (b : ℤ) [ZMOD (p : ℤ) ^ l]) :
    f.eval ![x, y] ≠ 0 ∧ padicValInt p (f.eval ![x, y]) = l - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have hndvd : ¬ ((p : ℤ) ^ (n + 1) ∣ f.eval ![(a : ℤ), (b : ℤ)]) :=
    ((bivariateLabel_eq_terminal_iff f p (n + 1) a b n).mp hlab).1
  rcases hmem with ⟨a₀, b₀, _, hdvd₀, i, _, j, _, heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨ha_eq, hb_eq⟩
  have ha' : (a : ℤ) ≡ (a₀ : ℤ) [ZMOD (p : ℤ) ^ n] := by
    rw [ha_eq]; exact Int.natCast_modEq_iff.mpr (add_pow_mul_modEq_self a₀ p n i)
  have hb' : (b : ℤ) ≡ (b₀ : ℤ) [ZMOD (p : ℤ) ^ n] := by
    rw [hb_eq]; exact Int.natCast_modEq_iff.mpr (add_pow_mul_modEq_self b₀ p n j)
  simpa using padicValInt_eval_eq_of_dvd_of_not_dvd hp hdvd₀ hndvd ha' hb' hx hy

/-! ### Infinite branches and correspondence with $\mathbb{Z}_p^2$ and $\mathbb{Q}_p^2$ roots -/

/-- An infinite nonterminal branch in the bivariate $p$-adic valuation tree of `f`: a sequence
`seq : ℕ → ℕ × ℕ` starting at `(0, 0)` such that every `seq k` is a nonterminal level-`k` vertex
and `seq (k + 1)` is a child `bivariateChild p k (seq k).1 (seq k).2 i j` with `i, j < p`. -/
def IsBivariateBranch (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) (seq : ℕ → ℕ × ℕ) : Prop :=
  seq 0 = (0, 0) ∧ ∀ k : ℕ, seq k ∈ bivariateTreeVertices f p k ∧
    (p : ℤ) ^ k ∣ f.eval ![((seq k).1 : ℤ), ((seq k).2 : ℤ)] ∧
    ∃ i < p, ∃ j < p, seq (k + 1) = bivariateChild p k (seq k).1 (seq k).2 i j

theorem isBivariateBranch_def (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) (seq : ℕ → ℕ × ℕ) :
    IsBivariateBranch f p seq =
      (seq 0 = (0, 0) ∧ ∀ k : ℕ, seq k ∈ bivariateTreeVertices f p k ∧
        (p : ℤ) ^ k ∣ f.eval ![((seq k).1 : ℤ), ((seq k).2 : ℤ)] ∧
        ∃ i < p, ∃ j < p, seq (k + 1) = bivariateChild p k (seq k).1 (seq k).2 i j) := by
  rfl

@[simp, grind =] theorem isBivariateBranch_iff (f : MvPolynomial (Fin 2) ℤ) (p : ℕ)
    (seq : ℕ → ℕ × ℕ) :
    IsBivariateBranch f p seq ↔
      seq 0 = (0, 0) ∧ ∀ k : ℕ, seq k ∈ bivariateTreeVertices f p k ∧
        (p : ℤ) ^ k ∣ f.eval ![((seq k).1 : ℤ), ((seq k).2 : ℤ)] ∧
        ∃ i < p, ∃ j < p, seq (k + 1) = bivariateChild p k (seq k).1 (seq k).2 i j := by
  rfl

private lemma lt_of_isBivariateBranch {f : MvPolynomial (Fin 2) ℤ} {p : ℕ}
    {seq : ℕ → ℕ × ℕ} (hseq : IsBivariateBranch f p seq) (k : ℕ) :
    (seq k).1 < p ^ k ∧ (seq k).2 < p ^ k :=
  lt_of_mem_bivariateTreeVertices (hseq.2 k).1

private lemma dvd_sub_of_isBivariateBranch {f : MvPolynomial (Fin 2) ℤ} {p : ℕ} [Fact p.Prime]
    {seq : ℕ → ℕ × ℕ} (hseq : IsBivariateBranch f p seq) {m n : ℕ} (hmn : m ≤ n) :
    (p : ℤ_[p]) ^ m ∣ ((seq n).1 : ℤ_[p]) - ((seq m).1 : ℤ_[p]) ∧
      (p : ℤ_[p]) ^ m ∣ ((seq n).2 : ℤ_[p]) - ((seq m).2 : ℤ_[p]) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rcases ih with ⟨ih1, ih2⟩
    rcases (hseq.2 (m + d)).2.2 with ⟨i, _, j, _, hstep⟩
    have hrew1 : ((seq (m + (d + 1))).1 : ℤ_[p]) - ((seq m).1 : ℤ_[p]) =
        (((seq (m + d + 1)).1 : ℤ_[p]) - ((seq (m + d)).1 : ℤ_[p])) +
          (((seq (m + d)).1 : ℤ_[p]) - ((seq m).1 : ℤ_[p])) := by
      rw [← add_assoc]; ring
    have hrew2 : ((seq (m + (d + 1))).2 : ℤ_[p]) - ((seq m).2 : ℤ_[p]) =
        (((seq (m + d + 1)).2 : ℤ_[p]) - ((seq (m + d)).2 : ℤ_[p])) +
          (((seq (m + d)).2 : ℤ_[p]) - ((seq m).2 : ℤ_[p])) := by
      rw [← add_assoc]; ring
    have h1 : (p : ℤ_[p]) ^ m ∣ ((seq (m + d + 1)).1 : ℤ_[p]) - ((seq (m + d)).1 : ℤ_[p]) := by
      rw [hstep, bivariateChild_def]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ_[p]) (Nat.le_add_right m d)) _
    have h2 : (p : ℤ_[p]) ^ m ∣ ((seq (m + d + 1)).2 : ℤ_[p]) - ((seq (m + d)).2 : ℤ_[p]) := by
      rw [hstep, bivariateChild_def]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ_[p]) (Nat.le_add_right m d)) _
    exact ⟨hrew1 ▸ dvd_add h1 ih1, hrew2 ▸ dvd_add h2 ih2⟩

private lemma tendsto_isBivariateBranch_component {f : MvPolynomial (Fin 2) ℤ} {p : ℕ}
    [hp : Fact p.Prime] {seq : ℕ → ℕ × ℕ} (hseq : IsBivariateBranch f p seq) :
    (∃ x : ℤ_[p], Tendsto (fun k ↦ ((seq k).1 : ℤ_[p])) atTop (𝓝 x)) ∧
      (∃ y : ℤ_[p], Tendsto (fun k ↦ ((seq k).2 : ℤ_[p])) atTop (𝓝 y)) := by
  have hcauchy : ∀ (proj : ℕ × ℕ → ℕ),
      (∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ ((proj (seq (k + 1)) : ℕ) : ℤ_[p]) - (proj (seq k) : ℤ_[p])) →
      ∃ z : ℤ_[p], Tendsto (fun k ↦ ((proj (seq k) : ℕ) : ℤ_[p])) atTop (𝓝 z) := by
    intro proj hstep
    have hC : CauchySeq (fun k ↦ ((proj (seq k) : ℕ) : ℤ_[p])) := by
      refine cauchySeq_of_le_geometric ((p : ℝ)⁻¹) 1 (by
        rw [inv_lt_one_iff₀]; right; exact_mod_cast hp.out.one_lt) fun k ↦ ?_
      rw [one_mul, dist_eq_norm, ← norm_neg, neg_sub]
      simpa only [inv_pow, zpow_neg, zpow_natCast] using
        (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr (Ideal.mem_span_singleton.mpr (hstep k))
    exact cauchySeq_tendsto_of_complete hC
  exact ⟨hcauchy Prod.fst fun k ↦ (dvd_sub_of_isBivariateBranch hseq (Nat.le_succ k)).1,
    hcauchy Prod.snd fun k ↦ (dvd_sub_of_isBivariateBranch hseq (Nat.le_succ k)).2⟩

private lemma aeval_eq_zero_of_tendsto_branch {f : MvPolynomial (Fin 2) ℤ} {p : ℕ}
    [hp : Fact p.Prime] {seq : ℕ → ℕ × ℕ} (hseq : IsBivariateBranch f p seq) {x y : ℤ_[p]}
    (hx : Tendsto (fun k ↦ ((seq k).1 : ℤ_[p])) atTop (𝓝 x))
    (hy : Tendsto (fun k ↦ ((seq k).2 : ℤ_[p])) atTop (𝓝 y)) :
    MvPolynomial.aeval ![x, y] f = 0 := by
  have hvec : Tendsto (fun k ↦ ![((seq k).1 : ℤ_[p]), ((seq k).2 : ℤ_[p])]) atTop (𝓝 ![x, y]) :=
    tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> assumption
  have heval_cont : Continuous (fun v : Fin 2 → ℤ_[p] ↦ MvPolynomial.aeval v f) := by
    have heq : (fun v : Fin 2 → ℤ_[p] ↦ MvPolynomial.aeval v f) =
        fun v ↦ MvPolynomial.eval v (MvPolynomial.map (Int.castRingHom ℤ_[p]) f) := by
      ext v; simp [MvPolynomial.aeval_def, MvPolynomial.eval_map]
    rw [heq]; exact MvPolynomial.continuous_eval _
  have hlim1 : Tendsto (fun k ↦ MvPolynomial.aeval ![((seq k).1 : ℤ_[p]), ((seq k).2 : ℤ_[p])] f)
      atTop (𝓝 (MvPolynomial.aeval ![x, y] f)) :=
    heval_cont.continuousAt.tendsto.comp hvec
  have hlim2 : Tendsto (fun k ↦ MvPolynomial.aeval ![((seq k).1 : ℤ_[p]), ((seq k).2 : ℤ_[p])] f)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)))
    rw [sub_zero]
    have hpow_dvd : (p : ℤ_[p]) ^ k ∣
        MvPolynomial.aeval ![((seq k).1 : ℤ_[p]), ((seq k).2 : ℤ_[p])] f := by
      have haeval_int : MvPolynomial.aeval ![((seq k).1 : ℤ_[p]), ((seq k).2 : ℤ_[p])] f =
          ((f.eval ![((seq k).1 : ℤ), ((seq k).2 : ℤ)] : ℤ) : ℤ_[p]) := by
        simpa using aeval_intCast_padicInt f ((seq k).1 : ℤ) ((seq k).2 : ℤ)
      rw [haeval_int, PadicInt.pow_p_dvd_int_iff]
      exact (hseq.2 k).2.1
    simpa only [inv_pow, zpow_neg, zpow_natCast] using
      (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr (Ideal.mem_span_singleton.mpr hpow_dvd)
  exact tendsto_nhds_unique hlim1 hlim2

/-- Every infinite nonterminal branch in the bivariate $p$-adic valuation tree converges in
$\mathbb{Z}_p \times \mathbb{Z}_p$ to a root `(x, y)` of `f` (and hence also a root in
$\mathbb{Q}_p \times \mathbb{Q}_p$). -/
theorem exists_padicRoot_of_isBivariateBranch {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) ℤ} {seq : ℕ → ℕ × ℕ} (hseq : IsBivariateBranch f p seq) :
    ∃ x y : ℤ_[p],
      Tendsto (fun k ↦ ((seq k).1 : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun k ↦ ((seq k).2 : ℤ_[p])) atTop (𝓝 y) ∧
      MvPolynomial.aeval ![x, y] f = 0 ∧
      MvPolynomial.aeval ![(x : ℚ_[p]), (y : ℚ_[p])] f = 0 := by
  rcases tendsto_isBivariateBranch_component hseq with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have hzero : MvPolynomial.aeval ![x, y] f = 0 := aeval_eq_zero_of_tendsto_branch hseq hx hy
  have hzeroQ : MvPolynomial.aeval ![(x : ℚ_[p]), (y : ℚ_[p])] f = 0 := by
    rw [coe_aeval_padicInt f x y, hzero, PadicInt.coe_zero]
  exact ⟨x, y, hx, hy, hzero, hzeroQ⟩

private lemma isBivariateBranch_appr {f : MvPolynomial (Fin 2) ℤ} {p : ℕ} [hp : Fact p.Prime]
    {x y : ℤ_[p]} (hzero : MvPolynomial.aeval ![x, y] f = 0) :
    IsBivariateBranch f p (fun k ↦ (x.appr k, y.appr k)) := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  rw [isBivariateBranch_iff]
  refine ⟨Prod.ext (PadicInt.appr_zero_right x) (PadicInt.appr_zero_right y), fun k ↦ ?_⟩
  have hdvd_k : (p : ℤ) ^ k ∣ f.eval ![(x.appr k : ℤ), (y.appr k : ℤ)] := by
    have hsub : (p : ℤ_[p]) ^ k ∣
        MvPolynomial.aeval ![x, y] f -
          MvPolynomial.aeval ![(x.appr k : ℤ_[p]), (y.appr k : ℤ_[p])] f :=
      f.aeval_sub_dvd_of_dvd fun i ↦ by
        fin_cases i
        · exact x.dvd_sub_appr k
        · exact y.dvd_sub_appr k
    rw [hzero, zero_sub, dvd_neg] at hsub
    have haeval_int : MvPolynomial.aeval ![(x.appr k : ℤ_[p]), (y.appr k : ℤ_[p])] f =
        ((f.eval ![(x.appr k : ℤ), (y.appr k : ℤ)] : ℤ) : ℤ_[p]) := by
      simpa using aeval_intCast_padicInt f (x.appr k : ℤ) (y.appr k : ℤ)
    rw [haeval_int, PadicInt.pow_p_dvd_int_iff] at hsub
    exact hsub
  have hmem : (x.appr k, y.appr k) ∈ bivariateTreeVertices f p k := by
    cases k with
    | zero =>
      simp [PadicInt.appr_zero_right]
    | succ m =>
      refine (mem_bivariateTreeVertices_iff hp1 (Nat.le_add_left 1 m)).mpr
        ⟨x.appr_lt _, y.appr_lt _, fun r _ hrlt ↦ ?_⟩
      exact dvd_trans (pow_dvd_pow (p : ℤ) hrlt.le) hdvd_k
  have hstep : ∀ z : ℤ_[p], ∃ i < p, z.appr (k + 1) = z.appr k + p ^ k * i := fun z ↦ by
    have hle : z.appr k ≤ z.appr (k + 1) := z.appr_mono (Nat.le_succ k)
    obtain ⟨i, hi_eq⟩ := z.dvd_appr_sub_appr k (k + 1) (Nat.le_succ k)
    have hadd : z.appr (k + 1) = z.appr k + p ^ k * i := by omega
    have hi_lt : i < p := by
      by_contra hge
      push Not at hge
      have hbad : p ^ (k + 1) ≤ z.appr (k + 1) := calc
        p ^ (k + 1) = p ^ k * p := by ring
        _ ≤ p ^ k * i := Nat.mul_le_mul_left _ hge
        _ ≤ z.appr k + p ^ k * i := Nat.le_add_left _ _
        _ = z.appr (k + 1) := hadd.symm
      exact absurd hbad (not_le_of_gt (z.appr_lt (k + 1)))
    exact ⟨i, hi_lt, hadd⟩
  rcases hstep x with ⟨i, hi, hix⟩
  rcases hstep y with ⟨j, hj, hjy⟩
  exact ⟨hmem, hdvd_k, i, hi, j, hj, Prod.ext hix hjy⟩

private noncomputable def bivariateBranchRoot (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) [Fact p.Prime]
    (s : {seq : ℕ → ℕ × ℕ // IsBivariateBranch f p seq}) :
    {z : ℤ_[p] × ℤ_[p] // MvPolynomial.aeval ![z.1, z.2] f = 0} :=
  let h := exists_padicRoot_of_isBivariateBranch s.property
  ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.2.2.1⟩

private lemma bivariateBranchRoot_tendsto {f : MvPolynomial (Fin 2) ℤ} {p : ℕ} [Fact p.Prime]
    (s : {seq : ℕ → ℕ × ℕ // IsBivariateBranch f p seq}) :
    Tendsto (fun k ↦ ((s.val k).1 : ℤ_[p])) atTop (𝓝 (bivariateBranchRoot f p s).val.1) ∧
      Tendsto (fun k ↦ ((s.val k).2 : ℤ_[p])) atTop (𝓝 (bivariateBranchRoot f p s).val.2) := by
  have h := exists_padicRoot_of_isBivariateBranch s.property
  exact ⟨h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1⟩

/-- Canonical bijection between infinite nonterminal branches of `f` at prime `p` and zeros of
`f` in `ℤ_[p] × ℤ_[p]`, sending a zero `(x, y)` to `(x.appr k, y.appr k)` and a branch to its
$p$-adic limit. -/
noncomputable def isBivariateBranchEquivPadicIntZeroSet (f : MvPolynomial (Fin 2) ℤ)
    (p : ℕ) [Fact p.Prime] :
    {seq : ℕ → ℕ × ℕ // IsBivariateBranch f p seq} ≃
      {z : ℤ_[p] × ℤ_[p] // MvPolynomial.aeval ![z.1, z.2] f = 0} where
  toFun := bivariateBranchRoot f p
  invFun z := ⟨fun k ↦ (z.val.1.appr k, z.val.2.appr k), isBivariateBranch_appr z.property⟩
  left_inv s := by
    apply Subtype.ext; funext k
    have hlim := bivariateBranchRoot_tendsto s
    have hclose : ∀ k : ℕ,
        ‖(bivariateBranchRoot f p s).val.1 - ((s.val k).1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧
        ‖(bivariateBranchRoot f p s).val.2 - ((s.val k).2 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
            fun k ↦ by
      constructor
      · refine le_of_tendsto (hlim.1.sub tendsto_const_nhds).norm ?_
        filter_upwards [eventually_ge_atTop k] with n hkn
        rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
        exact (dvd_sub_of_isBivariateBranch s.property hkn).1
      · refine le_of_tendsto (hlim.2.sub tendsto_const_nhds).norm ?_
        filter_upwards [eventually_ge_atTop k] with n hkn
        rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
        exact (dvd_sub_of_isBivariateBranch s.property hkn).2
    have hlt := lt_of_isBivariateBranch s.property k
    exact Prod.ext
      ((PadicInt.appr_eq_iff_norm_sub_le _ hlt.1).mpr (hclose k).1)
      ((PadicInt.appr_eq_iff_norm_sub_le _ hlt.2).mpr (hclose k).2)
  right_inv z := by
    apply Subtype.ext
    let s : {seq : ℕ → ℕ × ℕ // IsBivariateBranch f p seq} :=
      ⟨fun k ↦ (z.val.1.appr k, z.val.2.appr k), isBivariateBranch_appr z.property⟩
    have hlim := bivariateBranchRoot_tendsto s
    exact Prod.ext
      (tendsto_nhds_unique hlim.1 (PadicInt.tendsto_appr z.val.1))
      (tendsto_nhds_unique hlim.2 (PadicInt.tendsto_appr z.val.2))

@[simp] theorem isBivariateBranchEquivPadicIntZeroSet_symm_apply_coe
    (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) [Fact p.Prime]
    (z : {z : ℤ_[p] × ℤ_[p] // MvPolynomial.aeval ![z.1, z.2] f = 0}) (k : ℕ) :
    ((isBivariateBranchEquivPadicIntZeroSet f p).symm z).val k =
        (z.val.1.appr k, z.val.2.appr k) := by
  rfl

/-- The first coordinate of `seq k` converges $p$-adically to the first coordinate of
`isBivariateBranchEquivPadicIntZeroSet f p s`. -/
theorem tendsto_fst_isBivariateBranchEquivPadicIntZeroSet (f : MvPolynomial (Fin 2) ℤ)
    (p : ℕ) [Fact p.Prime] (s : {seq : ℕ → ℕ × ℕ // IsBivariateBranch f p seq}) :
    Tendsto (fun k ↦ ((s.val k).1 : ℤ_[p])) atTop
      (𝓝 ((isBivariateBranchEquivPadicIntZeroSet f p s).val.1)) :=
  (bivariateBranchRoot_tendsto s).1

/-- The second coordinate of `seq k` converges $p$-adically to the second coordinate of
`isBivariateBranchEquivPadicIntZeroSet f p s`. -/
theorem tendsto_snd_isBivariateBranchEquivPadicIntZeroSet (f : MvPolynomial (Fin 2) ℤ)
    (p : ℕ) [Fact p.Prime] (s : {seq : ℕ → ℕ × ℕ // IsBivariateBranch f p seq}) :
    Tendsto (fun k ↦ ((s.val k).2 : ℤ_[p])) atTop
      (𝓝 ((isBivariateBranchEquivPadicIntZeroSet f p s).val.2)) :=
  (bivariateBranchRoot_tendsto s).2

/-- Characterization of the forward map of `isBivariateBranchEquivPadicIntZeroSet`: a branch
corresponds to `(x, y)` if and only if its coordinates converge $p$-adically to `(x, y)`. -/
theorem isBivariateBranchEquivPadicIntZeroSet_apply_iff (f : MvPolynomial (Fin 2) ℤ)
    (p : ℕ) [Fact p.Prime] (s : {seq : ℕ → ℕ × ℕ // IsBivariateBranch f p seq})
    (z : {z : ℤ_[p] × ℤ_[p] // MvPolynomial.aeval ![z.1, z.2] f = 0}) :
    isBivariateBranchEquivPadicIntZeroSet f p s = z ↔
      Tendsto (fun k ↦ ((s.val k).1 : ℤ_[p])) atTop (𝓝 z.val.1) ∧
        Tendsto (fun k ↦ ((s.val k).2 : ℤ_[p])) atTop (𝓝 z.val.2) := by
  constructor
  · rintro rfl
    exact ⟨tendsto_fst_isBivariateBranchEquivPadicIntZeroSet f p s,
      tendsto_snd_isBivariateBranchEquivPadicIntZeroSet f p s⟩
  · rintro ⟨hx, hy⟩
    apply Subtype.ext; apply Prod.ext
    · exact tendsto_nhds_unique (tendsto_fst_isBivariateBranchEquivPadicIntZeroSet f p s) hx
    · exact tendsto_nhds_unique (tendsto_snd_isBivariateBranchEquivPadicIntZeroSet f p s) hy

@[simp] theorem appr_fst_isBivariateBranchEquivPadicIntZeroSet (f : MvPolynomial (Fin 2) ℤ)
    (p : ℕ) [Fact p.Prime] (s : {seq : ℕ → ℕ × ℕ // IsBivariateBranch f p seq}) (k : ℕ) :
    ((isBivariateBranchEquivPadicIntZeroSet f p s).val.1).appr k = (s.val k).1 := by
  have h := congrArg (fun u ↦ (u.val k).1)
    ((isBivariateBranchEquivPadicIntZeroSet f p).symm_apply_apply s)
  simpa only [isBivariateBranchEquivPadicIntZeroSet_symm_apply_coe] using h

@[simp] theorem appr_snd_isBivariateBranchEquivPadicIntZeroSet (f : MvPolynomial (Fin 2) ℤ)
    (p : ℕ) [Fact p.Prime] (s : {seq : ℕ → ℕ × ℕ // IsBivariateBranch f p seq}) (k : ℕ) :
    ((isBivariateBranchEquivPadicIntZeroSet f p s).val.2).appr k = (s.val k).2 := by
  have h := congrArg (fun u ↦ (u.val k).2)
    ((isBivariateBranchEquivPadicIntZeroSet f p).symm_apply_apply s)
  simpa only [isBivariateBranchEquivPadicIntZeroSet_symm_apply_coe] using h

/-! ### Boundedness when no $\mathbb{Q}_p^2$ root exists -/

/-- If `f : MvPolynomial (Fin 2) ℤ` has no roots in `ℚ_[p] × ℚ_[p]`, then its bivariate valuation
tree terminates uniformly by some finite level `M ≥ 1`, and `padicValInt p (f(x, y)) < M` for all
`(x, y) ∈ ℤ × ℤ`. -/
theorem exists_bound_of_no_padic_root {p : ℕ} [hp : Fact p.Prime]
    {f : MvPolynomial (Fin 2) ℤ}
    (hno : ¬ ∃ x y : ℚ_[p], MvPolynomial.aeval ![x, y] f = 0) :
    ∃ M : ℕ, 1 ≤ M ∧
      (∀ v ∈ bivariateTreeVertices f p M, bivariateLabel f p M v.1 v.2 ≠ .nonterminal) ∧
      (∀ x y : ℤ, f.eval ![x, y] ≠ 0 ∧ padicValInt p (f.eval ![x, y]) < M) := by
  let φ : ℤ_[p] × ℤ_[p] → ℝ := fun z ↦ ‖MvPolynomial.aeval ![z.1, z.2] f‖
  have hcont : Continuous φ := by
    have hvec : Continuous (fun z : ℤ_[p] × ℤ_[p] ↦ ![z.1, z.2]) :=
      continuous_pi fun i ↦ by fin_cases i <;> fun_prop
    have heq : (fun z : ℤ_[p] × ℤ_[p] ↦ MvPolynomial.aeval ![z.1, z.2] f) =
        fun z ↦ MvPolynomial.eval ![z.1, z.2] (MvPolynomial.map (Int.castRingHom ℤ_[p]) f) := by
      ext z; simp [MvPolynomial.aeval_def, MvPolynomial.eval_map]
    refine Continuous.norm ?_
    rw [heq]
    exact (MvPolynomial.continuous_eval _).comp hvec
  obtain ⟨z₀, -, hz₀_min⟩ :=
    isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set (ℤ_[p] × ℤ_[p])).Nonempty)
      hcont.continuousOn
  have hz₀_ne : MvPolynomial.aeval ![z₀.1, z₀.2] f ≠ 0 := by
    intro h0
    apply hno
    refine ⟨(z₀.1 : ℚ_[p]), (z₀.2 : ℚ_[p]), ?_⟩
    rw [coe_aeval_padicInt f z₀.1 z₀.2, h0, PadicInt.coe_zero]
  have hmin_pos : 0 < φ z₀ := norm_pos_iff.mpr hz₀_ne
  obtain ⟨M₀, hM₀⟩ := PadicInt.exists_pow_neg_lt p hmin_pos
  let M : ℕ := max 1 M₀
  have hM_lt : (p : ℝ) ^ (-(M : ℤ)) < φ z₀ := by
    refine lt_of_le_of_lt ?_ hM₀
    exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le)
      (neg_le_neg (by exact_mod_cast le_max_right 1 M₀))
  have hnot_dvd : ∀ x y : ℤ, ¬ ((p : ℤ) ^ M ∣ f.eval ![x, y]) := fun x y hdvd ↦ by
    have hnorm_le : φ ((x : ℤ_[p]), (y : ℤ_[p])) ≤ (p : ℝ) ^ (-(M : ℤ)) := by
      change ‖MvPolynomial.aeval ![(x : ℤ_[p]), (y : ℤ_[p])] f‖ ≤ (p : ℝ) ^ (-(M : ℤ))
      rw [aeval_intCast_padicInt f x y, PadicInt.norm_le_pow_iff_mem_span_pow,
        Ideal.mem_span_singleton, PadicInt.pow_p_dvd_int_iff]
      exact hdvd
    exact absurd (hz₀_min (Set.mem_univ ((x : ℤ_[p]), (y : ℤ_[p]))))
      (not_le_of_gt (lt_of_le_of_lt hnorm_le hM_lt))
  refine ⟨M, le_max_left 1 M₀, fun v _ hlab ↦ ?_, fun x y ↦ ?_⟩
  · rw [bivariateLabel_eq_nonterminal_iff] at hlab
    exact hnot_dvd v.1 v.2 hlab
  · have hnd := hnot_dvd x y
    have hne : f.eval ![x, y] ≠ 0 := fun h0 ↦ hnd (h0 ▸ dvd_zero _)
    have hlt : padicValInt p (f.eval ![x, y]) < M := lt_of_not_ge fun hge ↦
      hnd ((padicValInt_dvd_iff M (f.eval ![x, y])).mpr (Or.inr hge))
    exact ⟨hne, hlt⟩

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive branch witness: `X 0 ^ 2 + X 1 ^ 2` at `p = 2` has the constant infinite branch
`fun _ ↦ (0, 0)`. -/
theorem isBivariateBranch_sum_sq_two :
    IsBivariateBranch (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 2 (fun _ ↦ (0, 0)) := by
  rw [isBivariateBranch_iff]
  have heval0 : (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).eval
      ![(0 : ℤ), 0] = 0 := by
    simp
  refine ⟨rfl, fun k ↦ ⟨?_, ?_, 0, by omega, 0, by omega, by simp⟩⟩
  · induction k with
    | zero => simp
    | succ k ih => exact ⟨0, 0, ih, by simp [heval0], 0, by omega, 0, by omega, by simp⟩
  · simp [heval0]

/-- Concrete terminal leaf witness for `X 0 ^ 2 + X 1 ^ 2` at `p = 2`: `(1, 1)` is a level-`2`
vertex with label `.terminal 1`, giving `padicValInt 2 (x^2 + y^2) = 1` for all odd `x, y` with
`x ≡ 1 [ZMOD 4]` and `y ≡ 1 [ZMOD 4]`. -/
theorem bivariateLabel_sum_sq_two_terminal_one :
    let f : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
    (1, 1) ∈ bivariateTreeVertices f 2 2 ∧
      bivariateLabel f 2 2 1 1 = .terminal 1 ∧
      ∀ x y : ℤ, x ≡ 1 [ZMOD 4] → y ≡ 1 [ZMOD 4] →
        f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) = 1 := by
  intro f
  have heval11 : f.eval ![((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ)] = 2 := by
    simp [f]
  have hmem : (1, 1) ∈ bivariateTreeVertices f 2 2 :=
    (mem_bivariateTreeVertices_two_add_iff (f := f) (p := 2) (k := 0) (by decide)).mpr
      ⟨by decide, by decide, by rw [pow_one, heval11]; decide⟩
  have hlab : bivariateLabel f 2 2 1 1 = .terminal 1 :=
    (bivariateLabel_eq_terminal_iff f 2 2 1 1 1).mpr
      ⟨by rw [heval11]; decide, rfl⟩
  refine ⟨hmem, hlab, fun x y hx hy ↦ ?_⟩
  have hx' : x ≡ ((1 : ℕ) : ℤ) [ZMOD (2 : ℤ) ^ 2] := by simpa using hx
  have hy' : y ≡ ((1 : ℕ) : ℤ) [ZMOD (2 : ℤ) ^ 2] := by simpa using hy
  exact padicValInt_eval_eq_of_bivariateLabel_terminal (f := f) Nat.prime_two
    (by decide : 1 ≤ 2) hmem hlab hx' hy'

/-- Negative root witness: `X 0 ^ 2 + X 1 ^ 2 + 1` has no roots in `ℚ_[2] × ℚ_[2]`. -/
theorem not_exists_padic_root_sum_sq_add_one_two :
    ¬ ∃ x y : ℚ_[2], MvPolynomial.aeval ![x, y]
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1 : MvPolynomial (Fin 2) ℤ) = 0 := by
  rintro ⟨x, y, hxy⟩
  have heq : x ^ 2 + y ^ 2 + 1 = 0 := by simpa using hxy
  have hz4_1 : ∀ a b : ZMod (2 ^ 2), a ^ 2 + b ^ 2 + 1 ≠ 0 := by decide
  have hz4_0 : ∀ a b : ZMod (2 ^ 2), a ^ 2 + b ^ 2 = 0 → a = 0 ∨ a = 2 := by decide
  have hdom : ∀ u v : ℚ_[2], u ^ 2 + v ^ 2 + 1 = 0 → 1 < ‖u‖ → ‖v‖ ≤ ‖u‖ → False := by
    intro u v huv hu1 hvu
    have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu1; linarith
    have h2pos : (1 : ℝ) < 2 := by norm_num
    have hzv : 0 < -u.valuation := by
      by_contra hle
      push Not at hle
      have h1 : ‖u‖ ≤ 1 := by
        rw [Padic.norm_eq_zpow_neg_valuation hu0]
        exact zpow_le_one_of_nonpos₀ h2pos.le hle
      linarith
    let n : ℕ := (-u.valuation).toNat
    have hn_cast : (n : ℤ) = -u.valuation := Int.toNat_of_nonneg hzv.le
    have hn_pos : 1 ≤ n := by omega
    have hnorm_p2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
      rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]; norm_num
    have hnu : ‖(2 : ℚ_[2]) ^ n * u‖ = 1 := by
      rw [norm_mul, norm_pow, hnorm_p2, Padic.norm_eq_zpow_neg_valuation hu0, Nat.cast_ofNat,
        ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        hn_cast, neg_add_cancel, zpow_zero]
    have hnv : ‖(2 : ℚ_[2]) ^ n * v‖ ≤ 1 := by
      rw [norm_mul]
      calc
        ‖(2 : ℚ_[2]) ^ n‖ * ‖v‖ ≤ ‖(2 : ℚ_[2]) ^ n‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_left hvu (norm_nonneg _)
        _ = ‖(2 : ℚ_[2]) ^ n * u‖ := (norm_mul _ _).symm
        _ = 1 := hnu
    let u' : ℤ_[2] := Padic.lift ((2 : ℚ_[2]) ^ n * u) hnu.le
    let v' : ℤ_[2] := Padic.lift ((2 : ℚ_[2]) ^ n * v) hnv
    have hscale : u' ^ 2 + v' ^ 2 + (2 : ℤ_[2]) ^ (2 * n) = 0 := PadicInt.coe_inj.mp (by
      have heqQ : (u' : ℚ_[2]) ^ 2 + (v' : ℚ_[2]) ^ 2 + ((2 : ℤ_[2]) ^ (2 * n) : ℚ_[2]) =
          (2 : ℚ_[2]) ^ (2 * n) * (u ^ 2 + v ^ 2 + 1) := by
        simp only [u', v', PadicInt.coe_lift]
        have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
          rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, PadicInt.coe_natCast]; norm_num
        rw [h2coe]; ring
      simpa [huv] using heqQ)
    have h2n_dvd : ((2 : ℕ) : ℤ_[2]) ^ 2 ∣ (2 : ℤ_[2]) ^ (2 * n) := by
      have hpow : (2 : ℤ_[2]) ^ 2 ∣ (2 : ℤ_[2]) ^ (2 * n) := pow_dvd_pow (2 : ℤ_[2]) (by omega)
      simpa using hpow
    have hmod_pow : PadicInt.toZModPow 2 ((2 : ℤ_[2]) ^ (2 * n)) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact h2n_dvd
    have hmod := congrArg (PadicInt.toZModPow 2) hscale
    simp only [map_add, map_pow, hmod_pow, add_zero, map_zero] at hmod
    have hdvd_two : (2 : ℤ_[2]) ∣ u' := by
      rcases hz4_0 (PadicInt.toZModPow 2 u') (PadicInt.toZModPow 2 v') hmod with h0 | h2
      · rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h0
        have h2sq : (2 : ℤ_[2]) ∣ ((2 : ℕ) : ℤ_[2]) ^ 2 := by
          norm_num; exact ⟨2, by ring⟩
        exact h2sq.trans h0
      · have hsub : PadicInt.toZModPow 2 (u' - 2) = 0 := by
          rw [map_sub, map_ofNat, h2, sub_self]
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hsub
        have h2sq : (2 : ℤ_[2]) ∣ ((2 : ℕ) : ℤ_[2]) ^ 2 := by
          norm_num; exact ⟨2, by ring⟩
        have hdvd_sub : (2 : ℤ_[2]) ∣ u' - 2 := h2sq.trans hsub
        simpa using dvd_add hdvd_sub (dvd_refl (2 : ℤ_[2]))
    have hlt_u' : ‖(2 : ℚ_[2]) ^ n * u‖ < 1 := by
      have hlt' := (PadicInt.norm_lt_one_iff_dvd u').mpr (by simpa using hdvd_two)
      simpa [u', PadicInt.norm_coe] using hlt'
    exact hlt_u'.ne hnu
  by_cases hbd : ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1
  · let x₀ : ℤ_[2] := Padic.lift x hbd.1
    let y₀ : ℤ_[2] := Padic.lift y hbd.2
    have h0 : x₀ ^ 2 + y₀ ^ 2 + 1 = 0 := PadicInt.coe_inj.mp (by
      simpa [x₀, y₀, PadicInt.coe_lift] using heq)
    have hmod := congrArg (PadicInt.toZModPow 2) h0
    simp only [map_add, map_pow, map_one, map_zero] at hmod
    exact hz4_1 (PadicInt.toZModPow 2 x₀) (PadicInt.toZModPow 2 y₀) hmod
  · rw [not_and_or, not_le, not_le] at hbd
    rcases le_total ‖x‖ ‖y‖ with hxy_le | hyx_le
    · have hy1 : 1 < ‖y‖ := hbd.elim (fun hx1 ↦ hx1.trans_le hxy_le) id
      exact hdom y x (by linear_combination heq) hy1 hxy_le
    · have hx1 : 1 < ‖x‖ := hbd.elim id (fun hy1 ↦ hy1.trans_le hyx_le)
      exact hdom x y heq hx1 hyx_le

/-- Sharp bounded valuation witness for `X 0 ^ 2 + X 1 ^ 2 + 1` at `p = 2`: no vertex at level `2`
is nonterminal, and every `(x, y) ∈ ℤ × ℤ` satisfies `x^2 + y^2 + 1 ≠ 0` and
`padicValInt 2 (x^2 + y^2 + 1) < 3` (in fact `< 2`). -/
theorem padicValInt_eval_sum_sq_add_one_two_lt_three :
    let f : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1
    (∀ v ∈ bivariateTreeVertices f 2 2, bivariateLabel f 2 2 v.1 v.2 ≠ .nonterminal) ∧
      (∀ x y : ℤ, f.eval ![x, y] ≠ 0 ∧ padicValInt 2 (f.eval ![x, y]) < 3) := by
  intro f
  have hnot_dvd4 : ∀ x y : ℤ, ¬ ((4 : ℤ) ∣ f.eval ![x, y]) := fun x y ⟨k, hk⟩ ↦ by
    have hev : f.eval ![x, y] = x ^ 2 + y ^ 2 + 1 := by simp [f]
    rw [hev] at hk
    have hmod := congrArg (Int.cast : ℤ → ZMod 4) hk
    push_cast at hmod
    have h4 : (4 : ZMod 4) = 0 := by decide
    rw [h4, zero_mul] at hmod
    have hz4 : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 + 1 ≠ 0 := by decide
    exact hz4 (x : ZMod 4) (y : ZMod 4) hmod
  refine ⟨fun v _ hlab ↦ ?_, fun x y ↦ ?_⟩
  · rw [bivariateLabel_eq_nonterminal_iff] at hlab
    exact hnot_dvd4 v.1 v.2 (by simpa using hlab)
  · have hnd := hnot_dvd4 x y
    have hne : f.eval ![x, y] ≠ 0 := fun h0 ↦ hnd (h0 ▸ dvd_zero _)
    have hlt2 : padicValInt 2 (f.eval ![x, y]) < 2 := lt_of_not_ge fun hge ↦
      hnd (by simpa using (padicValInt_dvd_iff 2 (f.eval ![x, y])).mpr (Or.inr hge))
    exact ⟨hne, by omega⟩

end Padic
