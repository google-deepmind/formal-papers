module

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Precision Floating-Point Perturbations, Rounded Square Root, and Nonnegative Dot Products

This module develops reusable mixed-precision floating-point perturbation theory, rounded square
root modeling, and two-sided nonnegative summation and self-inner-product enclosures (following
Higham, *Accuracy and Stability of Numerical Algorithms*, Chapter 3):

1. **Mixed-precision perturbation constants and predicates** (`etaMixed`, `muMixed`,
   `IsMixedTheta`): $\eta_{p,q}(u_h, u_\ell) = (1 - u_h)^{-p}(1 - u_\ell)^{-q} - 1$,
   $\mu_{p,q}(u_h, u_\ell) = p u_h + q u_\ell$, product/inverse closure,
   $|\theta_{p,q}| \le \eta_{p,q}$, composition law, Bernoulli sandwich, quadratic remainder
   $\eta_{p,q} - \mu_{p,q} \le \mu_{p,q}^2 / (1 - \mu_{p,q})$, and $O(u^2)$.
2. **Rounded square root and nonnegative dot-product enclosures** (`flSqrt`,
   `flSum_bounds_of_nonneg`, `flDot_self_bounds`): `IsFloatRound` bridge and
   $(1 - u)^m \|x\|_2^2 \le \mathrm{fl}(x^{\mathsf{T}} x) \le (1 + u)^m \|x\|_2^2 \le
   (1 - u)^{-m} \|x\|_2^2$.

## Main declarations

- `FloatingPoint.etaMixed`, `FloatingPoint.muMixed`, `FloatingPoint.IsMixedTheta`,
  `FloatingPoint.exists_isMixedTheta_nontrivial`, `FloatingPoint.exists_not_isMixedTheta`.
- `FloatingPoint.etaMixed_nonneg`, `FloatingPoint.etaMixed_mono`,
  `FloatingPoint.etaMixed_add_mul`, `FloatingPoint.isMixedTheta_zero`,
  `FloatingPoint.isMixedTheta_mono`, `FloatingPoint.isMixedTheta_mul`,
  `FloatingPoint.isMixedTheta_inv`, `FloatingPoint.IsMixedTheta.one_add_pos`,
  `FloatingPoint.IsMixedTheta.abs_le_etaMixed`.
- `FloatingPoint.muMixed_le_etaMixed`, `FloatingPoint.etaMixed_le_div_one_sub_muMixed`,
  `FloatingPoint.sub_le_etaMixed_sub_muMixed`, `FloatingPoint.etaMixed_sub_muMixed_le`,
  `FloatingPoint.isBigO_etaMixed_sub_muMixed`.
- `FloatingPoint.flSqrt`, `FloatingPoint.isFloatRound_flSqrt`,
  `FloatingPoint.flSum_bounds_of_nonneg`, `FloatingPoint.flDot_self_bounds`.

## References

* Peter Benner, Martin Köhler, Xiaobo Liu, Eda Oktay, *Reduced and Mixed-Precision Block
  Householder QR Factorization*, arXiv:2610.38537 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Mixed-precision perturbation constants and predicates -/

section MixedConstants

/-- All-orders mixed-precision relative error constant
`((1 - u_h) ^ p * (1 - u_l) ^ q)⁻¹ - 1` for `p` high-precision and `q` low-precision factors. -/
noncomputable def etaMixed (u_h u_l : ℝ) (p q : ℕ) : ℝ :=
  ((1 - u_h) ^ p * (1 - u_l) ^ q)⁻¹ - 1

/-- Definitional expansion of `FloatingPoint.etaMixed`. -/
theorem etaMixed_def (u_h u_l : ℝ) (p q : ℕ) :
    etaMixed u_h u_l p q = ((1 - u_h) ^ p * (1 - u_l) ^ q)⁻¹ - 1 := by rfl

@[simp, grind =] theorem etaMixed_zero_counts (u_h u_l : ℝ) : etaMixed u_h u_l 0 0 = 0 := by
  simp [etaMixed_def]

@[simp, grind =] theorem etaMixed_zero_roundoffs (p q : ℕ) : etaMixed 0 0 p q = 0 := by
  simp [etaMixed_def]

/-- First-order mixed-precision linear combination `p * u_h + q * u_l`. -/
def muMixed (u_h u_l : ℝ) (p q : ℕ) : ℝ := (p : ℝ) * u_h + (q : ℝ) * u_l

/-- Definitional expansion of `FloatingPoint.muMixed`. -/
theorem muMixed_def (u_h u_l : ℝ) (p q : ℕ) :
    muMixed u_h u_l p q = (p : ℝ) * u_h + (q : ℝ) * u_l := by rfl

@[simp, grind =] theorem muMixed_zero_counts (u_h u_l : ℝ) : muMixed u_h u_l 0 0 = 0 := by
  simp [muMixed_def]

@[simp, grind =] theorem muMixed_zero_roundoffs (p q : ℕ) : muMixed 0 0 p q = 0 := by
  simp [muMixed_def]

/-- Nonnegativity of `muMixed` for nonnegative unit roundoffs. -/
theorem muMixed_nonneg {u_h u_l : ℝ} (huh : 0 ≤ u_h) (hul : 0 ≤ u_l) (p q : ℕ) :
    0 ≤ muMixed u_h u_l p q := by rw [muMixed_def]; positivity

/-- Additivity of `muMixed` in the factor counts `(p, q)`. -/
theorem muMixed_add_counts (u_h u_l : ℝ) (p₁ q₁ p₂ q₂ : ℕ) :
    muMixed u_h u_l (p₁ + p₂) (q₁ + q₂) = muMixed u_h u_l p₁ q₁ + muMixed u_h u_l p₂ q₂ := by
  rw [muMixed_def, muMixed_def, muMixed_def]; push_cast; ring

/-- Monotonicity of `muMixed` in both unit roundoffs and factor counts for nonnegative roundoffs. -/
theorem muMixed_mono {u_h u_h' u_l u_l' : ℝ} {p₁ p₂ q₁ q₂ : ℕ}
    (huh : 0 ≤ u_h) (huh' : u_h ≤ u_h') (hul : 0 ≤ u_l) (hul' : u_l ≤ u_l')
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    muMixed u_h u_l p₁ q₁ ≤ muMixed u_h' u_l' p₂ q₂ := by
  rw [muMixed_def, muMixed_def]
  exact add_le_add (mul_le_mul (Nat.cast_le.mpr hp) huh' huh (Nat.cast_nonneg _))
    (mul_le_mul (Nat.cast_le.mpr hq) hul' hul (Nat.cast_nonneg _))

/-- `(p, q)`-mixed-precision relative perturbation predicate: `1 + θ` is a product of `p` signed
factors `(1 + δ_h i) ^ (ρ_h i)` with `|δ_h i| ≤ u_h` and `q` signed factors `(1 + δ_l j) ^ (ρ_l j)`
with `|δ_l j| ≤ u_l` and exponents in `{-1, 1}`. -/
def IsMixedTheta (u_h u_l : ℝ) (p q : ℕ) (θ : ℝ) : Prop :=
  ∃ (δ_h : Fin p → ℝ) (ρ_h : Fin p → ℤ) (δ_l : Fin q → ℝ) (ρ_l : Fin q → ℤ),
    (∀ i, |δ_h i| ≤ u_h) ∧ (∀ i, ρ_h i = 1 ∨ ρ_h i = -1) ∧
    (∀ j, |δ_l j| ≤ u_l) ∧ (∀ j, ρ_l j = 1 ∨ ρ_l j = -1) ∧
    1 + θ = (∏ i, (1 + δ_h i) ^ (ρ_h i)) * (∏ j, (1 + δ_l j) ^ (ρ_l j))

/-- Definitional expansion of `FloatingPoint.IsMixedTheta`. -/
theorem isMixedTheta_def (u_h u_l : ℝ) (p q : ℕ) (θ : ℝ) :
    IsMixedTheta u_h u_l p q θ =
      (∃ (δ_h : Fin p → ℝ) (ρ_h : Fin p → ℤ) (δ_l : Fin q → ℝ) (ρ_l : Fin q → ℤ),
        (∀ i, |δ_h i| ≤ u_h) ∧ (∀ i, ρ_h i = 1 ∨ ρ_h i = -1) ∧
        (∀ j, |δ_l j| ≤ u_l) ∧ (∀ j, ρ_l j = 1 ∨ ρ_l j = -1) ∧
        1 + θ = (∏ i, (1 + δ_h i) ^ (ρ_h i)) * (∏ j, (1 + δ_l j) ^ (ρ_l j))) := by rfl

/-- Characterization of `FloatingPoint.IsMixedTheta`. -/
theorem isMixedTheta_iff (u_h u_l : ℝ) (p q : ℕ) (θ : ℝ) :
    IsMixedTheta u_h u_l p q θ ↔
      ∃ (δ_h : Fin p → ℝ) (ρ_h : Fin p → ℤ) (δ_l : Fin q → ℝ) (ρ_l : Fin q → ℤ),
        (∀ i, |δ_h i| ≤ u_h) ∧ (∀ i, ρ_h i = 1 ∨ ρ_h i = -1) ∧
        (∀ j, |δ_l j| ≤ u_l) ∧ (∀ j, ρ_l j = 1 ∨ ρ_l j = -1) ∧
        1 + θ = (∏ i, (1 + δ_h i) ^ (ρ_h i)) * (∏ j, (1 + δ_l j) ^ (ρ_l j)) := by rfl

/-- At `(0, 0)` operation counts, `IsMixedTheta` holds if and only if `θ = 0`. -/
@[simp, grind =] theorem isMixedTheta_zero_counts_iff (u_h u_l θ : ℝ) :
    IsMixedTheta u_h u_l 0 0 θ ↔ θ = 0 := by
  rw [isMixedTheta_iff]
  constructor
  · rintro ⟨_, _, _, _, -, -, -, -, hθ⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hθ; linarith
  · rintro rfl
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩

/-- Zero is a `(p, q)`-mixed-precision perturbation whenever `0 ≤ u_h` and `0 ≤ u_l`. -/
theorem isMixedTheta_zero {u_h u_l : ℝ} (huh : 0 ≤ u_h) (hul : 0 ≤ u_l) (p q : ℕ) :
    IsMixedTheta u_h u_l p q 0 :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1,
    fun _ ↦ by simpa using huh, fun _ ↦ Or.inl rfl,
    fun _ ↦ by simpa using hul, fun _ ↦ Or.inl rfl, by simp⟩

/-- A single relative error `|δ| ≤ u_h` defines a `(1, 0)`-mixed-precision perturbation. -/
theorem isMixedTheta_single_high {u_h u_l δ : ℝ} (hδ : |δ| ≤ u_h) :
    IsMixedTheta u_h u_l 1 0 δ :=
  ⟨fun _ ↦ δ, fun _ ↦ 1, fun j ↦ j.elim0, fun j ↦ j.elim0,
    fun _ ↦ hδ, fun _ ↦ Or.inl rfl, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩

/-- A single relative error `|δ| ≤ u_l` defines a `(0, 1)`-mixed-precision perturbation. -/
theorem isMixedTheta_single_low {u_h u_l δ : ℝ} (hδ : |δ| ≤ u_l) :
    IsMixedTheta u_h u_l 0 1 δ :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ δ, fun _ ↦ 1,
    fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ hδ, fun _ ↦ Or.inl rfl, by simp⟩

/-- There exist mixed-precision parameters `0 < u_h < u_l < 1`, positive counts `p, q`, and
`θ ≠ 0` satisfying `IsMixedTheta u_h u_l p q θ`. -/
theorem exists_isMixedTheta_nontrivial :
    ∃ (u_h u_l : ℝ) (p q : ℕ) (θ : ℝ),
      0 < u_h ∧ u_h < u_l ∧ u_l < 1 ∧ 0 < p ∧ 0 < q ∧ θ ≠ 0 ∧ IsMixedTheta u_h u_l p q θ := by
  refine ⟨1 / 8, 1 / 4, 1, 1, 1 / 2, by norm_num, by norm_num, by norm_num,
    Nat.one_pos, Nat.one_pos, by norm_num, fun _ ↦ 1 / 8, fun _ ↦ 1, fun _ ↦ -1 / 4, fun _ ↦ -1,
    fun _ ↦ by norm_num, fun _ ↦ Or.inl rfl, fun _ ↦ by norm_num, fun _ ↦ Or.inr rfl, ?_⟩
  simp only [Fin.prod_univ_one]; norm_num

/-- There exist mixed-precision parameters `u_h, u_l ∈ (0, 1)`, positive counts `p, q`, and
`θ : ℝ` not satisfying `IsMixedTheta u_h u_l p q θ`. -/
theorem exists_not_isMixedTheta :
    ∃ (u_h u_l : ℝ) (p q : ℕ) (θ : ℝ),
      0 < u_h ∧ u_h < 1 ∧ 0 < u_l ∧ u_l < 1 ∧ 0 < p ∧ 0 < q ∧ ¬ IsMixedTheta u_h u_l p q θ := by
  refine ⟨1 / 4, 1 / 4, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    Nat.one_pos, Nat.one_pos, fun ⟨δ_h, ρ_h, δ_l, ρ_l, hδh, hρh, hδl, hρl, hθ⟩ ↦ ?_⟩
  simp only [Fin.prod_univ_one] at hθ
  have hh_pos : 0 < 1 + δ_h 0 := by linarith [(abs_le.mp (hδh 0)).1]
  have hl_pos : 0 < 1 + δ_l 0 := by linarith [(abs_le.mp (hδl 0)).1]
  have hh_le : (1 + δ_h 0) ^ (ρ_h 0) ≤ 4 / 3 := by
    rcases hρh 0 with h1 | hm1
    · rw [h1, zpow_one]; linarith [(abs_le.mp (hδh 0)).2]
    · rw [hm1, zpow_neg_one, inv_le_comm₀ hh_pos (by norm_num)]; linarith [(abs_le.mp (hδh 0)).1]
  have hl_le : (1 + δ_l 0) ^ (ρ_l 0) ≤ 4 / 3 := by
    rcases hρl 0 with h1 | hm1
    · rw [h1, zpow_one]; linarith [(abs_le.mp (hδl 0)).2]
    · rw [hm1, zpow_neg_one, inv_le_comm₀ hl_pos (by norm_num)]; linarith [(abs_le.mp (hδl 0)).1]
  nlinarith [mul_le_mul hh_le hl_le (zpow_nonneg hl_pos.le _) (by norm_num)]

end MixedConstants

/-! ### Algebraic closure, all-orders bounds, and Bernoulli asymptotics -/

section MixedClosureAndBounds
open Filter Topology

private lemma extend_fin_factors {n₁ n₂ : ℕ} {u : ℝ} (hu : 0 ≤ u) (h₁ : n₁ ≤ n₂)
    (δ : Fin n₁ → ℝ) (ρ : Fin n₁ → ℤ)
    (hδ : ∀ i, |δ i| ≤ u) (hρ : ∀ i, ρ i = 1 ∨ ρ i = -1) :
    ∃ (δ' : Fin n₂ → ℝ) (ρ' : Fin n₂ → ℤ),
      (∀ i, |δ' i| ≤ u) ∧ (∀ i, ρ' i = 1 ∨ ρ' i = -1) ∧
      (∏ i, (1 + δ' i) ^ (ρ' i)) = ∏ i, (1 + δ i) ^ (ρ i) := by
  let δ' : Fin n₂ → ℝ := fun i ↦ if h : i.val < n₁ then δ ⟨i.val, h⟩ else 0
  let ρ' : Fin n₂ → ℤ := fun i ↦ if h : i.val < n₁ then ρ ⟨i.val, h⟩ else 1
  refine ⟨δ', ρ', fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp only [δ']; split_ifs with h; exacts [hδ ⟨i.val, h⟩, by simpa using hu]
  · dsimp only [ρ']; split_ifs with h; exacts [hρ ⟨i.val, h⟩, Or.inl rfl]
  · let emb : Fin n₁ ↪ Fin n₂ :=
      ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt h₁⟩, fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab)⟩
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : (emb i).val < n₁ := i.isLt
      dsimp only [δ', ρ']
      split_ifs
      rfl
    · intro x _ hx
      have hnot : ¬ x.val < n₁ := fun hlt ↦
        hx (Finset.mem_map.mpr ⟨⟨x.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [δ', ρ', hnot]

private lemma concat_fin_factors {n₁ n₂ : ℕ} {u : ℝ}
    (δ₁ : Fin n₁ → ℝ) (ρ₁ : Fin n₁ → ℤ) (δ₂ : Fin n₂ → ℝ) (ρ₂ : Fin n₂ → ℤ)
    (hδ₁ : ∀ i, |δ₁ i| ≤ u) (hρ₁ : ∀ i, ρ₁ i = 1 ∨ ρ₁ i = -1)
    (hδ₂ : ∀ i, |δ₂ i| ≤ u) (hρ₂ : ∀ i, ρ₂ i = 1 ∨ ρ₂ i = -1) :
    ∃ (δ : Fin (n₁ + n₂) → ℝ) (ρ : Fin (n₁ + n₂) → ℤ),
      (∀ i, |δ i| ≤ u) ∧ (∀ i, ρ i = 1 ∨ ρ i = -1) ∧
      (∏ i, (1 + δ i) ^ (ρ i)) =
        (∏ i, (1 + δ₁ i) ^ (ρ₁ i)) * (∏ i, (1 + δ₂ i) ^ (ρ₂ i)) := by
  refine ⟨Fin.append δ₁ δ₂, Fin.append ρ₁ ρ₂, ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ by simpa using hδ₁ i) (fun j ↦ by simpa using hδ₂ j)
  · refine Fin.addCases (fun i ↦ by simpa using hρ₁ i) (fun j ↦ by simpa using hρ₂ j)
  · rw [Fin.prod_univ_add]; simp

/-- Monotonicity of `IsMixedTheta` in the unit roundoffs `(u_h, u_l)` and factor counts `(p, q)`. -/
theorem isMixedTheta_mono {u_h u_h' u_l u_l' : ℝ} {p₁ p₂ q₁ q₂ : ℕ} {θ : ℝ}
    (huh : 0 ≤ u_h') (huh' : u_h ≤ u_h') (hul : 0 ≤ u_l') (hul' : u_l ≤ u_l')
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) (hθ : IsMixedTheta u_h u_l p₁ q₁ θ) :
    IsMixedTheta u_h' u_l' p₂ q₂ θ := by
  rcases hθ with ⟨δ_h, ρ_h, δ_l, ρ_l, hδh, hρh, hδl, hρl, heq⟩
  obtain ⟨δ_h', ρ_h', hδh', hρh', hprod_h⟩ :=
    extend_fin_factors huh hp δ_h ρ_h (fun i ↦ (hδh i).trans huh') hρh
  obtain ⟨δ_l', ρ_l', hδl', hρl', hprod_l⟩ :=
    extend_fin_factors hul hq δ_l ρ_l (fun j ↦ (hδl j).trans hul') hρl
  exact ⟨δ_h', ρ_h', δ_l', ρ_l', hδh', hρh', hδl', hρl', by rw [hprod_h, hprod_l, heq]⟩

/-- Multiplicative closure of mixed-precision perturbations: if `θ₁` is `(p₁, q₁)` and `θ₂` is
`(p₂, q₂)`, then `(1 + θ₁) * (1 + θ₂) - 1 = θ₁ + θ₂ + θ₁ * θ₂` is `(p₁ + p₂, q₁ + q₂)`. -/
theorem isMixedTheta_mul {u_h u_l : ℝ} {p₁ q₁ p₂ q₂ : ℕ} {θ₁ θ₂ : ℝ}
    (h₁ : IsMixedTheta u_h u_l p₁ q₁ θ₁) (h₂ : IsMixedTheta u_h u_l p₂ q₂ θ₂) :
    IsMixedTheta u_h u_l (p₁ + p₂) (q₁ + q₂) ((1 + θ₁) * (1 + θ₂) - 1) := by
  rcases h₁ with ⟨δ_h₁, ρ_h₁, δ_l₁, ρ_l₁, hδh₁, hρh₁, hδl₁, hρl₁, heq₁⟩
  rcases h₂ with ⟨δ_h₂, ρ_h₂, δ_l₂, ρ_l₂, hδh₂, hρh₂, hδl₂, hρl₂, heq₂⟩
  obtain ⟨δ_h, ρ_h, hδh, hρh, hprod_h⟩ :=
    concat_fin_factors δ_h₁ ρ_h₁ δ_h₂ ρ_h₂ hδh₁ hρh₁ hδh₂ hρh₂
  obtain ⟨δ_l, ρ_l, hδl, hρl, hprod_l⟩ :=
    concat_fin_factors δ_l₁ ρ_l₁ δ_l₂ ρ_l₂ hδl₁ hρl₁ hδl₂ hρl₂
  refine ⟨δ_h, ρ_h, δ_l, ρ_l, hδh, hρh, hδl, hρl, ?_⟩
  rw [hprod_h, hprod_l]
  linear_combination (1 + θ₂) * heq₁ +
    ((∏ i, (1 + δ_h₁ i) ^ ρ_h₁ i) * (∏ j, (1 + δ_l₁ j) ^ ρ_l₁ j)) * heq₂

private lemma one_add_le_inv_one_sub {u : ℝ} (hu1 : u < 1) :
    1 + u ≤ (1 - u)⁻¹ := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu1
  have hmul : (1 + u) * (1 - u) ≤ (1 - u)⁻¹ * (1 - u) := by
    rw [inv_mul_cancel₀ hpos.ne']
    nlinarith [sq_nonneg u]
  exact le_of_mul_le_mul_right hmul hpos

private lemma signed_factor_sandwich {u δ : ℝ} {ρ : ℤ} (hu1 : u < 1)
    (hδ : |δ| ≤ u) (hρ : ρ = 1 ∨ ρ = -1) :
    0 < (1 + δ) ^ ρ ∧ 1 - u ≤ (1 + δ) ^ ρ ∧ (1 + δ) ^ ρ ≤ (1 - u)⁻¹ := by
  have h1mu_pos : 0 < 1 - u := sub_pos.mpr hu1
  have hδ_bounds := abs_le.mp hδ
  have h1δ_pos : 0 < 1 + δ := by linarith
  have h1δ_low : 1 - u ≤ 1 + δ := by linarith
  have h1δ_high : 1 + δ ≤ (1 - u)⁻¹ :=
    (by linarith : 1 + δ ≤ 1 + u).trans (one_add_le_inv_one_sub hu1)
  rcases hρ with rfl | rfl
  · rw [zpow_one]; exact ⟨h1δ_pos, h1δ_low, h1δ_high⟩
  · rw [zpow_neg_one]
    exact ⟨inv_pos.mpr h1δ_pos, (le_inv_comm₀ h1mu_pos h1δ_pos).mpr h1δ_high,
      (inv_le_inv₀ h1δ_pos h1mu_pos).mpr h1δ_low⟩

private lemma prod_signed_factors_sandwich {n : ℕ} {u : ℝ} (hu1 : u < 1) :
    ∀ (δ : Fin n → ℝ) (ρ : Fin n → ℤ),
      (∀ i, |δ i| ≤ u) → (∀ i, ρ i = 1 ∨ ρ i = -1) →
      (1 - u) ^ n ≤ ∏ i, (1 + δ i) ^ (ρ i) ∧
        (∏ i, (1 + δ i) ^ (ρ i)) ≤ ((1 - u) ^ n)⁻¹ := by
  induction n with
  | zero => intro _ _ _ _; simp
  | succ k ih =>
    intro δ ρ hδ hρ
    rw [Fin.prod_univ_succ, pow_succ']
    obtain ⟨h0_pos, h0_low, h0_high⟩ := signed_factor_sandwich hu1 (hδ 0) (hρ 0)
    obtain ⟨ih_low, ih_high⟩ :=
      ih (fun i ↦ δ i.succ) (fun i ↦ ρ i.succ) (fun i ↦ hδ i.succ) (fun i ↦ hρ i.succ)
    have h1mu : 0 < 1 - u := sub_pos.mpr hu1
    have htail_nonneg : 0 ≤ ∏ i : Fin k, (1 + δ i.succ) ^ ρ i.succ :=
      le_trans (pow_nonneg h1mu.le k) ih_low
    refine ⟨mul_le_mul h0_low ih_low (pow_nonneg h1mu.le k) h0_pos.le, ?_⟩
    rw [mul_inv]
    exact mul_le_mul h0_high ih_high htail_nonneg (inv_nonneg.mpr h1mu.le)

/-- Two-sided multiplicative enclosure of `1 + θ` when `0 ≤ u_h < 1` and `0 ≤ u_l < 1`. -/
theorem IsMixedTheta.one_add_sandwich {u_h u_l : ℝ} {p q : ℕ} {θ : ℝ}
    (_huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (_hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hθ : IsMixedTheta u_h u_l p q θ) :
    (1 - u_h) ^ p * (1 - u_l) ^ q ≤ 1 + θ ∧
      1 + θ ≤ ((1 - u_h) ^ p * (1 - u_l) ^ q)⁻¹ := by
  rcases hθ with ⟨δ_h, ρ_h, δ_l, ρ_l, hδh, hρh, hδl, hρl, heq⟩
  obtain ⟨hh_low, hh_high⟩ := prod_signed_factors_sandwich huh1 δ_h ρ_h hδh hρh
  obtain ⟨hl_low, hl_high⟩ := prod_signed_factors_sandwich hul1 δ_l ρ_l hδl hρl
  have hh_pow_pos : 0 < (1 - u_h) ^ p := pow_pos (sub_pos.mpr huh1) p
  have hl_pow_pos : 0 < (1 - u_l) ^ q := pow_pos (sub_pos.mpr hul1) q
  rw [heq, mul_inv]
  exact ⟨mul_le_mul hh_low hl_low hl_pow_pos.le (hh_pow_pos.le.trans hh_low),
    mul_le_mul hh_high hl_high (hl_pow_pos.le.trans hl_low) (inv_nonneg.mpr hh_pow_pos.le)⟩

/-- Positivity of `1 + θ` when `0 ≤ u_h < 1`, `0 ≤ u_l < 1`, and `IsMixedTheta u_h u_l p q θ`. -/
theorem IsMixedTheta.one_add_pos {u_h u_l : ℝ} {p q : ℕ} {θ : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hθ : IsMixedTheta u_h u_l p q θ) :
    0 < 1 + θ :=
  lt_of_lt_of_le (mul_pos (pow_pos (sub_pos.mpr huh1) p) (pow_pos (sub_pos.mpr hul1) q))
    (hθ.one_add_sandwich huh0 huh1 hul0 hul1).1

/-- Algebraic inverse closure of mixed-precision perturbations: `(1 + θ)⁻¹ - 1` satisfies
`IsMixedTheta u_h u_l p q` for every `IsMixedTheta u_h u_l p q θ`. -/
theorem isMixedTheta_inv_sub_one {u_h u_l : ℝ} {p q : ℕ} {θ : ℝ}
    (hθ : IsMixedTheta u_h u_l p q θ) :
    IsMixedTheta u_h u_l p q ((1 + θ)⁻¹ - 1) := by
  rcases hθ with ⟨δ_h, ρ_h, δ_l, ρ_l, hδh, hρh, hδl, hρl, heq⟩
  refine ⟨δ_h, fun i ↦ -ρ_h i, δ_l, fun j ↦ -ρ_l j, hδh, ?_, hδl, ?_, ?_⟩
  · intro i
    dsimp only
    rcases hρh i with h1 | hm1
    · exact Or.inr (by rw [h1])
    · exact Or.inl (by rw [hm1, neg_neg])
  · intro j
    dsimp only
    rcases hρl j with h1 | hm1
    · exact Or.inr (by rw [h1])
    · exact Or.inl (by rw [hm1, neg_neg])
  · simp only [zpow_neg, Finset.prod_inv_distrib]
    rw [← mul_inv, ← heq]
    ring

/-- Inverse closure of mixed-precision perturbations on `[0, 1)`: when `0 ≤ u_h < 1` and
`0 ≤ u_l < 1`, `(1 + θ)⁻¹ = 1 + θ'` for a `(p, q)`-mixed-precision perturbation `θ'` satisfying
`(1 + θ) * (1 + θ') = 1`. -/
theorem isMixedTheta_inv {u_h u_l : ℝ} {p q : ℕ} {θ : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hθ : IsMixedTheta u_h u_l p q θ) :
    ∃ θ' : ℝ, IsMixedTheta u_h u_l p q θ' ∧ (1 + θ)⁻¹ = 1 + θ' ∧ (1 + θ) * (1 + θ') = 1 := by
  have hpos := hθ.one_add_pos huh0 huh1 hul0 hul1
  refine ⟨(1 + θ)⁻¹ - 1, isMixedTheta_inv_sub_one hθ, by ring, ?_⟩
  have h1 : 1 + ((1 + θ)⁻¹ - 1) = (1 + θ)⁻¹ := by ring
  rw [h1, mul_inv_cancel₀ hpos.ne']

/-- Nonnegativity of `etaMixed` for `0 ≤ u_h < 1` and `0 ≤ u_l < 1`. -/
theorem etaMixed_nonneg {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1)
    (hul0 : 0 ≤ u_l) (hul1 : u_l < 1) (p q : ℕ) :
    0 ≤ etaMixed u_h u_l p q := by
  rw [etaMixed_def, sub_nonneg]
  have hpos : 0 < (1 - u_h) ^ p * (1 - u_l) ^ q :=
    mul_pos (pow_pos (sub_pos.mpr huh1) p) (pow_pos (sub_pos.mpr hul1) q)
  have hle1 : (1 - u_h) ^ p * (1 - u_l) ^ q ≤ 1 := by
    have hh1 : (1 - u_h) ^ p ≤ 1 := pow_le_one₀ (sub_pos.mpr huh1).le (by linarith)
    have hl1 : (1 - u_l) ^ q ≤ 1 := pow_le_one₀ (sub_pos.mpr hul1).le (by linarith)
    exact (mul_le_mul hh1 hl1 (pow_nonneg (sub_pos.mpr hul1).le q) zero_le_one).trans_eq (mul_one 1)
  exact (one_le_inv₀ hpos).mpr hle1

/-- Monotonicity of `etaMixed` in both unit roundoffs on `[0, 1)` and factor counts `(p, q)`. -/
theorem etaMixed_mono {u_h u_h' u_l u_l' : ℝ} {p₁ p₂ q₁ q₂ : ℕ}
    (huh0 : 0 ≤ u_h) (huh' : u_h ≤ u_h') (huh1 : u_h' < 1)
    (hul0 : 0 ≤ u_l) (hul' : u_l ≤ u_l') (hul1 : u_l' < 1)
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    etaMixed u_h u_l p₁ q₁ ≤ etaMixed u_h' u_l' p₂ q₂ := by
  rw [etaMixed_def, etaMixed_def, sub_le_sub_iff_right]
  have hh'_pos : 0 < 1 - u_h' := sub_pos.mpr huh1
  have hl'_pos : 0 < 1 - u_l' := sub_pos.mpr hul1
  have hh_pow : (1 - u_h') ^ p₂ ≤ (1 - u_h) ^ p₁ :=
    (pow_le_pow_left₀ hh'_pos.le (by linarith) p₂).trans
      (pow_le_pow_of_le_one (by linarith) (by linarith) hp)
  have hl_pow : (1 - u_l') ^ q₂ ≤ (1 - u_l) ^ q₁ :=
    (pow_le_pow_left₀ hl'_pos.le (by linarith) q₂).trans
      (pow_le_pow_of_le_one (by linarith) (by linarith) hq)
  have hprod_pos : 0 < (1 - u_h') ^ p₂ * (1 - u_l') ^ q₂ :=
    mul_pos (pow_pos hh'_pos p₂) (pow_pos hl'_pos q₂)
  have hprod_le : (1 - u_h') ^ p₂ * (1 - u_l') ^ q₂ ≤ (1 - u_h) ^ p₁ * (1 - u_l) ^ q₁ :=
    mul_le_mul hh_pow hl_pow (pow_nonneg hl'_pos.le q₂) (pow_nonneg (by linarith) p₁)
  exact (inv_le_inv₀ (lt_of_lt_of_le hprod_pos hprod_le) hprod_pos).mpr hprod_le

/-- Exact multiplicative composition identity for `etaMixed`:
`etaMixed u_h u_l p₁ q₁ + (1 + etaMixed u_h u_l p₁ q₁) * etaMixed u_h u_l p₂ q₂ =
etaMixed u_h u_l (p₁ + p₂) (q₁ + q₂)`. -/
theorem etaMixed_add_mul (u_h u_l : ℝ) (p₁ q₁ p₂ q₂ : ℕ) :
    etaMixed u_h u_l p₁ q₁ + (1 + etaMixed u_h u_l p₁ q₁) * etaMixed u_h u_l p₂ q₂ =
      etaMixed u_h u_l (p₁ + p₂) (q₁ + q₂) := by
  simp only [etaMixed_def, pow_add]
  have halg :
      (((1 - u_h) ^ p₁ * (1 - u_l) ^ q₁)⁻¹ - 1) +
        (1 + (((1 - u_h) ^ p₁ * (1 - u_l) ^ q₁)⁻¹ - 1)) *
          (((1 - u_h) ^ p₂ * (1 - u_l) ^ q₂)⁻¹ - 1) =
        ((1 - u_h) ^ p₁ * (1 - u_l) ^ q₁)⁻¹ * ((1 - u_h) ^ p₂ * (1 - u_l) ^ q₂)⁻¹ - 1 := by ring
  rw [halg, ← mul_inv]; congr 2; ring

/-- All-orders bound for mixed-precision perturbations: if `0 ≤ u_h < 1`, `0 ≤ u_l < 1`, and
`IsMixedTheta u_h u_l p q θ`, then `|θ| ≤ etaMixed u_h u_l p q`. -/
theorem IsMixedTheta.abs_le_etaMixed {u_h u_l : ℝ} {p q : ℕ} {θ : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hθ : IsMixedTheta u_h u_l p q θ) :
    |θ| ≤ etaMixed u_h u_l p q := by
  obtain ⟨hlow, hhigh⟩ := hθ.one_add_sandwich huh0 huh1 hul0 hul1
  set L : ℝ := (1 - u_h) ^ p * (1 - u_l) ^ q
  have hL_pos : 0 < L := mul_pos (pow_pos (sub_pos.mpr huh1) p) (pow_pos (sub_pos.mpr hul1) q)
  have hLinv_ge : 1 ≤ L⁻¹ := by
    have h1 := etaMixed_nonneg huh0 huh1 hul0 hul1 p q
    rw [etaMixed_def] at h1; linarith
  have h1mL_le : 1 - L ≤ L⁻¹ - 1 := by
    have hprod : L * L⁻¹ = 1 := mul_inv_cancel₀ hL_pos.ne'
    have hL_le : L ≤ 1 := (one_le_inv₀ hL_pos).mp hLinv_ge
    nlinarith
  rw [etaMixed_def, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma one_sub_muMixed_le_prod_pow {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h ≤ 1)
    (hul0 : 0 ≤ u_l) (hul1 : u_l ≤ 1) :
    ∀ p q : ℕ, 1 - muMixed u_h u_l p q ≤ (1 - u_h) ^ p * (1 - u_l) ^ q := by
  have hh_step : ∀ p : ℕ, 1 - (p : ℝ) * u_h ≤ (1 - u_h) ^ p := fun p ↦ by
    induction p with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr huh1)
      have hku : 0 ≤ (k : ℝ) * u_h * u_h := by positivity
      linarith
  intro p q
  induction q with
  | zero => simpa [muMixed_def] using hh_step p
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hul1)
    have hmu_succ : muMixed u_h u_l p (k + 1) = muMixed u_h u_l p k + u_l := by
      simp only [muMixed_def, Nat.cast_succ]; ring
    have hmu_ul : 0 ≤ muMixed u_h u_l p k * u_l :=
      mul_nonneg (muMixed_nonneg huh0 hul0 p k) hul0
    rw [hmu_succ]; linarith

/-- First-order lower bound on `etaMixed`: for `0 ≤ u_h < 1` and `0 ≤ u_l < 1`,
`muMixed u_h u_l p q ≤ etaMixed u_h u_l p q`. -/
theorem muMixed_le_etaMixed {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1)
    (hul0 : 0 ≤ u_l) (hul1 : u_l < 1) (p q : ℕ) :
    muMixed u_h u_l p q ≤ etaMixed u_h u_l p q := by
  have hh_pos : 0 < 1 - u_h := sub_pos.mpr huh1
  have hh_ber : 1 + (p : ℝ) * u_h ≤ ((1 - u_h) ^ p)⁻¹ := by
    calc 1 + (p : ℝ) * u_h
        ≤ (1 + u_h) ^ p := one_add_mul_le_pow (by linarith) p
      _ ≤ ((1 - u_h)⁻¹) ^ p := pow_le_pow_left₀ (by linarith) (one_add_le_inv_one_sub huh1) p
      _ = ((1 - u_h) ^ p)⁻¹ := inv_pow (1 - u_h) p
  have hl_ber : 1 + (q : ℝ) * u_l ≤ ((1 - u_l) ^ q)⁻¹ := by
    calc 1 + (q : ℝ) * u_l
        ≤ (1 + u_l) ^ q := one_add_mul_le_pow (by linarith) q
      _ ≤ ((1 - u_l)⁻¹) ^ q := pow_le_pow_left₀ (by linarith) (one_add_le_inv_one_sub hul1) q
      _ = ((1 - u_l) ^ q)⁻¹ := inv_pow (1 - u_l) q
  have hprod : (1 + (p : ℝ) * u_h) * (1 + (q : ℝ) * u_l) ≤
      ((1 - u_h) ^ p * (1 - u_l) ^ q)⁻¹ := by
    rw [mul_inv]
    exact mul_le_mul hh_ber hl_ber (by positivity) (inv_nonneg.mpr (pow_nonneg hh_pos.le p))
  have hmu_le : 1 + muMixed u_h u_l p q ≤ (1 + (p : ℝ) * u_h) * (1 + (q : ℝ) * u_l) := by
    rw [muMixed_def]
    have hnonneg : 0 ≤ ((p : ℝ) * u_h) * ((q : ℝ) * u_l) := by positivity
    linarith
  rw [etaMixed_def]; linarith

/-- Bernoulli rational upper bound on `etaMixed`: when `0 ≤ u_h < 1`, `0 ≤ u_l < 1`, and
`muMixed u_h u_l p q < 1`, `etaMixed ≤ muMixed / (1 - muMixed)`. -/
theorem etaMixed_le_div_one_sub_muMixed {u_h u_l : ℝ} {p q : ℕ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hmu : muMixed u_h u_l p q < 1) :
    etaMixed u_h u_l p q ≤ muMixed u_h u_l p q / (1 - muMixed u_h u_l p q) := by
  have hden_pos : 0 < 1 - muMixed u_h u_l p q := sub_pos.mpr hmu
  have hprod_ge := one_sub_muMixed_le_prod_pow huh0 huh1.le hul0 hul1.le p q
  have hinv_le : ((1 - u_h) ^ p * (1 - u_l) ^ q)⁻¹ ≤ (1 - muMixed u_h u_l p q)⁻¹ :=
    (inv_le_inv₀ (lt_of_lt_of_le hden_pos hprod_ge) hden_pos).mpr hprod_ge
  have hident : (1 - muMixed u_h u_l p q)⁻¹ - 1 =
      muMixed u_h u_l p q / (1 - muMixed u_h u_l p q) := by
    have hne : 1 - muMixed u_h u_l p q ≠ 0 := hden_pos.ne'
    field_simp; ring
  rw [etaMixed_def, ← hident]; linarith

/-- Nonnegativity of the quadratic remainder `etaMixed u_h u_l p q - muMixed u_h u_l p q`. -/
theorem sub_le_etaMixed_sub_muMixed {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1)
    (hul0 : 0 ≤ u_l) (hul1 : u_l < 1) (p q : ℕ) :
    0 ≤ etaMixed u_h u_l p q - muMixed u_h u_l p q :=
  sub_nonneg.mpr (muMixed_le_etaMixed huh0 huh1 hul0 hul1 p q)

/-- Quadratic remainder bound: when `0 ≤ u_h < 1`, `0 ≤ u_l < 1`, and `muMixed u_h u_l p q < 1`,
`etaMixed - muMixed ≤ muMixed ^ 2 / (1 - muMixed)`. -/
theorem etaMixed_sub_muMixed_le {u_h u_l : ℝ} {p q : ℕ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hmu : muMixed u_h u_l p q < 1) :
    etaMixed u_h u_l p q - muMixed u_h u_l p q ≤
      muMixed u_h u_l p q ^ 2 / (1 - muMixed u_h u_l p q) := by
  have hle := etaMixed_le_div_one_sub_muMixed huh0 huh1 hul0 hul1 hmu
  have hden_ne : 1 - muMixed u_h u_l p q ≠ 0 := (sub_pos.mpr hmu).ne'
  have hident : muMixed u_h u_l p q / (1 - muMixed u_h u_l p q) - muMixed u_h u_l p q =
      muMixed u_h u_l p q ^ 2 / (1 - muMixed u_h u_l p q) := by
    field_simp; ring
  linarith

/-- Asymptotic $O(u^2)$ remainder bound along rays `(u_h, u_l) = (a * u, b * u)` as `u → 0⁺`:
for `0 ≤ a` and `0 ≤ b`, `etaMixed (a * u) (b * u) p q - muMixed (a * u) (b * u) p q = O(u^2)`. -/
theorem isBigO_etaMixed_sub_muMixed {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : ℕ) :
    (fun u : ℝ ↦ etaMixed (a * u) (b * u) p q - muMixed (a * u) (b * u) p q)
      =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  set c : ℝ := (p : ℝ) * a + (q : ℝ) * b
  have hc_nonneg : 0 ≤ c := by positivity
  let δ : ℝ := 1 / (2 * (a + b + c + 1))
  have hδ_pos : 0 < δ := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * c ^ 2, ?_⟩
  have hmem : Set.Ico (0 : ℝ) δ ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio δ, isOpen_Iio, hδ_pos, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with u hu
  rcases hu with ⟨hu0, huδ⟩
  have hmul_lt : u * (2 * (a + b + c + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp huδ
  have hau_lt : a * u < 1 := by nlinarith
  have hbu_lt : b * u < 1 := by nlinarith
  have hmu_eq : muMixed (a * u) (b * u) p q = c * u := by simp only [muMixed_def, c]; ring
  have hcu_le_half : c * u ≤ 1 / 2 := by nlinarith
  have hmu_lt : muMixed (a * u) (b * u) p q < 1 := by rw [hmu_eq]; linarith
  have hnonneg := sub_le_etaMixed_sub_muMixed (mul_nonneg ha hu0) hau_lt
    (mul_nonneg hb hu0) hbu_lt p q
  have hupper := etaMixed_sub_muMixed_le (mul_nonneg ha hu0) hau_lt
    (mul_nonneg hb hu0) hbu_lt hmu_lt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg (sq_nonneg u)]
  have hdiv_le : (c * u) ^ 2 / (1 - c * u) ≤ 2 * c ^ 2 * u ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (c * u)]
  calc etaMixed (a * u) (b * u) p q - muMixed (a * u) (b * u) p q
      ≤ muMixed (a * u) (b * u) p q ^ 2 / (1 - muMixed (a * u) (b * u) p q) := hupper
    _ = (c * u) ^ 2 / (1 - c * u) := by rw [hmu_eq]
    _ ≤ 2 * c ^ 2 * u ^ 2 := hdiv_le

end MixedClosureAndBounds

/-! ### Rounded square root and two-sided nonnegative dot-product bounds -/

section SqrtAndNonnegDot

/-- Floating-point square root `fl(√x) = √x * (1 + δ)` in the standard relative-error model. -/
noncomputable def flSqrt (x δ : ℝ) : ℝ := Real.sqrt x * (1 + δ)

/-- Definitional expansion of `FloatingPoint.flSqrt`. -/
theorem flSqrt_def (x δ : ℝ) : flSqrt x δ = Real.sqrt x * (1 + δ) := by rfl

/-- Application formula for `FloatingPoint.flSqrt`. -/
theorem flSqrt_apply (x δ : ℝ) : flSqrt x δ = Real.sqrt x * (1 + δ) := by rfl

/-- `flSqrt x δ` satisfies `IsFloatRound u (Real.sqrt x)` whenever `|δ| ≤ u`. -/
theorem isFloatRound_flSqrt {u x δ : ℝ} (hδ : |δ| ≤ u) :
    IsFloatRound u (Real.sqrt x) (flSqrt x δ) :=
  (isFloatRound_iff u (Real.sqrt x) (flSqrt x δ)).mpr ⟨δ, hδ, flSqrt_def x δ⟩

/-- Two-sided enclosure for left-to-right floating-point summation of nonnegative summands:
if `0 ≤ x i` and `|η i| ≤ u` with `0 ≤ u ≤ 1`, then
`(1 - u) ^ (m - 1) * ∑ i, x i ≤ flSum x η ≤ (1 + u) ^ (m - 1) * ∑ i, x i`. -/
theorem flSum_bounds_of_nonneg {m : ℕ} (x η : Fin m → ℝ) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx : ∀ i, 0 ≤ x i) (hη : ∀ i, |η i| ≤ u) :
    (1 - u) ^ (m - 1) * (∑ i : Fin m, x i) ≤ flSum x η ∧
      flSum x η ≤ (1 + u) ^ (m - 1) * (∑ i : Fin m, x i) := by
  induction m with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [flSum_succ_succ, Fin.sum_univ_castSucc, Nat.add_sub_cancel]
      obtain ⟨ih_low, ih_high⟩ := ih (Fin.init x) (Fin.init η)
        (fun i ↦ hx i.castSucc) (fun i ↦ hη i.castSucc)
      have hS_eq : (∑ i : Fin (k + 1), Fin.init x i) = ∑ i : Fin (k + 1), x i.castSucc := rfl
      rw [hS_eq, Nat.add_sub_cancel] at ih_low ih_high
      set S : ℝ := ∑ i : Fin (k + 1), x i.castSucc
      set Shat : ℝ := flSum (Fin.init x) (Fin.init η)
      set a : ℝ := x (Fin.last (k + 1))
      set e : ℝ := η (Fin.last (k + 1))
      have ha_nonneg : 0 ≤ a := hx (Fin.last (k + 1))
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hx i.castSucc
      have h1mu_nonneg : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      have hShat_nonneg : 0 ≤ Shat :=
        le_trans (mul_nonneg (pow_nonneg h1mu_nonneg k) hS_nonneg) ih_low
      have he_bounds := abs_le.mp (hη (Fin.last (k + 1)))
      have h1e_low : 1 - u ≤ 1 + e := by linarith
      have h1e_high : 1 + e ≤ 1 + u := by linarith
      constructor
      · have hpow_le : (1 - u) ^ k ≤ 1 := pow_le_one₀ h1mu_nonneg (by linarith)
        have hsum_low : (1 - u) ^ k * S + (1 - u) ^ k * a ≤ Shat + a := by nlinarith
        calc (1 - u) ^ (k + 1) * (S + a)
            = ((1 - u) ^ k * S + (1 - u) ^ k * a) * (1 - u) := by rw [pow_succ]; ring
          _ ≤ (Shat + a) * (1 + e) :=
              mul_le_mul hsum_low h1e_low h1mu_nonneg (add_nonneg hShat_nonneg ha_nonneg)
      · have hpow_ge : 1 ≤ (1 + u) ^ k := one_le_pow₀ (by linarith)
        have hsum_high : Shat + a ≤ (1 + u) ^ k * S + (1 + u) ^ k * a := by nlinarith
        calc (Shat + a) * (1 + e)
            ≤ ((1 + u) ^ k * S + (1 + u) ^ k * a) * (1 + u) :=
              mul_le_mul hsum_high h1e_high (le_trans h1mu_nonneg h1e_low)
                (add_nonneg (mul_nonneg (by positivity) hS_nonneg)
                  (mul_nonneg (by positivity) ha_nonneg))
          _ = (1 + u) ^ (k + 1) * (S + a) := by rw [pow_succ]; ring

/-- Two-sided enclosure for the floating-point self-inner-product `flDot x x δ η`:
when `0 ≤ u < 1`, `|δ i| ≤ u`, and `|η i| ≤ u`, we have
`(1 - u) ^ m * ∑ x_i^2 ≤ flDot x x δ η ≤ (1 + u) ^ m * ∑ x_i^2 ≤ ((1 - u) ^ m)⁻¹ * ∑ x_i^2`. -/
theorem flDot_self_bounds {m : ℕ} (x δ η : Fin m → ℝ) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    (1 - u) ^ m * (∑ i : Fin m, x i ^ 2) ≤ flDot x x δ η ∧
      flDot x x δ η ≤ (1 + u) ^ m * (∑ i : Fin m, x i ^ 2) ∧
      flDot x x δ η ≤ ((1 - u) ^ m)⁻¹ * (∑ i : Fin m, x i ^ 2) := by
  have h1mu_pos : 0 < 1 - u := sub_pos.mpr hu1
  have h1u_le_inv : (1 + u) ^ m ≤ ((1 - u) ^ m)⁻¹ :=
    (pow_le_pow_left₀ (by linarith) (one_add_le_inv_one_sub hu1) m).trans_eq (inv_pow (1 - u) m)
  cases m with
  | zero => simp
  | succ k =>
    rw [flDot_def]
    let p : Fin (k + 1) → ℝ := fun i ↦ x i * x i * (1 + δ i)
    have hp_nonneg : ∀ i, 0 ≤ p i := fun i ↦
      mul_nonneg (mul_self_nonneg (x i)) (by linarith [(abs_le.mp (hδ i)).1])
    obtain ⟨hsum_low, hsum_high⟩ := flSum_bounds_of_nonneg p η hu0 hu1.le hp_nonneg hη
    rw [Nat.add_sub_cancel] at hsum_low hsum_high
    have hp_sum_low : (1 - u) * (∑ i : Fin (k + 1), x i ^ 2) ≤ ∑ i : Fin (k + 1), p i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1δ : 1 - u ≤ 1 + δ i := by linarith [(abs_le.mp (hδ i)).1]
      simpa only [p, sq, mul_comm (1 - u)] using
        mul_le_mul_of_nonneg_left h1δ (mul_self_nonneg (x i))
    have hp_sum_high : ∑ i : Fin (k + 1), p i ≤ (1 + u) * (∑ i : Fin (k + 1), x i ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1δ : 1 + δ i ≤ 1 + u := by linarith [(abs_le.mp (hδ i)).2]
      simpa only [p, sq, mul_comm (1 + u)] using
        mul_le_mul_of_nonneg_left h1δ (mul_self_nonneg (x i))
    have hlow : (1 - u) ^ (k + 1) * (∑ i : Fin (k + 1), x i ^ 2) ≤ flSum p η := by
      calc (1 - u) ^ (k + 1) * (∑ i : Fin (k + 1), x i ^ 2)
          = (1 - u) ^ k * ((1 - u) * (∑ i : Fin (k + 1), x i ^ 2)) := by rw [pow_succ]; ring
        _ ≤ (1 - u) ^ k * (∑ i : Fin (k + 1), p i) :=
            mul_le_mul_of_nonneg_left hp_sum_low (pow_nonneg h1mu_pos.le k)
        _ ≤ flSum p η := hsum_low
    have hhigh : flSum p η ≤ (1 + u) ^ (k + 1) * (∑ i : Fin (k + 1), x i ^ 2) := by
      calc flSum p η
          ≤ (1 + u) ^ k * (∑ i : Fin (k + 1), p i) := hsum_high
        _ ≤ (1 + u) ^ k * ((1 + u) * (∑ i : Fin (k + 1), x i ^ 2)) :=
            mul_le_mul_of_nonneg_left hp_sum_high (pow_nonneg (by linarith) k)
        _ = (1 + u) ^ (k + 1) * (∑ i : Fin (k + 1), x i ^ 2) := by rw [pow_succ]; ring
    exact ⟨hlow, hhigh, hhigh.trans
      (mul_le_mul_of_nonneg_right h1u_le_inv (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)))⟩

end SqrtAndNonnegDot

end FloatingPoint
