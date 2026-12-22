module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Chebyshev

/-!
# Möbius Transformation Incidences and Dyadic Weight-Lifting

This module develops the finite incidence theory of real Möbius transformations
$y = (u_1 x + u_2) / (x + u_3)$ on product grids $X \times X \subseteq \mathbb{R}^2$, including
$K_{2,3}$-free curve-pair rigidity, the unconditional Kővári–Sós–Turán bound, the canonical
Sharir–Solomon incidence predicate, and Mudgal's unconditional (under standard Lean axioms) dyadic
weight-lifting
lemma.

## Main declarations

- **Möbius transformation incidence API**:
  `Real.IsNondegenMobius`, `Real.isNondegenMobius_iff`,
  `Real.IsMobiusIncident`, `Real.isMobiusIncident_iff`, `Real.isMobiusIncident_iff_div`,
  `Finset.mobiusIncidences`, `Finset.mobiusIncidences_def`,
  `Finset.mobiusIncidences_empty_left`, `Finset.mobiusIncidences_empty_right`,
  `Finset.mobiusIncidences_mono`, `Finset.mobiusIncidences_eq_sum_curves`,
  `Finset.mobiusIncidences_eq_sum_points`, `Finset.mobiusIncidences_union_right_le`,
  `Finset.mobiusIncidences_le_card_mul_card`,
  `Finset.weightedMobiusIncidences`, `Finset.weightedMobiusIncidences_def`,
  `Finset.weightedMobiusIncidences_eq_sum_points`, `Finset.weightedMobiusIncidences_const_one`,
  `Finset.weightedMobiusIncidences_mono`, `Finset.weightedMobiusIncidences_union_right_le`,
  `Finset.weightedMobiusIncidences_empty_left`, `Finset.weightedMobiusIncidences_empty_right`.
- **$K_{2,3}$-free rigidity and Kővári–Sós–Turán bound**:
  `Finset.card_filter_mobiusIncident_pair_le_two`, `Finset.mobiusIncidences_le_kst`.
- **Canonical Sharir–Solomon predicate and witnesses**:
  `Finset.MobiusIncidenceBound`, `Finset.mobiusIncidenceBound_def`,
  `Finset.mobiusIncidenceBound_iff`, `Finset.MobiusIncidenceBound.pos`,
  `Finset.MobiusIncidenceBound.bound`, `Finset.MobiusIncidenceBound.mono`,
  `Finset.exists_mobiusIncidences_witness`, `Finset.not_mobiusIncidenceBound_of_le`,
  `Finset.exists_mobiusIncident_pair_three_without_nondegen`,
  `Finset.not_forall_mobiusIncidenceBound_without_nondegen`.
- **Mudgal dyadic weight-lifting and weighted Sharir–Solomon bound**:
  `Finset.sum_dyadicShell_rpow_le`, `Finset.weightedMobiusIncidences_le_of_mobiusIncidenceBound`.

## References

* Yifan Jing, Akshat Mudgal, *Finding large additive and multiplicative Sidon sets in sets of
  integers*, arXiv:2203.13174 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Möbius Transformation Incidence Definitions & API -/

namespace Real

/-- Nondegeneracy predicate for a Möbius transformation `(u₁, u₂, u₃) : ℝ × ℝ × ℝ`:
$u_2 \neq u_1 u_3$, preventing the rational function $(u_1 x + u_2) / (x + u_3)$ from collapsing
to a constant or degenerate cross. -/
def IsNondegenMobius (u : ℝ × ℝ × ℝ) : Prop := u.2.1 ≠ u.1 * u.2.2

@[simp, grind =]
theorem isNondegenMobius_iff (u : ℝ × ℝ × ℝ) :
    IsNondegenMobius u ↔ u.2.1 ≠ u.1 * u.2.2 := Iff.rfl

/-- Incidence relation between a Möbius transformation parameter `u = (u₁, u₂, u₃)` and a planar
point `p = (x, y)`: $(x + u_3) y = u_1 x + u_2$. Under `IsNondegenMobius u`, this is equivalent to
$x + u_3 \neq 0$ and $y = (u_1 x + u_2) / (x + u_3)$. -/
def IsMobiusIncident (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  (p.1 + u.2.2) * p.2 = u.1 * p.1 + u.2.1

@[simp, grind =]
theorem isMobiusIncident_iff (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) :
    IsMobiusIncident u p ↔ (p.1 + u.2.2) * p.2 = u.1 * p.1 + u.2.1 := Iff.rfl

/-- Totalized-division guard for `Real.IsMobiusIncident`: for a nondegenerate Möbius
transformation `u`, incidence $(x + u_3) y = u_1 x + u_2$ holds if and only if the denominator
$x + u_3$ is nonzero and $y = (u_1 x + u_2) / (x + u_3)$. -/
theorem isMobiusIncident_iff_div {u : ℝ × ℝ × ℝ} (hu : IsNondegenMobius u) (p : ℝ × ℝ) :
    IsMobiusIncident u p ↔ p.1 + u.2.2 ≠ 0 ∧ p.2 = (u.1 * p.1 + u.2.1) / (p.1 + u.2.2) := by
  constructor
  · intro h
    have hden : p.1 + u.2.2 ≠ 0 := by
      intro h0
      have hp1 : p.1 = -u.2.2 := by linarith
      have hnum : u.1 * (-u.2.2) + u.2.1 = 0 := by
        calc u.1 * (-u.2.2) + u.2.1 = u.1 * p.1 + u.2.1 := by rw [hp1]
          _ = (p.1 + u.2.2) * p.2 := h.symm
          _ = 0 * p.2 := by rw [h0]
          _ = 0 := zero_mul _
      exact hu (by linarith)
    exact ⟨hden, (eq_div_iff hden).mpr (by rw [mul_comm]; exact h)⟩
  · rintro ⟨hden, hy⟩
    rw [isMobiusIncident_iff, hy, mul_div_cancel₀ _ hden]

end Real

namespace Finset

section IncidenceAPI

/-- Unweighted Möbius incidence count $I(X \times X, H)$ between the Cartesian product grid
`X ×ˢ X` and a finite set of Möbius parameters `H : Finset (ℝ × ℝ × ℝ)`. -/
noncomputable def mobiusIncidences (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ)) : ℕ := by
  classical
  exact ((X ×ˢ X ×ˢ H).filter fun t ↦ Real.IsMobiusIncident t.2.2 (t.1, t.2.1)).card

/-- Definitional expansion of `Finset.mobiusIncidences`. -/
theorem mobiusIncidences_def (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ))
    [DecidablePred fun t : ℝ × ℝ × ℝ × ℝ × ℝ ↦ Real.IsMobiusIncident t.2.2 (t.1, t.2.1)] :
    mobiusIncidences X H =
      ((X ×ˢ X ×ˢ H).filter fun t ↦ Real.IsMobiusIncident t.2.2 (t.1, t.2.1)).card := by
  unfold mobiusIncidences; congr 1; ext t; simp

@[simp, grind =]
theorem mobiusIncidences_empty_left (H : Finset (ℝ × ℝ × ℝ)) :
    mobiusIncidences ∅ H = 0 := by
  classical simp [mobiusIncidences_def]

@[simp, grind =]
theorem mobiusIncidences_empty_right (X : Finset ℝ) :
    mobiusIncidences X ∅ = 0 := by
  classical simp [mobiusIncidences_def]

/-- Monotonicity of `Finset.mobiusIncidences` in both arguments. -/
theorem mobiusIncidences_mono {X₁ X₂ : Finset ℝ} {H₁ H₂ : Finset (ℝ × ℝ × ℝ)}
    (hX : X₁ ⊆ X₂) (hH : H₁ ⊆ H₂) :
    mobiusIncidences X₁ H₁ ≤ mobiusIncidences X₂ H₂ := by
  classical
  rw [mobiusIncidences_def, mobiusIncidences_def]
  exact card_le_card
    (filter_subset_filter _ (product_subset_product hX (product_subset_product hX hH)))

/-- Fiber-sum expansion of `Finset.mobiusIncidences` summing over Möbius transformations `u ∈ H`. -/
theorem mobiusIncidences_eq_sum_curves (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ))
    [∀ u : ℝ × ℝ × ℝ, DecidablePred fun p : ℝ × ℝ ↦ Real.IsMobiusIncident u p] :
    mobiusIncidences X H =
      ∑ u ∈ H, ((X ×ˢ X).filter fun p ↦ Real.IsMobiusIncident u p).card := by
  classical
  rw [mobiusIncidences_def]
  trans ((H ×ˢ (X ×ˢ X)).filter fun up ↦ Real.IsMobiusIncident up.1 up.2).card
  · refine card_bij (fun t _ ↦ (t.2.2, (t.1, t.2.1))) ?_ ?_ ?_
    · intro ⟨x, y, u⟩ ht
      simp only [mem_filter, mem_product] at ht ⊢
      exact ⟨⟨ht.1.2.2, ht.1.1, ht.1.2.1⟩, ht.2⟩
    · intro ⟨x₁, y₁, u₁⟩ _ ⟨x₂, y₂, u₂⟩ _ h
      have hx : x₁ = x₂ := congrArg (fun z ↦ z.2.1) h
      have hy : y₁ = y₂ := congrArg (fun z ↦ z.2.2) h
      have hu : u₁ = u₂ := congrArg Prod.fst h
      simp [hx, hy, hu]
    · intro ⟨u, ⟨x, y⟩⟩ hu
      simp only [mem_filter, mem_product] at hu
      exact ⟨(x, y, u), mem_filter.mpr
        ⟨mem_product.mpr ⟨hu.1.2.1, mem_product.mpr ⟨hu.1.2.2, hu.1.1⟩⟩, hu.2⟩, rfl⟩
  · rw [card_filter, sum_product]
    exact sum_congr rfl fun u _ ↦ by rw [card_filter]

/-- Fiber-sum expansion of `Finset.mobiusIncidences` summing over grid points `p ∈ X ×ˢ X`. -/
theorem mobiusIncidences_eq_sum_points (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ))
    [∀ p : ℝ × ℝ, DecidablePred fun u : ℝ × ℝ × ℝ ↦ Real.IsMobiusIncident u p] :
    mobiusIncidences X H =
      ∑ p ∈ X ×ˢ X, (H.filter fun u ↦ Real.IsMobiusIncident u p).card := by
  classical
  rw [mobiusIncidences_def]
  trans (((X ×ˢ X) ×ˢ H).filter fun pu ↦ Real.IsMobiusIncident pu.2 pu.1).card
  · refine card_bij (fun t _ ↦ ((t.1, t.2.1), t.2.2)) ?_ ?_ ?_
    · intro ⟨x, y, u⟩ ht
      simp only [mem_filter, mem_product] at ht ⊢
      exact ⟨⟨⟨ht.1.1, ht.1.2.1⟩, ht.1.2.2⟩, ht.2⟩
    · intro ⟨x₁, y₁, u₁⟩ _ ⟨x₂, y₂, u₂⟩ _ h
      have hx : x₁ = x₂ := congrArg (fun z ↦ z.1.1) h
      have hy : y₁ = y₂ := congrArg (fun z ↦ z.1.2) h
      have hu : u₁ = u₂ := congrArg Prod.snd h
      simp [hx, hy, hu]
    · intro ⟨⟨x, y⟩, u⟩ hpu
      simp only [mem_filter, mem_product] at hpu
      exact ⟨(x, y, u), mem_filter.mpr
        ⟨mem_product.mpr ⟨hpu.1.1.1, mem_product.mpr ⟨hpu.1.1.2, hpu.1.2⟩⟩, hpu.2⟩, rfl⟩
  · rw [card_filter, sum_product]
    exact sum_congr rfl fun p _ ↦ by rw [card_filter]

/-- Subadditivity of `Finset.mobiusIncidences` under finite unions of curve families. -/
theorem mobiusIncidences_union_right_le [DecidableEq (ℝ × ℝ × ℝ)]
    (X : Finset ℝ) (H₁ H₂ : Finset (ℝ × ℝ × ℝ)) :
    mobiusIncidences X (H₁ ∪ H₂) ≤ mobiusIncidences X H₁ + mobiusIncidences X H₂ := by
  classical
  rw [mobiusIncidences_eq_sum_points, mobiusIncidences_eq_sum_points,
    mobiusIncidences_eq_sum_points, ← sum_add_distrib]
  exact sum_le_sum fun p _ ↦ by rw [filter_union]; exact card_union_le _ _

/-- Trivial product upper bound $I(X \times X, H) \le |X|^2 |H|$. -/
theorem mobiusIncidences_le_card_mul_card (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ)) :
    mobiusIncidences X H ≤ X.card ^ 2 * H.card := by
  classical
  rw [mobiusIncidences_def]
  calc ((X ×ˢ X ×ˢ H).filter fun t ↦ Real.IsMobiusIncident t.2.2 (t.1, t.2.1)).card
      ≤ (X ×ˢ X ×ˢ H).card := card_filter_le _ _
    _ = X.card ^ 2 * H.card := by rw [card_product, card_product, sq, mul_assoc]

/-- Weighted Möbius incidence sum
$\sum_{u \in H} |\{p \in X \times X : p \text{ incident to } u\}| w(u)$. -/
noncomputable def weightedMobiusIncidences (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ))
    (w : ℝ × ℝ × ℝ → ℕ) : ℕ := by
  classical
  exact ∑ u ∈ H, ((X ×ˢ X).filter fun p ↦ Real.IsMobiusIncident u p).card * w u

/-- Definitional expansion of `Finset.weightedMobiusIncidences`. -/
theorem weightedMobiusIncidences_def (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ))
    (w : ℝ × ℝ × ℝ → ℕ)
    [∀ u : ℝ × ℝ × ℝ, DecidablePred fun p : ℝ × ℝ ↦ Real.IsMobiusIncident u p] :
    weightedMobiusIncidences X H w =
      ∑ u ∈ H, ((X ×ˢ X).filter fun p ↦ Real.IsMobiusIncident u p).card * w u := by
  unfold weightedMobiusIncidences
  exact sum_congr rfl fun u _ ↦ by congr 2; ext p; simp

/-- Point-fiber expansion of `Finset.weightedMobiusIncidences` summing over `p ∈ X ×ˢ X`. -/
theorem weightedMobiusIncidences_eq_sum_points (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ))
    (w : ℝ × ℝ × ℝ → ℕ)
    [∀ p : ℝ × ℝ, DecidablePred fun u : ℝ × ℝ × ℝ ↦ Real.IsMobiusIncident u p] :
    weightedMobiusIncidences X H w =
      ∑ p ∈ X ×ˢ X, ∑ u ∈ H.filter fun u ↦ Real.IsMobiusIncident u p, w u := by
  classical
  rw [weightedMobiusIncidences_def]
  have h1 : ∑ u ∈ H, ((X ×ˢ X).filter fun p ↦ Real.IsMobiusIncident u p).card * w u =
      ∑ u ∈ H, ∑ p ∈ X ×ˢ X, if Real.IsMobiusIncident u p then w u else 0 := by
    refine sum_congr rfl fun u _ ↦ ?_
    rw [card_filter, sum_mul]
    exact sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  rw [h1, sum_comm]
  exact sum_congr rfl fun p _ ↦ by rw [sum_filter]

@[simp, grind =]
theorem weightedMobiusIncidences_const_one (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ)) :
    weightedMobiusIncidences X H (fun _ ↦ 1) = mobiusIncidences X H := by
  classical
  rw [weightedMobiusIncidences_def, mobiusIncidences_eq_sum_curves]
  simp

@[simp, grind =]
theorem weightedMobiusIncidences_empty_left (H : Finset (ℝ × ℝ × ℝ)) (w : ℝ × ℝ × ℝ → ℕ) :
    weightedMobiusIncidences ∅ H w = 0 := by
  classical simp [weightedMobiusIncidences_def]

@[simp, grind =]
theorem weightedMobiusIncidences_empty_right (X : Finset ℝ) (w : ℝ × ℝ × ℝ → ℕ) :
    weightedMobiusIncidences X ∅ w = 0 := by
  classical simp [weightedMobiusIncidences_def]

/-- Monotonicity of `Finset.weightedMobiusIncidences` in grids, curve sets, and weights. -/
theorem weightedMobiusIncidences_mono {X₁ X₂ : Finset ℝ} {H₁ H₂ : Finset (ℝ × ℝ × ℝ)}
    {w₁ w₂ : ℝ × ℝ × ℝ → ℕ} (hX : X₁ ⊆ X₂) (hH : H₁ ⊆ H₂) (hw : ∀ u ∈ H₁, w₁ u ≤ w₂ u) :
    weightedMobiusIncidences X₁ H₁ w₁ ≤ weightedMobiusIncidences X₂ H₂ w₂ := by
  classical
  rw [weightedMobiusIncidences_def, weightedMobiusIncidences_def]
  refine (sum_le_sum fun u hu ↦ ?_).trans (sum_le_sum_of_subset hH)
  exact Nat.mul_le_mul (card_le_card (filter_subset_filter _ (product_subset_product hX hX)))
    (hw u hu)

/-- Subadditivity of `Finset.weightedMobiusIncidences` under finite unions of curve families. -/
theorem weightedMobiusIncidences_union_right_le [DecidableEq (ℝ × ℝ × ℝ)]
    (X : Finset ℝ) (H₁ H₂ : Finset (ℝ × ℝ × ℝ)) (w : ℝ × ℝ × ℝ → ℕ) :
    weightedMobiusIncidences X (H₁ ∪ H₂) w ≤
      weightedMobiusIncidences X H₁ w + weightedMobiusIncidences X H₂ w := by
  classical
  rw [weightedMobiusIncidences_def, weightedMobiusIncidences_def, weightedMobiusIncidences_def]
  have h := sum_union_inter (s₁ := H₁) (s₂ := H₂)
    (f := fun u ↦ ((X ×ˢ X).filter fun p ↦ Real.IsMobiusIncident u p).card * w u)
  omega

end IncidenceAPI

/-! ### 2. Unconditional standard Lean axioms $K_{2,3}$-Free Rigidity and Kővári–Sós–Turán
Bound -/

section KovariSosTuran

private lemma mobius_quadratic_coeffs_ne_zero {u v : ℝ × ℝ × ℝ}
    (hv : Real.IsNondegenMobius v) (huv : u ≠ v) :
    u.1 - v.1 ≠ 0 ∨ (u.1 * v.2.2 + u.2.1) - (v.1 * u.2.2 + v.2.1) ≠ 0 ∨
      u.2.1 * v.2.2 - v.2.1 * u.2.2 ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨ha, hb, hc⟩
  have h1 : u.1 = v.1 := sub_eq_zero.mp ha
  have h2 : u.2.1 - v.2.1 = v.1 * (u.2.2 - v.2.2) := by
    rw [h1] at hb; linarith
  have hprod : (v.2.1 - v.1 * v.2.2) * (v.2.2 - u.2.2) = 0 := by
    have hu2 : u.2.1 = v.2.1 + v.1 * (u.2.2 - v.2.2) := by linarith
    have hmul : u.2.1 * v.2.2 = v.2.1 * u.2.2 := sub_eq_zero.mp hc
    rw [hu2] at hmul
    linarith
  rcases mul_eq_zero.mp hprod with hdeg | h3
  · exact hv (sub_eq_zero.mp hdeg)
  · have h3' : u.2.2 = v.2.2 := (sub_eq_zero.mp h3).symm
    have h2' : u.2.1 = v.2.1 := by rw [h3', sub_self, mul_zero] at h2; exact sub_eq_zero.mp h2
    exact huv (Prod.ext h1 (Prod.ext h2' h3'))

private lemma card_roots_quadratic_le_two (S : Finset ℝ) {a b c : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hroot : ∀ x ∈ S, a * x ^ 2 + b * x + c = 0) :
    S.card ≤ 2 := by
  by_contra hlt
  have h2 : 2 < S.card := Nat.lt_of_not_le hlt
  obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp h2
  have hr₁ := hroot x₁ hx₁
  have hr₂ := hroot x₂ hx₂
  have hr₃ := hroot x₃ hx₃
  have hlin12 : a * (x₁ + x₂) + b = 0 := by
    have hdiff : (x₁ - x₂) * (a * (x₁ + x₂) + b) = 0 := by
      calc (x₁ - x₂) * (a * (x₁ + x₂) + b)
          = (a * x₁ ^ 2 + b * x₁ + c) - (a * x₂ ^ 2 + b * x₂ + c) := by ring
        _ = 0 := by rw [hr₁, hr₂, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h12)
  have hlin13 : a * (x₁ + x₃) + b = 0 := by
    have hdiff : (x₁ - x₃) * (a * (x₁ + x₃) + b) = 0 := by
      calc (x₁ - x₃) * (a * (x₁ + x₃) + b)
          = (a * x₁ ^ 2 + b * x₁ + c) - (a * x₃ ^ 2 + b * x₃ + c) := by ring
        _ = 0 := by rw [hr₁, hr₃, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h13)
  have ha0 : a = 0 := by
    have hdiff : a * (x₂ - x₃) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr h23)
  have hb0 : b = 0 := by rw [ha0, zero_mul, zero_add] at hlin12; exact hlin12
  have hc0 : c = 0 := by rw [ha0, hb0, zero_mul, zero_mul, zero_add, zero_add] at hr₁; exact hr₁
  rcases hne with h | h | h <;> contradiction

/-- **$K_{2,3}$-free rigidity of nondegenerate Möbius transformations**: any two distinct
nondegenerate Möbius transformations `u ≠ v` share at most $2$ incident points in `X ×ˢ X`. -/
theorem card_filter_mobiusIncident_pair_le_two {u v : ℝ × ℝ × ℝ}
    (hu : Real.IsNondegenMobius u) (hv : Real.IsNondegenMobius v) (huv : u ≠ v)
    (X : Finset ℝ) [DecidablePred fun p : ℝ × ℝ ↦
      Real.IsMobiusIncident u p ∧ Real.IsMobiusIncident v p] :
    ((X ×ˢ X).filter fun p ↦
      Real.IsMobiusIncident u p ∧ Real.IsMobiusIncident v p).card ≤ 2 := by
  classical
  set S := (X ×ˢ X).filter fun p ↦ Real.IsMobiusIncident u p ∧ Real.IsMobiusIncident v p
  set a := u.1 - v.1
  set b := (u.1 * v.2.2 + u.2.1) - (v.1 * u.2.2 + v.2.1)
  set c := u.2.1 * v.2.2 - v.2.1 * u.2.2
  have hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := by
    intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hfst
    dsimp only at hfst
    subst hfst
    have hu₁ := (Real.isMobiusIncident_iff_div hu (x₁, y₁)).mp
      (mem_filter.mp (mem_coe.mp h₁)).2.1
    have hu₂ := (Real.isMobiusIncident_iff_div hu (x₁, y₂)).mp
      (mem_filter.mp (mem_coe.mp h₂)).2.1
    exact Prod.ext rfl (hu₁.2.trans hu₂.2.symm)
  have hroots : ∀ x ∈ S.image Prod.fst, a * x ^ 2 + b * x + c = 0 := by
    intro x hx
    obtain ⟨⟨x', y⟩, hp, rfl⟩ := mem_image.mp hx
    have hp' := (mem_filter.mp hp).2
    have hdu := (Real.isMobiusIncident_iff_div hu (x', y)).mp hp'.1
    have hdv := (Real.isMobiusIncident_iff_div hv (x', y)).mp hp'.2
    have hcross : (u.1 * x' + u.2.1) * (x' + v.2.2) = (v.1 * x' + v.2.1) * (x' + u.2.2) := by
      have hdiv : (u.1 * x' + u.2.1) / (x' + u.2.2) = (v.1 * x' + v.2.1) / (x' + v.2.2) :=
        hdu.2.symm.trans hdv.2
      exact (div_eq_div_iff hdu.1 hdv.1).mp hdiv
    dsimp only [a, b, c]
    linarith
  rw [← card_image_of_injOn hinj]
  exact card_roots_quadratic_le_two (S.image Prod.fst)
    (mobius_quadratic_coeffs_ne_zero hv huv) hroots

/-- **Unconditional (under standard Lean axioms) Kővári–Sós–Turán bound for Möbius incidences**: for
every finite
`X : Finset ℝ` and finite nondegenerate `H : Finset (ℝ × ℝ × ℝ)`,
$I(X \times X, H) \le \sqrt{2} |X| |H| + |X|^2$. -/
theorem mobiusIncidences_le_kst (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ))
    (hH : ∀ u ∈ H, Real.IsNondegenMobius u) :
    (mobiusIncidences X H : ℝ) ≤
      Real.sqrt 2 * (#X : ℝ) * (#H : ℝ) + (#X : ℝ) ^ 2 := by
  classical
  let d : ℝ × ℝ → ℕ := fun p ↦ (H.filter fun u ↦ Real.IsMobiusIncident u p).card
  have hI_sum : mobiusIncidences X H = ∑ p ∈ X ×ˢ X, d p :=
    mobiusIncidences_eq_sum_points X H
  have hcs : (mobiusIncidences X H) ^ 2 ≤ X.card ^ 2 * ∑ p ∈ X ×ˢ X, d p ^ 2 := by
    rw [hI_sum]
    calc (∑ p ∈ X ×ˢ X, d p) ^ 2
        ≤ (X ×ˢ X).card * ∑ p ∈ X ×ˢ X, d p ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = X.card ^ 2 * ∑ p ∈ X ×ˢ X, d p ^ 2 := by rw [card_product, sq]
  have hsq_split : ∀ p : ℝ × ℝ, d p ^ 2 = d p * (d p - 1) + d p := fun p ↦ by
    cases hdp : d p with
    | zero => simp
    | succ k => simp [sq]; ring
  have hpair_sum : ∑ p ∈ X ×ˢ X, d p * (d p - 1) =
      ∑ uv ∈ H.offDiag, ((X ×ˢ X).filter fun p ↦
        Real.IsMobiusIncident uv.1 p ∧ Real.IsMobiusIncident uv.2 p).card := by
    have hleft : ∀ p : ℝ × ℝ, d p * (d p - 1) =
        (H.offDiag.filter fun uv ↦
          Real.IsMobiusIncident uv.1 p ∧ Real.IsMobiusIncident uv.2 p).card := fun p ↦ by
      have hcard : d p * (d p - 1) =
          ((H.filter fun u ↦ Real.IsMobiusIncident u p).offDiag).card := by
        rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      rw [hcard]
      congr 1
      ext ⟨u, v⟩
      simp only [mem_offDiag, mem_filter]
      tauto
    simp_rw [hleft, card_filter]
    rw [sum_comm]
  have hpair_le : ∑ p ∈ X ×ˢ X, d p * (d p - 1) ≤ 2 * H.card ^ 2 := by
    rw [hpair_sum]
    calc ∑ uv ∈ H.offDiag, ((X ×ˢ X).filter fun p ↦
            Real.IsMobiusIncident uv.1 p ∧ Real.IsMobiusIncident uv.2 p).card
        ≤ ∑ _uv ∈ H.offDiag, 2 := sum_le_sum fun uv huv ↦
          card_filter_mobiusIncident_pair_le_two (hH _ (mem_offDiag.mp huv).1)
            (hH _ (mem_offDiag.mp huv).2.1) (mem_offDiag.mp huv).2.2 X
      _ = H.offDiag.card * 2 := by rw [sum_const, smul_eq_mul]
      _ ≤ H.card ^ 2 * 2 := Nat.mul_le_mul_right 2 (by rw [offDiag_card, sq]; exact Nat.sub_le _ _)
      _ = 2 * H.card ^ 2 := by ring
  have hnat : mobiusIncidences X H ^ 2 ≤
      X.card ^ 2 * (2 * H.card ^ 2 + mobiusIncidences X H) := by
    calc mobiusIncidences X H ^ 2
        ≤ X.card ^ 2 * ∑ p ∈ X ×ˢ X, d p ^ 2 := hcs
      _ = X.card ^ 2 * ∑ p ∈ X ×ˢ X, (d p * (d p - 1) + d p) := by simp_rw [hsq_split]
      _ = X.card ^ 2 * (∑ p ∈ X ×ˢ X, d p * (d p - 1) + mobiusIncidences X H) := by
          rw [sum_add_distrib, ← hI_sum]
      _ ≤ X.card ^ 2 * (2 * H.card ^ 2 + mobiusIncidences X H) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hpair_le _)
  have hreal : (mobiusIncidences X H : ℝ) ^ 2 ≤
      (#X : ℝ) ^ 2 * (2 * (#H : ℝ) ^ 2 + (mobiusIncidences X H : ℝ)) := by
    exact_mod_cast hnat
  by_contra hgt
  push Not at hgt
  set I : ℝ := (mobiusIncidences X H : ℝ)
  set x : ℝ := (#X : ℝ)
  set h : ℝ := (#H : ℝ)
  have hpos1 : Real.sqrt 2 * x * h < I - x ^ 2 := by linarith
  have hpos2 : Real.sqrt 2 * x * h < I := by
    have : 0 ≤ x ^ 2 := sq_nonneg x
    linarith
  have hnn : 0 ≤ Real.sqrt 2 * x * h := by positivity
  have hmul : (Real.sqrt 2 * x * h) * (Real.sqrt 2 * x * h) < I * (I - x ^ 2) :=
    mul_lt_mul'' hpos2 hpos1 hnn hnn
  have hsq2 : (Real.sqrt 2 * x * h) * (Real.sqrt 2 * x * h) = 2 * x ^ 2 * h ^ 2 := by
    calc (Real.sqrt 2 * x * h) * (Real.sqrt 2 * x * h)
        = (Real.sqrt 2) ^ 2 * x ^ 2 * h ^ 2 := by ring
      _ = 2 * x ^ 2 * h ^ 2 := by rw [Real.sq_sqrt zero_le_two]
  linarith

end KovariSosTuran

/-! ### 3. Canonical Sharir–Solomon Predicate and Witnesses -/

section SharirSolomon

/-- Canonical Sharir–Solomon incidence predicate on Möbius transformations over `ℝ`:
`MobiusIncidenceBound C` asserts `0 < C` and that every finite `X : Finset ℝ` and finite
nondegenerate `H : Finset (ℝ × ℝ × ℝ)` satisfy
$$I(X \times X, H) \le C \bigl(|X|^{4/3} |H|^{2/3} + |X|^{12/11} |H|^{9/11} \log(\max(2, |X|))
  + |X|^2 + |H|\bigr).$$ -/
def MobiusIncidenceBound (C : ℝ) : Prop :=
  0 < C ∧ ∀ (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ)),
    (∀ u ∈ H, Real.IsNondegenMobius u) →
    (mobiusIncidences X H : ℝ) ≤ C * (
      (#X : ℝ) ^ ((4 : ℝ) / 3) * (#H : ℝ) ^ ((2 : ℝ) / 3) +
      (#X : ℝ) ^ ((12 : ℝ) / 11) * (#H : ℝ) ^ ((9 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) +
      (#X : ℝ) ^ 2 + (#H : ℝ))

/-- Definitional expansion of `Finset.MobiusIncidenceBound`. -/
theorem mobiusIncidenceBound_def (C : ℝ) :
    MobiusIncidenceBound C ↔
      0 < C ∧ ∀ (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ)),
        (∀ u ∈ H, Real.IsNondegenMobius u) →
        (mobiusIncidences X H : ℝ) ≤ C * (
          (#X : ℝ) ^ ((4 : ℝ) / 3) * (#H : ℝ) ^ ((2 : ℝ) / 3) +
          (#X : ℝ) ^ ((12 : ℝ) / 11) * (#H : ℝ) ^ ((9 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) +
          (#X : ℝ) ^ 2 + (#H : ℝ)) := Iff.rfl

@[simp, grind =]
theorem mobiusIncidenceBound_iff (C : ℝ) :
    MobiusIncidenceBound C ↔
      0 < C ∧ ∀ (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ)),
        (∀ u ∈ H, Real.IsNondegenMobius u) →
        (mobiusIncidences X H : ℝ) ≤ C * (
          (#X : ℝ) ^ ((4 : ℝ) / 3) * (#H : ℝ) ^ ((2 : ℝ) / 3) +
          (#X : ℝ) ^ ((12 : ℝ) / 11) * (#H : ℝ) ^ ((9 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) +
          (#X : ℝ) ^ 2 + (#H : ℝ)) := Iff.rfl

/-- Positivity of the constant `C` under `Finset.MobiusIncidenceBound C`. -/
theorem MobiusIncidenceBound.pos {C : ℝ} (hC : MobiusIncidenceBound C) : 0 < C := hC.1

/-- Unpacks the incidence inequality from `Finset.MobiusIncidenceBound C`. -/
theorem MobiusIncidenceBound.bound {C : ℝ} (hC : MobiusIncidenceBound C)
    (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ)) (hH : ∀ u ∈ H, Real.IsNondegenMobius u) :
    (mobiusIncidences X H : ℝ) ≤ C * (
      (#X : ℝ) ^ ((4 : ℝ) / 3) * (#H : ℝ) ^ ((2 : ℝ) / 3) +
      (#X : ℝ) ^ ((12 : ℝ) / 11) * (#H : ℝ) ^ ((9 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) +
      (#X : ℝ) ^ 2 + (#H : ℝ)) := hC.2 X H hH

/-- Monotonicity of `Finset.MobiusIncidenceBound` in the constant `C`. -/
theorem MobiusIncidenceBound.mono {C₁ C₂ : ℝ} (h₁ : MobiusIncidenceBound C₁) (hle : C₁ ≤ C₂) :
    MobiusIncidenceBound C₂ := by
  refine ⟨lt_of_lt_of_le h₁.pos hle, fun X H hH ↦ ?_⟩
  have hlog : 0 ≤ Real.log (max 2 (#X : ℝ)) :=
    Real.log_nonneg (le_trans one_le_two (le_max_left _ _))
  have hrhs : 0 ≤ (#X : ℝ) ^ ((4 : ℝ) / 3) * (#H : ℝ) ^ ((2 : ℝ) / 3) +
      (#X : ℝ) ^ ((12 : ℝ) / 11) * (#H : ℝ) ^ ((9 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) +
      (#X : ℝ) ^ 2 + (#H : ℝ) := by positivity
  exact (h₁.bound X H hH).trans (mul_le_mul_of_nonneg_right hle hrhs)

/-- Positive non-vacuity witness on the hyperbola $y = 1 / x$ (`u = (0, 1, 0)`):
`X = {1 / 2, 1, 2}` and `H = {(0, 1, 0)}` satisfy `Real.IsNondegenMobius`, achieve
`mobiusIncidences X H = 3`, and satisfy the Sharir–Solomon bound at constant `C = 1`. -/
theorem exists_mobiusIncidences_witness :
    ∃ (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ)),
      X.card = 3 ∧ H.card = 1 ∧ (∀ u ∈ H, Real.IsNondegenMobius u) ∧
        mobiusIncidences X H = 3 ∧
        (mobiusIncidences X H : ℝ) ≤ 1 * (
          (#X : ℝ) ^ ((4 : ℝ) / 3) * (#H : ℝ) ^ ((2 : ℝ) / 3) +
          (#X : ℝ) ^ ((12 : ℝ) / 11) * (#H : ℝ) ^ ((9 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) +
          (#X : ℝ) ^ 2 + (#H : ℝ)) := by
  classical
  let X : Finset ℝ := {1 / 2, 1, 2}
  let u : ℝ × ℝ × ℝ := (0, 1, 0)
  have hX_card : X.card = 3 := by
    rw [card_insert_of_notMem (by norm_num), card_insert_of_notMem (by norm_num), card_singleton]
  have hinc : ((X ×ˢ X).filter fun p ↦ Real.IsMobiusIncident u p).card = 3 := by
    have hfilt : (X ×ˢ X).filter (fun p ↦ Real.IsMobiusIncident u p) =
        {(1 / 2, 2), (1, 1), (2, 1 / 2)} := by
      ext ⟨x, y⟩
      simp only [X, mem_filter, mem_product, mem_insert, mem_singleton, Real.isMobiusIncident_iff,
        u, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, h⟩
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | (norm_num at h; done) | norm_num
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    rw [hfilt, card_insert_of_notMem (by norm_num), card_insert_of_notMem (by norm_num),
      card_singleton]
  refine ⟨X, {u}, hX_card, card_singleton u, fun v hv ↦ ?_, ?_, ?_⟩
  · rw [mem_singleton.mp hv, Real.isNondegenMobius_iff]; norm_num [u]
  · rw [mobiusIncidences_eq_sum_curves, sum_singleton]; exact hinc
  · have hmob : mobiusIncidences X {u} = 3 := by
      rw [mobiusIncidences_eq_sum_curves, sum_singleton]; exact hinc
    rw [hmob, hX_card, card_singleton]
    have hlog : 0 ≤ Real.log (max 2 ((3 : ℕ) : ℝ)) :=
      Real.log_nonneg (le_trans one_le_two (le_max_left _ _))
    have hnn1 : 0 ≤ ((3 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) * ((1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
      positivity
    have hnn2 : 0 ≤ ((3 : ℕ) : ℝ) ^ ((12 : ℝ) / 11) * ((1 : ℕ) : ℝ) ^ ((9 : ℝ) / 11) *
        Real.log (max 2 ((3 : ℕ) : ℝ)) := by positivity
    norm_num at hnn1 hnn2 ⊢
    linarith

/-- Non-tautology witness for `Finset.MobiusIncidenceBound`: any constant `C ≤ 1 / 4` fails
`MobiusIncidenceBound C` on `X = {1}`, `H = {(0, 1, 0)}`. -/
theorem not_mobiusIncidenceBound_of_le {C : ℝ} (hC : C ≤ 1 / 4) : ¬ MobiusIncidenceBound C := by
  intro hB
  have hpos := hB.pos
  have hbound := hB.bound {1} {(0, 1, 0)} (fun v hv ↦ by
    rw [Finset.mem_singleton.mp hv, Real.isNondegenMobius_iff]; norm_num)
  have hinc : mobiusIncidences {1} {(0, 1, 0)} = 1 := by
    classical
    rw [mobiusIncidences_eq_sum_curves, sum_singleton]
    have hfilt : ({1} ×ˢ {1} : Finset (ℝ × ℝ)).filter (fun p ↦ Real.IsMobiusIncident (0, 1, 0) p) =
        {(1, 1)} := by
      ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_singleton, Real.isMobiusIncident_iff]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, _⟩; rfl
      · rintro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; norm_num
    rw [hfilt, card_singleton]
  rw [hinc, card_singleton, card_singleton] at hbound
  have hlog2 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)]
  have hmax2 : max (2 : ℝ) ((1 : ℕ) : ℝ) = 2 := by norm_num
  rw [hmax2] at hbound
  norm_num at hbound
  nlinarith

/-- Sharpness witness for $K_{2,3}$-free rigidity: dropping `Real.IsNondegenMobius` allows two
distinct degenerate Möbius parameters `(0, 0, 0)` and `(1, 0, 0)` to share three points on
`X = {0, 1, 2}`. -/
theorem exists_mobiusIncident_pair_three_without_nondegen :
    ∃ (u v : ℝ × ℝ × ℝ) (X : Finset ℝ) (P : Finset (ℝ × ℝ)),
      P ⊆ X ×ˢ X ∧ 2 < P.card ∧ u ≠ v ∧
        ¬ Real.IsNondegenMobius u ∧ ¬ Real.IsNondegenMobius v ∧
        ∀ p ∈ P, Real.IsMobiusIncident u p ∧ Real.IsMobiusIncident v p := by
  classical
  refine ⟨(0, 0, 0), (1, 0, 0), {0, 1, 2}, {(0, 0), (0, 1), (0, 2)}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> exact mem_product.mpr ⟨by simp, by simp⟩
  · rw [card_insert_of_notMem (by norm_num), card_insert_of_notMem (by norm_num), card_singleton]
    omega
  · intro h; have := congrArg Prod.fst h; norm_num at this
  · simp [Real.isNondegenMobius_iff]
  · simp [Real.isNondegenMobius_iff]
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [Real.isMobiusIncident_iff]

/-- Sharpness witness for `Finset.MobiusIncidenceBound`: dropping `Real.IsNondegenMobius` allows
degenerate curves `u_k = (k, 0, 0)` to achieve $I(X \times X, H) \ge |X| |H|$, violating the
Sharir–Solomon bound for every `C > 0`. -/
theorem not_forall_mobiusIncidenceBound_without_nondegen {C : ℝ} (hC : 0 < C) :
    ∃ (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ)),
      (∀ u ∈ H, ¬ Real.IsNondegenMobius u) ∧
      C * (
        (#X : ℝ) ^ ((4 : ℝ) / 3) * (#H : ℝ) ^ ((2 : ℝ) / 3) +
        (#X : ℝ) ^ ((12 : ℝ) / 11) * (#H : ℝ) ^ ((9 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) +
        (#X : ℝ) ^ 2 + (#H : ℝ)) < (mobiusIncidences X H : ℝ) := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (4 * C))
  have hn2 : (2 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn4C : 4 * C < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (4 * C * (n : ℝ) ^ 3))
  have hK2 : (2 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
  have hKC : 4 * C * (n : ℝ) ^ 3 < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
  let X : Finset ℝ := (range n).image (fun i : ℕ ↦ (i : ℝ))
  let H : Finset (ℝ × ℝ × ℝ) := (range (K ^ 33)).image (fun k : ℕ ↦ ((k : ℝ), 0, 0))
  have hX_card : X.card = n :=
    card_image_of_injective _ Nat.cast_injective |>.trans (card_range n)
  have hH_card : H.card = K ^ 33 := by
    refine (card_image_of_injective _ ?_).trans (card_range _)
    intro a b hab
    exact Nat.cast_injective (congrArg Prod.fst hab)
  have h0X : (0 : ℝ) ∈ X := mem_image.mpr ⟨0, mem_range.mpr (by
    have : (0 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this), by norm_num⟩
  have hinc_lb : n * K ^ 33 ≤ mobiusIncidences X H := by
    rw [mobiusIncidences_eq_sum_curves]
    have hcurve : ∀ u ∈ H, X.card ≤ ((X ×ˢ X).filter fun p ↦ Real.IsMobiusIncident u p).card := by
      intro u hu
      obtain ⟨k, _, rfl⟩ := mem_image.mp hu
      have hinj : Function.Injective (fun y : ℝ ↦ ((0 : ℝ), y)) := fun y₁ y₂ h ↦
        congrArg Prod.snd h
      rw [← card_image_of_injective X hinj]
      refine card_le_card fun p hp ↦ ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h0X, hy⟩, by simp [Real.isMobiusIncident_iff]⟩
    calc n * K ^ 33 = H.card * X.card := by rw [hX_card, hH_card, mul_comm]
      _ = ∑ _u ∈ H, X.card := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ H, ((X ×ˢ X).filter fun p ↦ Real.IsMobiusIncident u p).card :=
          sum_le_sum hcurve
  refine ⟨X, H, fun u hu ↦ ?_, ?_⟩
  · obtain ⟨k, _, rfl⟩ := mem_image.mp hu
    simp [Real.isNondegenMobius_iff]
  · have hinc_real : (n : ℝ) * (K : ℝ) ^ 33 ≤ (mobiusIncidences X H : ℝ) := by
      exact_mod_cast hinc_lb
    have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    have hmax : max 2 (#X : ℝ) = (n : ℝ) := by rw [hX_card]; exact max_eq_right hn2.le
    have hx43 : (#X : ℝ) ^ ((4 : ℝ) / 3) ≤ (n : ℝ) ^ 2 := by
      rw [hX_card]
      calc (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (n : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) ^ 2 := Real.rpow_two _
    have hx12 : (#X : ℝ) ^ ((12 : ℝ) / 11) ≤ (n : ℝ) ^ 2 := by
      rw [hX_card]
      calc (n : ℝ) ^ ((12 : ℝ) / 11) ≤ (n : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) ^ 2 := Real.rpow_two _
    have hh23 : (#H : ℝ) ^ ((2 : ℝ) / 3) = (K : ℝ) ^ 22 := by
      rw [hH_card, Nat.cast_pow, ← Real.rpow_natCast (K : ℝ) 33, ← Real.rpow_mul hK_pos.le]
      have hexp : ((33 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((22 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    have hh91 : (#H : ℝ) ^ ((9 : ℝ) / 11) = (K : ℝ) ^ 27 := by
      rw [hH_card, Nat.cast_pow, ← Real.rpow_natCast (K : ℝ) 33, ← Real.rpow_mul hK_pos.le]
      have hexp : ((33 : ℕ) : ℝ) * ((9 : ℝ) / 11) = ((27 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    have hlog_le : Real.log (max 2 (#X : ℝ)) ≤ (n : ℝ) := by
      rw [hmax]
      exact (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hlog_nn : 0 ≤ Real.log (max 2 (#X : ℝ)) :=
      Real.log_nonneg (le_trans one_le_two (le_max_left _ _))
    have hK22_le : (K : ℝ) ^ 22 ≤ (K : ℝ) ^ 27 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    have hK1_le : (1 : ℝ) ≤ (K : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    have hK27_33 : (K : ℝ) ^ 27 * (K : ℝ) = (K : ℝ) ^ 28 := by ring
    have hK28_le : (K : ℝ) ^ 28 ≤ (K : ℝ) ^ 33 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    have hK27_pos : (0 : ℝ) < (K : ℝ) ^ 27 := by positivity
    have ht1 : C * ((#X : ℝ) ^ ((4 : ℝ) / 3) * (#H : ℝ) ^ ((2 : ℝ) / 3)) <
        (1 / 4 : ℝ) * (n : ℝ) * (K : ℝ) ^ 33 := by
      calc C * ((#X : ℝ) ^ ((4 : ℝ) / 3) * (#H : ℝ) ^ ((2 : ℝ) / 3))
          ≤ C * ((n : ℝ) ^ 2 * (K : ℝ) ^ 22) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hx43 hh23.le (by positivity) (by positivity)) hC.le
        _ ≤ C * ((n : ℝ) ^ 3 * (K : ℝ) ^ 27) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hK22_le (by positivity) (by positivity))
              hC.le
            nlinarith [hn1]
        _ = (C * (n : ℝ) ^ 3) * (K : ℝ) ^ 27 := by ring
        _ < ((1 / 4 : ℝ) * (K : ℝ)) * (K : ℝ) ^ 27 := by
            exact mul_lt_mul_of_pos_right (by linarith) hK27_pos
        _ = (1 / 4 : ℝ) * (K : ℝ) ^ 28 := by ring
        _ ≤ (1 / 4 : ℝ) * (n : ℝ) * (K : ℝ) ^ 33 := by
            have : (K : ℝ) ^ 28 ≤ (n : ℝ) * (K : ℝ) ^ 33 :=
              calc (K : ℝ) ^ 28 ≤ (K : ℝ) ^ 33 := hK28_le
                _ ≤ (n : ℝ) * (K : ℝ) ^ 33 := le_mul_of_one_le_left (by positivity) hn1
            linarith
    have ht2 : C * ((#X : ℝ) ^ ((12 : ℝ) / 11) * (#H : ℝ) ^ ((9 : ℝ) / 11) *
        Real.log (max 2 (#X : ℝ))) < (1 / 4 : ℝ) * (n : ℝ) * (K : ℝ) ^ 33 := by
      calc C * ((#X : ℝ) ^ ((12 : ℝ) / 11) * (#H : ℝ) ^ ((9 : ℝ) / 11) *
            Real.log (max 2 (#X : ℝ)))
          ≤ C * ((n : ℝ) ^ 2 * (K : ℝ) ^ 27 * (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hx12 hh91.le (by positivity)
              (by positivity)) hlog_le hlog_nn (by positivity)) hC.le
        _ = (C * (n : ℝ) ^ 3) * (K : ℝ) ^ 27 := by ring
        _ < ((1 / 4 : ℝ) * (K : ℝ)) * (K : ℝ) ^ 27 :=
            mul_lt_mul_of_pos_right (by linarith) hK27_pos
        _ = (1 / 4 : ℝ) * (K : ℝ) ^ 28 := by ring
        _ ≤ (1 / 4 : ℝ) * (n : ℝ) * (K : ℝ) ^ 33 := by
            have : (K : ℝ) ^ 28 ≤ (n : ℝ) * (K : ℝ) ^ 33 :=
              calc (K : ℝ) ^ 28 ≤ (K : ℝ) ^ 33 := hK28_le
                _ ≤ (n : ℝ) * (K : ℝ) ^ 33 := le_mul_of_one_le_left (by positivity) hn1
            linarith
    have ht3 : C * (#X : ℝ) ^ 2 < (1 / 4 : ℝ) * (n : ℝ) * (K : ℝ) ^ 33 := by
      rw [hX_card]
      calc C * (n : ℝ) ^ 2 ≤ C * (n : ℝ) ^ 3 := by
            refine mul_le_mul_of_nonneg_left ?_ hC.le; nlinarith [hn1]
        _ < (1 / 4 : ℝ) * (K : ℝ) := by linarith
        _ ≤ (1 / 4 : ℝ) * (n : ℝ) * (K : ℝ) ^ 33 := by
            have hK32 : (1 : ℝ) ≤ (K : ℝ) ^ 32 := one_le_pow₀ (by linarith)
            have hK33 : (K : ℝ) ≤ (n : ℝ) * (K : ℝ) ^ 33 := by
              calc (K : ℝ) = 1 * (K : ℝ) * 1 := by ring
                _ ≤ (n : ℝ) * (K : ℝ) * (K : ℝ) ^ 32 :=
                  mul_le_mul (mul_le_mul hn1 le_rfl (by positivity) (by positivity)) hK32
                    (by norm_num) (by positivity)
                _ = (n : ℝ) * (K : ℝ) ^ 33 := by ring
            linarith
    have ht4 : C * (#H : ℝ) < (1 / 4 : ℝ) * (n : ℝ) * (K : ℝ) ^ 33 := by
      rw [hH_card, Nat.cast_pow]
      have hK33_pos : (0 : ℝ) < (K : ℝ) ^ 33 := by positivity
      calc C * (K : ℝ) ^ 33 < ((1 / 4 : ℝ) * (n : ℝ)) * (K : ℝ) ^ 33 :=
            mul_lt_mul_of_pos_right (by linarith) hK33_pos
        _ = (1 / 4 : ℝ) * (n : ℝ) * (K : ℝ) ^ 33 := by ring
    linarith

end SharirSolomon

/-! ### 4. Mudgal Dyadic Weight-Lifting and Weighted Sharir–Solomon Bound -/

section WeightLifting

private lemma two_pow_floor_logb_bounds_one {T : ℝ} (hT : 1 ≤ T) :
    let j₀ := Nat.floor (Real.logb 2 T)
    (2 : ℝ) ^ j₀ ≤ T ∧ T < 2 * (2 : ℝ) ^ j₀ := by
  intro j₀
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hj_le : (j₀ : ℝ) ≤ Real.logb 2 T := Nat.floor_le (Real.logb_nonneg one_lt_two hT)
  have hj_lt : Real.logb 2 T < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2_ne : (2 : ℝ) ≠ 1 := by norm_num
  refine ⟨?_, ?_⟩
  · calc (2 : ℝ) ^ j₀ = (2 : ℝ) ^ (j₀ : ℝ) := (Real.rpow_natCast 2 j₀).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 T := Real.rpow_le_rpow_of_exponent_le one_le_two hj_le
      _ = T := Real.rpow_logb zero_lt_two h2_ne hT_pos
  · calc T = (2 : ℝ) ^ Real.logb 2 T := (Real.rpow_logb zero_lt_two h2_ne hT_pos).symm
      _ < (2 : ℝ) ^ ((j₀ : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hj_lt
      _ = 2 * (2 : ℝ) ^ j₀ := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_natCast, mul_comm]

private lemma sum_geom_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ range m, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrn : 0 ≤ r ^ m := pow_nonneg hr0 m
  calc (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
    _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith) h1r.le

/-- **General dyadic-shell weight-lifting lemma**: for any exponent
$\alpha \in (1/2, 1)$, finite set `H : Finset ι`, integer weights `w : ι → ℕ`, and cutoff `J : ℕ`,
partitioning $\{u \in H : w(u) > 0\}$ into dyadic shells
$H_j = \{u \in H : 2^j \le w(u) < 2^{j+1}\}$ gives
$$\sum_{j=0}^J 2^{j+1} |H_j|^\alpha \le
  \left(\frac{2}{1 - 2^{-(1-\alpha)}} + \frac{2}{1 - 2^{-(2\alpha - 1)}}\right)
  W_2^{1-\alpha} W_1^{2\alpha - 1},$$
where $W_1 = \sum_{u \in H} w(u)$ and $W_2 = \sum_{u \in H} w(u)^2$. -/
theorem sum_dyadicShell_rpow_le {ι : Type*} (H : Finset ι) (w : ι → ℕ) {α : ℝ}
    (hα₁ : (1 : ℝ) / 2 < α) (hα₂ : α < 1) (J : ℕ) :
    ∑ j ∈ range (J + 1),
        (2 : ℝ) ^ (j + 1) * (#(H.filter fun u ↦ 2 ^ j ≤ w u ∧ w u < 2 ^ (j + 1)) : ℝ) ^ α ≤
      (2 / (1 - (2 : ℝ) ^ (-(1 - α))) + 2 / (1 - (2 : ℝ) ^ (-(2 * α - 1)))) *
        (∑ u ∈ H, (w u : ℝ) ^ 2) ^ (1 - α) * (∑ u ∈ H, (w u : ℝ)) ^ (2 * α - 1) := by
  let shell : ℕ → Finset ι := fun j ↦ H.filter fun u ↦ 2 ^ j ≤ w u ∧ w u < 2 ^ (j + 1)
  have hα_pos : 0 < α := by linarith
  have hc₁ : 0 < 1 - α := sub_pos.mpr hα₂
  have hc₂ : 0 < 2 * α - 1 := by linarith
  have hr₁_lt : (2 : ℝ) ^ (-(1 - α)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc₁)
  have hr₂_lt : (2 : ℝ) ^ (-(2 * α - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc₂)
  set W₁ : ℝ := ∑ u ∈ H, (w u : ℝ)
  set W₂ : ℝ := ∑ u ∈ H, (w u : ℝ) ^ 2
  by_cases hW₁ : W₁ = 0
  · have hw0 : ∀ u ∈ H, w u = 0 := fun u hu ↦ by
      have hnonneg : ∀ x ∈ H, 0 ≤ (w x : ℝ) := fun x _ ↦ Nat.cast_nonneg _
      exact Nat.cast_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnonneg).mp hW₁ u hu)
    have hLHS : ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α = 0 := by
      refine sum_eq_zero fun j _ ↦ ?_
      have hemp : shell j = ∅ := by
        ext u
        simp only [shell, mem_filter, notMem_empty, iff_false, not_and]
        intro hu hlo
        have hpos : 0 < w u := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hlo
        exfalso; exact hpos.ne' (hw0 u hu)
      rw [hemp, card_empty, Nat.cast_zero, Real.zero_rpow hα_pos.ne', mul_zero]
    rw [hLHS]
    have h1 : 0 ≤ 2 / (1 - (2 : ℝ) ^ (-(1 - α))) + 2 / (1 - (2 : ℝ) ^ (-(2 * α - 1))) := by
      have : 0 < 1 - (2 : ℝ) ^ (-(1 - α)) := sub_pos.mpr hr₁_lt
      have : 0 < 1 - (2 : ℝ) ^ (-(2 * α - 1)) := sub_pos.mpr hr₂_lt
      positivity
    positivity
  · have hW₁_pos : 0 < W₁ :=
      lt_of_le_of_ne (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Ne.symm hW₁)
    have hW₁_le_W₂ : W₁ ≤ W₂ := by
      refine sum_le_sum fun u _ ↦ ?_
      exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) (w u))
    have hW₂_pos : 0 < W₂ := lt_of_lt_of_le hW₁_pos hW₁_le_W₂
    set T : ℝ := W₂ / W₁
    have h1_le_T : 1 ≤ T := (one_le_div hW₁_pos).mpr hW₁_le_W₂
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one h1_le_T
    set j₀ : ℕ := Nat.floor (Real.logb 2 T)
    obtain ⟨hj₀_lo, hj₀_hi⟩ := two_pow_floor_logb_bounds_one h1_le_T
    have hshell_W₁ : ∀ j : ℕ, (#(shell j) : ℝ) ≤ W₁ / (2 : ℝ) ^ j := fun j ↦ by
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      refine (le_div_iff₀ h2j_pos).mpr ?_
      calc (#(shell j) : ℝ) * (2 : ℝ) ^ j = ∑ _u ∈ shell j, (2 : ℝ) ^ j := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ shell j, (w u : ℝ) := sum_le_sum fun u hu ↦ by
            exact_mod_cast (mem_filter.mp hu).2.1
        _ ≤ W₁ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ ↦ Nat.cast_nonneg _
    have hshell_W₂ : ∀ j : ℕ, (#(shell j) : ℝ) ≤ W₂ / (2 : ℝ) ^ (2 * j) := fun j ↦ by
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * j) := by positivity
      refine (le_div_iff₀ h2j_pos).mpr ?_
      calc (#(shell j) : ℝ) * (2 : ℝ) ^ (2 * j) = ∑ _u ∈ shell j, ((2 : ℝ) ^ j) ^ 2 := by
            rw [sum_const, nsmul_eq_mul, ← pow_mul, mul_comm j 2]
        _ ≤ ∑ u ∈ shell j, (w u : ℝ) ^ 2 := sum_le_sum fun u hu ↦ by
            have hle : ((2 ^ j : ℕ) : ℝ) ≤ (w u : ℝ) := by
              exact_mod_cast (mem_filter.mp hu).2.1
            push_cast at hle
            exact pow_le_pow_left₀ (by positivity) hle 2
        _ ≤ W₂ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ ↦ sq_nonneg _
    have hterm_lo : ∀ j : ℕ, (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α ≤
        2 * W₁ ^ α * ((2 : ℝ) ^ (1 - α)) ^ j := fun j ↦ by
      have hpow : (2 : ℝ) ^ (j + 1) * (W₁ / (2 : ℝ) ^ j) ^ α =
          2 * W₁ ^ α * ((2 : ℝ) ^ (1 - α)) ^ j := by
        rw [Real.div_rpow hW₁_pos.le (by positivity), pow_succ', ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul zero_le_two]
        have hdiv : (2 : ℝ) ^ (j : ℝ) / (2 : ℝ) ^ ((j : ℝ) * α) =
            (2 : ℝ) ^ ((1 - α) * (j : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]
          congr 1; ring
        calc 2 * (2 : ℝ) ^ (j : ℝ) * (W₁ ^ α / (2 : ℝ) ^ ((j : ℝ) * α))
            = 2 * W₁ ^ α * ((2 : ℝ) ^ (j : ℝ) / (2 : ℝ) ^ ((j : ℝ) * α)) := by ring
          _ = 2 * W₁ ^ α * (2 : ℝ) ^ ((1 - α) * (j : ℝ)) := by rw [hdiv]
          _ = 2 * W₁ ^ α * ((2 : ℝ) ^ (1 - α)) ^ j := by
              rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
      calc (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α
          ≤ (2 : ℝ) ^ (j + 1) * (W₁ / (2 : ℝ) ^ j) ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (hshell_W₁ j) hα_pos.le) (by positivity)
        _ = 2 * W₁ ^ α * ((2 : ℝ) ^ (1 - α)) ^ j := hpow
    have hterm_hi : ∀ j : ℕ, (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α ≤
        2 * W₂ ^ α * ((2 : ℝ) ^ (-(2 * α - 1))) ^ j := fun j ↦ by
      have hpow : (2 : ℝ) ^ (j + 1) * (W₂ / (2 : ℝ) ^ (2 * j)) ^ α =
          2 * W₂ ^ α * ((2 : ℝ) ^ (-(2 * α - 1))) ^ j := by
        rw [Real.div_rpow hW₂_pos.le (by positivity), pow_succ',
          ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast (2 : ℝ) (2 * j),
          ← Real.rpow_mul zero_le_two]
        have hdiv : (2 : ℝ) ^ (j : ℝ) / (2 : ℝ) ^ (((2 * j : ℕ) : ℝ) * α) =
            (2 : ℝ) ^ (-(2 * α - 1) * (j : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]
          congr 1; push_cast; ring
        calc 2 * (2 : ℝ) ^ (j : ℝ) * (W₂ ^ α / (2 : ℝ) ^ (((2 * j : ℕ) : ℝ) * α))
            = 2 * W₂ ^ α * ((2 : ℝ) ^ (j : ℝ) / (2 : ℝ) ^ (((2 * j : ℕ) : ℝ) * α)) := by ring
          _ = 2 * W₂ ^ α * (2 : ℝ) ^ (-(2 * α - 1) * (j : ℝ)) := by rw [hdiv]
          _ = 2 * W₂ ^ α * ((2 : ℝ) ^ (-(2 * α - 1))) ^ j := by
              rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
      calc (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α
          ≤ (2 : ℝ) ^ (j + 1) * (W₂ / (2 : ℝ) ^ (2 * j)) ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (hshell_W₂ j) hα_pos.le) (by positivity)
        _ = 2 * W₂ ^ α * ((2 : ℝ) ^ (-(2 * α - 1))) ^ j := hpow
    have hsplit := sum_filter_add_sum_filter_not (range (J + 1)) (fun j ↦ j ≤ j₀)
      (fun j ↦ (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α)
    have hS_lo : ∑ j ∈ (range (J + 1)).filter (fun j ↦ j ≤ j₀),
          (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α ≤
        (2 / (1 - (2 : ℝ) ^ (-(1 - α)))) * W₂ ^ (1 - α) * W₁ ^ (2 * α - 1) := by
      have hsub : (range (J + 1)).filter (fun j ↦ j ≤ j₀) ⊆ range (j₀ + 1) := fun j hj ↦
        mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
      have hsum_le : ∑ j ∈ (range (J + 1)).filter (fun j ↦ j ≤ j₀),
            (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α ≤
          ∑ j ∈ range (j₀ + 1), 2 * W₁ ^ α * ((2 : ℝ) ^ (1 - α)) ^ j := by
        calc ∑ j ∈ (range (J + 1)).filter (fun j ↦ j ≤ j₀),
              (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α
            ≤ ∑ j ∈ (range (J + 1)).filter (fun j ↦ j ≤ j₀),
                2 * W₁ ^ α * ((2 : ℝ) ^ (1 - α)) ^ j := sum_le_sum fun j _ ↦ hterm_lo j
          _ ≤ ∑ j ∈ range (j₀ + 1), 2 * W₁ ^ α * ((2 : ℝ) ^ (1 - α)) ^ j :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      have hgeom : ∑ j ∈ range (j₀ + 1), ((2 : ℝ) ^ (1 - α)) ^ j =
          ((2 : ℝ) ^ (1 - α)) ^ j₀ * ∑ k ∈ range (j₀ + 1), ((2 : ℝ) ^ (-(1 - α))) ^ k := by
        rw [← sum_range_reflect (fun j ↦ ((2 : ℝ) ^ (1 - α)) ^ j) (j₀ + 1), mul_sum]
        refine sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ j₀ := Nat.lt_succ_iff.mp (mem_range.mp hk)
        simp only [Nat.add_sub_cancel]
        rw [Real.rpow_neg zero_le_two, inv_pow, ← pow_sub₀ _ (by positivity) hk_le]
      have hT1 : ((2 : ℝ) ^ (1 - α)) ^ j₀ ≤ T ^ (1 - α) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - α)) j₀, ← Real.rpow_mul zero_le_two,
          mul_comm (1 - α) _, Real.rpow_mul zero_le_two, Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) hj₀_lo hc₁.le
      have hWT : W₁ ^ α * T ^ (1 - α) = W₂ ^ (1 - α) * W₁ ^ (2 * α - 1) := by
        dsimp only [T]
        rw [Real.div_rpow hW₂_pos.le hW₁_pos.le, div_eq_mul_inv, ← Real.rpow_neg hW₁_pos.le]
        have hW : W₁ ^ α * W₁ ^ (-(1 - α)) = W₁ ^ (2 * α - 1) := by
          rw [← Real.rpow_add hW₁_pos]; congr 1; ring
        calc W₁ ^ α * (W₂ ^ (1 - α) * W₁ ^ (-(1 - α)))
            = W₂ ^ (1 - α) * (W₁ ^ α * W₁ ^ (-(1 - α))) := by ring
          _ = W₂ ^ (1 - α) * W₁ ^ (2 * α - 1) := by rw [hW]
      calc ∑ j ∈ (range (J + 1)).filter (fun j ↦ j ≤ j₀),
            (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α
          ≤ 2 * W₁ ^ α * ∑ j ∈ range (j₀ + 1), ((2 : ℝ) ^ (1 - α)) ^ j := by
            rw [mul_sum]; exact hsum_le
        _ = 2 * W₁ ^ α * (((2 : ℝ) ^ (1 - α)) ^ j₀ *
              ∑ k ∈ range (j₀ + 1), ((2 : ℝ) ^ (-(1 - α))) ^ k) := by rw [hgeom]
        _ ≤ 2 * W₁ ^ α * (T ^ (1 - α) * (1 / (1 - (2 : ℝ) ^ (-(1 - α))))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hT1
              (sum_geom_le_inv_one_sub (by positivity) hr₁_lt _) (by positivity)
              (by positivity)) (by positivity)
        _ = (2 / (1 - (2 : ℝ) ^ (-(1 - α)))) * (W₁ ^ α * T ^ (1 - α)) := by ring
        _ = (2 / (1 - (2 : ℝ) ^ (-(1 - α)))) * W₂ ^ (1 - α) * W₁ ^ (2 * α - 1) := by
            rw [hWT, mul_assoc]
    have hS_hi : ∑ j ∈ (range (J + 1)).filter (fun j ↦ ¬ j ≤ j₀),
          (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α ≤
        (2 / (1 - (2 : ℝ) ^ (-(2 * α - 1)))) * W₂ ^ (1 - α) * W₁ ^ (2 * α - 1) := by
      have hsub : (range (J + 1)).filter (fun j ↦ ¬ j ≤ j₀) ⊆
          (range (J + 1)).image (fun k ↦ j₀ + 1 + k) := by
        intro j hj
        rcases mem_filter.mp hj with ⟨hjR, hjn⟩
        have hgt : j₀ < j := not_le.mp hjn
        have hlt : j < J + 1 := mem_range.mp hjR
        exact mem_image.mpr ⟨j - (j₀ + 1), mem_range.mpr (by omega), by omega⟩
      have hsum_le : ∑ j ∈ (range (J + 1)).filter (fun j ↦ ¬ j ≤ j₀),
            (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α ≤
          ∑ k ∈ range (J + 1), 2 * W₂ ^ α * ((2 : ℝ) ^ (-(2 * α - 1))) ^ (j₀ + 1 + k) := by
        calc ∑ j ∈ (range (J + 1)).filter (fun j ↦ ¬ j ≤ j₀),
              (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α
            ≤ ∑ j ∈ (range (J + 1)).filter (fun j ↦ ¬ j ≤ j₀),
                2 * W₂ ^ α * ((2 : ℝ) ^ (-(2 * α - 1))) ^ j :=
              sum_le_sum fun j _ ↦ hterm_hi j
          _ ≤ ∑ j ∈ (range (J + 1)).image (fun k ↦ j₀ + 1 + k),
                2 * W₂ ^ α * ((2 : ℝ) ^ (-(2 * α - 1))) ^ j :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ = ∑ k ∈ range (J + 1), 2 * W₂ ^ α * ((2 : ℝ) ^ (-(2 * α - 1))) ^ (j₀ + 1 + k) := by
              rw [sum_image fun _ _ _ _ h ↦ by omega]
      have hT2 : ((2 : ℝ) ^ (-(2 * α - 1))) ^ (j₀ + 1) ≤ T ^ (-(2 * α - 1)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(2 * α - 1))) (j₀ + 1),
          ← Real.rpow_mul zero_le_two, mul_comm (-(2 * α - 1)) _,
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
        have hTle : T ≤ (2 : ℝ) ^ (j₀ + 1) := by rw [pow_succ']; exact hj₀_hi.le
        exact Real.rpow_le_rpow_of_nonpos hT_pos hTle (neg_nonpos.mpr hc₂.le)
      have hWT : W₂ ^ α * T ^ (-(2 * α - 1)) = W₂ ^ (1 - α) * W₁ ^ (2 * α - 1) := by
        dsimp only [T]
        rw [Real.div_rpow hW₂_pos.le hW₁_pos.le, div_eq_mul_inv, ← Real.rpow_neg hW₁_pos.le,
          neg_neg]
        have hW : W₂ ^ α * W₂ ^ (-(2 * α - 1)) = W₂ ^ (1 - α) := by
          rw [← Real.rpow_add hW₂_pos]; congr 1; ring
        calc W₂ ^ α * (W₂ ^ (-(2 * α - 1)) * W₁ ^ (2 * α - 1))
            = (W₂ ^ α * W₂ ^ (-(2 * α - 1))) * W₁ ^ (2 * α - 1) := by ring
          _ = W₂ ^ (1 - α) * W₁ ^ (2 * α - 1) := by rw [hW]
      have hfact : ∑ k ∈ range (J + 1), 2 * W₂ ^ α * ((2 : ℝ) ^ (-(2 * α - 1))) ^ (j₀ + 1 + k) =
          2 * W₂ ^ α * (((2 : ℝ) ^ (-(2 * α - 1))) ^ (j₀ + 1) *
            ∑ k ∈ range (J + 1), ((2 : ℝ) ^ (-(2 * α - 1))) ^ k) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [pow_add, mul_assoc]
      calc ∑ j ∈ (range (J + 1)).filter (fun j ↦ ¬ j ≤ j₀),
            (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ α
          ≤ 2 * W₂ ^ α * (((2 : ℝ) ^ (-(2 * α - 1))) ^ (j₀ + 1) *
              ∑ k ∈ range (J + 1), ((2 : ℝ) ^ (-(2 * α - 1))) ^ k) := hsum_le.trans_eq hfact
        _ ≤ 2 * W₂ ^ α * (T ^ (-(2 * α - 1)) * (1 / (1 - (2 : ℝ) ^ (-(2 * α - 1))))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hT2
              (sum_geom_le_inv_one_sub (by positivity) hr₂_lt _) (by positivity)
              (by positivity)) (by positivity)
        _ = (2 / (1 - (2 : ℝ) ^ (-(2 * α - 1)))) * (W₂ ^ α * T ^ (-(2 * α - 1))) := by ring
        _ = (2 / (1 - (2 : ℝ) ^ (-(2 * α - 1)))) * W₂ ^ (1 - α) * W₁ ^ (2 * α - 1) := by
            rw [hWT, mul_assoc]
    linarith

private lemma rpow_neg_one_third_lt : (2 : ℝ) ^ (-((1 : ℝ) / 3)) < 4 / 5 := by
  have h : ((2 : ℝ) ^ (-((1 : ℝ) / 3))) ^ (3 : ℕ) < (4 / 5 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((1 : ℝ) / 3))) 3, ← Real.rpow_mul zero_le_two]
    norm_num [Real.rpow_neg]
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) h

private lemma rpow_neg_two_elevenths_lt : (2 : ℝ) ^ (-((2 : ℝ) / 11)) < 8 / 9 := by
  have h : ((2 : ℝ) ^ (-((2 : ℝ) / 11))) ^ (11 : ℕ) < (8 / 9 : ℝ) ^ (11 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((2 : ℝ) / 11))) 11, ← Real.rpow_mul zero_le_two]
    norm_num [Real.rpow_neg]
  exact lt_of_pow_lt_pow_left₀ 11 (by norm_num) h

private lemma rpow_neg_seven_elevenths_lt : (2 : ℝ) ^ (-((7 : ℝ) / 11)) < 2 / 3 := by
  have h : ((2 : ℝ) ^ (-((7 : ℝ) / 11))) ^ (11 : ℕ) < (2 / 3 : ℝ) ^ (11 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((7 : ℝ) / 11))) 11, ← Real.rpow_mul zero_le_two]
    norm_num [Real.rpow_neg]
  exact lt_of_pow_lt_pow_left₀ 11 (by norm_num) h

/-- **Weighted Sharir–Solomon Möbius incidence bound (Mudgal dyadic weight-lifting)**:
for any constant `C` satisfying `Finset.MobiusIncidenceBound C`, any finite `X : Finset ℝ`, any
finite nondegenerate `H : Finset (ℝ × ℝ × ℝ)`, and any weight `w : ℝ × ℝ × ℝ → ℕ`,
$$\sum_{u \in H} |\{p \in X \times X : p \text{ incident to } u\}|\, w(u) \le
  24 C \Bigl(|X|^{4/3} W_2^{1/3} W_1^{1/3}
    + |X|^{12/11} W_2^{2/11} W_1^{7/11} \log(\max(2, |X|))
    + \Bigl(\sup_{u \in H} w(u)\Bigr) |X|^2 + W_1\Bigr),$$
where $W_1 = \sum_{u \in H} w(u)$ and $W_2 = \sum_{u \in H} w(u)^2$. -/
theorem weightedMobiusIncidences_le_of_mobiusIncidenceBound {C : ℝ}
    (hB : MobiusIncidenceBound C) (X : Finset ℝ) (H : Finset (ℝ × ℝ × ℝ))
    (hH : ∀ u ∈ H, Real.IsNondegenMobius u) (w : ℝ × ℝ × ℝ → ℕ) :
    (weightedMobiusIncidences X H w : ℝ) ≤
      (24 * C) * (
        (#X : ℝ) ^ ((4 : ℝ) / 3) *
          (∑ u ∈ H, (w u : ℝ) ^ 2) ^ ((1 : ℝ) / 3) * (∑ u ∈ H, (w u : ℝ)) ^ ((1 : ℝ) / 3) +
        (#X : ℝ) ^ ((12 : ℝ) / 11) *
          (∑ u ∈ H, (w u : ℝ) ^ 2) ^ ((2 : ℝ) / 11) * (∑ u ∈ H, (w u : ℝ)) ^ ((7 : ℝ) / 11) *
          Real.log (max 2 (#X : ℝ)) +
        ((H.sup w : ℕ) : ℝ) * (#X : ℝ) ^ 2 + (∑ u ∈ H, (w u : ℝ))) := by
  classical
  have hC := hB.pos
  set W₁ : ℝ := ∑ u ∈ H, (w u : ℝ)
  set W₂ : ℝ := ∑ u ∈ H, (w u : ℝ) ^ 2
  set Hpos : Finset (ℝ × ℝ × ℝ) := H.filter fun u ↦ 0 < w u
  have hlog_nn : 0 ≤ Real.log (max 2 (#X : ℝ)) :=
    Real.log_nonneg (le_trans one_le_two (le_max_left _ _))
  by_cases hHpos : Hpos = ∅
  · have hw0 : ∀ u ∈ H, w u = 0 := fun u hu ↦ by
      by_contra hne
      have hmem : u ∈ Hpos := mem_filter.mpr ⟨hu, Nat.pos_of_ne_zero hne⟩
      rw [hHpos] at hmem
      exact notMem_empty u hmem
    have hLHS : weightedMobiusIncidences X H w = 0 := by
      rw [weightedMobiusIncidences_def]
      exact sum_eq_zero fun u hu ↦ by rw [hw0 u hu, mul_zero]
    rw [hLHS, Nat.cast_zero]
    have hW₁_nn : 0 ≤ W₁ := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hW₂_nn : 0 ≤ W₂ := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsup_nn : (0 : ℝ) ≤ ((H.sup w : ℕ) : ℝ) := Nat.cast_nonneg _
    positivity
  · obtain ⟨u₀, hu₀⟩ := ne_empty_iff_nonempty.mp hHpos
    have hu₀_H : u₀ ∈ H := (mem_filter.mp hu₀).1
    have hw₀_pos : 0 < w u₀ := (mem_filter.mp hu₀).2
    have hsup_pos : 0 < H.sup w := lt_of_lt_of_le hw₀_pos (le_sup hu₀_H)
    set J : ℕ := Nat.log 2 (H.sup w)
    let shell : ℕ → Finset (ℝ × ℝ × ℝ) := fun j ↦
      H.filter fun u ↦ 2 ^ j ≤ w u ∧ w u < 2 ^ (j + 1)
    have hdisj : (range (J + 1) : Set ℕ).PairwiseDisjoint shell := by
      intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro u hui huj
      have hi := (mem_filter.mp hui).2
      have hj := (mem_filter.mp huj).2
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hlt
        omega
      · have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hlt
        omega
    have hpart : (range (J + 1)).biUnion shell = Hpos := by
      ext u
      simp only [mem_biUnion, mem_range, mem_filter, shell, Hpos]
      constructor
      · rintro ⟨j, _, huH, hlo, _⟩
        exact ⟨huH, lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hlo⟩
      · rintro ⟨huH, hwu⟩
        refine ⟨Nat.log 2 (w u), Nat.lt_succ_of_le ?_, huH,
          Nat.pow_log_le_self 2 hwu.ne', Nat.lt_pow_succ_log_self one_lt_two (w u)⟩
        exact Nat.log_mono_right (le_sup huH)
    have hW_split : weightedMobiusIncidences X H w = weightedMobiusIncidences X Hpos w := by
      rw [weightedMobiusIncidences_def, weightedMobiusIncidences_def,
        ← sum_filter_add_sum_filter_not H (fun u ↦ 0 < w u)]
      have hzero : ∑ u ∈ H.filter (fun u ↦ ¬ 0 < w u),
          ((X ×ˢ X).filter fun p ↦ Real.IsMobiusIncident u p).card * w u = 0 := by
        refine sum_eq_zero fun u hu ↦ ?_
        have hwu : w u = 0 := Nat.eq_zero_of_not_pos (mem_filter.mp hu).2
        rw [hwu, mul_zero]
      rw [hzero, add_zero]
    have hnat_le : weightedMobiusIncidences X H w ≤
        ∑ j ∈ range (J + 1), 2 ^ (j + 1) * mobiusIncidences X (shell j) := by
      rw [hW_split, weightedMobiusIncidences_def, ← hpart, sum_biUnion hdisj]
      refine sum_le_sum fun j _ ↦ ?_
      rw [mobiusIncidences_eq_sum_curves, mul_sum]
      refine sum_le_sum fun u hu ↦ ?_
      have hlt : w u < 2 ^ (j + 1) := (mem_filter.mp hu).2.2
      rw [mul_comm (2 ^ (j + 1))]
      exact Nat.mul_le_mul_left _ hlt.le
    have hreal_le : (weightedMobiusIncidences X H w : ℝ) ≤
        ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (mobiusIncidences X (shell j) : ℝ) := by
      exact_mod_cast hnat_le
    have hbound_shells : (weightedMobiusIncidences X H w : ℝ) ≤
        C * (#X : ℝ) ^ ((4 : ℝ) / 3) *
          (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((2 : ℝ) / 3)) +
        C * (#X : ℝ) ^ ((12 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) *
          (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((9 : ℝ) / 11)) +
        C * (#X : ℝ) ^ 2 * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1)) +
        C * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ)) := by
      have hstep : ∀ j ∈ range (J + 1),
          (2 : ℝ) ^ (j + 1) * (mobiusIncidences X (shell j) : ℝ) ≤
            C * (#X : ℝ) ^ ((4 : ℝ) / 3) * ((2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((2 : ℝ) / 3)) +
            C * (#X : ℝ) ^ ((12 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) *
              ((2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((9 : ℝ) / 11)) +
            C * (#X : ℝ) ^ 2 * (2 : ℝ) ^ (j + 1) +
            C * ((2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ)) := fun j _ ↦ by
        have hsub : ∀ u ∈ shell j, Real.IsNondegenMobius u := fun u hu ↦
          hH u (mem_filter.mp hu).1
        have hSj := mul_le_mul_of_nonneg_left (hB.bound X (shell j) hsub)
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1))
        linarith
      calc (weightedMobiusIncidences X H w : ℝ)
          ≤ ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (mobiusIncidences X (shell j) : ℝ) := hreal_le
        _ ≤ ∑ j ∈ range (J + 1), (
              C * (#X : ℝ) ^ ((4 : ℝ) / 3) *
                ((2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((2 : ℝ) / 3)) +
              C * (#X : ℝ) ^ ((12 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) *
                ((2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((9 : ℝ) / 11)) +
              C * (#X : ℝ) ^ 2 * (2 : ℝ) ^ (j + 1) +
              C * ((2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ))) := sum_le_sum hstep
        _ = C * (#X : ℝ) ^ ((4 : ℝ) / 3) *
              (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((2 : ℝ) / 3)) +
            C * (#X : ℝ) ^ ((12 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) *
              (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((9 : ℝ) / 11)) +
            C * (#X : ℝ) ^ 2 * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1)) +
            C * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ)) := by
            simp only [sum_add_distrib, ← mul_sum]
    have hK23 : 2 / (1 - (2 : ℝ) ^ (-(1 - (2 : ℝ) / 3))) +
        2 / (1 - (2 : ℝ) ^ (-(2 * ((2 : ℝ) / 3) - 1))) ≤ 24 := by
      have h1 : (2 : ℝ) ^ (-(1 - (2 : ℝ) / 3)) = (2 : ℝ) ^ (-((1 : ℝ) / 3)) := by norm_num
      have h2 : (2 : ℝ) ^ (-(2 * ((2 : ℝ) / 3) - 1)) = (2 : ℝ) ^ (-((1 : ℝ) / 3)) := by norm_num
      rw [h1, h2]
      have hlt := rpow_neg_one_third_lt
      have hpos : 0 < 1 - (2 : ℝ) ^ (-((1 : ℝ) / 3)) := by linarith
      have hdiv : 2 / (1 - (2 : ℝ) ^ (-((1 : ℝ) / 3))) < 10 := by
        rw [div_lt_iff₀ hpos]; linarith
      linarith
    have hK91 : 2 / (1 - (2 : ℝ) ^ (-(1 - (9 : ℝ) / 11))) +
        2 / (1 - (2 : ℝ) ^ (-(2 * ((9 : ℝ) / 11) - 1))) ≤ 24 := by
      have h1 : (2 : ℝ) ^ (-(1 - (9 : ℝ) / 11)) = (2 : ℝ) ^ (-((2 : ℝ) / 11)) := by norm_num
      have h2 : (2 : ℝ) ^ (-(2 * ((9 : ℝ) / 11) - 1)) = (2 : ℝ) ^ (-((7 : ℝ) / 11)) := by
        norm_num
      rw [h1, h2]
      have hlt₁ := rpow_neg_two_elevenths_lt
      have hlt₂ := rpow_neg_seven_elevenths_lt
      have hpos₁ : 0 < 1 - (2 : ℝ) ^ (-((2 : ℝ) / 11)) := by linarith
      have hpos₂ : 0 < 1 - (2 : ℝ) ^ (-((7 : ℝ) / 11)) := by linarith
      have hdiv₁ : 2 / (1 - (2 : ℝ) ^ (-((2 : ℝ) / 11))) < 18 := by
        rw [div_lt_iff₀ hpos₁]; linarith
      have hdiv₂ : 2 / (1 - (2 : ℝ) ^ (-((7 : ℝ) / 11))) < 6 := by
        rw [div_lt_iff₀ hpos₂]; linarith
      linarith
    have hsum23 : ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((2 : ℝ) / 3) ≤
        24 * W₂ ^ ((1 : ℝ) / 3) * W₁ ^ ((1 : ℝ) / 3) := by
      have hbase := sum_dyadicShell_rpow_le H w (by norm_num : (1 : ℝ) / 2 < 2 / 3)
        (by norm_num : (2 : ℝ) / 3 < 1) J
      have h23a : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
      have h23b : 2 * ((2 : ℝ) / 3) - 1 = 1 / 3 := by norm_num
      rw [h23a, h23b] at hbase
      have hW_nn : 0 ≤ W₂ ^ ((1 : ℝ) / 3) * W₁ ^ ((1 : ℝ) / 3) := by positivity
      calc ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((2 : ℝ) / 3)
          ≤ (2 / (1 - (2 : ℝ) ^ (-(1 - (2 : ℝ) / 3))) +
              2 / (1 - (2 : ℝ) ^ (-(2 * ((2 : ℝ) / 3) - 1)))) *
              (W₂ ^ ((1 : ℝ) / 3) * W₁ ^ ((1 : ℝ) / 3)) := by
            rw [← mul_assoc, h23a, h23b]
            exact hbase
        _ ≤ 24 * (W₂ ^ ((1 : ℝ) / 3) * W₁ ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right hK23 hW_nn
        _ = 24 * W₂ ^ ((1 : ℝ) / 3) * W₁ ^ ((1 : ℝ) / 3) := by ring
    have hsum91 : ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((9 : ℝ) / 11) ≤
        24 * W₂ ^ ((2 : ℝ) / 11) * W₁ ^ ((7 : ℝ) / 11) := by
      have hbase := sum_dyadicShell_rpow_le H w (by norm_num : (1 : ℝ) / 2 < 9 / 11)
        (by norm_num : (9 : ℝ) / 11 < 1) J
      have h91a : (1 : ℝ) - 9 / 11 = 2 / 11 := by norm_num
      have h91b : 2 * ((9 : ℝ) / 11) - 1 = 7 / 11 := by norm_num
      rw [h91a, h91b] at hbase
      have hW_nn : 0 ≤ W₂ ^ ((2 : ℝ) / 11) * W₁ ^ ((7 : ℝ) / 11) := by positivity
      calc ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((9 : ℝ) / 11)
          ≤ (2 / (1 - (2 : ℝ) ^ (-(1 - (9 : ℝ) / 11))) +
              2 / (1 - (2 : ℝ) ^ (-(2 * ((9 : ℝ) / 11) - 1)))) *
              (W₂ ^ ((2 : ℝ) / 11) * W₁ ^ ((7 : ℝ) / 11)) := by
            rw [← mul_assoc, h91a, h91b]
            exact hbase
        _ ≤ 24 * (W₂ ^ ((2 : ℝ) / 11) * W₁ ^ ((7 : ℝ) / 11)) :=
            mul_le_mul_of_nonneg_right hK91 hW_nn
        _ = 24 * W₂ ^ ((2 : ℝ) / 11) * W₁ ^ ((7 : ℝ) / 11) := by ring
    have hsum_pow2 : ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) ≤ 24 * ((H.sup w : ℕ) : ℝ) := by
      have hgeom : ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) = 2 * ((2 : ℝ) ^ (J + 1) - 1) := by
        have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (J + 1)
        have h2p : ∑ i ∈ range (J + 1), (2 : ℝ) ^ (i + 1) =
            (∑ i ∈ range (J + 1), (2 : ℝ) ^ i) * 2 := by
          rw [sum_mul]
          exact sum_congr rfl fun i _ ↦ pow_succ 2 i
        rw [h2p, hg]
        ring
      have hJ_le : (2 : ℝ) ^ J ≤ ((H.sup w : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hsup_pos.ne'
      rw [hgeom, pow_succ]
      linarith [show (0 : ℝ) ≤ ((H.sup w : ℕ) : ℝ) from Nat.cast_nonneg _]
    have hsum_W₁ : ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ≤ 24 * W₁ := by
      have h2W : ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ≤ 2 * W₁ := by
        calc ∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ)
            = ∑ j ∈ range (J + 1), ∑ _u ∈ shell j, 2 * (2 : ℝ) ^ j := by
              refine sum_congr rfl fun j _ ↦ ?_
              rw [sum_const, nsmul_eq_mul, pow_succ']; ring
          _ ≤ ∑ j ∈ range (J + 1), ∑ u ∈ shell j, 2 * (w u : ℝ) := by
              refine sum_le_sum fun j _ ↦ sum_le_sum fun u hu ↦ ?_
              have hlo : ((2 ^ j : ℕ) : ℝ) ≤ (w u : ℝ) := by
                exact_mod_cast (mem_filter.mp hu).2.1
              push_cast at hlo
              linarith
          _ = 2 * ∑ j ∈ range (J + 1), ∑ u ∈ shell j, (w u : ℝ) := by
              rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by rw [← mul_sum]
          _ = 2 * ∑ u ∈ Hpos, (w u : ℝ) := by rw [← sum_biUnion hdisj, hpart]
          _ ≤ 2 * W₁ := mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _)
              zero_le_two
      have hW₁_nn : 0 ≤ W₁ := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith
    have ht1 : C * (#X : ℝ) ^ ((4 : ℝ) / 3) *
        (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((2 : ℝ) / 3)) ≤
        (24 * C) * ((#X : ℝ) ^ ((4 : ℝ) / 3) * W₂ ^ ((1 : ℝ) / 3) * W₁ ^ ((1 : ℝ) / 3)) := by
      calc C * (#X : ℝ) ^ ((4 : ℝ) / 3) *
            (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((2 : ℝ) / 3))
          ≤ C * (#X : ℝ) ^ ((4 : ℝ) / 3) * (24 * W₂ ^ ((1 : ℝ) / 3) * W₁ ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hsum23 (by positivity)
        _ = (24 * C) * ((#X : ℝ) ^ ((4 : ℝ) / 3) * W₂ ^ ((1 : ℝ) / 3) * W₁ ^ ((1 : ℝ) / 3)) := by
            ring
    have ht2 : C * (#X : ℝ) ^ ((12 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) *
        (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((9 : ℝ) / 11)) ≤
        (24 * C) * ((#X : ℝ) ^ ((12 : ℝ) / 11) * W₂ ^ ((2 : ℝ) / 11) * W₁ ^ ((7 : ℝ) / 11) *
          Real.log (max 2 (#X : ℝ))) := by
      calc C * (#X : ℝ) ^ ((12 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) *
            (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ) ^ ((9 : ℝ) / 11))
          ≤ C * (#X : ℝ) ^ ((12 : ℝ) / 11) * Real.log (max 2 (#X : ℝ)) *
              (24 * W₂ ^ ((2 : ℝ) / 11) * W₁ ^ ((7 : ℝ) / 11)) :=
            mul_le_mul_of_nonneg_left hsum91 (by positivity)
        _ = (24 * C) * ((#X : ℝ) ^ ((12 : ℝ) / 11) * W₂ ^ ((2 : ℝ) / 11) * W₁ ^ ((7 : ℝ) / 11) *
              Real.log (max 2 (#X : ℝ))) := by ring
    have ht3 : C * (#X : ℝ) ^ 2 * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1)) ≤
        (24 * C) * (((H.sup w : ℕ) : ℝ) * (#X : ℝ) ^ 2) := by
      calc C * (#X : ℝ) ^ 2 * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1))
          ≤ C * (#X : ℝ) ^ 2 * (24 * ((H.sup w : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_pow2 (by positivity)
        _ = (24 * C) * (((H.sup w : ℕ) : ℝ) * (#X : ℝ) ^ 2) := by ring
    have ht4 : C * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ)) ≤
        (24 * C) * W₁ := by
      calc C * (∑ j ∈ range (J + 1), (2 : ℝ) ^ (j + 1) * (#(shell j) : ℝ))
          ≤ C * (24 * W₁) := mul_le_mul_of_nonneg_left hsum_W₁ hC.le
        _ = (24 * C) * W₁ := by ring
    linarith

end WeightLifting

end Finset

