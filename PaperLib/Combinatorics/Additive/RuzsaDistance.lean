module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.DoublingConst

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ruzsa Distance: Semimetric Axioms, Doubling Bounds, Perturbation, Union, and Product Laws

This module develops the multiplicative and additive Ruzsa distance `Finset.mulRuzsaDist` and
`Finset.addRuzsaDist` on finite subsets of commutative groups (Tao–Vu, Chapter 2), built directly on
top of Mathlib's `DoublingConst` (`σₘ[A]`, `δₘ[A]`, `σ[A]`, `δ[A]`) and `PluenneckeRuzsa`:

1. **Definition and semimetric axioms**: for finite subsets `A, B ⊆ G` of a commutative group,
   `mulRuzsaDist A B := Real.log (#(A / B) / Real.sqrt (#A * #B))` (additively
   `addRuzsaDist A B := Real.log (#(A - B) / Real.sqrt (#A * #B))`). On nonempty sets, Ruzsa
   distance is nonnegative, symmetric, translation-invariant, and satisfies the triangle inequality
   `d(A, C) ≤ d(A, B) + d(B, C)`.
2. **Difference and doubling bounds**: for nonempty `A, B ⊆ G`,
   `(δₘ[A] : ℝ) ≤ Real.exp (2 * mulRuzsaDist A B)`,
   `(σₘ[A] : ℝ) ≤ Real.exp (4 * mulRuzsaDist A B)`, and
   `(σₘ[A] : ℝ) ≤ Real.exp (6 * mulRuzsaDist A B)` (and their additive counterparts).
3. **Sumset perturbation bounds**: for nonempty `A, B, C, D ⊆ G`,
   `d(A, B) - (1 / 2) * log (|C| * |D|) ≤ d(A * C, B * D) ≤ d(A, B) + log |C / D|`.
4. **Union bound and direct-product additivity**: for nonempty finite sets,
   `d(A, B ∪ C) ≤ max (d(A, B)) (d(A, C)) + log 2` and
   `d(A ×ˢ A', B ×ˢ B') = d(A, B) + d(A', B')`.
5. **Witnesses**: explicit witnesses in `ℤ` show `addRuzsaDist {0} {0} = 0` while
   `0 < addRuzsaDist {0, 1} {0, 1}` (demonstrating that Ruzsa distance need not vanish on the
   diagonal).

## Main declarations

* `Finset.mulRuzsaDist`, `Finset.addRuzsaDist`, `Finset.mulRuzsaDist_def`,
  `Finset.addRuzsaDist_def`, `Finset.mulRuzsaDist_self`, `Finset.addRuzsaDist_self`: Ruzsa distance
  and self-distance identity via the difference constant.
* `Finset.mulRuzsaDist_nonneg`, `Finset.addRuzsaDist_nonneg`, `Finset.mulRuzsaDist_comm`,
  `Finset.addRuzsaDist_comm`, `Finset.mulRuzsaDist_triangle`, `Finset.addRuzsaDist_triangle`,
  `Finset.mulRuzsaDist_smul_smul`, `Finset.addRuzsaDist_vadd_vadd`: semimetric axioms and
  translation invariance.
* `Finset.divConst_le_exp_two_mul_mulRuzsaDist`, `Finset.subConst_le_exp_two_mul_addRuzsaDist`,
  `Finset.mulConst_le_exp_four_mul_mulRuzsaDist`, `Finset.addConst_le_exp_four_mul_addRuzsaDist`,
  `Finset.mulConst_le_exp_six_mul_mulRuzsaDist`, `Finset.addConst_le_exp_six_mul_addRuzsaDist`:
  exponential control of difference and doubling constants.
* `Finset.mulRuzsaDist_sub_le_mulRuzsaDist_mul`, `Finset.addRuzsaDist_sub_le_addRuzsaDist_add`,
  `Finset.mulRuzsaDist_mul_le_add_log_card_div`, `Finset.addRuzsaDist_add_le_add_log_card_sub`:
  perturbation bounds under product sets / sumsets.
* `Finset.mulRuzsaDist_union_right_le`, `Finset.addRuzsaDist_union_right_le`,
  `Finset.mulRuzsaDist_product`, `Finset.addRuzsaDist_product`: union bound and direct-product
  additivity.

## Source correspondence

* `def:add_ruzsa_dist`: `Finset.mulRuzsaDist`, `Finset.addRuzsaDist`, `Finset.mulRuzsaDist_def`,
  `Finset.addRuzsaDist_def`, `Finset.mulRuzsaDist_self`, `Finset.addRuzsaDist_self`,
  `Finset.addRuzsaDist_singleton_and_pair_int`
* `thm:add_ruzsa_dist_props`: `Finset.mulRuzsaDist_nonneg`, `Finset.addRuzsaDist_nonneg`,
  `Finset.mulRuzsaDist_comm`, `Finset.addRuzsaDist_comm`, `Finset.mulRuzsaDist_triangle`,
  `Finset.addRuzsaDist_triangle`, `Finset.mulRuzsaDist_smul_smul`,
  `Finset.addRuzsaDist_vadd_vadd`, `Finset.divConst_le_exp_two_mul_mulRuzsaDist`,
  `Finset.subConst_le_exp_two_mul_addRuzsaDist`, `Finset.mulConst_le_exp_four_mul_mulRuzsaDist`,
  `Finset.addConst_le_exp_four_mul_addRuzsaDist`, `Finset.mulConst_le_exp_six_mul_mulRuzsaDist`,
  `Finset.addConst_le_exp_six_mul_addRuzsaDist`, `Finset.mulRuzsaDist_sub_le_mulRuzsaDist_mul`,
  `Finset.addRuzsaDist_sub_le_addRuzsaDist_add`, `Finset.mulRuzsaDist_mul_le_add_log_card_div`,
  `Finset.addRuzsaDist_add_le_add_log_card_sub`, `Finset.mulRuzsaDist_union_right_le`,
  `Finset.addRuzsaDist_union_right_le`, `Finset.mulRuzsaDist_product`,
  `Finset.addRuzsaDist_product`

## References

* Jop Briët, Davi Castro-Silva, *A near-optimal Quadratic Goldreich-Levin algorithm*,
  arXiv:2505.13134 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Finset

section Basic

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- The *multiplicative Ruzsa distance* between two finite subsets `A, B` of a commutative group
`G`, defined by `Real.log (#(A / B) / Real.sqrt (#A * #B))`. -/
@[to_additive
/-- The *additive Ruzsa distance* between two finite subsets `A, B` of an additive commutative
group `G`, defined by `Real.log (#(A - B) / Real.sqrt (#A * #B))`. -/]
noncomputable def mulRuzsaDist (A B : Finset G) : ℝ :=
  Real.log ((#(A / B) : ℝ) / Real.sqrt ((#A : ℝ) * (#B : ℝ)))

/-- Definitional unfolding of `Finset.mulRuzsaDist`. -/
@[to_additive /-- Definitional unfolding of `Finset.addRuzsaDist`. -/]
theorem mulRuzsaDist_def (A B : Finset G) :
    mulRuzsaDist A B = Real.log ((#(A / B) : ℝ) / Real.sqrt ((#A : ℝ) * (#B : ℝ))) :=
  rfl

/-- Helper: `#(A / B)` is strictly positive when `A` and `B` are nonempty. -/
@[to_additive]
private theorem card_div_pos_of_nonempty {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    (0 : ℝ) < #(A / B) :=
  Nat.cast_pos.mpr (hA.div hB).card_pos

/-- Helper: `Real.sqrt (#A * #B)` is strictly positive when `A` and `B` are nonempty. -/
private theorem sqrt_card_mul_pos {α β : Type*} {A : Finset α} {B : Finset β}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (0 : ℝ) < Real.sqrt ((#A : ℝ) * (#B : ℝ)) :=
  Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos))

/-- Helper: `#(B / A) = #(A / B)`. -/
@[to_additive]
private theorem card_div_comm (A B : Finset G) : #(B / A) = #(A / B) := by
  rw [← card_inv (A / B), inv_div]

/-- The self Ruzsa distance equals `Real.log (δₘ[A] : ℝ)` for nonempty `A`. -/
@[to_additive
/-- The self additive Ruzsa distance equals `Real.log (δ[A] : ℝ)` for nonempty `A`. -/]
theorem mulRuzsaDist_self {A : Finset G} (hA : A.Nonempty) :
    mulRuzsaDist A A = Real.log (δₘ[A] : ℝ) := by
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  rw [mulRuzsaDist_def, Real.sqrt_mul_self hApos.le]
  congr 1
  simp [Finset.divConst]

/-- Nonnegativity of Ruzsa distance on nonempty finite sets. -/
@[to_additive /-- Nonnegativity of additive Ruzsa distance on nonempty finite sets. -/]
theorem mulRuzsaDist_nonneg {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    0 ≤ mulRuzsaDist A B := by
  rw [mulRuzsaDist_def]
  apply Real.log_nonneg
  rw [one_le_div (sqrt_card_mul_pos hA hB)]
  have h1 : (#A : ℝ) ≤ #(A / B) := Nat.cast_le.mpr (Finset.card_le_card_div_right hB)
  have h2 : (#B : ℝ) ≤ #(A / B) := Nat.cast_le.mpr (Finset.card_le_card_div_left hA)
  have hsq : (#A : ℝ) * (#B : ℝ) ≤ (#(A / B) : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    Real.sqrt ((#A : ℝ) * (#B : ℝ)) ≤ Real.sqrt ((#(A / B) : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = #(A / B) := Real.sqrt_sq (Nat.cast_nonneg _)

/-- Symmetry of Ruzsa distance. -/
@[to_additive /-- Symmetry of additive Ruzsa distance. -/]
theorem mulRuzsaDist_comm (A B : Finset G) : mulRuzsaDist A B = mulRuzsaDist B A := by
  rw [mulRuzsaDist_def, mulRuzsaDist_def, card_div_comm B A, mul_comm (#A : ℝ)]

/-- Helper: left translation preserves cardinality in a commutative group. -/
@[to_additive]
private theorem card_smul_eq (x : G) (A : Finset G) : #(x • A) = #A := by
  rw [← image_smul]
  simpa only [smul_eq_mul] using card_image_of_injective A (mul_right_injective x)

/-- Translation invariance of Ruzsa distance under scalar multiplication (additively, translation)
on both arguments. -/
@[to_additive
/-- Translation invariance of additive Ruzsa distance under translation of both arguments. -/]
theorem mulRuzsaDist_smul_smul (x y : G) (A B : Finset G) :
    mulRuzsaDist (x • A) (y • B) = mulRuzsaDist A B := by
  rw [mulRuzsaDist_def, mulRuzsaDist_def]
  have hdiv_eq : (x • A) / (y • B) = (x / y) • (A / B) := by
    ext z
    simp only [mem_div, mem_smul_finset]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a / b, ⟨a, ha, b, hb, rfl⟩,
        by simp only [smul_eq_mul]; exact div_mul_div_comm x y a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨x • a, ⟨a, ha, rfl⟩, y • b, ⟨b, hb, rfl⟩,
        by simp only [smul_eq_mul]; exact (div_mul_div_comm x y a b).symm⟩
  rw [hdiv_eq, card_smul_eq, card_smul_eq, card_smul_eq]

/-- **Ruzsa triangle inequality** for `Finset.mulRuzsaDist`:
`d(A, C) ≤ d(A, B) + d(B, C)` for nonempty finite sets `A, B, C`. -/
@[to_additive
/-- **Ruzsa triangle inequality** for `Finset.addRuzsaDist`:
`d(A, C) ≤ d(A, B) + d(B, C)` for nonempty finite sets `A, B, C`. -/]
theorem mulRuzsaDist_triangle {A B C : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    mulRuzsaDist A C ≤ mulRuzsaDist A B + mulRuzsaDist B C := by
  have hAB_pos : (0 : ℝ) < #(A / B) := card_div_pos_of_nonempty hA hB
  have hBC_pos : (0 : ℝ) < #(B / C) := card_div_pos_of_nonempty hB hC
  have hAC_pos : (0 : ℝ) < #(A / C) := card_div_pos_of_nonempty hA hC
  have hAB_s : (0 : ℝ) < Real.sqrt ((#A : ℝ) * (#B : ℝ)) := sqrt_card_mul_pos hA hB
  have hBC_s : (0 : ℝ) < Real.sqrt ((#B : ℝ) * (#C : ℝ)) := sqrt_card_mul_pos hB hC
  have hAC_s : (0 : ℝ) < Real.sqrt ((#A : ℝ) * (#C : ℝ)) := sqrt_card_mul_pos hA hC
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  rw [mulRuzsaDist_def, mulRuzsaDist_def, mulRuzsaDist_def,
    ← Real.log_mul (div_pos hAB_pos hAB_s).ne' (div_pos hBC_pos hBC_s).ne']
  apply Real.log_le_log (div_pos hAC_pos hAC_s)
  have htri_nat : #(A / C) * #B ≤ #(A / B) * #(B / C) := by
    have h := ruzsa_triangle_inequality_div_div_div A B C
    rwa [card_div_comm B C] at h
  have htri : (#(A / C) : ℝ) * (#B : ℝ) ≤ (#(A / B) : ℝ) * (#(B / C) : ℝ) := by
    exact_mod_cast htri_nat
  have hdenom :
      Real.sqrt ((#A : ℝ) * (#B : ℝ)) * Real.sqrt ((#B : ℝ) * (#C : ℝ)) =
        Real.sqrt ((#A : ℝ) * (#C : ℝ)) * (#B : ℝ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg _)]
    have hsq : Real.sqrt (#B : ℝ) * Real.sqrt (#B : ℝ) = (#B : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc
      Real.sqrt (#A : ℝ) * Real.sqrt (#B : ℝ) * (Real.sqrt (#B : ℝ) * Real.sqrt (#C : ℝ))
        = Real.sqrt (#A : ℝ) * Real.sqrt (#C : ℝ) * (Real.sqrt (#B : ℝ) * Real.sqrt (#B : ℝ)) := by
          ring
      _ = Real.sqrt (#A : ℝ) * Real.sqrt (#C : ℝ) * (#B : ℝ) := by rw [hsq]
  rw [div_mul_div_comm, hdenom, div_le_div_iff₀ hAC_s (mul_pos hAC_s hB_pos)]
  calc
    (#(A / C) : ℝ) * (Real.sqrt ((#A : ℝ) * (#C : ℝ)) * (#B : ℝ))
      = Real.sqrt ((#A : ℝ) * (#C : ℝ)) * ((#(A / C) : ℝ) * (#B : ℝ)) := by ring
    _ ≤ Real.sqrt ((#A : ℝ) * (#C : ℝ)) * ((#(A / B) : ℝ) * (#(B / C) : ℝ)) :=
      mul_le_mul_of_nonneg_left htri hAC_s.le
    _ = (#(A / B) : ℝ) * (#(B / C) : ℝ) * Real.sqrt ((#A : ℝ) * (#C : ℝ)) := by ring

/-- Difference-constant bound via Ruzsa distance: `δₘ[A] ≤ exp(2 * d(A, B))`. -/
@[to_additive subConst_le_exp_two_mul_addRuzsaDist
/-- Difference-constant bound via additive Ruzsa distance: `δ[A] ≤ exp(2 * d(A, B))`. -/]
theorem divConst_le_exp_two_mul_mulRuzsaDist {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (δₘ[A] : ℝ) ≤ Real.exp (2 * mulRuzsaDist A B) := by
  have hδ_pos : (0 : ℝ) < (δₘ[A] : ℝ) := by
    have h1 : (0 : ℝ) < #(A / A) := card_div_pos_of_nonempty hA hA
    have h2 : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
    simpa [Finset.divConst] using div_pos h1 h2
  have htri : mulRuzsaDist A A ≤ 2 * mulRuzsaDist A B := by
    calc
      mulRuzsaDist A A ≤ mulRuzsaDist A B + mulRuzsaDist B A := mulRuzsaDist_triangle hA hB hA
      _ = 2 * mulRuzsaDist A B := by rw [mulRuzsaDist_comm B A]; ring
  rw [mulRuzsaDist_self hA] at htri
  calc
    (δₘ[A] : ℝ) = Real.exp (Real.log (δₘ[A] : ℝ)) := (Real.exp_log hδ_pos).symm
    _ ≤ Real.exp (2 * mulRuzsaDist A B) := Real.exp_le_exp.mpr htri

/-- Sharp doubling-constant bound via Ruzsa distance: `σₘ[A] ≤ exp(4 * d(A, B))`. -/
@[to_additive addConst_le_exp_four_mul_addRuzsaDist
/-- Sharp doubling-constant bound via additive Ruzsa distance: `σ[A] ≤ exp(4 * d(A, B))`. -/]
theorem mulConst_le_exp_four_mul_mulRuzsaDist {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (σₘ[A] : ℝ) ≤ Real.exp (4 * mulRuzsaDist A B) := by
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hpr : (#(A * A) : ℚ≥0) ≤ δₘ[A] ^ 2 * #A := by
    simpa [pow_two, Finset.divConst] using pluennecke_ruzsa_inequality_pow_div hA A 2
  have hσ_le_δsq : (σₘ[A] : ℝ) ≤ (δₘ[A] : ℝ) ^ 2 := by
    have hpr_real : (#(A * A) : ℝ) ≤ (δₘ[A] : ℝ) ^ 2 * #A := by exact_mod_cast hpr
    have hσ_def : (σₘ[A] : ℝ) = (#(A * A) : ℝ) / #A := by
      simp [Finset.mulConst]
    rw [hσ_def, div_le_iff₀ hApos]
    exact hpr_real
  have hδ := divConst_le_exp_two_mul_mulRuzsaDist hA hB
  calc
    (σₘ[A] : ℝ) ≤ (δₘ[A] : ℝ) ^ 2 := hσ_le_δsq
    _ ≤ (Real.exp (2 * mulRuzsaDist A B)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hδ 2
    _ = Real.exp (4 * mulRuzsaDist A B) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring

/-- Doubling-constant bound via Ruzsa distance: `σₘ[A] ≤ exp(6 * d(A, B))`. -/
@[to_additive addConst_le_exp_six_mul_addRuzsaDist
/-- Doubling-constant bound via additive Ruzsa distance: `σ[A] ≤ exp(6 * d(A, B))`. -/]
theorem mulConst_le_exp_six_mul_mulRuzsaDist {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (σₘ[A] : ℝ) ≤ Real.exp (6 * mulRuzsaDist A B) := by
  have hd : 0 ≤ mulRuzsaDist A B := mulRuzsaDist_nonneg hA hB
  exact (mulConst_le_exp_four_mul_mulRuzsaDist hA hB).trans
    (Real.exp_le_exp.mpr (by linarith))

/-- Lower perturbation bound for Ruzsa distance under product sets:
`d(A, B) - (1 / 2) * log (|C| * |D|) ≤ d(A * C, B * D)`. -/
@[to_additive
/-- Lower perturbation bound for additive Ruzsa distance under sumsets:
`d(A, B) - (1 / 2) * log (|C| * |D|) ≤ d(A + C, B + D)`. -/]
theorem mulRuzsaDist_sub_le_mulRuzsaDist_mul {A B C D : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty) :
    mulRuzsaDist A B - (1 / 2 : ℝ) * Real.log ((#C : ℝ) * (#D : ℝ)) ≤
      mulRuzsaDist (A * C) (B * D) := by
  have hAC_ne : (A * C).Nonempty := hA.mul hC
  have hBD_ne : (B * D).Nonempty := hB.mul hD
  have hCD_pos : (0 : ℝ) < (#C : ℝ) * (#D : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hC.card_pos) (Nat.cast_pos.mpr hD.card_pos)
  obtain ⟨c₀, hc₀⟩ := hC
  obtain ⟨d₀, hd₀⟩ := hD
  have hAB_pos : (0 : ℝ) < #(A / B) := card_div_pos_of_nonempty hA hB
  have hAB_s : (0 : ℝ) < Real.sqrt ((#A : ℝ) * (#B : ℝ)) := sqrt_card_mul_pos hA hB
  have hCD_s : (0 : ℝ) < Real.sqrt ((#C : ℝ) * (#D : ℝ)) := Real.sqrt_pos.mpr hCD_pos
  have hACBD_s : (0 : ℝ) < Real.sqrt ((#(A * C) : ℝ) * (#(B * D) : ℝ)) :=
    sqrt_card_mul_pos hAC_ne hBD_ne
  have hlog_half : (1 / 2 : ℝ) * Real.log ((#C : ℝ) * (#D : ℝ)) =
      Real.log (Real.sqrt ((#C : ℝ) * (#D : ℝ))) := by
    rw [Real.log_sqrt hCD_pos.le]
    ring
  rw [mulRuzsaDist_def, mulRuzsaDist_def, hlog_half,
    ← Real.log_div (div_pos hAB_pos hAB_s).ne' hCD_s.ne']
  apply Real.log_le_log (div_pos (div_pos hAB_pos hAB_s) hCD_s)
  have hnum_nat : #(A / B) ≤ #((A * C) / (B * D)) := by
    calc
      #(A / B) = #((c₀ / d₀) • (A / B)) := (card_smul_eq _ _).symm
      _ ≤ #((A * C) / (B * D)) := by
        refine card_le_card fun x hx ↦ ?_
        rcases mem_smul_finset.mp hx with ⟨z, hz, rfl⟩
        rcases mem_div.mp hz with ⟨a, ha, b, hb, rfl⟩
        refine mem_div.mpr ⟨a * c₀, mul_mem_mul ha hc₀, b * d₀, mul_mem_mul hb hd₀, ?_⟩
        simp only [smul_eq_mul]
        rw [mul_comm (c₀ / d₀), div_mul_div_comm]
  have hnum : (#(A / B) : ℝ) ≤ #((A * C) / (B * D)) := Nat.cast_le.mpr hnum_nat
  have hAC_le : (#(A * C) : ℝ) ≤ (#A : ℝ) * (#C : ℝ) := by exact_mod_cast card_mul_le
  have hBD_le : (#(B * D) : ℝ) ≤ (#B : ℝ) * (#D : ℝ) := by exact_mod_cast card_mul_le
  have hden : Real.sqrt ((#(A * C) : ℝ) * (#(B * D) : ℝ)) ≤
      Real.sqrt ((#A : ℝ) * (#B : ℝ)) * Real.sqrt ((#C : ℝ) * (#D : ℝ)) := by
    rw [← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    apply Real.sqrt_le_sqrt
    calc
      (#(A * C) : ℝ) * (#(B * D) : ℝ)
        ≤ ((#A : ℝ) * (#C : ℝ)) * ((#B : ℝ) * (#D : ℝ)) :=
          mul_le_mul hAC_le hBD_le (Nat.cast_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (#A : ℝ) * (#B : ℝ) * ((#C : ℝ) * (#D : ℝ)) := by ring
  rw [div_div]
  exact div_le_div₀ (Nat.cast_nonneg _) hnum hACBD_s hden

/-- Upper perturbation bound for Ruzsa distance under product sets:
`d(A * C, B * D) ≤ d(A, B) + log |C / D|`. -/
@[to_additive
/-- Upper perturbation bound for additive Ruzsa distance under sumsets:
`d(A + C, B + D) ≤ d(A, B) + log |C - D|`. -/]
theorem mulRuzsaDist_mul_le_add_log_card_div {A B C D : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty) :
    mulRuzsaDist (A * C) (B * D) ≤ mulRuzsaDist A B + Real.log (#(C / D) : ℝ) := by
  have hAC_ne : (A * C).Nonempty := hA.mul hC
  have hBD_ne : (B * D).Nonempty := hB.mul hD
  have hAB_pos : (0 : ℝ) < #(A / B) := card_div_pos_of_nonempty hA hB
  have hCD_pos : (0 : ℝ) < #(C / D) := card_div_pos_of_nonempty hC hD
  have hACBD_pos : (0 : ℝ) < #((A * C) / (B * D)) := card_div_pos_of_nonempty hAC_ne hBD_ne
  have hAB_s : (0 : ℝ) < Real.sqrt ((#A : ℝ) * (#B : ℝ)) := sqrt_card_mul_pos hA hB
  have hACBD_s : (0 : ℝ) < Real.sqrt ((#(A * C) : ℝ) * (#(B * D) : ℝ)) :=
    sqrt_card_mul_pos hAC_ne hBD_ne
  rw [mulRuzsaDist_def, mulRuzsaDist_def,
    ← Real.log_mul (div_pos hAB_pos hAB_s).ne' hCD_pos.ne']
  apply Real.log_le_log (div_pos hACBD_pos hACBD_s)
  have hnum_nat : #((A * C) / (B * D)) ≤ #(A / B) * #(C / D) := by
    have heq : (A * C) / (B * D) = (A / B) * (C / D) := by
      ext x
      simp only [mem_div, mem_mul]
      constructor
      · rintro ⟨_, ⟨a, ha, c, hc, rfl⟩, _, ⟨b, hb, d, hd, rfl⟩, rfl⟩
        exact ⟨a / b, ⟨a, ha, b, hb, rfl⟩, c / d, ⟨c, hc, d, hd, rfl⟩, div_mul_div_comm a b c d⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨c, hc, d, hd, rfl⟩, rfl⟩
        exact ⟨a * c, ⟨a, ha, c, hc, rfl⟩, b * d, ⟨b, hb, d, hd, rfl⟩,
          (div_mul_div_comm a b c d).symm⟩
    rw [heq]
    exact card_mul_le
  have hnum : (#((A * C) / (B * D)) : ℝ) ≤ (#(A / B) : ℝ) * (#(C / D) : ℝ) := by
    exact_mod_cast hnum_nat
  have hAC_ge : (#A : ℝ) ≤ #(A * C) := by
    obtain ⟨c₀, hc₀⟩ := hC
    exact_mod_cast (show #A ≤ #(A * C) by
      calc
        #A = #(A.image fun a ↦ a * c₀) :=
          (card_image_of_injective A (mul_left_injective c₀)).symm
        _ ≤ #(A * C) := card_le_card fun x hx ↦ by
          rcases mem_image.mp hx with ⟨a, ha, rfl⟩
          exact mul_mem_mul ha hc₀)
  have hBD_ge : (#B : ℝ) ≤ #(B * D) := by
    obtain ⟨d₀, hd₀⟩ := hD
    exact_mod_cast (show #B ≤ #(B * D) by
      calc
        #B = #(B.image fun b ↦ b * d₀) :=
          (card_image_of_injective B (mul_left_injective d₀)).symm
        _ ≤ #(B * D) := card_le_card fun x hx ↦ by
          rcases mem_image.mp hx with ⟨b, hb, rfl⟩
          exact mul_mem_mul hb hd₀)
  have hden : Real.sqrt ((#A : ℝ) * (#B : ℝ)) ≤
      Real.sqrt ((#(A * C) : ℝ) * (#(B * D) : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul hAC_ge hBD_ge (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg hAB_pos.le hCD_pos.le) hnum hAB_s hden

/-- Union bound for Ruzsa distance:
`d(A, B ∪ C) ≤ max (d(A, B)) (d(A, C)) + log 2`. -/
@[to_additive
/-- Union bound for additive Ruzsa distance:
`d(A, B ∪ C) ≤ max (d(A, B)) (d(A, C)) + log 2`. -/]
theorem mulRuzsaDist_union_right_le {A B C : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    mulRuzsaDist A (B ∪ C) ≤ max (mulRuzsaDist A B) (mulRuzsaDist A C) + Real.log 2 := by
  have hBC_ne : (B ∪ C).Nonempty := hB.mono subset_union_left
  let qB : ℝ := (#(A / B) : ℝ) / Real.sqrt ((#A : ℝ) * (#B : ℝ))
  let qC : ℝ := (#(A / C) : ℝ) / Real.sqrt ((#A : ℝ) * (#C : ℝ))
  let qBC : ℝ := (#(A / (B ∪ C)) : ℝ) / Real.sqrt ((#A : ℝ) * (#(B ∪ C) : ℝ))
  have hqB_pos : 0 < qB := div_pos (card_div_pos_of_nonempty hA hB) (sqrt_card_mul_pos hA hB)
  have hqC_pos : 0 < qC := div_pos (card_div_pos_of_nonempty hA hC) (sqrt_card_mul_pos hA hC)
  have hqBC_pos : 0 < qBC :=
    div_pos (card_div_pos_of_nonempty hA hBC_ne) (sqrt_card_mul_pos hA hBC_ne)
  have hM_pos : 0 < max qB qC := lt_of_lt_of_le hqB_pos (le_max_left _ _)
  have hcard_union : (#(A / (B ∪ C)) : ℝ) ≤ (#(A / B) : ℝ) + (#(A / C) : ℝ) := by
    have hsub : A / (B ∪ C) ⊆ (A / B) ∪ (A / C) := by
      intro x hx
      rcases mem_div.mp hx with ⟨a, ha, y, hy, rfl⟩
      rcases mem_union.mp hy with hyB | hyC
      · exact mem_union_left _ (div_mem_div ha hyB)
      · exact mem_union_right _ (div_mem_div ha hyC)
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hdenB : Real.sqrt ((#A : ℝ) * (#B : ℝ)) ≤ Real.sqrt ((#A : ℝ) * (#(B ∪ C) : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card subset_union_left)) (Nat.cast_nonneg _))
  have hdenC : Real.sqrt ((#A : ℝ) * (#C : ℝ)) ≤ Real.sqrt ((#A : ℝ) * (#(B ∪ C) : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card subset_union_right)) (Nat.cast_nonneg _))
  have hq_le : qBC ≤ max qB qC * 2 := by
    calc
      qBC ≤ ((#(A / B) : ℝ) + (#(A / C) : ℝ)) / Real.sqrt ((#A : ℝ) * (#(B ∪ C) : ℝ)) :=
        div_le_div_of_nonneg_right hcard_union (sqrt_card_mul_pos hA hBC_ne).le
      _ = (#(A / B) : ℝ) / Real.sqrt ((#A : ℝ) * (#(B ∪ C) : ℝ)) +
            (#(A / C) : ℝ) / Real.sqrt ((#A : ℝ) * (#(B ∪ C) : ℝ)) := add_div _ _ _
      _ ≤ qB + qC := add_le_add
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sqrt_card_mul_pos hA hB) hdenB)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sqrt_card_mul_pos hA hC) hdenC)
      _ ≤ max qB qC + max qB qC := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = max qB qC * 2 := by ring
  have hmax_log : max (Real.log qB) (Real.log qC) = Real.log (max qB qC) := by
    rcases le_total qB qC with hle | hle
    · rw [max_eq_right hle, max_eq_right (Real.log_le_log hqB_pos hle)]
    · rw [max_eq_left hle, max_eq_left (Real.log_le_log hqC_pos hle)]
  calc
    mulRuzsaDist A (B ∪ C) = Real.log qBC := rfl
    _ ≤ Real.log (max qB qC * 2) := Real.log_le_log hqBC_pos hq_le
    _ = Real.log (max qB qC) + Real.log 2 := Real.log_mul hM_pos.ne' (by norm_num)
    _ = max (mulRuzsaDist A B) (mulRuzsaDist A C) + Real.log 2 := by rw [← hmax_log]; rfl

/-- Direct-product additivity of Ruzsa distance:
`d(A ×ˢ A', B ×ˢ B') = d(A, B) + d(A', B')` on nonempty finite subsets of `G × G'`. -/
@[to_additive
/-- Direct-product additivity of additive Ruzsa distance:
`d(A ×ˢ A', B ×ˢ B') = d(A, B) + d(A', B')` on nonempty finite subsets of `G × G'`. -/]
theorem mulRuzsaDist_product {G' : Type*} [CommGroup G'] [DecidableEq G']
    {A B : Finset G} {A' B' : Finset G'}
    (hA : A.Nonempty) (hB : B.Nonempty) (hA' : A'.Nonempty) (hB' : B'.Nonempty) :
    mulRuzsaDist (A ×ˢ A') (B ×ˢ B') = mulRuzsaDist A B + mulRuzsaDist A' B' := by
  have hdiv_eq : (A ×ˢ A') / (B ×ˢ B') = (A / B) ×ˢ (A' / B') := by
    ext ⟨x, y⟩
    simp only [mem_div, mem_product]
    constructor
    · rintro ⟨⟨a, a'⟩, ⟨ha, ha'⟩, ⟨b, b'⟩, ⟨hb, hb'⟩, hxy⟩
      have hx : a / b = x := congrArg Prod.fst hxy
      have hy : a' / b' = y := congrArg Prod.snd hxy
      exact ⟨⟨a, ha, b, hb, hx⟩, ⟨a', ha', b', hb', hy⟩⟩
    · rintro ⟨⟨a, ha, b, hb, rfl⟩, ⟨a', ha', b', hb', rfl⟩⟩
      exact ⟨(a, a'), ⟨ha, ha'⟩, (b, b'), ⟨hb, hb'⟩, rfl⟩
  have hAB_pos : (0 : ℝ) < #(A / B) := card_div_pos_of_nonempty hA hB
  have hA'B'_pos : (0 : ℝ) < #(A' / B') := card_div_pos_of_nonempty hA' hB'
  have hAB_s : (0 : ℝ) < Real.sqrt ((#A : ℝ) * (#B : ℝ)) := sqrt_card_mul_pos hA hB
  have hA'B'_s : (0 : ℝ) < Real.sqrt ((#A' : ℝ) * (#B' : ℝ)) := sqrt_card_mul_pos hA' hB'
  rw [mulRuzsaDist_def, mulRuzsaDist_def, mulRuzsaDist_def,
    ← Real.log_mul (div_pos hAB_pos hAB_s).ne' (div_pos hA'B'_pos hA'B'_s).ne']
  congr 1
  rw [hdiv_eq, card_product, card_product, card_product, div_mul_div_comm]
  push_cast
  congr 1
  rw [← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  congr 1
  ring

end Basic

section Witnesses

/-- Concrete witnesses in `ℤ`: `addRuzsaDist {0} {0} = 0` while `0 < addRuzsaDist {0, 1} {0, 1}`
(showing that Ruzsa distance does not vanish identically on the diagonal). -/
theorem addRuzsaDist_singleton_and_pair_int :
    addRuzsaDist ({0} : Finset ℤ) ({0} : Finset ℤ) = 0 ∧
      0 < addRuzsaDist ({0, 1} : Finset ℤ) ({0, 1} : Finset ℤ) := by
  refine ⟨?_, ?_⟩
  · have hsub : ({0} : Finset ℤ) - ({0} : Finset ℤ) = {0} := by decide
    simp [addRuzsaDist_def, hsub]
  · have hsub : #(({0, 1} : Finset ℤ) - ({0, 1} : Finset ℤ)) = 3 := by decide
    have hcard : #({0, 1} : Finset ℤ) = 2 := by decide
    rw [addRuzsaDist_def, hsub, hcard]
    push_cast
    have hsqrt : Real.sqrt ((2 : ℝ) * 2) = 2 := by
      rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqrt]
    exact Real.log_pos (by norm_num)

end Witnesses

end Finset
