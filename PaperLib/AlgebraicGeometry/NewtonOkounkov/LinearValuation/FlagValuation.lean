module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.LinearValuation.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Polynomial Flag Valuations and Minimal Total-Degree Valuations

Concrete polynomial `AlgebraValuation` witnesses built on `LinearValuation.Basic`: the lowest-term
lexicographic flag valuation `MvPolynomial.lexFlagValuation` (which has leaves of dimension at most
one and value semigroup `ℕ^d` inside `Lex (Fin d →₀ ℤ)`) and the minimal total-degree valuation
`MvPolynomial.minTotalDegValuation` (which fails `HasOneDimLeaves` in two variables with a
`2`-dimensional degree-one leaf).

## Main declarations

* `MvPolynomial.lexExponent`, `MvPolynomial.lexFlagValuation`,
  `MvPolynomial.mem_semigroup_lexFlagValuation_iff`,
  `MvPolynomial.hasOneDimLeaves_lexFlagValuation`.
* `MvPolynomial.minTotalDegValuation`, `MvPolynomial.leafOneEquivFinTwo`,
  `MvPolynomial.finrank_leaf_one_minTotalDegValuation_fin_two`,
  `MvPolynomial.not_hasOneDimLeaves_minTotalDegValuation_fin_two`.

## References

* Alexey Yashunsky, Dmitrii Tabalin, *Value distributions for read-once polynomials on finite
  fields*, arXiv:2608.00081 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial
section LexFlagValuation
variable (k : Type*) [Field k] (d : ℕ)
/-- Cast an exponent tuple `α : Fin d →₀ ℕ` into `Lex (Fin d →₀ ℤ)`. -/
noncomputable def lexExponent (α : Fin d →₀ ℕ) : Lex (Fin d →₀ ℤ) :=
  toLex (α.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero)

/-- Definitional unfolding of `lexExponent d α`. -/
theorem lexExponent_def (α : Fin d →₀ ℕ) :
    lexExponent d α = toLex (α.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) := rfl

/-- Each coordinate of `ofLex (lexExponent d α)` is the integer cast `(α i : ℤ)`. -/
@[simp, grind =] theorem ofLex_lexExponent_apply (α : Fin d →₀ ℕ) (i : Fin d) :
    ofLex (lexExponent d α) i = (α i : ℤ) := by simp [lexExponent]

/-- `lexExponent d` maps the zero exponent tuple to `0`. -/
@[simp, grind =] theorem lexExponent_zero : lexExponent d 0 = 0 := ofLex.injective (by ext i; simp)

/-- `lexExponent d` preserves addition of exponent tuples. -/
@[simp, grind =] theorem lexExponent_add (α β : Fin d →₀ ℕ) :
    lexExponent d (α + β) = lexExponent d α + lexExponent d β := ofLex.injective (by ext i; simp)

/-- `lexExponent d` is injective on exponent tuples `Fin d →₀ ℕ`. -/
theorem lexExponent_injective : Function.Injective (lexExponent d) := fun α β h ↦ by
  have h' : α.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero =
      β.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero := ofLex.injective h
  ext i; simpa using DFunLike.congr_fun h' i

/-- The range of `lexExponent d` consists of tuples with nonnegative integer coordinates. -/
theorem range_lexExponent :
    Set.range (lexExponent d) = {x : Lex (Fin d →₀ ℤ) | ∀ i : Fin d, 0 ≤ ofLex x i} := by
  ext x; refine ⟨by rintro ⟨α, rfl⟩ i; simp, fun hx ↦ ⟨(ofLex x).mapRange Int.toNat rfl, ?_⟩⟩
  apply ofLex.injective; ext i; simp [Int.toNat_of_nonneg (hx i)]

private lemma lexExponent_pair_eq {α₀ β₀ α β : Fin d →₀ ℕ}
    (hle1 : lexExponent d α₀ ≤ lexExponent d α) (hle2 : lexExponent d β₀ ≤ lexExponent d β)
    (hsum : α + β = α₀ + β₀) : (α, β) = (α₀, β₀) := by
  have heq_sum : lexExponent d α₀ + lexExponent d β₀ = lexExponent d α + lexExponent d β := by
    rw [← lexExponent_add, ← lexExponent_add, hsum]
  have h1 := (lt_or_eq_of_le hle1).resolve_left fun h ↦ (add_lt_add_of_lt_of_le h hle2).ne heq_sum
  have h2 := (lt_or_eq_of_le hle2).resolve_left fun h ↦ (add_lt_add_of_le_of_lt hle1 h).ne heq_sum
  exact Prod.ext (lexExponent_injective d h1).symm (lexExponent_injective d h2).symm

/-- Every nonzero polynomial has a support exponent minimizing `lexExponent d`. -/
theorem exists_min_lexExponent {f : MvPolynomial (Fin d) k} (hf : f ≠ 0) : ∃ α ∈ f.support,
    (f.support.inf fun β ↦ (lexExponent d β : WithTop (Lex (Fin d →₀ ℤ)))) =
        (lexExponent d α : WithTop (Lex (Fin d →₀ ℤ))) ∧
      ∀ β ∈ f.support, lexExponent d α ≤ lexExponent d β := by
  obtain ⟨α, hα, hmin⟩ := f.support.exists_min_image (lexExponent d) (support_nonempty.mpr hf)
  exact ⟨α, hα, le_antisymm
    (Finset.inf_le (f := fun β ↦ (lexExponent d β : WithTop (Lex (Fin d →₀ ℤ)))) hα)
    (Finset.le_inf fun β hβ ↦ WithTop.coe_le_coe.mpr (hmin β hβ)), hmin⟩

/-- Lowest-term lexicographic flag valuation on `MvPolynomial (Fin d) k`. -/
noncomputable def lexFlagValuation :
    AlgebraValuation k (MvPolynomial (Fin d) k) (Lex (Fin d →₀ ℤ)) where
  toFun f := f.support.inf fun α ↦ (lexExponent d α : WithTop (Lex (Fin d →₀ ℤ)))
  map_zero' := by simp
  eq_zero_of_map_eq_top' hf := by_contradiction fun hne ↦
    WithTop.coe_ne_top ((exists_min_lexExponent k d hne).choose_spec.2.1.symm.trans hf)
  min_le_map_add' f g := by classical
    exact Finset.inf_union.symm.le.trans (Finset.inf_mono support_add)
  map_smul_ne_zero' hc f := by rw [support_smul_eq hc f]
  map_one' := by classical
    rw [show (1 : MvPolynomial (Fin d) k) = monomial 0 1 from rfl, support_monomial,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, Finset.inf_singleton, lexExponent_zero,
      WithTop.coe_zero]
  map_mul' f g := by classical
    by_cases hf : f = 0; · simp [hf]
    by_cases hg : g = 0; · simp [hg]
    obtain ⟨α₀, hα₀, hvf, hminf⟩ := exists_min_lexExponent k d hf
    obtain ⟨β₀, hβ₀, hvg, hming⟩ := exists_min_lexExponent k d hg
    have hcoeff_ne : (f * g).coeff (α₀ + β₀) ≠ 0 := by
      rw [coeff_mul, Finset.sum_eq_single_of_mem (α₀, β₀) (Finset.mem_antidiagonal.mpr rfl)
        fun p hp hpne ↦ by_contradiction fun hmul ↦ hpne (lexExponent_pair_eq d
          (hminf p.1 (mem_support_iff.mpr (left_ne_zero_of_mul hmul)))
          (hming p.2 (mem_support_iff.mpr (right_ne_zero_of_mul hmul)))
          (Finset.mem_antidiagonal.mp hp))]
      exact mul_ne_zero (mem_support_iff.mp hα₀) (mem_support_iff.mp hβ₀)
    rw [hvf, hvg, ← WithTop.coe_add, ← lexExponent_add]
    refine le_antisymm (Finset.inf_le (f := fun β ↦ (lexExponent d β : WithTop (Lex (Fin d →₀ ℤ))))
      (mem_support_iff.mpr hcoeff_ne)) (Finset.le_inf fun γ hγ ↦ ?_)
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (coeff_mul f g γ ▸ mem_support_iff.mp hγ)
    rw [WithTop.coe_le_coe, ← Finset.mem_antidiagonal.mp hp, lexExponent_add]
    exact add_le_add (hminf p.1 (mem_support_iff.mpr (left_ne_zero_of_mul hpne)))
      (hming p.2 (mem_support_iff.mpr (right_ne_zero_of_mul hpne)))

/-- Definitional unfolding of `lexFlagValuation k d f` as an infimum over `f.support`. -/
theorem lexFlagValuation_def (f : MvPolynomial (Fin d) k) : lexFlagValuation k d f =
    f.support.inf fun α ↦ (lexExponent d α : WithTop (Lex (Fin d →₀ ℤ))) := rfl

/-- A nonzero monomial `monomial α c` has `lexFlagValuation` equal to `lexExponent d α`. -/
@[simp, grind =] theorem lexFlagValuation_monomial (α : Fin d →₀ ℕ) {c : k} (hc : c ≠ 0) :
    lexFlagValuation k d (monomial α c) = (lexExponent d α : WithTop (Lex (Fin d →₀ ℤ))) := by
  classical
  rw [lexFlagValuation_def, support_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h hc,
    Finset.inf_singleton]

/-- The variable `X i` has `lexFlagValuation` equal to `lexExponent d (Finsupp.single i 1)`. -/
@[simp, grind =] theorem lexFlagValuation_X (i : Fin d) : lexFlagValuation k d (X i) =
    (lexExponent d (Finsupp.single i 1) : WithTop (Lex (Fin d →₀ ℤ))) :=
  lexFlagValuation_monomial k d (Finsupp.single i 1) one_ne_zero

/-- The valuation semigroup of `lexFlagValuation k d` is `{x | ∀ i, 0 ≤ ofLex x i}`. -/
@[simp, grind =] theorem mem_semigroup_lexFlagValuation_iff {x : Lex (Fin d →₀ ℤ)} :
    x ∈ (lexFlagValuation k d).semigroup ↔ ∀ i : Fin d, 0 ≤ ofLex x i := by
  rw [AlgebraValuation.mem_semigroup_iff, show (∀ i : Fin d, 0 ≤ ofLex x i) ↔
    x ∈ Set.range (lexExponent d) from by rw [range_lexExponent d]; rfl]
  refine ⟨?_, fun ⟨α, hα⟩ ↦ hα ▸ ⟨monomial α 1, lexFlagValuation_monomial k d α one_ne_zero⟩⟩
  rintro ⟨f, hf⟩; obtain ⟨α, _, hmin, _⟩ := exists_min_lexExponent k d
    ((lexFlagValuation k d).map_ne_top_iff.mp (hf ▸ WithTop.coe_ne_top))
  exact ⟨α, WithTop.coe_eq_coe.mp (hmin.symm.trans hf)⟩

/-- The carrier of `(lexFlagValuation k d).semigroup` is `{x | ∀ i, 0 ≤ ofLex x i}`. -/
theorem semigroup_lexFlagValuation_carrier :
    ((lexFlagValuation k d).semigroup : Set (Lex (Fin d →₀ ℤ))) =
      {x : Lex (Fin d →₀ ℤ) | ∀ i : Fin d, 0 ≤ ofLex x i} :=
  Set.ext fun _ ↦ mem_semigroup_lexFlagValuation_iff k d

private lemma lt_lexFlagValuation_sub_monomial (α : Fin d →₀ ℕ) (f : MvPolynomial (Fin d) k)
    (hf : (lexExponent d α : WithTop (Lex (Fin d →₀ ℤ))) ≤ lexFlagValuation k d f) :
    (lexExponent d α : WithTop (Lex (Fin d →₀ ℤ))) <
      lexFlagValuation k d (f - f.coeff α • monomial α 1) := by classical
  rw [lexFlagValuation_def, Finset.lt_inf_iff (WithTop.coe_lt_top (lexExponent d α))]
  intro β hβ; have hβ_ne : β ≠ α := fun h ↦ mem_support_iff.mp hβ (h ▸ by simp [smul_monomial])
  have hβ_supp : β ∈ f.support := mem_support_iff.mpr <| by
    simpa [smul_monomial, coeff_monomial, hβ_ne] using mem_support_iff.mp hβ
  exact lt_of_le_of_ne
    (hf.trans (Finset.inf_le (f := fun γ ↦ (lexExponent d γ : WithTop (Lex (Fin d →₀ ℤ)))) hβ_supp))
    fun heq ↦ hβ_ne (lexExponent_injective d (WithTop.coe_eq_coe.mp heq)).symm

/-- `lexFlagValuation k d` has leaves of dimension at most one over `k`. -/
theorem hasOneDimLeaves_lexFlagValuation : (lexFlagValuation k d).HasOneDimLeaves := by
  intro γ u w hu; let v := (lexFlagValuation k d).toLinearValuation
  by_cases hγ : γ ∈ v.valueSet
  · obtain ⟨α, rfl⟩ : γ ∈ Set.range (lexExponent d) := by
      rw [range_lexExponent d]; exact (mem_semigroup_lexFlagValuation_iff k d).mp hγ
    let m₀ := v.leafMk (lexExponent d α)
      ⟨monomial α 1, (lexFlagValuation_monomial k d α one_ne_zero).ge⟩
    have hd : ∀ q : v.leaf (lexExponent d α), ∃ c : k, q = c • m₀ := fun q ↦ by
      obtain ⟨x, rfl⟩ := v.leafMk_surjective (lexExponent d α) q
      refine ⟨x.val.coeff α, sub_eq_zero.mp ?_⟩; rw [← LinearMap.map_smul, ← LinearMap.map_sub,
        v.leafMk_eq_zero_iff]; exact lt_lexFlagValuation_sub_monomial k d α x.val x.property
    obtain ⟨cu, hcu⟩ := hd u; obtain ⟨cw, hcw⟩ := hd w
    exact ⟨cw * cu⁻¹, by rw [hcw, hcu, mul_smul, inv_smul_smul₀ (fun h0 ↦ hu (by simp [hcu, h0]))]⟩
  · have _ : Subsingleton (v.leaf γ) := v.subsingleton_leaf_iff_notMem_valueSet.mpr hγ
    exact absurd (Subsingleton.elim u 0) hu
end LexFlagValuation
end MvPolynomial
end
public section
namespace MvPolynomial
section MinTotalDegValuation
variable (k : Type*) [Field k] (σ : Type*)
private lemma sum_int_eq_degree (α : σ →₀ ℕ) : (α.sum fun _ n ↦ (n : ℤ)) = (α.degree : ℤ) :=
  (Nat.cast_sum α.support fun i ↦ α i).symm

private lemma exists_min_totalDegree {f : MvPolynomial σ k} (hf : f ≠ 0) :
    ∃ α ∈ f.support, (f.support.inf fun β ↦ WithTop.some (β.sum fun _ n ↦ (n : ℤ))) =
      ((α.degree : ℤ) : WithTop ℤ) ∧ ∀ β ∈ f.support, α.degree ≤ β.degree := by
  obtain ⟨α, hα, hmin⟩ := f.support.exists_min_image Finsupp.degree (support_nonempty.mpr hf)
  refine ⟨α, hα, le_antisymm ?_ (Finset.le_inf fun β hβ ↦ ?_), hmin⟩
  · simpa [sum_int_eq_degree] using Finset.inf_le
      (f := fun β : σ →₀ ℕ ↦ WithTop.some (β.sum fun _ n ↦ (n : ℤ))) hα
  · change ((α.degree : ℤ) : WithTop ℤ) ≤ _
    rw [sum_int_eq_degree, WithTop.coe_le_coe, Nat.cast_le]; exact hmin β hβ

/-- Minimal total-degree valuation on `MvPolynomial σ k`, sending `f` to its minimum degree. -/
noncomputable def minTotalDegValuation : AlgebraValuation k (MvPolynomial σ k) ℤ where
  toFun f := f.support.inf fun α ↦ WithTop.some (α.sum fun _ n ↦ (n : ℤ))
  map_zero' := by simp
  eq_zero_of_map_eq_top' {f} hf := by_contradiction fun hne ↦
    let ⟨_, _, hmin, _⟩ := exists_min_totalDegree k σ hne; WithTop.coe_ne_top (hmin.symm.trans hf)
  min_le_map_add' f g := by classical
    exact Finset.inf_union.symm.le.trans (Finset.inf_mono support_add)
  map_smul_ne_zero' {c} hc f := by rw [support_smul_eq hc f]
  map_one' := by classical
    rw [show (1 : MvPolynomial σ k) = monomial 0 1 from rfl, support_monomial,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, Finset.inf_singleton]; simp
  map_mul' f g := by classical
    by_cases hf : f = 0; · simp [hf]
    by_cases hg : g = 0; · simp [hg]
    obtain ⟨α₀, hα₀, hvf, hminf⟩ := exists_min_totalDegree k σ hf
    obtain ⟨β₀, hβ₀, hvg, hming⟩ := exists_min_totalDegree k σ hg
    have hhom : ∀ {p : MvPolynomial σ k} {α : σ →₀ ℕ}, α ∈ p.support →
        homogeneousComponent α.degree p ≠ 0 := fun {p α} hα h0 ↦ mem_support_iff.mp hα <| by
      have hc : (homogeneousComponent α.degree p).coeff α = 0 := by simp [h0]
      rwa [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hc
    obtain ⟨γ₀, hγ₀⟩ := support_nonempty.mpr (mul_ne_zero (hhom hα₀) (hhom hβ₀))
    have hγ₀_deg : γ₀.degree = α₀.degree + β₀.degree := by
      change (γ₀.sum fun _ n ↦ n) = α₀.degree + β₀.degree
      simpa [Finsupp.weight_apply] using ((homogeneousComponent_isHomogeneous α₀.degree f).mul
        (homogeneousComponent_isHomogeneous β₀.degree g)) (mem_support_iff.mp hγ₀)
    have hγ₀_fg : γ₀ ∈ (f * g).support := mem_support_iff.mpr <| by
      have hne := mem_support_iff.mp hγ₀
      rwa [coeff_mul, Finset.sum_congr rfl fun p hp ↦ ?_, ← coeff_mul] at hne
      have hp_sum : p.1.degree + p.2.degree = α₀.degree + β₀.degree := by
        rw [← map_add, Finset.mem_antidiagonal.mp hp, hγ₀_deg]
      by_cases hp1 : p.1 ∈ f.support
      · by_cases hp2 : p.2 ∈ g.support
        · have h1 := hminf p.1 hp1; have h2 := hming p.2 hp2
          simp [coeff_homogeneousComponent, show p.1.degree = α₀.degree by omega,
            show p.2.degree = β₀.degree by omega]
        · simp [notMem_support_iff.mp hp2, coeff_homogeneousComponent]
      · simp [notMem_support_iff.mp hp1, coeff_homogeneousComponent]
    rw [hvf, hvg, ← WithTop.coe_add, ← Nat.cast_add]
    refine le_antisymm ?_ (Finset.le_inf fun γ hγ ↦ ?_)
    · have hle := Finset.inf_le (s := (f * g).support)
        (f := fun β : σ →₀ ℕ ↦ WithTop.some (β.sum fun _ n ↦ (n : ℤ))) hγ₀_fg
      rwa [sum_int_eq_degree, hγ₀_deg] at hle
    · obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (coeff_mul f g γ ▸ mem_support_iff.mp hγ)
      change (((α₀.degree + β₀.degree : ℕ) : ℤ) : WithTop ℤ) ≤ _; rw [sum_int_eq_degree,
        WithTop.coe_le_coe, Nat.cast_le, ← Finset.mem_antidiagonal.mp hp, map_add]
      exact add_le_add (hminf p.1 (mem_support_iff.mpr (left_ne_zero_of_mul hpne)))
        (hming p.2 (mem_support_iff.mpr (right_ne_zero_of_mul hpne)))

/-- Definitional unfolding of `minTotalDegValuation k σ f` as an infimum over `f.support`. -/
theorem minTotalDegValuation_def (f : MvPolynomial σ k) : minTotalDegValuation k σ f =
    f.support.inf fun α ↦ WithTop.some (α.sum fun _ n ↦ (n : ℤ)) := (rfl)

/-- A nonzero monomial `monomial α c` has `minTotalDegValuation` equal to `α.degree`. -/
@[simp, grind =] theorem minTotalDegValuation_monomial (α : σ →₀ ℕ) {c : k} (hc : c ≠ 0) :
    minTotalDegValuation k σ (monomial α c) = ((α.degree : ℤ) : WithTop ℤ) := by classical
  rw [minTotalDegValuation_def, support_monomial, ite_eq_right_iff.mpr (absurd · hc),
    Finset.inf_singleton, sum_int_eq_degree]

/-- Each variable `X i` has `minTotalDegValuation` equal to `1`. -/
@[simp, grind =] theorem minTotalDegValuation_X (i : σ) :
    minTotalDegValuation k σ (X i) = (1 : WithTop ℤ) := by simp [X]

private lemma finTwo_degree_eq_one_iff (α : Fin 2 →₀ ℕ) :
    α.degree = 1 ↔ α = Finsupp.single 0 1 ∨ α = Finsupp.single 1 1 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have hsum : α.degree = α 0 + α 1 := by
    change (α.sum fun _ n ↦ n) = _; rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two]
  rcases (show α 0 = 1 ∧ α 1 = 0 ∨ α 0 = 0 ∧ α 1 = 1 by omega) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact .inl (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0, h1])
  · exact .inr (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0, h1])

/-- Canonical `k`-linear equivalence `(minTotalDegValuation k (Fin 2)).leaf 1 ≃ₗ[k] (Fin 2 → k)`. -/
noncomputable def leafOneEquivFinTwo :
    (minTotalDegValuation k (Fin 2)).leaf 1 ≃ₗ[k] (Fin 2 → k) := by
  let v := (minTotalDegValuation k (Fin 2)).toLinearValuation
  let φ : v.filtration 1 →ₗ[k] (Fin 2 → k) :=
    { toFun := fun f i ↦ f.val.coeff (Finsupp.single i 1), map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun c f ↦ by ext i; simp }
  have hne01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have hsurj : Function.Surjective φ := fun g ↦
    ⟨⟨g 0 • X 0 + g 1 • X 1, v.le_map_add
      ((minTotalDegValuation_X k (Fin 2) 0).symm.le.trans (v.le_map_smul (g 0) (X 0)))
      ((minTotalDegValuation_X k (Fin 2) 1).symm.le.trans (v.le_map_smul (g 1) (X 1)))⟩, by
      classical ext i; fin_cases i
      · change (g 0 • X 0 + g 1 • X 1 : MvPolynomial (Fin 2) k).coeff (Finsupp.single 0 1) = g 0
        simp [X, smul_monomial, coeff_monomial, hne01.symm]
      · change (g 0 • X 0 + g 1 • X 1 : MvPolynomial (Fin 2) k).coeff (Finsupp.single 1 1) = g 1
        simp [X, smul_monomial, coeff_monomial, hne01]⟩
  have hker : LinearMap.ker φ = (v.strictFiltration 1).comap (v.filtration 1).subtype := by
    ext f; rw [LinearMap.mem_ker, funext_iff, Submodule.mem_comap, Submodule.coe_subtype,
      v.mem_strictFiltration_iff]; change (∀ i : Fin 2, f.val.coeff (Finsupp.single i 1) = 0) ↔
        ((1 : ℤ) : WithTop ℤ) < minTotalDegValuation k (Fin 2) f.val
    rw [minTotalDegValuation_def, Finset.lt_inf_iff (WithTop.coe_lt_top (1 : ℤ))]
    refine ⟨fun h0 α hα ↦ ?_, fun hlt i ↦ by_contradiction fun hne ↦ ?_⟩
    · have hf2 : ((1 : ℤ) : WithTop ℤ) ≤ (f.val.support.inf _) := f.property
      have hge1 := hf2.trans (Finset.inf_le (s := f.val.support)
        (f := fun β : Fin 2 →₀ ℕ ↦ WithTop.some (β.sum fun _ n ↦ (n : ℤ))) hα)
      rw [sum_int_eq_degree] at hge1 ⊢; have h1 := WithTop.coe_le_coe.mp hge1
      have hne1 : α.degree ≠ 1 := fun heq ↦ (finTwo_degree_eq_one_iff α).mp heq |>.elim
        (fun h ↦ mem_support_iff.mp hα (h ▸ h0 0)) (fun h ↦ mem_support_iff.mp hα (h ▸ h0 1))
      exact WithTop.coe_lt_coe.mpr (by omega)
    · have hlt_i := hlt (Finsupp.single i 1) (mem_support_iff.mpr hne)
      rw [sum_int_eq_degree, show (Finsupp.single i 1).degree = 1 by simp] at hlt_i
      exact lt_irrefl _ hlt_i
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)

/-- The degree-one leaf of `minTotalDegValuation k (Fin 2)` has dimension `2` over `k`. -/
theorem finrank_leaf_one_minTotalDegValuation_fin_two :
    Module.finrank k ((minTotalDegValuation k (Fin 2)).leaf 1) = 2 :=
  (leafOneEquivFinTwo k).finrank_eq.trans (Module.finrank_fin_fun k)

/-- Negative witness: `minTotalDegValuation k (Fin 2)` does not have `≤ 1`-dimensional leaves. -/
theorem not_hasOneDimLeaves_minTotalDegValuation_fin_two :
    ¬ (minTotalDegValuation k (Fin 2)).HasOneDimLeaves := by
  rw [LinearValuation.hasOneDimLeaves_iff_finite_and_finrank_le_one]; intro h; have hle := (h 1).2
  rw [finrank_leaf_one_minTotalDegValuation_fin_two k] at hle; omega
end MinTotalDegValuation
end MvPolynomial
end
