module

public import PaperLib.Analysis.Polynomial.BernsteinLax

import PaperLib.Analysis.Polynomial.ConjReciprocalRoots
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Self-Inversive Polynomials: Multiplicity, Resultant Reality, and Cohn's Theorem

This module develops the root-multiplicity, resultant, and critical-point theory of
conjugate-reciprocal (self-inversive) polynomials in `ℂ[X]`:

1. **Conjugate-reciprocal reflection and root multiplicity**: expressing `F.conjReverse t` as
   `(F.reflect t).map (starRingEnd ℂ)` when coefficients above `t` vanish yields multiplicity
   preservation `(F.conjReverse t).rootMultiplicity (starRingEnd ℂ α)⁻¹ = F.rootMultiplicity α`
   for every nonzero `α : ℂ`, together with `IsRoot`, divisibility, zero-root, and multiset forms.
2. **Resultant reality and root-product factorization**: the degree-`t` resultant
   `F.resultant (F.conjReverse t) t t` is always real (via `Polynomial.resultant_reflect` and
   coefficient truncation), extends to the unparameterized resultant `F.resultant (F.conjReverse t)`
   when `F.natDegree = t` and either `F.coeff 0 ≠ 0` or `F.Monic`, and factors completely over any
   enumeration `α : Fin t → ℂ` of the roots (including when `F.coeff 0 = 0`) as well as over
   `F.roots ×ˢ F.roots`.
3. **Self-inversive derivative identity and Cohn's theorem (1922)**: for `1 ≤ d` and
   `F ∈ TauCeti.conjReciprocalPolynomials d` of exact degree `d`,
   `X * F.derivative + F.derivative.conjReverse (d - 1) = (d : ℂ[X]) * F`, and all roots of `F`
   lie on the unit circle `‖z‖ = 1` if and only if all roots of `F.derivative` lie in the closed
   unit disk `‖w‖ ≤ 1`, illustrated by positive and sharpness witnesses on `ℂ[X]`.

## Main declarations

- `Polynomial.conjReverse_eq_map_reflect`, `Polynomial.conjReverse_prod`,
  `Polynomial.natDegree_conjReverse_eq_of_coeff_zero_ne_zero`,
  `Polynomial.rootMultiplicity_conjReverse_eq`,
  `Polynomial.rootMultiplicity_conjReverse_eq_of_isRoot`,
  `Polynomial.isRoot_conjReverse_inv_conj_iff`, `Polynomial.pow_X_sub_C_dvd_conjReverse_iff`,
  `Polynomial.rootMultiplicity_inv_conj_eq_of_mem_conjReciprocal`,
  `Polynomial.rootMultiplicity_conjReverse_zero`, `Polynomial.roots_conjReverse`.
- `Polynomial.im_resultant_conjReverse_eq_zero`,
  `Polynomial.im_resultant_conjReverse_eq_zero_of_coeff_zero_ne_zero`,
  `Polynomial.Monic.im_resultant_conjReverse_eq_zero`,
  `Polynomial.resultant_C_mul_prod_X_sub_C_conjReverse`,
  `Polynomial.resultant_conjReverse_eq_prod_roots`,
  `Polynomial.exists_roots_resultant_conjReverse_eq_prod`,
  `Polynomial.resultant_conjReverse_eq_prod_multiset`,
  `Polynomial.resultant_conjReverse_eq_zero_iff_exists_root_mul_conj`.
- `Polynomial.X_mul_derivative_add_conjReverse_derivative`,
  `Polynomial.all_roots_norm_eq_one_iff_derivative_norm_le_one`,
  and positive/negative witnesses (`X^2 + 1`, `X^3 + X^2 + X + 1`, `X^2 + 3*X + 1`, `X - 2`, `X`).

## References

* Hua-Lin Huang, Yiming Liu, Yilun Tang, *On the Real Waring Rank of a Biharmonic Form*,
  arXiv:2610.17565 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real

namespace Polynomial

/-! ### Conjugate-Reciprocal Reflection and Root Multiplicity -/

section RootMultiplicity

/-- When all coefficients of `F` strictly above `t` vanish, `F.conjReverse t` equals
`(F.reflect t).map (starRingEnd ℂ)`. -/
theorem conjReverse_eq_map_reflect {t : ℕ} {F : ℂ[X]} (hdeg : ∀ j > t, F.coeff j = 0) :
    F.conjReverse t = (F.reflect t).map (starRingEnd ℂ) := by
  ext j
  rw [coeff_conjReverse, coeff_map, coeff_reflect]
  split_ifs with hj
  · rw [revAt_le hj]
  · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hj), hdeg j (Nat.lt_of_not_ge hj), map_zero]

/-- If all coefficients of `F` strictly above `t` vanish, then `F.conjReverse t = 0 ↔ F = 0`. -/
theorem conjReverse_eq_zero_iff {t : ℕ} {F : ℂ[X]} (hdeg : ∀ j > t, F.coeff j = 0) :
    F.conjReverse t = 0 ↔ F = 0 := by
  rw [conjReverse_eq_map_reflect hdeg, Polynomial.map_eq_zero_iff (starRingEnd ℂ).injective,
    reflect_eq_zero_iff]

/-- Degree bound for `Polynomial.conjReverse`. -/
theorem natDegree_conjReverse_le (t : ℕ) (F : ℂ[X]) : (F.conjReverse t).natDegree ≤ t :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ coeff_conjReverse_eq_zero_of_gt hj

/-- When `F.coeff 0 ≠ 0`, `F.conjReverse t` has exact natural degree `t`. -/
theorem natDegree_conjReverse_eq_of_coeff_zero_ne_zero {t : ℕ} {F : ℂ[X]} (h0 : F.coeff 0 ≠ 0) :
    (F.conjReverse t).natDegree = t := by
  refine le_antisymm (natDegree_conjReverse_le t F) (le_natDegree_of_ne_zero ?_)
  rw [coeff_conjReverse, ite_eq_left le_rfl, Nat.sub_self]
  exact mt (map_eq_zero (starRingEnd ℂ)).mp h0

/-- Graded multiplicativity of `Polynomial.conjReverse` over finite products. -/
theorem conjReverse_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (N : ι → ℕ)
    (h : ∀ i ∈ s, ∀ j > N i, (f i).coeff j = 0) :
    (∏ i ∈ s, f i).conjReverse (∑ i ∈ s, N i) = ∏ i ∈ s, (f i).conjReverse (N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_deg : ∀ j > ∑ i ∈ s, N i, (∏ i ∈ s, f i).coeff j = 0 := fun j hj ↦ by
      refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ((natDegree_prod_le _ _).trans ?_) hj)
      exact Finset.sum_le_sum fun i hi ↦
        natDegree_le_iff_coeff_eq_zero.mpr (h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      conjReverse_mul (h a (Finset.mem_insert_self a s)) hs_deg,
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- For `F : ℂ[X]` with coefficients above `t` vanishing and any nonzero `α : ℂ`, the root
multiplicity of `(starRingEnd ℂ α)⁻¹` in `F.conjReverse t` equals `F.rootMultiplicity α`. -/
theorem rootMultiplicity_conjReverse_eq {t : ℕ} {F : ℂ[X]}
    (hdeg : ∀ j > t, F.coeff j = 0) {α : ℂ} (hα : α ≠ 0) :
    (F.conjReverse t).rootMultiplicity (starRingEnd ℂ α)⁻¹ = F.rootMultiplicity α := by
  rw [conjReverse_eq_map_reflect hdeg, ← map_inv₀ (starRingEnd ℂ),
    ← eq_rootMultiplicity_map (starRingEnd ℂ).injective]
  have hle : F.natDegree ≤ t := natDegree_le_iff_coeff_eq_zero.mpr hdeg
  simpa using F.rootMultiplicity_reflect_eq_inv hle (inv_ne_zero hα)

/-- `IsRoot` form of `Polynomial.rootMultiplicity_conjReverse_eq` when `F.coeff 0 ≠ 0`. -/
theorem rootMultiplicity_conjReverse_eq_of_isRoot {t : ℕ} {F : ℂ[X]}
    (hdeg : ∀ j > t, F.coeff j = 0) (h0 : F.coeff 0 ≠ 0) {α : ℂ} (hα : F.IsRoot α) :
    (F.conjReverse t).IsRoot (starRingEnd ℂ α)⁻¹ ∧
      (F.conjReverse t).rootMultiplicity (starRingEnd ℂ α)⁻¹ = F.rootMultiplicity α := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact h0 (by simpa [IsRoot.def, coeff_zero_eq_eval_zero] using hα)
  have hmult := rootMultiplicity_conjReverse_eq hdeg hα0
  have hF0 : F ≠ 0 := fun h ↦ h0 (by simp [h])
  have hcr0 : F.conjReverse t ≠ 0 := (conjReverse_eq_zero_iff hdeg).not.mpr hF0
  refine ⟨(rootMultiplicity_pos hcr0).mp ?_, hmult⟩
  rw [hmult]
  exact (rootMultiplicity_pos hF0).mpr hα

/-- Equivalence of nonzero roots under `Polynomial.conjReverse`. -/
theorem isRoot_conjReverse_inv_conj_iff {t : ℕ} {F : ℂ[X]}
    (hdeg : ∀ j > t, F.coeff j = 0) {α : ℂ} (hα : α ≠ 0) :
    (F.conjReverse t).IsRoot (starRingEnd ℂ α)⁻¹ ↔ F.IsRoot α :=
  (eval_conjReverse_eq_zero_iff hdeg (inv_ne_zero (mt (map_eq_zero _).mp hα))).trans
    (by simp)

/-- Divisibility equivalence `(X - C (starRingEnd ℂ α)⁻¹) ^ m ∣ F.conjReverse t ↔ (X - C α) ^ m ∣ F`
for nonzero `α : ℂ` when coefficients of `F` above `t` vanish. -/
theorem pow_X_sub_C_dvd_conjReverse_iff {t : ℕ} {F : ℂ[X]}
    (hdeg : ∀ j > t, F.coeff j = 0) {α : ℂ} (hα : α ≠ 0) (m : ℕ) :
    (X - C (starRingEnd ℂ α)⁻¹) ^ m ∣ F.conjReverse t ↔ (X - C α) ^ m ∣ F := by
  by_cases hF0 : F = 0
  · subst hF0; simp
  have hcr0 : F.conjReverse t ≠ 0 := (conjReverse_eq_zero_iff hdeg).not.mpr hF0
  rw [← le_rootMultiplicity_iff hcr0, ← le_rootMultiplicity_iff hF0,
    rootMultiplicity_conjReverse_eq hdeg hα]

/-- A conjugate-reciprocal polynomial has equal root multiplicities at `α` and `(starRingEnd ℂ α)⁻¹`
for every nonzero `α : ℂ`. -/
theorem rootMultiplicity_inv_conj_eq_of_mem_conjReciprocal {t : ℕ} {F : ℂ[X]}
    (hF : F ∈ TauCeti.conjReciprocalPolynomials t) {α : ℂ} (hα : α ≠ 0) :
    F.rootMultiplicity (starRingEnd ℂ α)⁻¹ = F.rootMultiplicity α := by
  obtain ⟨hdeg, hfix⟩ := mem_conjReciprocalPolynomials_iff_conjReverse_eq_self.mp hF
  simpa [hfix] using rootMultiplicity_conjReverse_eq hdeg hα

/-- For nonzero `F` with coefficients above `t` vanishing, the multiplicity of `0` in
`F.conjReverse t` equals the degree drop `t - F.natDegree`. -/
theorem rootMultiplicity_conjReverse_zero {t : ℕ} {F : ℂ[X]} (hF : F ≠ 0)
    (hdeg : ∀ j > t, F.coeff j = 0) :
    (F.conjReverse t).rootMultiplicity 0 = t - F.natDegree := by
  rw [conjReverse_eq_map_reflect hdeg]
  have hinj := (starRingEnd ℂ).injective
  have h0 : (0 : ℂ) = starRingEnd ℂ 0 := (map_zero _).symm
  rw [h0, ← eq_rootMultiplicity_map hinj]
  exact F.rootMultiplicity_reflect_zero hF (natDegree_le_iff_coeff_eq_zero.mpr hdeg)

/-- When `F.natDegree = t` and `F.coeff 0 ≠ 0`, the root multiset of `F.conjReverse t` is the
image of `F.roots` under `α ↦ (starRingEnd ℂ α)⁻¹`. -/
theorem roots_conjReverse {t : ℕ} {F : ℂ[X]} (hdeg : F.natDegree = t) (h0 : F.coeff 0 ≠ 0) :
    (F.conjReverse t).roots = F.roots.map fun α ↦ (starRingEnd ℂ α)⁻¹ := by
  classical
  have hdeg' : ∀ j > t, F.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hj)
  have hF0 : F ≠ 0 := fun h ↦ h0 (by simp [h])
  have hno0 : (0 : ℂ) ∉ F.roots := fun hmem ↦
    h0 (by simpa [IsRoot.def, coeff_zero_eq_eval_zero] using (mem_roots hF0).mp hmem)
  ext β
  rw [count_roots]
  by_cases hβ : β = 0
  · subst hβ
    rw [rootMultiplicity_conjReverse_zero hF0 hdeg', hdeg, Nat.sub_self, eq_comm,
      Multiset.count_eq_zero]
    rintro hmem
    obtain ⟨α, hα, hαeq⟩ := Multiset.mem_map.mp hmem
    have hα0 : α = 0 := by simpa using inv_eq_zero.mp hαeq
    exact hno0 (hα0 ▸ hα)
  · have hβ_eq : (starRingEnd ℂ (starRingEnd ℂ β)⁻¹)⁻¹ = β := by simp
    conv_lhs => rw [← hβ_eq]
    conv_rhs => rw [← hβ_eq]
    rw [Multiset.count_map_eq_count' (fun α ↦ (starRingEnd ℂ α)⁻¹)]
    · rw [count_roots]
      have hinv : (starRingEnd ℂ β)⁻¹ ≠ 0 :=
        inv_ne_zero (mt (map_eq_zero (starRingEnd ℂ)).mp hβ)
      exact rootMultiplicity_conjReverse_eq hdeg' hinv
    · intro x y hxy
      have hx : starRingEnd ℂ x = starRingEnd ℂ y := by
        simpa using congrArg Inv.inv hxy
      exact (starRingEnd ℂ).injective hx

end RootMultiplicity

/-! ### Resultant Reality and Root-Product Factorization -/

section Resultant

/-- The degree-`t` resultant of `F` and `F.conjReverse t` is invariant under complex conjugation. -/
theorem conj_resultant_conjReverse (F : ℂ[X]) (t : ℕ) :
    starRingEnd ℂ (F.resultant (F.conjReverse t) t t) = F.resultant (F.conjReverse t) t t := by
  set σ := starRingEnd ℂ
  rw [← resultant_map_map F (F.conjReverse t) t t σ]
  have hcongr : (F.map σ).resultant ((F.conjReverse t).map σ) t t =
      ((F.conjReverse t).reflect t).resultant (F.reflect t) t t := by
    refine resultant_congr_of_coeff_eq (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [coeff_map, coeff_reflect, revAt_le hk, coeff_conjReverse, ite_eq_left (Nat.sub_le t k),
        Nat.sub_sub_self hk]
    · rw [coeff_map, coeff_reflect, revAt_le hk, coeff_conjReverse, ite_eq_left hk]
      simp [σ]
  rw [hcongr, resultant_reflect, resultant_comm (F.conjReverse t) F t t, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- For every `F : ℂ[X]` and `t : ℕ`, the resultant `F.resultant (F.conjReverse t) t t` is real. -/
theorem im_resultant_conjReverse_eq_zero (F : ℂ[X]) (t : ℕ) :
    (F.resultant (F.conjReverse t) t t).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_resultant_conjReverse F t)

/-- When `F.natDegree = t` and `F.coeff 0 ≠ 0`, the unparameterized resultant
`F.resultant (F.conjReverse t)` is real. -/
theorem im_resultant_conjReverse_eq_zero_of_coeff_zero_ne_zero {t : ℕ} {F : ℂ[X]}
    (hdeg : F.natDegree = t) (h0 : F.coeff 0 ≠ 0) :
    (F.resultant (F.conjReverse t)).im = 0 := by
  have hcr : (F.conjReverse t).natDegree = t := natDegree_conjReverse_eq_of_coeff_zero_ne_zero h0
  change (F.resultant (F.conjReverse t) F.natDegree (F.conjReverse t).natDegree).im = 0
  rw [hdeg, hcr]
  exact im_resultant_conjReverse_eq_zero F t

/-- When `F` is monic of degree `t`, the unparameterized resultant
`F.resultant (F.conjReverse t)` is real (even if `F.coeff 0 = 0`). -/
theorem Monic.im_resultant_conjReverse_eq_zero {t : ℕ} {F : ℂ[X]}
    (hmon : F.Monic) (hdeg : F.natDegree = t) :
    (F.resultant (F.conjReverse t)).im = 0 := by
  have hle : (F.conjReverse t).natDegree ≤ t := natDegree_conjReverse_le t F
  rw [← hmon.resultant_of_le hle, hdeg]
  exact Polynomial.im_resultant_conjReverse_eq_zero F t

private lemma resultant_mul_right_of_natDegree_le {R : Type*} [CommRing R] {f g₁ g₂ : R[X]}
    {m n₁ n₂ : ℕ} (hf : f.natDegree ≤ m) (hg₁ : g₁.natDegree ≤ n₁)
    (hg₂ : g₂.natDegree ≤ n₂) :
    f.resultant (g₁ * g₂) m (n₁ + n₂) = f.resultant g₁ m n₁ * f.resultant g₂ m n₂ := by
  rw [resultant_comm, resultant_mul_left_of_natDegree_le hg₁ hg₂ hf,
    resultant_comm g₁ f n₁ m, resultant_comm g₂ f n₂ m]
  have h1 : ∀ a : ℕ, (-1 : R) ^ a * (-1 : R) ^ a = 1 := fun a ↦ by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [show (-1 : R) ^ (m * (n₁ + n₂)) = (-1 : R) ^ (n₁ * m) * (-1 : R) ^ (n₂ * m) by
    rw [← pow_add, mul_add, mul_comm m n₁, mul_comm m n₂]]
  calc
    (-1 : R) ^ (n₁ * m) * (-1 : R) ^ (n₂ * m) *
        ((-1 : R) ^ (n₁ * m) * f.resultant g₁ m n₁ *
          ((-1 : R) ^ (n₂ * m) * f.resultant g₂ m n₂))
        = ((-1 : R) ^ (n₁ * m) * (-1 : R) ^ (n₁ * m)) *
            ((-1 : R) ^ (n₂ * m) * (-1 : R) ^ (n₂ * m)) *
            (f.resultant g₁ m n₁ * f.resultant g₂ m n₂) := by ring
    _ = f.resultant g₁ m n₁ * f.resultant g₂ m n₂ := by rw [h1, h1, one_mul, one_mul]

private lemma resultant_prod_left_of_natDegree_le {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R[X]) (g : R[X]) (m : ι → ℕ) (n : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ m i) (hg : g.natDegree ≤ n) :
    (∏ i ∈ s, f i).resultant g (∑ i ∈ s, m i) n = ∏ i ∈ s, (f i).resultant g (m i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hprod : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, m i :=
      (natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      resultant_mul_left_of_natDegree_le (hf a (Finset.mem_insert_self a s)) hprod hg,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma resultant_prod_right_of_natDegree_le {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : R[X]) (g : ι → R[X]) (m : ℕ) (n : ι → ℕ)
    (hf : f.natDegree ≤ m) (hg : ∀ i ∈ s, (g i).natDegree ≤ n i) :
    f.resultant (∏ i ∈ s, g i) m (∑ i ∈ s, n i) = ∏ i ∈ s, f.resultant (g i) m (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hprod : (∏ i ∈ s, g i).natDegree ≤ ∑ i ∈ s, n i :=
      (natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      resultant_mul_right_of_natDegree_le hf (hg a (Finset.mem_insert_self a s)) hprod,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma natDegree_one_sub_C_mul_X_le (c : ℂ) : (1 - C c * X).natDegree ≤ 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_sub, coeff_one, coeff_C_mul_X, ite_eq_right (by omega), ite_eq_right (by omega),
      sub_zero]

private lemma conjReverse_one_X_sub_C (a : ℂ) :
    (X - C a).conjReverse 1 = 1 - C (starRingEnd ℂ a) * X := by
  rw [conjReverse_sub, ← pow_one (X : ℂ[X]), conjReverse_X_pow le_rfl, Nat.sub_self, pow_zero,
    conjReverse_C, ← C_mul_X_pow_eq_monomial, pow_one]

private lemma prod_fin_sq_split (t : ℕ) (α : Fin t → ℂ) :
    ∏ i : Fin t, ∏ j : Fin t, (1 - α i * starRingEnd ℂ (α j)) =
      (∏ i : Fin t, (1 - (‖α i‖ ^ 2 : ℂ))) *
        ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, ((‖1 - α i * starRingEnd ℂ (α j)‖ ^ 2 : ℝ) : ℂ) := by
  let f : Fin t → Fin t → ℂ := fun i j ↦ 1 - α i * starRingEnd ℂ (α j)
  have hdiag : ∀ i : Fin t, f i i = 1 - (‖α i‖ ^ 2 : ℂ) := fun i ↦ by
    dsimp [f]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hpair : ∀ i j : Fin t,
      f i j * f j i = ((‖1 - α i * starRingEnd ℂ (α j)‖ ^ 2 : ℝ) : ℂ) := fun i j ↦ by
    dsimp [f]
    have hconj : starRingEnd ℂ (1 - α i * starRingEnd ℂ (α j)) =
        1 - α j * starRingEnd ℂ (α i) := by
      simp only [map_sub, map_one, map_mul, Complex.conj_conj, mul_comm]
    rw [← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrow : ∀ i : Fin t,
      ∏ j : Fin t, f i j =
        f i i * (∏ j ∈ Finset.Iio i, f i j) * (∏ j ∈ Finset.Ioi i, f i j) := fun i ↦ by
    have huniv : (Finset.univ : Finset (Fin t)) =
        insert i (Finset.Iio i ∪ Finset.Ioi i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi, true_iff]
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hdisj1 : i ∉ Finset.Iio i ∪ Finset.Ioi i := by simp
    have hdisj2 : Disjoint (Finset.Iio i) (Finset.Ioi i) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        rw [Finset.mem_Iio] at hj1
        rw [Finset.mem_Ioi] at hj2
        exact absurd (hj1.trans hj2) (lt_irrefl j)
    rw [huniv, Finset.prod_insert hdisj1, Finset.prod_union hdisj2]
    ring
  have hflip :
      (∏ i : Fin t, ∏ j ∈ Finset.Iio i, f i j) =
        ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, f j i := by
    let T₁ := Finset.univ.sigma fun i : Fin t ↦ Finset.Ioi i
    let T₂ := Finset.univ.sigma fun i : Fin t ↦ Finset.Iio i
    have hT₁ : (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, f j i) = ∏ p ∈ T₁, f p.2 p.1 := by
      simpa [T₁] using (Finset.prod_sigma Finset.univ (fun i : Fin t ↦ Finset.Ioi i)
        (fun p ↦ f p.2 p.1)).symm
    have hT₂ : (∏ i : Fin t, ∏ j ∈ Finset.Iio i, f i j) = ∏ p ∈ T₂, f p.1 p.2 := by
      simpa [T₂] using (Finset.prod_sigma Finset.univ (fun i : Fin t ↦ Finset.Iio i)
        (fun p ↦ f p.1 p.2)).symm
    rw [hT₁, hT₂]
    refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, ?_, rfl⟩) (fun _ _ ↦ rfl)
    · simp only [T₁, T₂, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
        true_and] at hp ⊢
      exact hp
    · cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; simp [h]
    · simp only [T₁, T₂, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
        true_and] at hq ⊢
      exact hq
  calc
    ∏ i : Fin t, ∏ j : Fin t, f i j
        = ∏ i : Fin t, (f i i * (∏ j ∈ Finset.Iio i, f i j) * (∏ j ∈ Finset.Ioi i, f i j)) :=
          Finset.prod_congr rfl fun i _ ↦ hrow i
    _ = (∏ i : Fin t, f i i) *
          ((∏ i : Fin t, ∏ j ∈ Finset.Iio i, f i j) *
            (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, f i j)) := by
          simp only [Finset.prod_mul_distrib, mul_assoc]
    _ = (∏ i : Fin t, f i i) *
          ((∏ i : Fin t, ∏ j ∈ Finset.Ioi i, f j i) *
            (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, f i j)) := by rw [hflip]
    _ = (∏ i : Fin t, (1 - (‖α i‖ ^ 2 : ℂ))) *
          ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, ((‖1 - α i * starRingEnd ℂ (α j)‖ ^ 2 : ℝ) : ℂ) := by
          congr 1
          · exact Finset.prod_congr rfl fun i _ ↦ hdiag i
          · rw [mul_comm, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ ↦ hpair i j

/-- Explicit root-product formula for the degree-`t` resultant of `C c * ∏ i : Fin t, (X - C (α i))`
and its conjugate-reciprocal reflection. -/
theorem resultant_C_mul_prod_X_sub_C_conjReverse (c : ℂ) (t : ℕ) (α : Fin t → ℂ) :
    (C c * ∏ i : Fin t, (X - C (α i))).resultant
      ((C c * ∏ i : Fin t, (X - C (α i))).conjReverse t) t t =
      ((‖c‖ ^ (2 * t) : ℝ) : ℂ) * (∏ i : Fin t, (1 - (‖α i‖ ^ 2 : ℂ))) *
        ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, ((‖1 - α i * starRingEnd ℂ (α j)‖ ^ 2 : ℝ) : ℂ) := by
  let P : ℂ[X] := ∏ i : Fin t, (X - C (α i))
  let Q : ℂ[X] := ∏ i : Fin t, (1 - C (starRingEnd ℂ (α i)) * X)
  have hP_deg : ∀ j > t, P.coeff j = 0 := fun j hj ↦ by
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ((natDegree_prod_le _ _).trans ?_) hj)
    have hsum : ∑ _i : Fin t, (X - C (α _i)).natDegree ≤ ∑ _i : Fin t, 1 :=
      Finset.sum_le_sum fun i _ ↦ natDegree_X_sub_C_le _
    exact hsum.trans_eq (by simp)
  have hC_deg : ∀ j > 0, (C c).coeff j = 0 := fun j hj ↦ coeff_C_of_ne_zero hj.ne'
  have hcr : (C c * P).conjReverse t = C (starRingEnd ℂ c) * Q := by
    rw [show t = 0 + t from (zero_add t).symm, conjReverse_mul hC_deg hP_deg, conjReverse_C]
    simp only [monomial_zero_left]
    congr 1
    have hsum1 : ∑ _i : Fin t, 1 = t := by simp
    have hprod : P.conjReverse (∑ _i : Fin t, 1) = ∏ i : Fin t, (X - C (α i)).conjReverse 1 :=
      conjReverse_prod Finset.univ (fun i ↦ X - C (α i)) (fun _ ↦ 1)
        fun i _ j hj ↦ coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_X_sub_C_le _) hj)
    rw [← hsum1, hprod]
    exact Finset.prod_congr rfl fun i _ ↦ conjReverse_one_X_sub_C (α i)
  rw [hcr, resultant_C_mul_left, resultant_C_mul_right]
  have hc_norm : c ^ t * starRingEnd ℂ c ^ t = ((‖c‖ ^ (2 * t) : ℝ) : ℂ) := by
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul,
      mul_comm 2 t]
  have hQ_nat : Q.natDegree ≤ ∑ _i : Fin t, 1 := (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ natDegree_one_sub_C_mul_X_le _)
  have hPQ : P.resultant Q t t =
      ∏ i : Fin t, ∏ j : Fin t, (1 - α i * starRingEnd ℂ (α j)) := by
    have hleft : P.resultant Q (∑ _i : Fin t, 1) t =
        ∏ i : Fin t, (X - C (α i)).resultant Q 1 t :=
      resultant_prod_left_of_natDegree_le Finset.univ _ Q (fun _ ↦ 1) t
        (fun i _ ↦ natDegree_X_sub_C_le _) (by simpa using hQ_nat)
    have hright : ∀ i : Fin t, (X - C (α i)).resultant Q 1 (∑ _j : Fin t, 1) =
        ∏ j : Fin t, (X - C (α i)).resultant (1 - C (starRingEnd ℂ (α j)) * X) 1 1 := fun i ↦
      resultant_prod_right_of_natDegree_le Finset.univ _ _ 1 (fun _ ↦ 1)
        (natDegree_X_sub_C_le _) (fun j _ ↦ natDegree_one_sub_C_mul_X_le _)
    have heach : ∀ i j : Fin t,
        (X - C (α i)).resultant (1 - C (starRingEnd ℂ (α j)) * X) 1 1 =
          1 - α i * starRingEnd ℂ (α j) := fun i j ↦ by
      rw [resultant_X_sub_C_left _ _ _ (natDegree_one_sub_C_mul_X_le _), eval_sub, eval_one,
        eval_mul, eval_C, eval_X, mul_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      at hleft hright
    rw [hleft]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hright i]
    exact Finset.prod_congr rfl fun j _ ↦ heach i j
  rw [← mul_assoc, hc_norm, hPQ, prod_fin_sq_split, mul_assoc]

/-- Root-product formula for `F.resultant (F.conjReverse t) t t` given a linear factorization
`F = C F.leadingCoeff * ∏ i : Fin t, (X - C (α i))` (including when `F.coeff 0 = 0`). -/
theorem resultant_conjReverse_eq_prod_roots (F : ℂ[X]) {t : ℕ} {α : Fin t → ℂ}
    (hfac : F = C F.leadingCoeff * ∏ i : Fin t, (X - C (α i))) :
    F.resultant (F.conjReverse t) t t =
      ((‖F.leadingCoeff‖ ^ (2 * t) : ℝ) : ℂ) * (∏ i : Fin t, (1 - (‖α i‖ ^ 2 : ℂ))) *
        ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, ((‖1 - α i * starRingEnd ℂ (α j)‖ ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rw [hfac]
  exact resultant_C_mul_prod_X_sub_C_conjReverse F.leadingCoeff t α

/-- Unparameterized form of `Polynomial.resultant_conjReverse_eq_prod_roots` when
`F.natDegree = t` and `F.coeff 0 ≠ 0`. -/
theorem resultant_conjReverse_eq_prod_roots_of_coeff_zero_ne_zero {F : ℂ[X]} {t : ℕ}
    {α : Fin t → ℂ} (hdeg : F.natDegree = t) (h0 : F.coeff 0 ≠ 0)
    (hfac : F = C F.leadingCoeff * ∏ i : Fin t, (X - C (α i))) :
    F.resultant (F.conjReverse t) =
      ((‖F.leadingCoeff‖ ^ (2 * t) : ℝ) : ℂ) * (∏ i : Fin t, (1 - (‖α i‖ ^ 2 : ℂ))) *
        ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, ((‖1 - α i * starRingEnd ℂ (α j)‖ ^ 2 : ℝ) : ℂ) := by
  have hcr : (F.conjReverse t).natDegree = t := natDegree_conjReverse_eq_of_coeff_zero_ne_zero h0
  change F.resultant (F.conjReverse t) F.natDegree (F.conjReverse t).natDegree = _
  rw [hdeg, hcr]
  exact resultant_conjReverse_eq_prod_roots F hfac

/-- Every `F : ℂ[X]` of degree `t` admits a root enumeration `α : Fin t → ℂ` satisfying the
root-product factorization of `F.resultant (F.conjReverse t) t t`. -/
theorem exists_roots_resultant_conjReverse_eq_prod {t : ℕ} (F : ℂ[X]) (hdeg : F.natDegree = t) :
    ∃ α : Fin t → ℂ, F = C F.leadingCoeff * ∏ i : Fin t, (X - C (α i)) ∧
      F.resultant (F.conjReverse t) t t =
        ((‖F.leadingCoeff‖ ^ (2 * t) : ℝ) : ℂ) * (∏ i : Fin t, (1 - (‖α i‖ ^ 2 : ℂ))) *
          ∏ i : Fin t, ∏ j ∈ Finset.Ioi i,
            ((‖1 - α i * starRingEnd ℂ (α j)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨α, hα⟩ := (exists_isRootEnumeration_iff_splits (R := ℂ) (f := F) (L := ℂ)
    (ι := Fin t) (by simp [hdeg])).2 (by simpa using IsAlgClosed.splits F)
  have hfac : F = C F.leadingCoeff * ∏ i : Fin t, (X - C (α i)) := by
    simpa using hα.eq_C_mul_prod_X_sub_C (by simp [hdeg])
  exact ⟨α, hfac, resultant_conjReverse_eq_prod_roots F hfac⟩

/-- Multiset root-product formula for `F.resultant (F.conjReverse t) t t` when
`F.natDegree = t` (including when `F.coeff 0 = 0`). -/
theorem resultant_conjReverse_eq_prod_multiset {t : ℕ} (F : ℂ[X]) (hdeg : F.natDegree = t) :
    F.resultant (F.conjReverse t) t t =
      ((‖F.leadingCoeff‖ ^ (2 * t) : ℝ) : ℂ) *
        ((F.roots ×ˢ F.roots).map fun p ↦ 1 - p.1 * starRingEnd ℂ p.2).prod := by
  obtain ⟨α, hα⟩ := (exists_isRootEnumeration_iff_splits (R := ℂ) (f := F) (L := ℂ)
    (ι := Fin t) (by simp [hdeg])).2 (by simpa using IsAlgClosed.splits F)
  have hfac : F = C F.leadingCoeff * ∏ i : Fin t, (X - C (α i)) := by
    simpa using hα.eq_C_mul_prod_X_sub_C (by simp [hdeg])
  have hroots : F.roots = Finset.univ.val.map α := by
    simpa using isRootEnumeration_iff.mp hα
  have hprod_fin :
      ∏ i : Fin t, ∏ j : Fin t, (1 - α i * starRingEnd ℂ (α j)) =
        ((F.roots ×ˢ F.roots).map fun p ↦ 1 - p.1 * starRingEnd ℂ p.2).prod := by
    rw [hroots, Multiset.prod_map_product_eq_prod_prod]
    simp only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
  rw [resultant_conjReverse_eq_prod_roots F hfac, mul_assoc, ← prod_fin_sq_split t α, hprod_fin]

/-- Unparameterized multiset root-product formula for `F.resultant (F.conjReverse t)` when
`F.natDegree = t` and `F.coeff 0 ≠ 0`. -/
theorem resultant_conjReverse_eq_prod_multiset_of_coeff_zero_ne_zero {t : ℕ} (F : ℂ[X])
    (hdeg : F.natDegree = t) (h0 : F.coeff 0 ≠ 0) :
    F.resultant (F.conjReverse t) =
      ((‖F.leadingCoeff‖ ^ (2 * t) : ℝ) : ℂ) *
        ((F.roots ×ˢ F.roots).map fun p ↦ 1 - p.1 * starRingEnd ℂ p.2).prod := by
  have hcr : (F.conjReverse t).natDegree = t := natDegree_conjReverse_eq_of_coeff_zero_ne_zero h0
  change F.resultant (F.conjReverse t) F.natDegree (F.conjReverse t).natDegree = _
  rw [hdeg, hcr]
  exact resultant_conjReverse_eq_prod_multiset F hdeg

/-- Vanishing of `F.resultant (F.conjReverse t) t t` for nonzero `F` of degree `t` is equivalent
to the existence of roots `α, β` of `F` with `α * starRingEnd ℂ β = 1`. -/
theorem resultant_conjReverse_eq_zero_iff_exists_root_mul_conj {t : ℕ} {F : ℂ[X]}
    (hF : F ≠ 0) (hdeg : F.natDegree = t) :
    F.resultant (F.conjReverse t) t t = 0 ↔
      ∃ α ∈ F.roots, ∃ β ∈ F.roots, α * starRingEnd ℂ β = 1 := by
  rw [resultant_conjReverse_eq_prod_multiset F hdeg, mul_eq_zero,
    Complex.ofReal_eq_zero, pow_eq_zero_iff', norm_eq_zero, leadingCoeff_eq_zero,
    or_iff_right (by rintro ⟨h, _⟩; exact hF h), Multiset.prod_eq_zero_iff]
  simp only [Multiset.mem_map, Multiset.mem_product, Prod.exists, sub_eq_zero,
    eq_comm (a := (1 : ℂ))]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩⟩

end Resultant

/-! ### Self-Inversive Derivative Identity and Cohn's Theorem -/

section CohnTheorem

/-- General conjugate-reciprocal derivative identity: for `1 ≤ d` and any `F : ℂ[X]`,
`X * (F.conjReverse d).derivative + F.derivative.conjReverse (d - 1) =
  (d : ℂ[X]) * F.conjReverse d`. -/
theorem X_mul_derivative_add_conjReverse_derivative_conjReverse {d : ℕ} (hd : 1 ≤ d)
    (F : ℂ[X]) :
    X * (F.conjReverse d).derivative + F.derivative.conjReverse (d - 1) =
      (d : ℂ[X]) * F.conjReverse d := by
  ext k
  rcases k with _ | k
  · rw [coeff_add, coeff_X_mul_zero, zero_add, coeff_conjReverse,
      ite_eq_left (Nat.zero_le (d - 1)), Nat.sub_zero, coeff_derivative, ← C_eq_natCast,
      coeff_C_mul, coeff_conjReverse, ite_eq_left (Nat.zero_le d), Nat.sub_zero,
      Nat.sub_add_cancel hd, map_mul, map_add, map_natCast, map_one,
      show (↑(d - 1) + 1 : ℂ) = d by rw [← Nat.cast_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hd]]
    ring
  · rw [coeff_add, coeff_X_mul, coeff_derivative, ← C_eq_natCast, coeff_C_mul]
    simp only [coeff_conjReverse]
    by_cases hk : k + 1 ≤ d
    · rw [ite_eq_left hk]
      by_cases h1 : k + 1 ≤ d - 1
      · have hk_lt : k + 1 < d := by omega
        have hsub : d - 1 - (k + 1) + 1 = d - (k + 1) := by omega
        rw [ite_eq_left h1, coeff_derivative, hsub, map_mul, map_add, map_natCast, map_one,
          show (↑(d - 1 - (k + 1)) + 1 : ℂ) = ↑(d - (k + 1)) by
            rw [← Nat.cast_succ, Nat.succ_eq_add_one, hsub],
          Nat.cast_sub hk_lt.le]
        push_cast
        ring
      · have hkd_eq : k + 1 = d := by omega
        have hkd_C : (d : ℂ) = (k : ℂ) + 1 := by exact_mod_cast hkd_eq.symm
        rw [ite_eq_right h1, hkd_eq, Nat.sub_self, add_zero, hkd_C]
        ring
    · have hgt : ¬ k + 1 ≤ d - 1 := by omega
      rw [ite_eq_right hk, ite_eq_right hgt, zero_mul, add_zero, mul_zero]

/-- **Self-inversive derivative identity**: for `1 ≤ d` and
`F ∈ TauCeti.conjReciprocalPolynomials d`,
`X * F.derivative + F.derivative.conjReverse (d - 1) = (d : ℂ[X]) * F`. -/
theorem X_mul_derivative_add_conjReverse_derivative {d : ℕ} (hd : 1 ≤ d) {F : ℂ[X]}
    (hF : F ∈ TauCeti.conjReciprocalPolynomials d) :
    X * F.derivative + F.derivative.conjReverse (d - 1) = (d : ℂ[X]) * F := by
  have hfix : F.conjReverse d = F :=
    (mem_conjReciprocalPolynomials_iff_conjReverse_eq_self.mp hF).2
  have hid := X_mul_derivative_add_conjReverse_derivative_conjReverse hd F
  rwa [hfix] at hid

/-- **Cohn's Self-Inversive Theorem (1922)**: for `1 ≤ d` and a degree-`d` conjugate-reciprocal
polynomial `F ∈ TauCeti.conjReciprocalPolynomials d` (`F.natDegree = d`), all roots of `F` lie on
the unit circle `‖z‖ = 1` if and only if all roots of `F.derivative` lie in the closed unit disk
`‖w‖ ≤ 1`. -/
theorem all_roots_norm_eq_one_iff_derivative_norm_le_one {d : ℕ} (hd : 1 ≤ d) {F : ℂ[X]}
    (hF : F ∈ TauCeti.conjReciprocalPolynomials d) (hdeg : F.natDegree = d) :
    (∀ z : ℂ, F.IsRoot z → ‖z‖ = 1) ↔ (∀ w : ℂ, F.derivative.IsRoot w → ‖w‖ ≤ 1) := by
  have hF0 : F ≠ 0 := by
    intro h0
    simp [h0] at hdeg
    omega
  have hdeg_pos : 0 < F.degree := natDegree_pos_iff_degree_pos.mp (hdeg ▸ hd)
  have hF'_ne : F.derivative ≠ 0 := by
    intro hd0
    have hcoeff : F.derivative.coeff (d - 1) = 0 := by rw [hd0, coeff_zero]
    rw [coeff_derivative, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd] at hcoeff
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlead : F.coeff d ≠ 0 := by
      rw [← hdeg, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hF0
    exact mul_ne_zero hlead hdC hcoeff
  constructor
  · intro hall w hw
    have hw_mem : w ∈ F.derivative.rootSet ℂ := (mem_rootSet_of_ne hF'_ne).mpr hw
    have hw_hull : w ∈ convexHull ℝ (F.rootSet ℂ) :=
      rootSet_derivative_subset_convexHull_rootSet hdeg_pos hw_mem
    have hsub : F.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hall z ((mem_rootSet_of_ne hF0).mp hz)).le
    have hw_ball : w ∈ Metric.closedBall (0 : ℂ) 1 :=
      (convex_closedBall (0 : ℂ) 1).convexHull_subset_iff.mpr hsub hw_hull
    rwa [Metric.mem_closedBall, dist_zero_right] at hw_ball
  · intro hderiv
    rw [← all_roots_norm_le_one_iff_norm_eq_one hF hF0 hdeg]
    intro z hz_root
    by_contra! hz_gt
    let G : ℂ[X] := F.derivative.conjReverse (d - 1)
    have hF'_deg : ∀ j > d - 1, F.derivative.coeff j = 0 := fun j hj ↦
      coeff_eq_zero_of_natDegree_lt ((natDegree_derivative_le F).trans_lt (by omega))
    have hG_deg : ∀ j > d - 1, G.coeff j = 0 := fun _ hj ↦ coeff_conjReverse_eq_zero_of_gt hj
    have hG_no_ball : ∀ w : ℂ, ‖w‖ < 1 → G.eval w ≠ 0 := by
      intro w hw hGw
      by_cases hw0 : w = 0
      · subst hw0
        rw [← coeff_zero_eq_eval_zero] at hGw
        dsimp only [G] at hGw
        rw [coeff_conjReverse, ite_eq_left (Nat.zero_le _), Nat.sub_zero, map_eq_zero,
          coeff_derivative, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd] at hGw
        have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hlead : F.coeff d ≠ 0 := by
          rw [← hdeg, ← leadingCoeff]
          exact leadingCoeff_ne_zero.mpr hF0
        exact mul_ne_zero hlead hdC hGw
      · have hw_root : F.derivative.IsRoot (starRingEnd ℂ w)⁻¹ :=
          (eval_conjReverse_eq_zero_iff hF'_deg hw0).mp hGw
        have hle := hderiv _ hw_root
        rw [norm_inv, Complex.norm_conj] at hle
        have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hw1 : 1 ≤ ‖w‖ := (inv_le_one_iff₀.mp hle).resolve_left hpos.not_ge
        exact hw.not_ge hw1
    have hext := norm_eval_le_norm_eval_conjReverse hG_deg hG_no_ball hz_gt.le
    rw [show G.conjReverse (d - 1) = F.derivative from conjReverse_conjReverse hF'_deg] at hext
    have hid := congrArg (eval z) (X_mul_derivative_add_conjReverse_derivative hd hF)
    rw [eval_add, eval_mul, eval_X, eval_natCast_mul, hz_root, mul_zero] at hid
    have hG_eq : G.eval z = -(z * F.derivative.eval z) := eq_neg_of_add_eq_zero_right hid
    rw [hG_eq, norm_neg, norm_mul] at hext
    have hF'z : F.derivative.eval z = 0 := by
      by_contra hne
      have hpos : 0 < ‖F.derivative.eval z‖ := norm_pos_iff.mpr hne
      nlinarith
    exact hz_gt.not_ge (hderiv z hF'z)

end CohnTheorem

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `X ^ 2 + 1` is degree-`2` conjugate-reciprocal, all its roots satisfy
`‖z‖ = 1`, all roots of its derivative `2 * X` satisfy `‖w‖ ≤ 1`, and its resultant with its
degree-`2` conjugate reverse vanishes. -/
theorem all_roots_norm_eq_one_and_deriv_X_sq_add_one :
    (X ^ 2 + 1 : ℂ[X]) ∈ TauCeti.conjReciprocalPolynomials 2 ∧
      (X ^ 2 + 1 : ℂ[X]).natDegree = 2 ∧
      (∀ z : ℂ, (X ^ 2 + 1 : ℂ[X]).IsRoot z → ‖z‖ = 1) ∧
      (∀ w : ℂ, (X ^ 2 + 1 : ℂ[X]).derivative.IsRoot w → ‖w‖ ≤ 1) ∧
      (X ^ 2 + 1 : ℂ[X]).resultant ((X ^ 2 + 1 : ℂ[X]).conjReverse 2) = 0 := by
  have hmem : (X ^ 2 + 1 : ℂ[X]) ∈ TauCeti.conjReciprocalPolynomials 2 :=
    (mem_conjReciprocalPolynomials_iff_conjReverse_eq_self (n := 2)).mpr
      ⟨fun m hm ↦ by
        rw [coeff_add, coeff_X_pow, coeff_one, ite_eq_right (by omega), ite_eq_right (by omega),
          add_zero],
        conjReverse_two_X_sq_add_one⟩
  have hdeg : (X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by compute_degree!
  have hroots : ∀ z : ℂ, (X ^ 2 + 1 : ℂ[X]).IsRoot z → ‖z‖ = 1 := fun z hz ↦ by
    rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hz
    have hz2 : z ^ 2 = -1 := eq_neg_of_add_eq_zero_left hz
    have hsq : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz2, norm_neg, norm_one]
    nlinarith [norm_nonneg z]
  have hderiv : ∀ w : ℂ, (X ^ 2 + 1 : ℂ[X]).derivative.IsRoot w → ‖w‖ ≤ 1 :=
    (all_roots_norm_eq_one_iff_derivative_norm_le_one (d := 2) (by omega) hmem hdeg).mp hroots
  have hres : (X ^ 2 + 1 : ℂ[X]).resultant ((X ^ 2 + 1 : ℂ[X]).conjReverse 2) = 0 := by
    rw [conjReverse_two_X_sq_add_one, resultant_self, hdeg]
    norm_num
  exact ⟨hmem, hdeg, hroots, hderiv, hres⟩

/-- Positive witness via Cohn's theorem: every root of `(X ^ 3 + X ^ 2 + X + 1).derivative`
lies in the closed unit disk `‖w‖ ≤ 1`. -/
theorem all_roots_norm_le_one_deriv_X_cube_add_X_sq_add_X_add_one :
    (X ^ 3 + X ^ 2 + X + 1 : ℂ[X]) ∈ TauCeti.conjReciprocalPolynomials 3 ∧
      (X ^ 3 + X ^ 2 + X + 1 : ℂ[X]).natDegree = 3 ∧
      ∀ w : ℂ, (X ^ 3 + X ^ 2 + X + 1 : ℂ[X]).derivative.IsRoot w → ‖w‖ ≤ 1 := by
  have hcub : (X ^ 3 + X ^ 2 + X + 1 : ℂ[X]) = conjReciprocalCubic 1 1 := by
    rw [conjReciprocalCubic_def]
    simp [add_assoc]
  have hmem : (X ^ 3 + X ^ 2 + X + 1 : ℂ[X]) ∈ TauCeti.conjReciprocalPolynomials 3 := by
    rw [hcub]
    exact mem_conjReciprocalPolynomials_conjReciprocalCubic 1
  have hdeg : (X ^ 3 + X ^ 2 + X + 1 : ℂ[X]).natDegree = 3 := by
    rw [hcub]
    exact natDegree_conjReciprocalCubic 1 1
  have hroots : ∀ z : ℂ, (X ^ 3 + X ^ 2 + X + 1 : ℂ[X]).IsRoot z → ‖z‖ = 1 := by
    rw [hcub]
    exact all_roots_norm_eq_one_conjReciprocalCubic_witness
  exact ⟨hmem, hdeg,
    (all_roots_norm_eq_one_iff_derivative_norm_le_one (d := 3) (by omega) hmem hdeg).mp hroots⟩

/-- Negative witness: `X ^ 2 + 3 * X + 1` is degree-`2` conjugate-reciprocal, and its derivative
`2 * X + 3` has the root `-3 / 2` strictly outside the closed unit disk. -/
theorem not_deriv_norm_le_one_X_sq_add_three_X_add_one :
    (X ^ 2 + 3 * X + 1 : ℂ[X]) ∈ TauCeti.conjReciprocalPolynomials 2 ∧
      (X ^ 2 + 3 * X + 1 : ℂ[X]).natDegree = 2 ∧
      (X ^ 2 + 3 * X + 1 : ℂ[X]).derivative.IsRoot (-3 / 2 : ℂ) ∧
      1 < ‖(-3 / 2 : ℂ)‖ ∧
      ¬ (∀ w : ℂ, (X ^ 2 + 3 * X + 1 : ℂ[X]).derivative.IsRoot w → ‖w‖ ≤ 1) := by
  have hmem : (X ^ 2 + 3 * X + 1 : ℂ[X]) ∈ TauCeti.conjReciprocalPolynomials 2 := by
    refine (mem_conjReciprocalPolynomials_iff_conjReverse_eq_self (n := 2)).mpr ⟨fun m hm ↦ ?_, ?_⟩
    · rw [coeff_add, coeff_add, coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_one,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    · ext j
      rw [coeff_conjReverse]
      rcases j with _ | _ | _ | k
      · simp [coeff_X_pow, coeff_X, coeff_one]
      · simp [coeff_X_pow, coeff_X, coeff_one, map_ofNat]
      · simp [coeff_X_pow, coeff_X, coeff_one]
      · simp only [show ¬ k + 3 ≤ 2 by omega, ↓reduceIte, coeff_add, coeff_X_pow,
          coeff_ofNat_mul, coeff_X, coeff_one]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        ring
  have hdeg : (X ^ 2 + 3 * X + 1 : ℂ[X]).natDegree = 2 := by compute_degree!
  have hroot : (X ^ 2 + 3 * X + 1 : ℂ[X]).derivative.IsRoot (-3 / 2 : ℂ) := by
    rw [IsRoot.def, derivative_add, derivative_add, derivative_X_pow, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, derivative_X, mul_one, derivative_one, add_zero]
    simp only [eval_add, eval_mul, eval_ofNat]
    norm_num
  have hnorm : 1 < ‖(-3 / 2 : ℂ)‖ := by
    rw [show (-3 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  exact ⟨hmem, hdeg, hroot, hnorm, fun hall ↦ hnorm.not_ge (hall _ hroot)⟩

/-- Negative witness via Cohn's theorem: `X ^ 2 + 3 * X + 1` does not have all roots on
`‖z‖ = 1`. -/
theorem not_all_roots_norm_eq_one_X_sq_add_three_X_add_one :
    ¬ (∀ z : ℂ, (X ^ 2 + 3 * X + 1 : ℂ[X]).IsRoot z → ‖z‖ = 1) := by
  obtain ⟨hmem, hdeg, _, _, hnot⟩ := not_deriv_norm_le_one_X_sq_add_three_X_add_one
  rwa [all_roots_norm_eq_one_iff_derivative_norm_le_one (d := 2) (by omega) hmem hdeg]

/-- Sharpness witness for the self-inversive hypothesis: `X - 2` has no derivative roots at all,
so all roots of `(X - 2).derivative` trivially lie in `‖w‖ ≤ 1`, yet
`X - 2 ∉ conjReciprocalPolynomials 1` and `X - 2` has the root `2` off the unit circle. -/
theorem sharpness_cohn_non_self_inversive_X_sub_two :
    (X - 2 : ℂ[X]) ∉ TauCeti.conjReciprocalPolynomials 1 ∧
      (X - 2 : ℂ[X]).natDegree = 1 ∧
      (∀ w : ℂ, (X - 2 : ℂ[X]).derivative.IsRoot w → ‖w‖ ≤ 1) ∧
      (X - 2 : ℂ[X]).IsRoot 2 ∧
      ‖(2 : ℂ)‖ ≠ 1 := by
  have hnotmem : (X - 2 : ℂ[X]) ∉ TauCeti.conjReciprocalPolynomials 1 := by
    intro h
    have hsym := (TauCeti.mem_conjReciprocalPolynomials_iff.mp h).2 0 1 (by norm_num)
    norm_num at hsym
  have hdeg : (X - 2 : ℂ[X]).natDegree = 1 := by compute_degree!
  have hderiv : ∀ w : ℂ, (X - 2 : ℂ[X]).derivative.IsRoot w → ‖w‖ ≤ 1 := fun w hw ↦ by
    simp [IsRoot.def] at hw
  have hroot : (X - 2 : ℂ[X]).IsRoot 2 := by simp [IsRoot.def]
  have hnorm : ‖(2 : ℂ)‖ ≠ 1 := by norm_num
  exact ⟨hnotmem, hdeg, hderiv, hroot, hnorm⟩

/-- Sharpness witness for the exact-degree hypothesis `F.natDegree = d`: `X` belongs to
`TauCeti.conjReciprocalPolynomials 2` with `X.derivative = 1`, so all derivative roots satisfy
`‖w‖ ≤ 1` vacuously, yet `X.IsRoot 0` with `‖(0 : ℂ)‖ ≠ 1`. -/
theorem sharpness_cohn_degree_drop_X :
    (X : ℂ[X]) ∈ TauCeti.conjReciprocalPolynomials 2 ∧
      (X : ℂ[X]).natDegree ≠ 2 ∧
      (∀ w : ℂ, (X : ℂ[X]).derivative.IsRoot w → ‖w‖ ≤ 1) ∧
      (X : ℂ[X]).IsRoot 0 ∧
      ‖(0 : ℂ)‖ ≠ 1 := by
  have hmem : (X : ℂ[X]) ∈ TauCeti.conjReciprocalPolynomials 2 :=
    (mem_conjReciprocalPolynomials_iff_conjReverse_eq_self (n := 2)).mpr
      ⟨fun m hm ↦ by rw [coeff_X, ite_eq_right (by omega)], conjReverse_two_X⟩
  have hdeg : (X : ℂ[X]).natDegree ≠ 2 := by simp
  have hderiv : ∀ w : ℂ, (X : ℂ[X]).derivative.IsRoot w → ‖w‖ ≤ 1 := fun w hw ↦ by
    simp [IsRoot.def] at hw
  exact ⟨hmem, hdeg, hderiv, by simp [IsRoot.def], by norm_num⟩

/-- Non-zero resultant witness via `Polynomial.resultant_conjReverse_eq_prod_roots`: for
`F = X - 1 / 2`, `F.resultant (F.conjReverse 1) = 3 / 4 ≠ 0`. -/
theorem resultant_conjReverse_X_sub_half :
    (X - C (1 / 2 : ℂ)).resultant ((X - C (1 / 2 : ℂ)).conjReverse 1) = (3 / 4 : ℂ) := by
  let F : ℂ[X] := X - C (1 / 2 : ℂ)
  have hdeg : F.natDegree = 1 := natDegree_X_sub_C _
  have h0 : F.coeff 0 ≠ 0 := by simp [F]
  have hlead : F.leadingCoeff = 1 := (monic_X_sub_C _).leadingCoeff
  have hfac : F = C F.leadingCoeff * ∏ i : Fin 1, (X - C ((fun _ : Fin 1 ↦ (1 / 2 : ℂ)) i)) := by
    simp [F]
  have hres := resultant_conjReverse_eq_prod_roots_of_coeff_zero_ne_zero hdeg h0 hfac
  rw [hres, hlead]
  norm_num

end Witnesses

end Polynomial

end
