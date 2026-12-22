module

public import PaperLib.NumberTheory.NumericalSemigroup.Ordinarization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.NumberTheory.Divisor.NumericalSemigroup.EffectivityDist
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Zhai's Asymptotic Genus Formula and O'Dorney's Effectivity Distribution

This module proves O'Dorney's `ℓ¹` asymptotic distribution theorem for the effectivity counts
`t(g, h)` across `h ∈ ℕ` and deduces Zhai's asymptotic Fibonacci-growth theorem for the genus count
`N(g)` of numerical semigroups (`lim_{g → ∞} N(g) / φ^g = C > 0`) as its first projection, together
with their interface (`AddSubmonoid.zhaiConstant`), absolute summability and geometric first-moment
evaluation, semigroup-tree effectivity tail and leaf-sum inequalities
(`t(g, 0) + t(g + 1, 0) ≤ N(g)` and `∑_{h=0}^{g+1} binom(h, 2) t(g, h) ≤ N(g + 2)`), asymptotic
ratio and mean-effectivity limits, the depth-two Fibonacci family
`𝒮_g^{≤ 2} = {S ∈ 𝒮_g | c(S) ≤ 2 m(S)}` of cardinality `F_{g+1}` (`N(g) ≥ F_{g+1}` and asymptotic
density `φ / √5`), and hypothesis-sharpness counterexamples refuting Fibonacci-type growth when
either cofiniteness (`IsNumericalSemigroup`) or additive closure (`AddSubmonoid`) is dropped.

## Main definitions

- `AddSubmonoid.zhaiConstant`: Zhai's asymptotic genus constant `lim_{g → ∞} N(g) / φ^g`.
- `AddSubmonoid.depthTwoSemigroupsOfGenus`: the depth-two stratum
  `𝒮_g^{≤ 2} = {S ∈ 𝒮_g | c(S) ≤ 2 m(S)}`.

## Main results

- `AddSubmonoid.summable_abs_numericalEffectivityCount_sub`,
  `Real.summable_mul_goldenRatio_zpow_neg`, `Real.tsum_mul_goldenRatio_zpow_neg`: summability of
  `h ↦ |t(g, h) - C φ^{g - (h + 2)}|` and the geometric moment identity
  `∑' h : ℕ, h * φ^{-(h + 2)} = φ`.
- `AddSubmonoid.effectiveGenerators_gt_subset_eraseMinimalGenerator`,
  `AddSubmonoid.sum_sub_mul_numericalEffectivityCount_le`,
  `AddSubmonoid.numericalEffectivityCount_zero_add_succ_le_genusCount`,
  `AddSubmonoid.sum_choose_two_mul_numericalEffectivityCount_le`: semigroup-tree effectivity tail
  inequality, leaf-sum bound `t(g, 0) + t(g + 1, 0) ≤ N(g)`, and second-moment bound
  `∑_{h=0}^{g+1} binom(h, 2) t(g, h) ≤ N(g + 2)`.
- `AddSubmonoid.ncard_depthTwoSemigroupsOfGenus`,
  `AddSubmonoid.fib_succ_le_numericalSemigroupGenusCount`,
  `AddSubmonoid.tendsto_ncard_depthTwoSemigroupsOfGenus_div_goldenRatio_pow`: enumeration
  `|𝒮_g^{≤ 2}| = F_{g+1}`, lower bound `F_{g+1} ≤ N(g)`, and Binet limit
  `|𝒮_g^{≤ 2}| / φ^g → φ / √5`.
- `AddSubmonoid.infinite_not_isNumericalSemigroup`,
  `AddSubmonoid.ncard_sets_zero_mem_tail_compl_ncard`,
  `AddSubmonoid.tendsto_choose_two_mul_sub_one_div_goldenRatio_pow`: sharpness witnesses showing
  infinitely many non-numerical additive submonoids `d ℕ` (`d ≥ 2`) and super-Fibonacci binomial
  growth `binom(2g - 1, g) / φ^g → +∞` without additive closure.
- `AddSubmonoid.odorney_numericalEffectivityCount_asymptotics`: O'Dorney's `ℓ¹` effectivity
  distribution theorem and Zhai's asymptotic genus limit.
- `AddSubmonoid.zhai_numericalSemigroupGenusCount_asymptotics`,
  `AddSubmonoid.zhaiConstant_pos`,
  `AddSubmonoid.tendsto_numericalSemigroupGenusCount_div_goldenRatio_pow`,
  `AddSubmonoid.existsUnique_zhai_limit`,
  `AddSubmonoid.goldenRatio_div_sqrt_five_le_zhaiConstant`,
  `AddSubmonoid.tendsto_numericalEffectivity_l1_error`,
  `AddSubmonoid.isLittleO_numericalEffectivity_l1_error`,
  `AddSubmonoid.tendsto_numericalEffectivityCount_div_genusCount`,
  `AddSubmonoid.tendsto_numericalEffectivityCount_zero_div_genusCount`,
  `AddSubmonoid.tendsto_numericalSemigroupGenusCount_succ_div`,
  `AddSubmonoid.tendsto_sum_numericalEffectivity_div_genusCount`: asymptotic limits for
  `N(g) / φ^g`, `t(g, h) / N(g)`, `N(g + 1) / N(g)`, and `(∑_{S ∈ 𝒮_g} h(S)) / N(g) → φ`.

## References

- E. O'Dorney, *Degree of saturation of numerical semigroups of a given genus*, Semigroup Forum
  **87** (2013), no. 3, 601–616.
- A. Zhai, *Fibonacci-like growth of numerical semigroups of a given genus*, Semigroup Forum **86**
  (2013), no. 3, 634–662.
* Sogol Cyrusian, Nathan Kaplan, *Ordinarization numbers of numerical semigroups*,
  arXiv:2506.10222 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### Golden-ratio moment series under standard Lean axioms -/

namespace Real

private theorem hasSum_mul_goldenRatio_zpow_neg_aux :
    HasSum (fun h : ℕ ↦ (h : ℝ) * goldenRatio ^ (-((h : ℤ) + 2))) goldenRatio := by
  set r : ℝ := goldenRatio⁻¹
  have hφ_pos : 0 < goldenRatio := goldenRatio_pos
  have hφ_ne : goldenRatio ≠ 0 := goldenRatio_ne_zero
  have hr_pos : 0 < r := inv_pos.mpr hφ_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_pos.le]
  have h1_sub : 1 - r = r ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hφ_ne)
    calc (1 - r) * goldenRatio ^ 2
        = goldenRatio ^ 2 - goldenRatio := by
          rw [sub_mul, one_mul, sq, ← mul_assoc, inv_mul_cancel₀ hφ_ne, one_mul]
      _ = 1 := by linarith [goldenRatio_sq]
      _ = r ^ 2 * goldenRatio ^ 2 := by
          rw [← mul_pow, inv_mul_cancel₀ hφ_ne, one_pow]
  have hterm : (fun h : ℕ ↦ (h : ℝ) * goldenRatio ^ (-((h : ℤ) + 2))) =
      fun h : ℕ ↦ r ^ 2 * ((h : ℝ) * r ^ h) := by
    ext h
    have hexp : -((h : ℤ) + 2) = -((h + 2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, show goldenRatio⁻¹ = r from rfl, pow_add]
    ring
  have hval : r ^ 2 * (r / (1 - r) ^ 2) = goldenRatio := by
    have hrat : ∀ {x : ℝ}, x ≠ 0 → x ^ 2 * (x / (x ^ 2) ^ 2) = x⁻¹ := fun hx ↦ by field_simp
    rw [h1_sub, hrat hr_ne, inv_inv]
  rw [hterm, ← hval]
  exact (hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).mul_left (r ^ 2)

/-- The weighted negative-power golden-ratio series `∑_{h=0}^∞ h φ^{-(h + 2)}` is summable in
`ℝ`. -/
theorem summable_mul_goldenRatio_zpow_neg :
    Summable (fun h : ℕ ↦ (h : ℝ) * goldenRatio ^ (-((h : ℤ) + 2))) :=
  hasSum_mul_goldenRatio_zpow_neg_aux.summable

/-- Geometric first-moment identity `∑_{h=0}^∞ h φ^{-(h + 2)} = φ` for the golden ratio `φ`. -/
theorem tsum_mul_goldenRatio_zpow_neg :
    (∑' h : ℕ, (h : ℝ) * goldenRatio ^ (-((h : ℤ) + 2))) = goldenRatio :=
  hasSum_mul_goldenRatio_zpow_neg_aux.tsum_eq

end Real

namespace AddSubmonoid

/-! ### Zhai constant and effectivity-series summability under standard Lean axioms -/

section ZhaiConstantAndSummability

/-- Zhai's asymptotic genus constant `C = lim_{g → ∞} N(g) / φ^g`, defined unconditionally under
standard Lean axioms via `Filter.limUnder`. -/
noncomputable def zhaiConstant : ℝ :=
  Filter.limUnder Filter.atTop
    (fun g : ℕ ↦ (numericalSemigroupGenusCount g : ℝ) / Real.goldenRatio ^ g)

/-- Definitional unfolding of `AddSubmonoid.zhaiConstant`. -/
theorem zhaiConstant_def :
    zhaiConstant =
      Filter.limUnder Filter.atTop
        (fun g : ℕ ↦ (numericalSemigroupGenusCount g : ℝ) / Real.goldenRatio ^ g) := by
  rw [zhaiConstant]

/-- For every real constant `C` and every genus `g : ℕ`, the `ℓ¹` effectivity-discrepancy series
`h ↦ |t(g, h) - C φ^{g - (h + 2)}|` is summable under standard Lean axioms because `t(g, h) = 0`
for `h > g + 1` and `φ⁻¹ ∈ (0, 1)`. -/
theorem summable_abs_numericalEffectivityCount_sub (C : ℝ) (g : ℕ) :
    Summable (fun h : ℕ ↦
      |(numericalEffectivityCount g h : ℝ) -
        C * Real.goldenRatio ^ ((g : ℤ) - ((h : ℤ) + 2))|) := by
  have hf₁ : Summable (fun h : ℕ ↦ (numericalEffectivityCount g h : ℝ)) := by
    refine summable_of_ne_finset_zero (s := Finset.range (g + 2)) fun h hh ↦ ?_
    rw [Finset.mem_range, not_lt] at hh
    rw [numericalEffectivityCount_eq_zero_of_gt (by omega : g + 1 < h), Nat.cast_zero]
  have hgeom : Summable (fun h : ℕ ↦ (Real.goldenRatio⁻¹) ^ h) :=
    summable_geometric_of_lt_one (inv_nonneg.mpr Real.goldenRatio_pos.le)
      (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
  have hf₂ : Summable (fun h : ℕ ↦ C * Real.goldenRatio ^ ((g : ℤ) - ((h : ℤ) + 2))) := by
    have hEq : (fun h : ℕ ↦ C * Real.goldenRatio ^ ((g : ℤ) - ((h : ℤ) + 2))) =
        fun h : ℕ ↦ (C * Real.goldenRatio ^ ((g : ℤ) - 2)) * (Real.goldenRatio⁻¹) ^ h := by
      ext h
      have hexp : (g : ℤ) - ((h : ℤ) + 2) = ((g : ℤ) - 2) + (-(h : ℤ)) := by ring
      rw [hexp, zpow_add₀ Real.goldenRatio_ne_zero, zpow_neg, zpow_natCast, ← inv_pow, mul_assoc]
    rw [hEq]
    exact hgeom.mul_left _
  exact (hf₁.sub hf₂).abs

end ZhaiConstantAndSummability

/-! ### Depth-two Fibonacci family under standard Lean axioms -/

section DepthTwoFibonacci

/-- The depth-two stratum `𝒮_g^{≤ 2} = {S ∈ 𝒮_g | c(S) ≤ 2 m(S)}` of numerical semigroups of
genus `g` whose conductor does not exceed twice their multiplicity. -/
def depthTwoSemigroupsOfGenus (g : ℕ) : Set (AddSubmonoid ℕ) :=
  {S ∈ numericalSemigroupsOfGenus g | S.numericalConductor ≤ 2 * S.numericalMultiplicity}

/-- Definitional unfolding of `AddSubmonoid.depthTwoSemigroupsOfGenus`. -/
theorem depthTwoSemigroupsOfGenus_def (g : ℕ) :
    depthTwoSemigroupsOfGenus g =
      {S ∈ numericalSemigroupsOfGenus g |
        S.numericalConductor ≤ 2 * S.numericalMultiplicity} := by
  rw [depthTwoSemigroupsOfGenus]

/-- Membership characterization for `AddSubmonoid.depthTwoSemigroupsOfGenus`. -/
@[simp, grind =]
theorem mem_depthTwoSemigroupsOfGenus_iff {g : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ depthTwoSemigroupsOfGenus g ↔
      S ∈ numericalSemigroupsOfGenus g ∧
        S.numericalConductor ≤ 2 * S.numericalMultiplicity := by
  rw [depthTwoSemigroupsOfGenus]
  rfl

/-- Every depth-two numerical semigroup of genus `g` belongs to `numericalSemigroupsOfGenus g`. -/
theorem depthTwoSemigroupsOfGenus_subset (g : ℕ) :
    depthTwoSemigroupsOfGenus g ⊆ numericalSemigroupsOfGenus g :=
  fun _ hS ↦ hS.1

/-- For every `g : ℕ`, `depthTwoSemigroupsOfGenus g` is finite. -/
theorem finite_depthTwoSemigroupsOfGenus (g : ℕ) : (depthTwoSemigroupsOfGenus g).Finite :=
  (finite_numericalSemigroupsOfGenus g).subset (depthTwoSemigroupsOfGenus_subset g)

private def mkDepthTwoSemigroup (m : ℕ) (E : Finset ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | n = 0 ∨ n = m ∨ (m < n ∧ n ∈ E) ∨ 2 * m ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa only [zero_add] using hb
    · rcases eq_or_ne b 0 with rfl | hb0
      · simpa only [add_zero] using ha
      · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem mem_mkDepthTwoSemigroup_iff {m : ℕ} {E : Finset ℕ} {n : ℕ} :
    n ∈ mkDepthTwoSemigroup m E ↔ n = 0 ∨ n = m ∨ (m < n ∧ n ∈ E) ∨ 2 * m ≤ n := Iff.rfl

private theorem ncard_Icc_eq (a b : ℕ) : (Set.Icc a b).ncard = b + 1 - a := by
  rw [← Finset.coe_Icc a b, Set.ncard_coe_finset, Nat.card_Icc]

private theorem mkDepthTwoSemigroup_props {m : ℕ} {E : Finset ℕ} (hm : 1 ≤ m)
    (hE : E ⊆ Finset.Icc (m + 1) (2 * m - 1)) :
    (mkDepthTwoSemigroup m E).IsNumericalSemigroup ∧
      (mkDepthTwoSemigroup m E).numericalMultiplicity = m ∧
      (mkDepthTwoSemigroup m E).numericalConductor ≤ 2 * m ∧
      (mkDepthTwoSemigroup m E).numericalGenus = 2 * m - 2 - E.card := by
  set S := mkDepthTwoSemigroup m E
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound S).mpr
      ⟨2 * m, fun n hn ↦ mem_mkDepthTwoSemigroup_iff.mpr (Or.inr (Or.inr (Or.inr hn)))⟩
  have hcond : S.numericalConductor ≤ 2 * m :=
    (numericalConductor_le_iff hS).mpr
      fun n hn ↦ mem_mkDepthTwoSemigroup_iff.mpr (Or.inr (Or.inr (Or.inr hn)))
  have hmult : S.numericalMultiplicity = m := by
    refine le_antisymm
      (numericalMultiplicity_le (mem_mkDepthTwoSemigroup_iff.mpr (Or.inr (Or.inl rfl)))
        (by omega)) ?_
    have hmem := mem_mkDepthTwoSemigroup_iff.mp (numericalMultiplicity_mem hS)
    have hpos := numericalMultiplicity_pos hS
    dsimp only [S] at hpos ⊢
    rcases hmem with h0 | hm_eq | ⟨hlt, _⟩ | hge
    · omega
    · omega
    · omega
    · omega
  have hgaps : S.numericalGaps =
      Set.Icc 1 (m - 1) ∪ (↑(Finset.Icc (m + 1) (2 * m - 1) \ E) : Set ℕ) := by
    ext n
    simp only [S, mem_numericalGaps, mem_mkDepthTwoSemigroup_iff, Set.mem_union, Set.mem_Icc,
      Finset.coe_sdiff, Finset.coe_Icc, Set.mem_sdiff, Finset.mem_coe]
    constructor
    · intro hn
      have hn0 : n ≠ 0 := fun h0 ↦ hn (Or.inl h0)
      have hnm : n ≠ m := fun hm' ↦ hn (Or.inr (Or.inl hm'))
      have hn2 : ¬ 2 * m ≤ n := fun h2 ↦ hn (Or.inr (Or.inr (Or.inr h2)))
      by_cases hlt : n < m
      · exact Or.inl ⟨by omega, by omega⟩
      · refine Or.inr ⟨⟨by omega, by omega⟩, fun hnE ↦ hn ?_⟩
        exact Or.inr (Or.inr (Or.inl ⟨by omega, hnE⟩))
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, hnE⟩)
      · rintro (rfl | rfl | ⟨_, _⟩ | _)
        · omega
        · omega
        · omega
        · omega
      · rintro (rfl | rfl | ⟨_, hmemE⟩ | _)
        · omega
        · omega
        · exact hnE hmemE
        · omega
  have hdisj : Disjoint (Set.Icc 1 (m - 1))
      (↑(Finset.Icc (m + 1) (2 * m - 1) \ E) : Set ℕ) := by
    rw [Set.disjoint_left]
    intro n hn1 hn2
    rw [Set.mem_Icc] at hn1
    rw [Finset.coe_sdiff, Finset.coe_Icc] at hn2
    have hn2' := hn2.1
    rw [Set.mem_Icc] at hn2'
    omega
  have hgen : S.numericalGenus = 2 * m - 2 - E.card := by
    rw [numericalGenus_def, hgaps,
      Set.ncard_union_eq hdisj (Set.finite_Icc _ _) (Finset.finite_toSet _),
      ncard_Icc_eq, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hE, Nat.card_Icc]
    have hcard_le : E.card ≤ m - 1 := by
      have hle := Finset.card_le_card hE
      rw [Nat.card_Icc] at hle
      omega
    omega
  exact ⟨hS, hmult, hcond, hgen⟩

private theorem eq_mkDepthTwoSemigroup_of_forall {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ depthTwoSemigroupsOfGenus g) {E : Finset ℕ}
    (hE_sub : E ⊆ Finset.Icc (S.numericalMultiplicity + 1) (2 * S.numericalMultiplicity - 1))
    (hE_mem : ∀ n ∈ Finset.Icc (S.numericalMultiplicity + 1) (2 * S.numericalMultiplicity - 1),
      n ∈ E ↔ n ∈ S) :
    mkDepthTwoSemigroup S.numericalMultiplicity E = S := by
  rcases hS with ⟨⟨hnum, _⟩, hcond⟩
  set m := S.numericalMultiplicity
  have hm_pos : 0 < m := numericalMultiplicity_pos hnum
  have hm_mem : m ∈ S := numericalMultiplicity_mem hnum
  ext n
  rw [mem_mkDepthTwoSemigroup_iff]
  constructor
  · rintro (rfl | rfl | ⟨_, hnE⟩ | hge)
    · exact S.zero_mem
    · exact hm_mem
    · exact (hE_mem n (hE_sub hnE)).mp hnE
    · exact mem_of_numericalConductor_le hnum (hcond.trans hge)
  · intro hnS
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Or.inl rfl
    · have hm_le : m ≤ n := numericalMultiplicity_le hnS (Nat.pos_of_ne_zero hn0)
      rcases eq_or_lt_of_le hm_le with rfl | hlt
      · exact Or.inr (Or.inl rfl)
      · by_cases hge : 2 * m ≤ n
        · exact Or.inr (Or.inr (Or.inr hge))
        · have hnI : n ∈ Finset.Icc (m + 1) (2 * m - 1) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact Or.inr (Or.inr (Or.inl ⟨hlt, (hE_mem n hnI).mpr hnS⟩))

private theorem ncard_depthTwo_fiber_multiplicity {g k : ℕ} (hg : 1 ≤ g) (hk : k ≤ g / 2) :
    {S ∈ depthTwoSemigroupsOfGenus g | S.numericalMultiplicity = g + 1 - k}.ncard =
      (g - k).choose k := by
  set m := g + 1 - k
  have hm : 2 ≤ m := by omega
  set I := Finset.Icc (m + 1) (2 * m - 1)
  have hI_card : I.card = g - k := by
    rw [Nat.card_Icc]
    omega
  set P := (I.powersetCard (g - 2 * k) : Set (Finset ℕ))
  set F := {S ∈ depthTwoSemigroupsOfGenus g | S.numericalMultiplicity = m}
  have hbij : Set.BijOn (mkDepthTwoSemigroup m) P F := by
    refine ⟨fun E hE ↦ ?_, fun E₁ hE₁ E₂ hE₂ hEq ↦ ?_, fun S hS ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powersetCard] at hE
      have hp := mkDepthTwoSemigroup_props (by omega : 1 ≤ m) hE.1
      refine ⟨⟨⟨hp.1, ?_⟩, hp.2.2.1.trans (by rw [hp.2.1])⟩, hp.2.1⟩
      rw [hp.2.2.2, hE.2]
      omega
    · rw [Finset.mem_coe, Finset.mem_powersetCard] at hE₁ hE₂
      ext n
      have hmem := SetLike.ext_iff.mp hEq n
      simp only [mem_mkDepthTwoSemigroup_iff] at hmem
      constructor
      · intro hn
        have hnI := Finset.mem_Icc.mp (hE₁.1 hn)
        rcases hmem.mp (Or.inr (Or.inr (Or.inl ⟨by omega, hn⟩))) with rfl | rfl | ⟨_, hn2⟩ | hge
        · omega
        · omega
        · exact hn2
        · omega
      · intro hn
        have hnI := Finset.mem_Icc.mp (hE₂.1 hn)
        rcases hmem.mpr (Or.inr (Or.inr (Or.inl ⟨by omega, hn⟩))) with rfl | rfl | ⟨_, hn1⟩ | hge
        · omega
        · omega
        · exact hn1
        · omega
    · classical
      rcases hS with ⟨hS_mem, hm_eq⟩
      set E := I.filter (· ∈ S)
      have hE_sub : E ⊆ I := Finset.filter_subset _ _
      have hS_eq : mkDepthTwoSemigroup m E = S := by
        rw [← hm_eq]
        exact eq_mkDepthTwoSemigroup_of_forall hS_mem (by simpa only [I, m, hm_eq] using hE_sub)
          (fun n hn ↦ by
            have hn' : n ∈ I := by simpa only [I, m, hm_eq] using hn
            exact Finset.mem_filter.trans (and_iff_right hn'))
      have hp := mkDepthTwoSemigroup_props (by omega : 1 ≤ m) hE_sub
      have hgen_eq : 2 * m - 2 - E.card = g := by
        rw [← hp.2.2.2, hS_eq, hS_mem.1.2]
      have hE_le : E.card ≤ g - k := hI_card ▸ Finset.card_le_card hE_sub
      refine ⟨E, ?_, hS_eq⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨hE_sub, by omega⟩
  rw [← hbij.ncard_eq, Set.ncard_coe_finset, Finset.card_powersetCard, hI_card]
  have hsub : g - k - (g - 2 * k) = k := by omega
  rw [← Nat.choose_symm (by omega : g - 2 * k ≤ g - k), hsub]

/-- For every genus `g : ℕ`, the number of depth-two numerical semigroups `S ∈ 𝒮_g` satisfying
`c(S) ≤ 2 m(S)` is the Fibonacci number `F_{g+1}`. -/
theorem ncard_depthTwoSemigroupsOfGenus (g : ℕ) :
    (depthTwoSemigroupsOfGenus g).ncard = Nat.fib (g + 1) := by
  rcases eq_or_ne g 0 with rfl | hg0
  · have h0 : depthTwoSemigroupsOfGenus 0 = {⊤} := by
      ext S
      rw [mem_depthTwoSemigroupsOfGenus_iff, numericalSemigroupsOfGenus_zero,
        Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ?_⟩
      subst h
      refine ⟨rfl, ?_⟩
      rw [numericalConductor_top]
      exact Nat.zero_le _
    rw [h0, Set.ncard_singleton, Nat.fib_one]
  · classical
    have hg : 1 ≤ g := Nat.pos_of_ne_zero hg0
    set D := (finite_depthTwoSemigroupsOfGenus g).toFinset
    let f : AddSubmonoid ℕ → ℕ := fun S ↦ g + 1 - S.numericalMultiplicity
    have hmaps : ∀ S ∈ D, f S ∈ Finset.range (g / 2 + 1) := by
      intro S hSD
      have hS := (finite_depthTwoSemigroupsOfGenus g).mem_toFinset.mp hSD
      set m := S.numericalMultiplicity
      have hm_le : m ≤ g + 1 := numericalMultiplicity_le_of_mem_numericalSemigroupsOfGenus hS.1
      have hm_pos : 1 ≤ m := numericalMultiplicity_pos hS.1.1
      set E := (Finset.Icc (m + 1) (2 * m - 1)).filter (· ∈ S)
      have hE_sub : E ⊆ Finset.Icc (m + 1) (2 * m - 1) := Finset.filter_subset _ _
      have hS_eq : mkDepthTwoSemigroup m E = S :=
        eq_mkDepthTwoSemigroup_of_forall hS hE_sub
          (fun n hn ↦ Finset.mem_filter.trans (and_iff_right hn))
      have hp := mkDepthTwoSemigroup_props hm_pos hE_sub
      have hgen_eq : 2 * m - 2 - E.card = g := by
        rw [← hp.2.2.2, hS_eq, hS.1.2]
      rw [Finset.mem_range]
      dsimp only [f]
      omega
    have hcard_D : (depthTwoSemigroupsOfGenus g).ncard = D.card :=
      Set.ncard_eq_toFinset_card _ (finite_depthTwoSemigroupsOfGenus g)
    rw [hcard_D, Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib_sum : ∀ k ∈ Finset.range (g / 2 + 1),
        (D.filter (fun S ↦ f S = k)).card = (g - k).choose k := by
      intro k hk
      have hk_le : k ≤ g / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← ncard_depthTwo_fiber_multiplicity hg hk_le,
        Set.ncard_eq_toFinset_card _
          ((finite_depthTwoSemigroupsOfGenus g).subset (Set.sep_subset _ _))]
      congr 1
      ext S
      simp only [Set.Finite.mem_toFinset, Set.mem_sep_iff, Finset.mem_filter, D, f]
      refine and_congr_right fun hS ↦ ?_
      have hm_le : S.numericalMultiplicity ≤ g + 1 :=
        numericalMultiplicity_le_of_mem_numericalSemigroupsOfGenus hS.1
      have hm_pos : 1 ≤ S.numericalMultiplicity := numericalMultiplicity_pos hS.1.1
      omega
    rw [Finset.sum_congr rfl hfib_sum]
    have hsum_ext : ∑ k ∈ Finset.range (g / 2 + 1), (g - k).choose k =
        ∑ k ∈ Finset.range (g + 1), (g - k).choose k := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hsum_ext, Nat.fib_succ_eq_sum_choose, ← Finset.Nat.sum_antidiagonal_swap]
    simp_rw [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ m.choose k) g]

/-- Unconditional Fibonacci lower bound `F_{g+1} ≤ N(g)` on the number of numerical semigroups of
genus `g`. -/
theorem fib_succ_le_numericalSemigroupGenusCount (g : ℕ) :
    Nat.fib (g + 1) ≤ numericalSemigroupGenusCount g := by
  rw [← ncard_depthTwoSemigroupsOfGenus g, numericalSemigroupGenusCount_def]
  exact Set.ncard_le_ncard (depthTwoSemigroupsOfGenus_subset g)
    (finite_numericalSemigroupsOfGenus g)

/-- Asymptotic Fibonacci density of the depth-two family:
`lim_{g → ∞} |𝒮_g^{≤ 2}| / φ^g = φ / √5`. -/
theorem tendsto_ncard_depthTwoSemigroupsOfGenus_div_goldenRatio_pow :
    Filter.Tendsto
      (fun g : ℕ ↦ ((depthTwoSemigroupsOfGenus g).ncard : ℝ) / Real.goldenRatio ^ g)
      Filter.atTop (nhds (Real.goldenRatio / √5)) := by
  have hEq : (fun g : ℕ ↦ ((depthTwoSemigroupsOfGenus g).ncard : ℝ) / Real.goldenRatio ^ g) =
      fun g : ℕ ↦
        (Real.goldenRatio - Real.goldenConj * (Real.goldenConj / Real.goldenRatio) ^ g) / √5 := by
    ext g
    calc ((depthTwoSemigroupsOfGenus g).ncard : ℝ) / Real.goldenRatio ^ g
        = ((Real.goldenRatio ^ (g + 1) - Real.goldenConj ^ (g + 1)) / √5) /
            Real.goldenRatio ^ g := by
          rw [ncard_depthTwoSemigroupsOfGenus, Real.coe_fib_eq]
      _ = (Real.goldenRatio ^ (g + 1) / Real.goldenRatio ^ g -
            Real.goldenConj ^ (g + 1) / Real.goldenRatio ^ g) / √5 := by
          rw [div_right_comm, sub_div]
      _ = (Real.goldenRatio -
            Real.goldenConj * (Real.goldenConj / Real.goldenRatio) ^ g) / √5 := by
          have hφ : Real.goldenRatio ^ g ≠ 0 := pow_ne_zero g Real.goldenRatio_ne_zero
          rw [pow_succ', mul_div_cancel_right₀ _ hφ, pow_succ', mul_div_assoc, ← div_pow]
  rw [hEq]
  have habs : |Real.goldenConj / Real.goldenRatio| < 1 := by
    rw [abs_div, abs_of_neg Real.goldenConj_neg, abs_of_pos Real.goldenRatio_pos,
      div_lt_one Real.goldenRatio_pos]
    linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio]
  have hpow : Filter.Tendsto (fun g : ℕ ↦ (Real.goldenConj / Real.goldenRatio) ^ g)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr habs
  simpa using ((tendsto_const_nhds.sub (hpow.const_mul Real.goldenConj)).div_const √5)

end DepthTwoFibonacci

/-! ### Hypothesis-sharpness counterexamples under standard Lean axioms -/

section HypothesisSharpness

/-- Dropping cofiniteness (`IsNumericalSemigroup`): there are infinitely many additive submonoids
of `ℕ` with infinite complement, witnessed by the cyclic submonoids `d ℕ = closure {d}` for
`d ≥ 2`. -/
theorem infinite_not_isNumericalSemigroup :
    {S : AddSubmonoid ℕ | ¬ S.IsNumericalSemigroup}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ closure ({k + 2} : Set ℕ))
    (fun a b hab ↦ ?_) (fun k ↦ ?_)
  · dsimp only at hab
    have ha : a + 2 ∈ closure ({b + 2} : Set ℕ) := hab ▸ subset_closure (Set.mem_singleton _)
    have hb : b + 2 ∈ closure ({a + 2} : Set ℕ) := hab.symm ▸ subset_closure (Set.mem_singleton _)
    rcases mem_closure_singleton.mp ha with ⟨qa, hqa⟩
    rcases mem_closure_singleton.mp hb with ⟨qb, hqb⟩
    rw [smul_eq_mul, mul_comm] at hqa hqb
    have heq := Nat.dvd_antisymm ⟨qb, hqb.symm⟩ ⟨qa, hqa.symm⟩
    omega
  · simp only [Set.mem_ofPred_eq, isNumericalSemigroup_iff_exists_bound]
    rintro ⟨c, hc⟩
    have hmem := hc ((c + 1) * (k + 2) + 1) (by nlinarith)
    rcases mem_closure_singleton.mp hmem with ⟨q, hq⟩
    rw [smul_eq_mul] at hq
    have hmod := congr_arg (· % (k + 2)) hq
    rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega : 1 < k + 2)] at hmod
    omega

/-- Dropping additive closure (`AddSubmonoid`): for every `g ≥ 1`, there are exactly
`binom(2g - 1, g)` subsets `A ⊆ ℕ` containing `0` and `[2g, ∞)` whose complement has cardinality
`g`. -/
theorem ncard_sets_zero_mem_tail_compl_ncard {g : ℕ} (hg : 1 ≤ g) :
    {A : Set ℕ | 0 ∈ A ∧ (∀ n ≥ 2 * g, n ∈ A) ∧ Aᶜ.ncard = g}.ncard =
      (2 * g - 1).choose g := by
  set I := Finset.Icc 1 (2 * g - 1)
  set Q := (I.powersetCard g : Set (Finset ℕ))
  set P := {A : Set ℕ | 0 ∈ A ∧ (∀ n ≥ 2 * g, n ∈ A) ∧ Aᶜ.ncard = g}
  have hbij : Set.BijOn (fun B : Finset ℕ ↦ (B : Set ℕ)ᶜ) Q P := by
    refine ⟨fun B hB ↦ ?_, fun B₁ _ B₂ _ hEq ↦ ?_, fun A hA ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powersetCard] at hB
      refine ⟨?_, fun n hn ↦ ?_, ?_⟩
      · simp only [Set.mem_compl_iff, Finset.mem_coe]
        intro h0
        have := Finset.mem_Icc.mp (hB.1 h0)
        omega
      · simp only [Set.mem_compl_iff, Finset.mem_coe]
        intro hnB
        have := Finset.mem_Icc.mp (hB.1 hnB)
        omega
      · rw [compl_compl, Set.ncard_coe_finset, hB.2]
    · exact Finset.coe_inj.mp (compl_injective hEq)
    · rcases hA with ⟨h0, htail, hcard⟩
      have hsub : Aᶜ ⊆ (I : Set ℕ) := by
        intro n hn
        rw [Set.mem_compl_iff] at hn
        rw [Finset.coe_Icc, Set.mem_Icc]
        refine ⟨?_, ?_⟩
        · by_contra hle
          exact hn ((show n = 0 by omega) ▸ h0)
        · by_contra hgt
          exact hn (htail n (by omega))
      have hfin : Aᶜ.Finite := I.finite_toSet.subset hsub
      refine ⟨hfin.toFinset, ?_, by simp⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun n hn ↦ hsub (hfin.mem_toFinset.mp hn), ?_⟩
      rwa [← Set.ncard_eq_toFinset_card _ hfin]
  rw [← hbij.ncard_eq, Set.ncard_coe_finset, Finset.card_powersetCard, Nat.card_Icc,
    Nat.add_sub_cancel]

private theorem three_pow_le_choose_two_mul_add_one (m : ℕ) :
    3 ^ m ≤ (2 * m + 1).choose (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Nat.add_one_mul_choose_eq (2 * m + 2) (m + 1)
    have h2 := Nat.add_one_mul_choose_eq (2 * m + 1) m
    have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
      simpa [show 2 * m + 1 - m = m + 1 by omega] using
        (Nat.choose_symm (by omega : m ≤ 2 * m + 1)).symm
    rw [hsym] at h2
    have hmid : (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1).choose (m + 1) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m)
      linarith
    have hprod : 3 ^ (m + 1) * (m + 2) ≤ (2 * m + 3).choose (m + 2) * (m + 2) := by
      rw [← h1, hmid, pow_succ]
      nlinarith
    exact Nat.le_of_mul_le_mul_right hprod (by omega)

/-- Without additive closure, the count `binom(2g - 1, g)` of cofinite `g`-gap subsets containing
`0` and `[2g, ∞)` grows strictly faster than `φ^g`:
`lim_{g → ∞} binom(2g - 1, g) / φ^g = +∞`. -/
theorem tendsto_choose_two_mul_sub_one_div_goldenRatio_pow :
    Filter.Tendsto
      (fun g : ℕ ↦ (((2 * g - 1).choose g : ℕ) : ℝ) / Real.goldenRatio ^ g)
      Filter.atTop Filter.atTop := by
  have hr : 1 < 3 / Real.goldenRatio := by
    rw [one_lt_div Real.goldenRatio_pos]
    linarith [Real.goldenRatio_lt_two]
  have hlow : Filter.Tendsto (fun g : ℕ ↦ (3 : ℝ)⁻¹ * (3 / Real.goldenRatio) ^ g)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop_atTop_of_one_lt hr)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlow
  filter_upwards [Filter.eventually_ge_atTop 1] with g hg
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := Nat.exists_eq_add_of_le' hg
  have hnat : (3 ^ m : ℝ) ≤ (((2 * (m + 1) - 1).choose (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ^ m ≤ (2 * m + 1).choose (m + 1) from
      three_pow_le_choose_two_mul_add_one m)
  have hφ_pos : 0 < Real.goldenRatio ^ (m + 1) := pow_pos Real.goldenRatio_pos (m + 1)
  have hEq : (3 : ℝ)⁻¹ * (3 / Real.goldenRatio) ^ (m + 1) =
      (3 ^ m : ℝ) / Real.goldenRatio ^ (m + 1) := by
    rw [div_pow, pow_succ']
    field_simp
  rw [hEq]
  exact div_le_div_of_nonneg_right hnat hφ_pos.le

end HypothesisSharpness

/-! ### Unconditional semigroup-tree effectivity bounds under standard Lean axioms -/

section EffectivityTreeBounds

/-- Removing an effective generator `e ∈ eg(S)` from `S ∈ 𝒮_g` preserves every strictly larger
effective generator: `{s ∈ eg(S) | e < s} ⊆ eg(S \ {e})`. -/
theorem effectiveGenerators_gt_subset_eraseMinimalGenerator {g e : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) (he : e ∈ S.effectiveGenerators) :
    {s ∈ S.effectiveGenerators | e < s} ⊆ (eraseMinimalGenerator S e).effectiveGenerators := by
  intro s ⟨hs_eg, he_lt⟩
  have hF := (eraseMinimalGenerator_mem_and_numericalFrobenius_eq hS he).2
  rw [mem_effectiveGenerators_iff, mem_minimalGenerators_iff, isMinimalGenerator_iff, hF]
  have hs_min := (isMinimalGenerator_iff S s).mp ((S.mem_minimalGenerators_iff).mp hs_eg.1)
  refine ⟨⟨mem_eraseMinimalGenerator_iff.mpr ⟨hs_min.1, fun _ ↦ by omega⟩, hs_min.2.1,
    fun a ha b hb ha0 hb0 hab ↦ ?_⟩, by omega⟩
  exact hs_min.2.2 a (mem_eraseMinimalGenerator_iff.mp ha).1
    b (mem_eraseMinimalGenerator_iff.mp hb).1 ha0 hb0 hab

private theorem card_filter_gt_lt_card {A : Finset ℕ} {e : ℕ} (he : e ∈ A) :
    (A.filter (e < ·)).card < A.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro hEq
  rw [← hEq, Finset.mem_filter] at he
  exact lt_irrefl e he.2

private theorem card_filter_gt_injOn (A : Finset ℕ) :
    Set.InjOn (fun e ↦ (A.filter (e < ·)).card) (A : Set ℕ) := by
  intro a ha b hb hEq
  rcases lt_trichotomy a b with hab | rfl | hba
  · exfalso
    have hsub : A.filter (b < ·) ⊂ A.filter (a < ·) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun hEq' ↦ ?_⟩
      · rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hab.trans hx.2⟩
      · have hb_mem : b ∈ A.filter (a < ·) := Finset.mem_filter.mpr ⟨hb, hab⟩
        rw [← hEq', Finset.mem_filter] at hb_mem
        exact lt_irrefl b hb_mem.2
    exact (Finset.card_lt_card hsub).ne hEq.symm
  · rfl
  · exfalso
    have hsub : A.filter (a < ·) ⊂ A.filter (b < ·) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun hEq' ↦ ?_⟩
      · rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hba.trans hx.2⟩
      · have ha_mem : a ∈ A.filter (b < ·) := Finset.mem_filter.mpr ⟨ha, hba⟩
        rw [← hEq', Finset.mem_filter] at ha_mem
        exact lt_irrefl a ha_mem.2
    exact (Finset.card_lt_card hsub).ne hEq

private theorem image_card_filter_gt (A : Finset ℕ) :
    A.image (fun e ↦ (A.filter (e < ·)).card) = Finset.range A.card := by
  refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
  · rcases Finset.mem_image.mp hk with ⟨e, he, rfl⟩
    exact Finset.mem_range.mpr (card_filter_gt_lt_card he)
  · rw [Finset.card_image_of_injOn (card_filter_gt_injOn A), Finset.card_range]

private theorem card_filter_le_card_filter_gt (A : Finset ℕ) (m : ℕ) :
    (A.filter (fun e ↦ m ≤ (A.filter (e < ·)).card)).card = A.card - m := by
  have himg : (A.filter (fun e ↦ m ≤ (A.filter (e < ·)).card)).image
      (fun e ↦ (A.filter (e < ·)).card) = (Finset.range A.card).filter (m ≤ ·) := by
    rw [← image_card_filter_gt A]
    ext k
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨he, hge⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, hge⟩
    · rintro ⟨⟨e, he, rfl⟩, hge⟩
      exact ⟨e, ⟨he, hge⟩, rfl⟩
  have hcard := congr_arg Finset.card himg
  rw [Finset.card_image_of_injOn ((card_filter_gt_injOn A).mono (Finset.filter_subset _ _))]
    at hcard
  have hfilter_eq : (Finset.range A.card).filter (m ≤ ·) = Finset.Ico m A.card := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hcard, hfilter_eq, Nat.card_Ico]

private theorem sum_card_filter_gt (A : Finset ℕ) :
    ∑ e ∈ A, (A.filter (e < ·)).card = A.card.choose 2 := by
  have hsum : ∑ e ∈ A, (A.filter (e < ·)).card = ∑ k ∈ Finset.range A.card, k := by
    rw [← image_card_filter_gt A,
      Finset.sum_image (fun a ha b hb h ↦ card_filter_gt_injOn A ha hb h)]
  rw [hsum, Finset.sum_range_id, Nat.choose_two_right]

private theorem sum_fiberwise_numericalEffectivityCount (g : ℕ) (w : ℕ → ℕ) :
    ∑ h ∈ Finset.range (g + 2), w h * numericalEffectivityCount g h =
      ∑ S ∈ (finite_numericalSemigroupsOfGenus g).toFinset, w S.numericalEffectivity := by
  classical
  set Sset := (finite_numericalSemigroupsOfGenus g).toFinset
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (g + 2)) (g := numericalEffectivity)
    (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (numericalEffectivity_le_of_mem_numericalSemigroupsOfGenus
        ((finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hS))))]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2],
    Finset.sum_const, smul_eq_mul, mul_comm, numericalEffectivityCount_def,
    Set.ncard_eq_toFinset_card _
      ((finite_numericalSemigroupsOfGenus g).subset (Set.sep_subset _ _))]
  congr 2
  ext S
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sep_iff]

/-- Unconditional semigroup-tree effectivity tail inequality: for every genus `g : ℕ` and threshold
`m : ℕ`, `∑_{h=0}^{g+1} (h - m) t(g, h) ≤ ∑_{j=m}^{g+2} t(g + 1, j)`. -/
theorem sum_sub_mul_numericalEffectivityCount_le (g m : ℕ) :
    ∑ h ∈ Finset.range (g + 2), (h - m) * numericalEffectivityCount g h ≤
      ∑ j ∈ Finset.Icc m (g + 2), numericalEffectivityCount (g + 1) j := by
  classical
  set Sset := (finite_numericalSemigroupsOfGenus g).toFinset
  set Tset := (finite_numericalSemigroupsOfGenus (g + 1)).toFinset
  let f : AddSubmonoid ℕ → Finset ℕ := fun S ↦ (finite_effectiveGenerators S).toFinset
  have hS_eff : ∀ S : AddSubmonoid ℕ, S.numericalEffectivity = (f S).card := fun S ↦ by
    rw [numericalEffectivity_def, Set.ncard_eq_toFinset_card _ (finite_effectiveGenerators S)]
  have hLHS : ∑ h ∈ Finset.range (g + 2), (h - m) * numericalEffectivityCount g h =
      ∑ S ∈ Sset, ((f S).filter (fun e ↦ m ≤ ((f S).filter (e < ·)).card)).card := by
    rw [sum_fiberwise_numericalEffectivityCount g (· - m)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [card_filter_le_card_filter_gt (f S) m, hS_eff S]
  have hRHS : ∑ j ∈ Finset.Icc m (g + 2), numericalEffectivityCount (g + 1) j =
      (Tset.filter (fun T ↦ m ≤ T.numericalEffectivity)).card := by
    have hmaps : ∀ T ∈ Tset.filter (fun T ↦ m ≤ T.numericalEffectivity),
        T.numericalEffectivity ∈ Finset.Icc m (g + 2) := fun T hT ↦ by
      rw [Finset.mem_filter] at hT
      have hTm := (finite_numericalSemigroupsOfGenus (g + 1)).mem_toFinset.mp hT.1
      exact Finset.mem_Icc.mpr ⟨hT.2, numericalEffectivity_le_of_mem_numericalSemigroupsOfGenus hTm⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hmj : m ≤ j := (Finset.mem_Icc.mp hj).1
    rw [numericalEffectivityCount_def,
      Set.ncard_eq_toFinset_card _
        ((finite_numericalSemigroupsOfGenus (g + 1)).subset (Set.sep_subset _ _))]
    congr 1
    ext T
    simp only [Tset, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sep_iff]
    exact ⟨fun ⟨hT, hjT⟩ ↦ ⟨⟨hT, hjT ▸ hmj⟩, hjT⟩, fun ⟨⟨hT, _⟩, hjT⟩ ↦ ⟨hT, hjT⟩⟩
  rw [hLHS, hRHS, ← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun p : Σ _ : AddSubmonoid ℕ, ℕ ↦ eraseMinimalGenerator p.1 p.2) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hp
    have hS := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hp.1
    have he : p.2 ∈ p.1.effectiveGenerators :=
      (finite_effectiveGenerators p.1).mem_toFinset.mp hp.2.1
    have hT := (eraseMinimalGenerator_mem_and_numericalFrobenius_eq hS he).1
    have hsub := effectiveGenerators_gt_subset_eraseMinimalGenerator hS he
    have hcard_le : ((f p.1).filter (p.2 < ·)).card ≤
        (eraseMinimalGenerator p.1 p.2).numericalEffectivity := by
      rw [numericalEffectivity_def, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun x hx ↦ hsub ?_) (finite_effectiveGenerators _)
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact ⟨(finite_effectiveGenerators p.1).mem_toFinset.mp hx.1, hx.2⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨(finite_numericalSemigroupsOfGenus (g + 1)).mem_toFinset.mpr hT, hp.2.2.trans hcard_le⟩)
  · intro p₁ hp₁ p₂ hp₂ hEq
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
    have hS₁ := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hp₁.1
    have hS₂ := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hp₂.1
    have he₁ := (finite_effectiveGenerators p₁.1).mem_toFinset.mp hp₁.2.1
    have he₂ := (finite_effectiveGenerators p₂.1).mem_toFinset.mp hp₂.2.1
    have hmap := (semigroupTreeEquiv g).injective (a₁ := ⟨⟨p₁.1, hS₁⟩, ⟨p₁.2, he₁⟩⟩)
      (a₂ := ⟨⟨p₂.1, hS₂⟩, ⟨p₂.2, he₂⟩⟩) (Subtype.ext hEq)
    have h1 : p₁.1 = p₂.1 := congr_arg (fun q ↦ q.1.val) hmap
    have h2 : p₁.2 = p₂.2 := congr_arg (fun q ↦ q.2.val) hmap
    exact Sigma.ext h1 (heq_of_eq h2)

/-- Unconditional leaf-sum bound `t(g, 0) + t(g + 1, 0) ≤ N(g)` matching the asymptotic identity
`φ^{-2} + φ^{-1} = 1`. -/
theorem numericalEffectivityCount_zero_add_succ_le_genusCount (g : ℕ) :
    numericalEffectivityCount g 0 + numericalEffectivityCount (g + 1) 0 ≤
      numericalSemigroupGenusCount g := by
  have htail := sum_sub_mul_numericalEffectivityCount_le g 1
  have hLHS : ∑ h ∈ Finset.range (g + 2), (h - 1) * numericalEffectivityCount g h +
      numericalSemigroupGenusCount g =
      numericalSemigroupGenusCount (g + 1) + numericalEffectivityCount g 0 := by
    rw [← sum_numericalEffectivityCount g, ← sum_mul_numericalEffectivityCount g,
      ← Finset.sum_add_distrib]
    nth_rw 1 [Finset.sum_range_succ']
    nth_rw 2 [Finset.sum_range_succ']
    simp only [Nat.zero_sub, zero_mul, zero_add]
    have hcongr : ∑ k ∈ Finset.range (g + 1),
        ((k + 1 - 1) * numericalEffectivityCount g (k + 1) +
          numericalEffectivityCount g (k + 1)) =
        ∑ k ∈ Finset.range (g + 1), (k + 1) * numericalEffectivityCount g (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_cancel, add_mul, one_mul]
    rw [hcongr, add_zero]
  have hRHS : ∑ j ∈ Finset.Icc 1 (g + 2), numericalEffectivityCount (g + 1) j +
      numericalEffectivityCount (g + 1) 0 = numericalSemigroupGenusCount (g + 1) := by
    have hrange_eq : Finset.range (g + 1 + 2) = insert 0 (Finset.Icc 1 (g + 2)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [← sum_numericalEffectivityCount (g + 1), hrange_eq, Finset.sum_insert (by simp), add_comm]
  omega

/-- Unconditional second-moment effectivity lower bound
`∑_{h=0}^{g+1} binom(h, 2) t(g, h) ≤ N(g + 2)`. -/
theorem sum_choose_two_mul_numericalEffectivityCount_le (g : ℕ) :
    ∑ h ∈ Finset.range (g + 2), h.choose 2 * numericalEffectivityCount g h ≤
      numericalSemigroupGenusCount (g + 2) := by
  classical
  set Sset := (finite_numericalSemigroupsOfGenus g).toFinset
  set Tset := (finite_numericalSemigroupsOfGenus (g + 1)).toFinset
  let f : AddSubmonoid ℕ → Finset ℕ := fun S ↦ (finite_effectiveGenerators S).toFinset
  have hS_eff : ∀ S : AddSubmonoid ℕ, S.numericalEffectivity = (f S).card := fun S ↦ by
    rw [numericalEffectivity_def, Set.ncard_eq_toFinset_card _ (finite_effectiveGenerators S)]
  have hLHS : ∑ h ∈ Finset.range (g + 2), h.choose 2 * numericalEffectivityCount g h =
      ∑ p ∈ Sset.sigma f, ((f p.1).filter (p.2 < ·)).card := by
    rw [sum_fiberwise_numericalEffectivityCount g (·.choose 2), Finset.sum_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [sum_card_filter_gt (f S), hS_eff S]
  rw [hLHS, ← sum_numericalEffectivity_eq_genusCount_succ (g + 1)]
  calc ∑ p ∈ Sset.sigma f, ((f p.1).filter (p.2 < ·)).card
      ≤ ∑ p ∈ Sset.sigma f, (eraseMinimalGenerator p.1 p.2).numericalEffectivity := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [Finset.mem_sigma] at hp
        have hS := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hp.1
        have he := (finite_effectiveGenerators p.1).mem_toFinset.mp hp.2
        have hsub := effectiveGenerators_gt_subset_eraseMinimalGenerator hS he
        rw [numericalEffectivity_def, ← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun x hx ↦ hsub ?_) (finite_effectiveGenerators _)
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        exact ⟨(finite_effectiveGenerators p.1).mem_toFinset.mp hx.1, hx.2⟩
    _ = ∑ T ∈ Tset, T.numericalEffectivity := by
        refine Finset.sum_nbij (fun p ↦ eraseMinimalGenerator p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro p hp
          rw [Finset.mem_sigma] at hp
          exact (finite_numericalSemigroupsOfGenus (g + 1)).mem_toFinset.mpr
            (eraseMinimalGenerator_mem_and_numericalFrobenius_eq
              ((finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hp.1)
              ((finite_effectiveGenerators p.1).mem_toFinset.mp hp.2)).1
        · intro p₁ hp₁ p₂ hp₂ hEq
          rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
          have hS₁ := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hp₁.1
          have hS₂ := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hp₂.1
          have he₁ := (finite_effectiveGenerators p₁.1).mem_toFinset.mp hp₁.2
          have he₂ := (finite_effectiveGenerators p₂.1).mem_toFinset.mp hp₂.2
          have hmap := (semigroupTreeEquiv g).injective (a₁ := ⟨⟨p₁.1, hS₁⟩, ⟨p₁.2, he₁⟩⟩)
            (a₂ := ⟨⟨p₂.1, hS₂⟩, ⟨p₂.2, he₂⟩⟩) (Subtype.ext hEq)
          exact Sigma.ext (congr_arg (fun q ↦ q.1.val) hmap)
            (heq_of_eq (congr_arg (fun q ↦ q.2.val) hmap))
        · intro T hT
          have hTm := (finite_numericalSemigroupsOfGenus (g + 1)).mem_toFinset.mp hT
          set p := (semigroupTreeEquiv g).symm ⟨T, hTm⟩
          refine ⟨⟨p.1.val, p.2.val⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
            ⟨(finite_numericalSemigroupsOfGenus g).mem_toFinset.mpr p.1.property,
              (finite_effectiveGenerators p.1.val).mem_toFinset.mpr p.2.property⟩), ?_⟩
          simpa only [semigroupTreeEquiv_apply] using
            congr_arg Subtype.val ((semigroupTreeEquiv g).apply_symm_apply ⟨T, hTm⟩)

end EffectivityTreeBounds

/-! ### Zhai's asymptotic genus theorem and O'Dorney's effectivity distribution -/

section ZhaiAndODorneyTheorems

/-- **O'Dorney's effectivity distribution theorem** (O'Dorney 2013, Theorem 2; Zhai 2013,
Theorem 1): there exists a positive real constant `C > 0` such that `lim_{g → ∞} N(g) / φ^g = C`
and the normalized `ℓ¹` discrepancy `φ^{-g} ∑_{h=0}^∞ |t(g, h) - C φ^{g - (h + 2)}|` converges to
`0` as `g → ∞`. -/
theorem odorney_numericalEffectivityCount_asymptotics :
    ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun g : ℕ ↦ (numericalSemigroupGenusCount g : ℝ) / Real.goldenRatio ^ g)
        Filter.atTop (nhds C) ∧
      Filter.Tendsto
        (fun g : ℕ ↦
          (Real.goldenRatio ^ g)⁻¹ *
            ∑' h : ℕ,
              |(numericalEffectivityCount g h : ℝ) -
                C * Real.goldenRatio ^ ((g : ℤ) - ((h : ℤ) + 2))|)
        Filter.atTop (nhds 0) :=
  ⟨PaperLib.AddSubmonoid.zhaiLimitConstant,
    PaperLib.AddSubmonoid.zhaiLimitConstant_pos,
    PaperLib.AddSubmonoid.tendsto_genusCount_div_goldenRatio_pow,
    PaperLib.AddSubmonoid.odorney_effectivity_l1_tendsto⟩

/-- **Zhai's asymptotic genus theorem** (Zhai 2013, Theorem 1): there exists a positive real
constant `C > 0` such that `lim_{g → ∞} N(g) / φ^g = C`, where `N(g)` is the number of numerical
semigroups of genus `g` and `φ = (1 + √5) / 2` is the golden ratio. Deduced directly as the first
projection of `AddSubmonoid.odorney_numericalEffectivityCount_asymptotics`. -/
theorem zhai_numericalSemigroupGenusCount_asymptotics :
    ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun g : ℕ ↦ (numericalSemigroupGenusCount g : ℝ) / Real.goldenRatio ^ g)
        Filter.atTop (nhds C) := by
  obtain ⟨C, hC_pos, hC_lim, _⟩ := odorney_numericalEffectivityCount_asymptotics
  exact ⟨C, hC_pos, hC_lim⟩

/-- Zhai's asymptotic constant `AddSubmonoid.zhaiConstant` is strictly positive. -/
theorem zhaiConstant_pos : 0 < zhaiConstant := by
  obtain ⟨C, hC_pos, hC_lim⟩ := zhai_numericalSemigroupGenusCount_asymptotics
  rwa [zhaiConstant_def, hC_lim.limUnder_eq]

/-- The normalized genus count `N(g) / φ^g` converges to `AddSubmonoid.zhaiConstant` as
`g → ∞`. -/
theorem tendsto_numericalSemigroupGenusCount_div_goldenRatio_pow :
    Filter.Tendsto
      (fun g : ℕ ↦ (numericalSemigroupGenusCount g : ℝ) / Real.goldenRatio ^ g)
      Filter.atTop (nhds zhaiConstant) := by
  obtain ⟨C, _, hC_lim⟩ := zhai_numericalSemigroupGenusCount_asymptotics
  rwa [zhaiConstant_def, hC_lim.limUnder_eq]

/-- Existence and uniqueness of Zhai's positive asymptotic genus constant `C > 0`. -/
theorem existsUnique_zhai_limit :
    ∃! C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun g : ℕ ↦ (numericalSemigroupGenusCount g : ℝ) / Real.goldenRatio ^ g)
        Filter.atTop (nhds C) :=
  ⟨zhaiConstant, ⟨zhaiConstant_pos, tendsto_numericalSemigroupGenusCount_div_goldenRatio_pow⟩,
    fun _ ⟨_, hC⟩ ↦ tendsto_nhds_unique hC tendsto_numericalSemigroupGenusCount_div_goldenRatio_pow⟩

/-- Zhai's asymptotic constant is bounded below by the depth-two Fibonacci density `φ / √5`. -/
theorem goldenRatio_div_sqrt_five_le_zhaiConstant :
    Real.goldenRatio / √5 ≤ zhaiConstant := by
  refine le_of_tendsto_of_tendsto tendsto_ncard_depthTwoSemigroupsOfGenus_div_goldenRatio_pow
    tendsto_numericalSemigroupGenusCount_div_goldenRatio_pow
    (Filter.Eventually.of_forall fun g ↦ ?_)
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg Real.goldenRatio_pos.le g)
  exact_mod_cast (ncard_depthTwoSemigroupsOfGenus g ▸ fib_succ_le_numericalSemigroupGenusCount g)

/-- Normalized `ℓ¹` convergence of the effectivity counts `t(g, h)` toward
`zhaiConstant * φ^{g - (h + 2)}`. -/
theorem tendsto_numericalEffectivity_l1_error :
    Filter.Tendsto
      (fun g : ℕ ↦
        (Real.goldenRatio ^ g)⁻¹ *
          ∑' h : ℕ,
            |(numericalEffectivityCount g h : ℝ) -
              zhaiConstant * Real.goldenRatio ^ ((g : ℤ) - ((h : ℤ) + 2))|)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hC_lim, hl1⟩ := odorney_numericalEffectivityCount_asymptotics
  have hC_eq : zhaiConstant = C := by rw [zhaiConstant_def, hC_lim.limUnder_eq]
  rwa [hC_eq]

/-- Little-`o` formulation of O'Dorney's `ℓ¹` effectivity approximation:
`∑_{h=0}^∞ |t(g, h) - zhaiConstant * φ^{g - (h + 2)}| = o(φ^g)` as `g → ∞`. -/
theorem isLittleO_numericalEffectivity_l1_error :
    (fun g : ℕ ↦
      ∑' h : ℕ,
        |(numericalEffectivityCount g h : ℝ) -
          zhaiConstant * Real.goldenRatio ^ ((g : ℤ) - ((h : ℤ) + 2))|)
      =o[Filter.atTop] (fun g : ℕ ↦ Real.goldenRatio ^ g) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · exact Filter.Eventually.of_forall fun g hg ↦
      (pow_ne_zero g Real.goldenRatio_ne_zero hg).elim
  · simpa only [div_eq_inv_mul] using tendsto_numericalEffectivity_l1_error

/-- For every fixed effectivity `h : ℕ`, the proportion `t(g, h) / N(g)` of numerical semigroups
of genus `g` having `h` effective generators converges to `φ^{-(h + 2)}` as `g → ∞`. -/
theorem tendsto_numericalEffectivityCount_div_genusCount (h : ℕ) :
    Filter.Tendsto
      (fun g : ℕ ↦
        (numericalEffectivityCount g h : ℝ) / (numericalSemigroupGenusCount g : ℝ))
      Filter.atTop (nhds (Real.goldenRatio ^ (-((h : ℤ) + 2)))) := by
  have hnum : Filter.Tendsto
      (fun g : ℕ ↦ (numericalEffectivityCount g h : ℝ) / Real.goldenRatio ^ g)
      Filter.atTop (nhds (zhaiConstant * Real.goldenRatio ^ (-((h : ℤ) + 2)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun g ↦ ?_)
      tendsto_numericalEffectivity_l1_error
    have hterm_le : |(numericalEffectivityCount g h : ℝ) -
        zhaiConstant * Real.goldenRatio ^ ((g : ℤ) - ((h : ℤ) + 2))| ≤
        ∑' k : ℕ, |(numericalEffectivityCount g k : ℝ) -
          zhaiConstant * Real.goldenRatio ^ ((g : ℤ) - ((k : ℤ) + 2))| := by
      simpa only [Finset.sum_singleton] using
        (summable_abs_numericalEffectivityCount_sub zhaiConstant g).sum_le_tsum {h}
          (fun _ _ ↦ abs_nonneg _)
    have hφ_pos : 0 < Real.goldenRatio ^ g := pow_pos Real.goldenRatio_pos g
    have hsub_eq : ‖(numericalEffectivityCount g h : ℝ) / Real.goldenRatio ^ g -
        zhaiConstant * Real.goldenRatio ^ (-((h : ℤ) + 2))‖ =
        (Real.goldenRatio ^ g)⁻¹ *
          |(numericalEffectivityCount g h : ℝ) -
            zhaiConstant * Real.goldenRatio ^ ((g : ℤ) - ((h : ℤ) + 2))| := by
      have hzpow : Real.goldenRatio ^ ((g : ℤ) - ((h : ℤ) + 2)) =
          Real.goldenRatio ^ g * Real.goldenRatio ^ (-((h : ℤ) + 2)) := by
        rw [sub_eq_add_neg, zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast]
      rw [Real.norm_eq_abs, hzpow, ← abs_of_pos (inv_pos.mpr hφ_pos), ← abs_mul]
      congr 1
      field_simp
    rw [hsub_eq]
    exact mul_le_mul_of_nonneg_left hterm_le (inv_nonneg.mpr hφ_pos.le)
  have hdiv := hnum.div tendsto_numericalSemigroupGenusCount_div_goldenRatio_pow
    zhaiConstant_pos.ne'
  have hlim_eq : zhaiConstant * Real.goldenRatio ^ (-((h : ℤ) + 2)) / zhaiConstant =
      Real.goldenRatio ^ (-((h : ℤ) + 2)) :=
    mul_div_cancel_left₀ _ zhaiConstant_pos.ne'
  rw [hlim_eq] at hdiv
  refine hdiv.congr fun g ↦ ?_
  dsimp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (pow_ne_zero g Real.goldenRatio_ne_zero) _ _

/-- Asymptotic leaf proportion in the semigroup tree: `lim_{g → ∞} t(g, 0) / N(g) = φ^{-2}`. -/
theorem tendsto_numericalEffectivityCount_zero_div_genusCount :
    Filter.Tendsto
      (fun g : ℕ ↦
        (numericalEffectivityCount g 0 : ℝ) / (numericalSemigroupGenusCount g : ℝ))
      Filter.atTop (nhds (Real.goldenRatio ^ (-2 : ℤ))) := by
  simpa using tendsto_numericalEffectivityCount_div_genusCount 0

/-- Asymptotic consecutive genus ratio `lim_{g → ∞} N(g + 1) / N(g) = φ`. -/
theorem tendsto_numericalSemigroupGenusCount_succ_div :
    Filter.Tendsto
      (fun g : ℕ ↦
        (numericalSemigroupGenusCount (g + 1) : ℝ) / (numericalSemigroupGenusCount g : ℝ))
      Filter.atTop (nhds Real.goldenRatio) := by
  have hu := tendsto_numericalSemigroupGenusCount_div_goldenRatio_pow
  have hu_succ : Filter.Tendsto
      (fun g : ℕ ↦ (numericalSemigroupGenusCount (g + 1) : ℝ) / Real.goldenRatio ^ (g + 1))
      Filter.atTop (nhds zhaiConstant) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hu
  have hcomb := (hu_succ.div hu zhaiConstant_pos.ne').const_mul Real.goldenRatio
  rw [div_self zhaiConstant_pos.ne', mul_one] at hcomb
  refine hcomb.congr fun g ↦ ?_
  dsimp only [Pi.div_apply]
  have hrat : ∀ {x a b : ℝ}, x ≠ 0 → x ^ g ≠ 0 →
      x * ((a / (x ^ g * x)) / (b / x ^ g)) = a / b := fun hx hxg ↦ by field_simp
  rw [pow_succ]
  exact hrat Real.goldenRatio_ne_zero (pow_ne_zero g Real.goldenRatio_ne_zero)

/-- Asymptotic mean effectivity across `𝒮_g`:
`lim_{g → ∞} (∑_{S ∈ 𝒮_g} h(S)) / N(g) = φ`. -/
theorem tendsto_sum_numericalEffectivity_div_genusCount :
    Filter.Tendsto
      (fun g : ℕ ↦
        (∑ S ∈ (finite_numericalSemigroupsOfGenus g).toFinset, (S.numericalEffectivity : ℝ)) /
          (numericalSemigroupGenusCount g : ℝ))
      Filter.atTop (nhds Real.goldenRatio) := by
  refine tendsto_numericalSemigroupGenusCount_succ_div.congr fun g ↦ ?_
  rw [← Nat.cast_sum, sum_numericalEffectivity_eq_genusCount_succ]

end ZhaiAndODorneyTheorems

end AddSubmonoid
