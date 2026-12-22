module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.Integration

/-!
# Even-Order Rosenthal Inequality for Finite Sums of Independent Random Variables

This module establishes independence of sums over disjoint finite index sets for mutually
independent families of random variables, together with the even-order Rosenthal moment inequality
for finite sums of independent centered real random variables on a probability space.

Given an independent family `Z : ι → Ω → ℝ` on a probability space `(Ω, μ)`, an integer `m ≥ 1`,
and a finite index set `s : Finset ι` such that `Z i` and `Z i ^ (2 * m)` are `μ`-integrable and
centered (`∫ ω, Z i ω ∂μ = 0`) for every `i ∈ s`, expanding `(∑ i ∈ s, Z i ω) ^ (2 * m)` over words
`w : Fin (2 * m) → s`, eliminating words with singleton fibers by independence and centering,
interpolating intermediate absolute moments via weighted arithmetic-geometric means, and grouping
surviving words by their ordered set of first fiber positions yields
`∫ ω, (∑ i ∈ s, Z i ω) ^ (2 * m) ∂μ ≤
  rosenthalEvenConst m * ((∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ) ^ m + ∑ i ∈ s, ∫ ω, (Z i ω) ^ (2 * m) ∂μ)`
with combinatorial constant `rosenthalEvenConst m = (2 * m) ^ (2 * m)`.

## Main definitions

* `PaperLib.ProbabilityTheory.rosenthalEvenConst`: combinatorial constant `(2 * m) ^ (2 * m)` in
  the even-order Rosenthal inequality.

## Main results

* `PaperLib.ProbabilityTheory.rosenthalEvenConst_def`: defining formula for `rosenthalEvenConst`.
* `PaperLib.ProbabilityTheory.rosenthalEvenConst_zero`: evaluation `rosenthalEvenConst 0 = 1`.
* `PaperLib.ProbabilityTheory.rosenthalEvenConst_one`: evaluation `rosenthalEvenConst 1 = 4`.
* `PaperLib.ProbabilityTheory.rosenthalEvenConst_pos`: strict positivity
  `0 < rosenthalEvenConst m`.
* `PaperLib.ProbabilityTheory.rosenthalEvenConst_nonneg`: nonnegativity
  `0 ≤ rosenthalEvenConst m`.
* `PaperLib.ProbabilityTheory.iIndepFun_finset_sum`: partial sums of a mutually independent family
  over an arbitrary indexed family of pairwise-disjoint finite sets are mutually independent.
* `PaperLib.ProbabilityTheory.indepFun_finset_sum`: sums of an independent family over disjoint
  finite sets are independent.
* `PaperLib.ProbabilityTheory.indepFun_finset_sum_of_notMem`: a finite sum of an independent family
  is independent of any coordinate outside the summation index set.
* `PaperLib.ProbabilityTheory.integrable_word_prod`: integrability of every word product
  `fun ω ↦ ∏ u : Fin (2 * m), Z (w u).1 ω` under integrability of `Z i` and `(Z i) ^ (2 * m)`.
* `PaperLib.ProbabilityTheory.integral_word_prod_eq_zero_of_ncard_fiber_eq_one`: vanishing
  expectation of a word product whenever some index `i₀ ∈ s` occurs with fiber cardinality `1` and
  `∫ Z i₀ ∂μ = 0`.
* `PaperLib.ProbabilityTheory.integral_sum_pow_two_mul_le`: the even-order Rosenthal moment
  inequality for finite sums of independent centered real random variables.

## References

* Haskell P. Rosenthal, *On the subspaces of $L^p$ ($p > 2$) spanned by sequences of independent
  random variables*, Israel J. Math. 8 (1970), 273–303, `doi:10.1007/bf02771562`.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities: A
  Nonasymptotic Theory of Independence*, Oxford University Press, 2013,
  `doi:10.1093/acprof:oso/9780199535255.001.0001`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Combinatorial Rosenthal constant -/

/-- Combinatorial constant $C_{\mathrm{Ros}}(m) = (2m)^{2m}$ in the even-order Rosenthal
inequality for sums of independent centered real random variables. -/
def rosenthalEvenConst (m : ℕ) : ℝ :=
  ((2 * m : ℕ) : ℝ) ^ (2 * m)

/-- Defining formula for `rosenthalEvenConst`. -/
lemma rosenthalEvenConst_def (m : ℕ) :
    rosenthalEvenConst m = ((2 * m : ℕ) : ℝ) ^ (2 * m) := by
  rw [rosenthalEvenConst]

/-- At `m = 0`, `rosenthalEvenConst 0 = 1`. -/
@[simp, grind =]
lemma rosenthalEvenConst_zero : rosenthalEvenConst 0 = 1 := by
  simp [rosenthalEvenConst]

/-- At `m = 1`, `rosenthalEvenConst 1 = 4`. -/
@[simp, grind =]
lemma rosenthalEvenConst_one : rosenthalEvenConst 1 = 4 := by
  norm_num [rosenthalEvenConst]

/-- For every `m : ℕ`, the constant `rosenthalEvenConst m` is strictly positive. -/
lemma rosenthalEvenConst_pos (m : ℕ) : 0 < rosenthalEvenConst m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact pow_pos (Nat.cast_pos.mpr (by positivity)) _

/-- For every `m : ℕ`, the constant `rosenthalEvenConst m` is nonnegative. -/
lemma rosenthalEvenConst_nonneg (m : ℕ) : 0 ≤ rosenthalEvenConst m :=
  (rosenthalEvenConst_pos m).le

/-! ### Independence of disjoint finite sums -/

section DisjointSums

variable {Ω ι M : Type*} [MeasurableSpace Ω] [MeasurableSpace M] [AddCommMonoid M]
  [MeasurableAdd₂ M] {μ : Measure Ω} {Z : ι → Ω → M}

/-- For a mutually independent family `Z : ι → Ω → M` of almost-everywhere measurable random
variables valued in an additive commutative monoid with jointly measurable addition, the family of
finite partial sums `fun q ω ↦ ∑ i ∈ A q, Z i ω` over any pairwise-disjoint indexed family
`A : κ → Finset ι` of finite subsets is mutually independent. -/
theorem iIndepFun_finset_sum {κ : Type*} (hZ : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {A : κ → Finset ι}
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    iIndepFun (fun q ω ↦ ∑ i ∈ A q, Z i ω) μ := by
  classical
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let Z' : ι → Ω → M := fun i ↦ (hZ_meas i).mk (Z i)
  have hZ'_meas (i : ι) : Measurable (Z' i) := (hZ_meas i).measurable_mk
  have hZ'_indep : iIndepFun Z' μ := hZ.congr fun i ↦ (hZ_meas i).ae_eq_mk
  let Y : κ → Ω → M := fun q ω ↦ ∑ i ∈ A q, Z' i ω
  have hY_indep : iIndepFun Y μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert ha,
        ← ih (fun q hq ↦ hsets q (Finset.mem_insert_of_mem hq))]
      let B : Finset ι := S.biUnion A
      have htuple := hZ'_indep.indepFun_finset (A a) B
        ((Finset.disjoint_biUnion_right (A a) S A).mpr fun q hq ↦
          hdisj (fun hqa ↦ ha (hqa ▸ hq))) hZ'_meas
      let φ : (A a → M) → M := fun x ↦ ∑ i : A a, x i
      have hφ_meas : Measurable φ :=
        Finset.measurable_sum Finset.univ fun (i : A a) _ ↦ measurable_pi_apply i
      let ψ : ∀ q ∈ S, (B → M) → M := fun q hq y ↦
        ∑ i : A q, y ⟨i.val, Finset.subset_biUnion_of_mem A hq i.property⟩
      have hψ_meas (q : κ) (hq : q ∈ S) : Measurable (ψ q hq) :=
        Finset.measurable_sum Finset.univ fun (i : A q) _ ↦ measurable_pi_apply _
      have hleft_eq : Y a ⁻¹' sets a =
          (fun ω (i : A a) ↦ Z' i.val ω) ⁻¹' (φ ⁻¹' sets a) := by
        ext ω
        simp only [Set.mem_preimage, Y, φ]
        rw [Finset.sum_coe_sort (A a) (fun i ↦ Z' i ω)]
      have hright_eq : (⋂ q ∈ S, Y q ⁻¹' sets q) =
          (fun ω (j : B) ↦ Z' j.val ω) ⁻¹' (⋂ (q : S), ψ q.val q.property ⁻¹' sets q.val) := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Subtype.forall, Y, ψ]
        exact forall₂_congr fun q _ ↦ by rw [Finset.sum_coe_sort (A q) (fun i ↦ Z' i ω)]
      rw [hleft_eq, hright_eq]
      exact htuple.measure_inter_preimage_eq_mul _ _
        (hφ_meas (hsets a (Finset.mem_insert_self a S)))
        (MeasurableSet.iInter fun q ↦
          hψ_meas q.val q.property (hsets q.val (Finset.mem_insert_of_mem q.property)))
  refine hY_indep.congr fun q ↦ ?_
  filter_upwards [ae_all_iff.mpr fun i : A q ↦ (hZ_meas i.val).ae_eq_mk.symm] with ω hω
  exact Finset.sum_congr rfl fun i hi ↦ hω ⟨i, hi⟩

/-- For a mutually independent family `Z : ι → Ω → M` of almost-everywhere measurable random
variables valued in an additive commutative monoid with jointly measurable addition, the finite
sums `fun ω ↦ ∑ i ∈ s, Z i ω` and `fun ω ↦ ∑ j ∈ t, Z j ω` over disjoint finite index sets `s`
and `t` are independent. -/
theorem indepFun_finset_sum (hZ : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s t : Finset ι} (hst : Disjoint s t) :
    IndepFun (fun ω ↦ ∑ i ∈ s, Z i ω) (fun ω ↦ ∑ j ∈ t, Z j ω) μ := by
  have hd : Pairwise (Function.onFun Disjoint fun b : Bool ↦ if b then s else t) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂ <;> simp_all [Function.onFun, hst.symm]
  simpa using (iIndepFun_finset_sum hZ hZ_meas hd).indepFun (i := true) (j := false) (by decide)

/-- For a mutually independent family `Z : ι → Ω → M` of almost-everywhere measurable random
variables valued in an additive commutative monoid with jointly measurable addition, the finite sum
`fun ω ↦ ∑ i ∈ t, Z i ω` is independent of `Z a` whenever `a ∉ t`. -/
theorem indepFun_finset_sum_of_notMem (hZ : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {t : Finset ι} {a : ι} (hat : a ∉ t) :
    IndepFun (fun ω ↦ ∑ i ∈ t, Z i ω) (Z a) μ := by
  classical
  simpa only [Finset.sum_singleton] using
    indepFun_finset_sum hZ hZ_meas (Finset.disjoint_singleton_right.mpr hat)

end DisjointSums

/-! ### Even-order Rosenthal inequality -/

private lemma finset_prod_le_prod {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma pow_two_mul_nonneg (m : ℕ) (u : ℝ) : 0 ≤ u ^ (2 * m) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg u) m

private lemma abs_pow_two_mul (m : ℕ) (u : ℝ) : |u| ^ (2 * m) = u ^ (2 * m) := by
  rw [pow_mul, sq_abs, ← pow_mul]

private lemma abs_pow_le_one_add_pow_two_mul {m k : ℕ} (hk : k ≤ 2 * m) (u : ℝ) :
    |u| ^ k ≤ 1 + u ^ (2 * m) := by
  have h2m_nonneg : 0 ≤ u ^ (2 * m) := pow_two_mul_nonneg m u
  by_cases hu : |u| ≤ 1
  · have hk1 : |u| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
    linarith
  · push Not at hu
    have hk2 : |u| ^ k ≤ |u| ^ (2 * m) := pow_le_pow_right₀ hu.le hk
    rw [abs_pow_two_mul] at hk2
    linarith

private lemma integrable_pow_of_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {m k : ℕ} (hk : k ≤ 2 * m)
    (hf1 : Integrable f μ) (hf2m : Integrable (fun ω ↦ (f ω) ^ (2 * m)) μ) :
    Integrable (fun ω ↦ (f ω) ^ k) μ := by
  refine ((integrable_const (1 : ℝ)).add hf2m).mono' (hf1.aestronglyMeasurable.pow k) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  exact abs_pow_le_one_add_pow_two_mul hk (f ω)

private lemma integrable_abs_pow_of_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {m k : ℕ} (hk : k ≤ 2 * m)
    (hf1 : Integrable f μ) (hf2m : Integrable (fun ω ↦ (f ω) ^ (2 * m)) μ) :
    Integrable (fun ω ↦ |f ω| ^ k) μ := by
  simpa only [Real.norm_eq_abs, abs_pow] using
    (integrable_pow_of_le_two_mul hk hf1 hf2m).norm

private lemma abs_prod_le_sum_pow_two_mul {m : ℕ} (hm : 1 ≤ m) (a : Fin (2 * m) → ℝ) :
    |∏ u : Fin (2 * m), a u| ≤ ∑ u : Fin (2 * m), (a u) ^ (2 * m) := by
  have hne : (Finset.univ : Finset (Fin (2 * m))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := Finset.exists_max_image Finset.univ (fun u ↦ |a u|) hne
  calc
    |∏ u : Fin (2 * m), a u|
      = ∏ u : Fin (2 * m), |a u| := by simp_rw [← Real.norm_eq_abs, norm_prod]
    _ ≤ ∏ _u : Fin (2 * m), |a u₀| :=
        finset_prod_le_prod Finset.univ (fun u _ ↦ abs_nonneg (a u)) (fun u hu ↦ hu₀_max u hu)
    _ = |a u₀| ^ (2 * m) := by simp
    _ = (a u₀) ^ (2 * m) := abs_pow_two_mul m (a u₀)
    _ ≤ ∑ u : Fin (2 * m), (a u) ^ (2 * m) :=
        Finset.single_le_sum (fun u _ ↦ pow_two_mul_nonneg m (a u)) hu₀_mem

/-- For any family `Z : ι → Ω → ℝ`, integer `m ≥ 1`, finite index set `s : Finset ι` such that
`Z i` and `fun ω ↦ (Z i ω) ^ (2 * m)` are `μ`-integrable for all `i ∈ s`, and word
`w : Fin (2 * m) → s`, the word product `fun ω ↦ ∏ u : Fin (2 * m), Z (w u).1 ω` is
`μ`-integrable. -/
theorem integrable_word_prod {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m) {s : Finset ι}
    (hZ_int1 : ∀ i ∈ s, Integrable (Z i) μ)
    (hZ_int2m : ∀ i ∈ s, Integrable (fun ω ↦ (Z i ω) ^ (2 * m)) μ)
    (w : Fin (2 * m) → s) :
    Integrable (fun ω ↦ ∏ u : Fin (2 * m), Z (w u).val ω) μ := by
  refine (integrable_finsetSum Finset.univ
    (fun u _ ↦ hZ_int2m (w u).val (w u).property)).mono'
    (Finset.aestronglyMeasurable_fun_prod Finset.univ
      (fun u _ ↦ (hZ_int1 (w u).val (w u).property).aestronglyMeasurable)) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact abs_prod_le_sum_pow_two_mul hm (fun u ↦ Z (w u).val ω)

/-- For a mutually independent family `Z : ι → Ω → ℝ` on a probability space `(Ω, μ)`, finite index
set `s : Finset ι` such that `Z i` and `fun ω ↦ (Z i ω) ^ (2 * m)` are `μ`-integrable for all
`i ∈ s`, and word `w : Fin (2 * m) → s`, if an index `i₀ : s` occurs in `w` with fiber cardinality
`1` (`{u : Fin (2 * m) | w u = i₀}.ncard = 1`) and is centered (`∫ ω, Z i₀.1 ω ∂μ = 0`), then the
expectation of the word product `∏ u : Fin (2 * m), Z (w u).1 ω` vanishes. -/
theorem integral_word_prod_eq_zero_of_ncard_fiber_eq_one {Ω ι : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ}
    (hZ_indep : iIndepFun Z μ) {m : ℕ} {s : Finset ι}
    (hZ_int1 : ∀ i ∈ s, Integrable (Z i) μ)
    (hZ_int2m : ∀ i ∈ s, Integrable (fun ω ↦ (Z i ω) ^ (2 * m)) μ)
    (w : Fin (2 * m) → s) {i₀ : s}
    (hcard : {u : Fin (2 * m) | w u = i₀}.ncard = 1)
    (hZ_zero : ∫ ω, Z i₀.val ω ∂μ = 0) :
    ∫ ω, (∏ u : Fin (2 * m), Z (w u).val ω) ∂μ = 0 := by
  classical
  have hcard' : (Finset.univ.filter fun u : Fin (2 * m) ↦ w u = i₀).card = 1 := by
    simpa only [← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_univ, true_and] using hcard
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hcard'
  have hmem_u₀ : u₀ ∈ Finset.univ.filter (fun u ↦ w u = i₀) :=
    hu₀ ▸ Finset.mem_singleton_self u₀
  have hw_u₀ : w u₀ = i₀ := (Finset.mem_filter.mp hmem_u₀).2
  let E : Finset (Fin (2 * m)) := Finset.univ.erase u₀
  have hw_ne (u : Fin (2 * m)) (hu : u ∈ E) : w u ≠ i₀ := fun h_eq ↦
    (Finset.mem_erase.mp hu).1 <| Finset.mem_singleton.mp <|
      hu₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, h_eq⟩
  let Y : Ω → ℝ := fun ω ↦ ∏ u ∈ E, Z (w u).val ω
  have h_split (ω : Ω) : ∏ u : Fin (2 * m), Z (w u).val ω = Z i₀.val ω * Y ω := by
    rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ Z (w u).val ω) (Finset.mem_univ u₀), hw_u₀]
  let R : Finset s := Finset.univ.erase i₀
  have htuple := (hZ_indep.precomp (g := Subtype.val) Subtype.val_injective).indepFun_finset₀
    ({i₀} : Finset s) R
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ Finset.univ))
    (fun i ↦ (hZ_int1 i.val i.property).aemeasurable)
  let ψ : (R → ℝ) → ℝ := fun y ↦
    ∏ u : E, y ⟨w u.val, Finset.mem_erase.mpr ⟨hw_ne u.val u.property, Finset.mem_univ _⟩⟩
  have hψ_meas : Measurable ψ :=
    Finset.measurable_prod Finset.univ fun (u : E) _ ↦ measurable_pi_apply _
  have hY_eq : (fun ω ↦ ∏ u : E, Z (w u.val).val ω) = Y := by
    ext ω; exact Finset.prod_coe_sort E (fun u ↦ Z (w u).val ω)
  have hXY_indep : IndepFun (Z i₀.val) Y μ := by
    simpa only [Function.comp_def, ψ, hY_eq] using htuple.comp
      (measurable_pi_apply (⟨i₀, Finset.mem_singleton_self i₀⟩ : ({i₀} : Finset s))) hψ_meas
  have hY_int : Integrable Y μ := by
    refine ((integrable_const (1 : ℝ)).add
      (integrable_finsetSum Finset.univ fun u _ ↦ hZ_int2m (w u).val (w u).property)).mono'
      (Finset.aestronglyMeasurable_fun_prod E
        fun u _ ↦ (hZ_int1 (w u).val (w u).property).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, Pi.add_apply]
    have hsum_nn : 0 ≤ ∑ u : Fin (2 * m), (Z (w u).val ω) ^ (2 * m) :=
      Finset.sum_nonneg fun u _ ↦ pow_two_mul_nonneg m _
    by_cases hE : E.Nonempty
    · obtain ⟨u₁, _, hu₁_max⟩ := Finset.exists_max_image E (fun u ↦ |Z (w u).val ω|) hE
      have hcard_le : E.card ≤ 2 * m :=
        (Finset.card_le_card (Finset.subset_univ E)).trans_eq (by simp)
      calc
        |Y ω| = ∏ u ∈ E, |Z (w u).val ω| := by simp_rw [Y, ← Real.norm_eq_abs, norm_prod]
        _ ≤ ∏ _u ∈ E, |Z (w u₁).val ω| := finset_prod_le_prod E (fun u _ ↦ abs_nonneg _) hu₁_max
        _ = |Z (w u₁).val ω| ^ E.card := by simp
        _ ≤ 1 + (Z (w u₁).val ω) ^ (2 * m) :=
          abs_pow_le_one_add_pow_two_mul hcard_le (Z (w u₁).val ω)
        _ ≤ 1 + ∑ u : Fin (2 * m), (Z (w u).val ω) ^ (2 * m) := by
            linarith [Finset.single_le_sum (fun u _ ↦ pow_two_mul_nonneg m (Z (w u).val ω))
              (Finset.mem_univ u₁)]
    · simp only [Y, Finset.not_nonempty_iff_eq_empty.mp hE, Finset.prod_empty, abs_one]
      linarith
  simp_rw [h_split]
  simpa only [ContinuousLinearMap.mul_apply', hZ_zero, zero_mul] using
    hXY_indep.integral_bilin (hZ_int1 i₀.val i₀.property) hY_int (ContinuousLinearMap.mul ℝ ℝ)

private lemma ae_eq_zero_of_integral_pow_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {n : ℕ} (hn : n ≠ 0) (h_nonneg : ∀ ω, 0 ≤ (f ω) ^ n)
    (h_int : Integrable (fun ω ↦ (f ω) ^ n) μ)
    (h_zero : ∫ ω, (f ω) ^ n ∂μ = 0) :
    f =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
  have hae : (fun ω ↦ (f ω) ^ n) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg h_nonneg h_int).mp h_zero
  filter_upwards [hae] with ω hω
  exact (pow_eq_zero_iff hn).mp hω

private lemma integral_abs_pow_eq_zero_of_ae_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : k ≠ 0) (hf0 : f =ᵐ[μ] fun _ ↦ (0 : ℝ)) :
    ∫ ω, |f ω| ^ k ∂μ = 0 := by
  have hfk0 : (fun ω ↦ |f ω| ^ k) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hf0] with ω hω
    rw [hω, abs_zero, zero_pow hk]
  rw [integral_congr_ae hfk0, integral_const, smul_zero]

private lemma integral_pow_eq_zero_of_ae_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : k ≠ 0) (hf0 : f =ᵐ[μ] fun _ ↦ (0 : ℝ)) :
    ∫ ω, (f ω) ^ k ∂μ = 0 := by
  have hfk0 : (fun ω ↦ (f ω) ^ k) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hf0] with ω hω
    rw [hω, zero_pow hk]
  rw [integral_congr_ae hfk0, integral_const, smul_zero]

private lemma integral_abs_pow_le_rpow_mul_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {m k : ℕ} (hm : 2 ≤ m) (hk2 : 2 ≤ k) (hk2m : k ≤ 2 * m)
    (hf1 : Integrable f μ) (hf2m : Integrable (fun ω ↦ (f ω) ^ (2 * m)) μ) :
    ∫ ω, |f ω| ^ k ∂μ ≤
      (∫ ω, (f ω) ^ 2 ∂μ) ^ ((2 * (m : ℝ) - (k : ℝ)) / (2 * (m : ℝ) - 2)) *
        (∫ ω, (f ω) ^ (2 * m) ∂μ) ^ (((k : ℝ) - 2) / (2 * (m : ℝ) - 2)) := by
  set w₁ : ℝ := (2 * (m : ℝ) - (k : ℝ)) / (2 * (m : ℝ) - 2)
  set w₂ : ℝ := ((k : ℝ) - 2) / (2 * (m : ℝ) - 2)
  set A : ℝ := ∫ ω, (f ω) ^ 2 ∂μ
  set B : ℝ := ∫ ω, (f ω) ^ (2 * m) ∂μ
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk2mR : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk2m
  have hD : 0 < 2 * (m : ℝ) - 2 := by linarith
  have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) hD.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) hD.le
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    rw [← add_div, div_eq_iff hD.ne']
    ring
  have hw_comb : ((2 : ℕ) : ℝ) * w₁ + ((2 * m : ℕ) : ℝ) * w₂ = (k : ℝ) := by
    dsimp [w₁, w₂]
    push_cast
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hD.ne']
    ring
  have hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ :=
    integrable_pow_of_le_two_mul (by omega) hf1 hf2m
  have hfk_abs : Integrable (fun ω ↦ |f ω| ^ k) μ :=
    integrable_abs_pow_of_le_two_mul hk2m hf1 hf2m
  have hA_nonneg : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have hB_nonneg : 0 ≤ B := integral_nonneg fun ω ↦ pow_two_mul_nonneg m (f ω)
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · rw [integral_abs_pow_eq_zero_of_ae_zero (by omega)
      (ae_eq_zero_of_integral_pow_eq_zero (by omega) (fun ω ↦ sq_nonneg (f ω)) hf2 hA0.symm)]
    positivity
  rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
  · rw [integral_abs_pow_eq_zero_of_ae_zero (by omega)
      (ae_eq_zero_of_integral_pow_eq_zero (by omega)
        (fun ω ↦ pow_two_mul_nonneg m (f ω)) hf2m hB0.symm)]
    positivity
  have hC_pos : 0 < A ^ w₁ * B ^ w₂ :=
    mul_pos (Real.rpow_pos_of_pos hA_pos w₁) (Real.rpow_pos_of_pos hB_pos w₂)
  have h_pt (ω : Ω) :
      |f ω| ^ k ≤ (A ^ w₁ * B ^ w₂) * (w₁ * ((f ω) ^ 2 / A) + w₂ * ((f ω) ^ (2 * m) / B)) := by
    by_cases hfω : f ω = 0
    · rw [hfω, abs_zero, zero_pow (by omega)]
      have h1 : 0 ≤ (f ω) ^ 2 / A := div_nonneg (sq_nonneg _) hA_pos.le
      have h2 : 0 ≤ (f ω) ^ (2 * m) / B := div_nonneg (pow_two_mul_nonneg m _) hB_pos.le
      positivity
    · have hu_pos : 0 < |f ω| := abs_pos.mpr hfω
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
        (div_nonneg (sq_nonneg (f ω)) hA_pos.le)
        (div_nonneg (pow_two_mul_nonneg m (f ω)) hB_pos.le) hw_sum
      have hmul := mul_le_mul_of_nonneg_left hamgm hC_pos.le
      refine le_trans ?_ hmul
      have hA_ne : A ^ w₁ ≠ 0 := (Real.rpow_pos_of_pos hA_pos w₁).ne'
      have hB_ne : B ^ w₂ ≠ 0 := (Real.rpow_pos_of_pos hB_pos w₂).ne'
      rw [← sq_abs (f ω), ← abs_pow_two_mul m (f ω),
        Real.div_rpow (pow_nonneg hu_pos.le 2) hA_pos.le w₁,
        Real.div_rpow (pow_nonneg hu_pos.le (2 * m)) hB_pos.le w₂]
      have h_cancel :
          (A ^ w₁ * B ^ w₂) * ((|f ω| ^ 2) ^ w₁ / A ^ w₁ * ((|f ω| ^ (2 * m)) ^ w₂ / B ^ w₂)) =
            (|f ω| ^ 2) ^ w₁ * (|f ω| ^ (2 * m)) ^ w₂ := by
        field_simp [hA_ne, hB_ne]
      rw [h_cancel, ← Real.rpow_natCast |f ω| 2, ← Real.rpow_natCast |f ω| (2 * m),
        ← Real.rpow_mul hu_pos.le, ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos,
        hw_comb, Real.rpow_natCast]
  have h_rhs_int :
      Integrable (fun ω ↦ (A ^ w₁ * B ^ w₂) *
        (w₁ * ((f ω) ^ 2 / A) + w₂ * ((f ω) ^ (2 * m) / B))) μ :=
    ((hf2.div_const A).const_mul w₁ |>.add ((hf2m.div_const B).const_mul w₂)).const_mul _
  calc
    ∫ ω, |f ω| ^ k ∂μ
      ≤ ∫ ω, (A ^ w₁ * B ^ w₂) * (w₁ * ((f ω) ^ 2 / A) + w₂ * ((f ω) ^ (2 * m) / B)) ∂μ :=
        integral_mono hfk_abs h_rhs_int h_pt
    _ = (A ^ w₁ * B ^ w₂) * (w₁ * (A / A) + w₂ * (B / B)) := by
        rw [integral_const_mul, integral_add ((hf2.div_const A).const_mul w₁)
          ((hf2m.div_const B).const_mul w₂),
          integral_const_mul, integral_const_mul, integral_div, integral_div]
    _ = A ^ w₁ * B ^ w₂ := by
        rw [div_self hA_pos.ne', div_self hB_pos.ne', mul_one, mul_one, hw_sum, mul_one]

private lemma sum_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    ∑ i ∈ s, a i ^ w₁ * b i ^ w₂ ≤ (∑ i ∈ s, a i) ^ w₁ * (∑ i ∈ s, b i) ^ w₂ := by
  rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
  · have hw₂1 : w₂ = 1 := by linarith
    subst hw₂1
    simp
  rcases eq_or_lt_of_le hw₂ with rfl | hw₂_pos
  · have hw₁1 : w₁ = 1 := by linarith
    subst hw₁1
    simp
  set Sa : ℝ := ∑ i ∈ s, a i
  set Sb : ℝ := ∑ i ∈ s, b i
  have hSa_nonneg : 0 ≤ Sa := Finset.sum_nonneg ha
  have hSb_nonneg : 0 ≤ Sb := Finset.sum_nonneg hb
  rcases eq_or_lt_of_le hSa_nonneg with hSa0 | hSa_pos
  · have ha0 : ∀ i ∈ s, a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg ha).mp hSa0.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [ha0 i hi, Real.zero_rpow hw₁_pos.ne', zero_mul]]
    positivity
  rcases eq_or_lt_of_le hSb_nonneg with hSb0 | hSb_pos
  · have hb0 : ∀ i ∈ s, b i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hb).mp hSb0.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hb0 i hi, Real.zero_rpow hw₂_pos.ne', mul_zero]]
    positivity
  have hSa_rpow_ne : Sa ^ w₁ ≠ 0 := (Real.rpow_pos_of_pos hSa_pos w₁).ne'
  have hSb_rpow_ne : Sb ^ w₂ ≠ 0 := (Real.rpow_pos_of_pos hSb_pos w₂).ne'
  have hC_nonneg : 0 ≤ Sa ^ w₁ * Sb ^ w₂ := by positivity
  have h_term (i : ι) (hi : i ∈ s) :
      a i ^ w₁ * b i ^ w₂ ≤ (Sa ^ w₁ * Sb ^ w₂) * (w₁ * (a i / Sa) + w₂ * (b i / Sb)) := by
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁_pos.le hw₂_pos.le
      (div_nonneg (ha i hi) hSa_pos.le) (div_nonneg (hb i hi) hSb_pos.le) hw
    have hmul := mul_le_mul_of_nonneg_left hamgm hC_nonneg
    refine le_trans ?_ hmul
    rw [Real.div_rpow (ha i hi) hSa_pos.le w₁, Real.div_rpow (hb i hi) hSb_pos.le w₂]
    apply le_of_eq
    field_simp [hSa_rpow_ne, hSb_rpow_ne]
  calc
    ∑ i ∈ s, a i ^ w₁ * b i ^ w₂
      ≤ ∑ i ∈ s, (Sa ^ w₁ * Sb ^ w₂) * (w₁ * (a i / Sa) + w₂ * (b i / Sb)) :=
        Finset.sum_le_sum h_term
    _ = (Sa ^ w₁ * Sb ^ w₂) *
          (w₁ * ((∑ i ∈ s, a i) / Sa) + w₂ * ((∑ i ∈ s, b i) / Sb)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_div, ← Finset.sum_div]
    _ = Sa ^ w₁ * Sb ^ w₂ := by
        change (Sa ^ w₁ * Sb ^ w₂) * (w₁ * (Sa / Sa) + w₂ * (Sb / Sb)) = _
        rw [div_self hSa_pos.ne', div_self hSb_pos.ne', mul_one, mul_one, hw, mul_one]

private lemma prod_rpow_eq_rpow_sum {α : Type*} (s : Finset α) {x : ℝ} (hx : 0 < x) (f : α → ℝ) :
    ∏ a ∈ s, x ^ (f a) = x ^ (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.rpow_add hx, ih]

private lemma prod_sum_abs_integral_pow_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : ι → Ω → ℝ} {m r : ℕ} (hm : 1 ≤ m) (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (s : Finset ι)
    (hZ_int1 : ∀ i ∈ s, Integrable (Z i) μ)
    (hZ_int2m : ∀ i ∈ s, Integrable (fun ω ↦ (Z i ω) ^ (2 * m)) μ)
    (c : Fin r → ℕ) (hc_sum : ∑ j : Fin r, c j = 2 * m) (hc_ge : ∀ j : Fin r, 2 ≤ c j) :
    ∏ j : Fin r, (∑ i ∈ s, |∫ ω, (Z i ω) ^ (c j) ∂μ|) ≤
      (∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ) ^ m + ∑ i ∈ s, ∫ ω, (Z i ω) ^ (2 * m) ∂μ := by
  set S₂ : ℝ := ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ
  set S₂ₘ : ℝ := ∑ i ∈ s, ∫ ω, (Z i ω) ^ (2 * m) ∂μ
  have h_int2 (i : ι) (hi : i ∈ s) : 0 ≤ ∫ ω, (Z i ω) ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg (Z i ω)
  have h_int2m_nn (i : ι) (hi : i ∈ s) : 0 ≤ ∫ ω, (Z i ω) ^ (2 * m) ∂μ :=
    integral_nonneg fun ω ↦ pow_two_mul_nonneg m (Z i ω)
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg h_int2
  have hS₂ₘ_nn : 0 ≤ S₂ₘ := Finset.sum_nonneg h_int2m_nn
  rcases eq_or_lt_of_le hm with hm1 | hm2
  · subst hm1
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have hc0 : c 0 = 2 := by simpa using hc_sum
    rw [Fin.prod_univ_one, hc0, pow_one]
    have h_abs_eq : ∑ i ∈ s, |∫ ω, (Z i ω) ^ 2 ∂μ| = S₂ :=
      Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (h_int2 i hi)
    rw [h_abs_eq]
    linarith
  rcases eq_or_lt_of_le hS₂_nn with hS₂0 | hS₂_pos
  · have h_zero_i (i : ι) (hi : i ∈ s) : ∫ ω, (Z i ω) ^ 2 ∂μ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg h_int2).mp hS₂0.symm i hi
    have h_factor0 : ∑ i ∈ s, |∫ ω, (Z i ω) ^ (c ⟨0, hr1⟩) ∂μ| = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [integral_pow_eq_zero_of_ae_zero (by have := hc_ge ⟨0, hr1⟩; omega)
        (ae_eq_zero_of_integral_pow_eq_zero (by omega) (fun ω ↦ sq_nonneg (Z i ω))
          (integrable_pow_of_le_two_mul (by omega) (hZ_int1 i hi) (hZ_int2m i hi))
          (h_zero_i i hi)), abs_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hr1⟩ : Fin r)) h_factor0]
    positivity
  rcases eq_or_lt_of_le hS₂ₘ_nn with hS₂ₘ0 | hS₂ₘ_pos
  · have h_zero_i (i : ι) (hi : i ∈ s) : ∫ ω, (Z i ω) ^ (2 * m) ∂μ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg h_int2m_nn).mp hS₂ₘ0.symm i hi
    have h_factor0 : ∑ i ∈ s, |∫ ω, (Z i ω) ^ (c ⟨0, hr1⟩) ∂μ| = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [integral_pow_eq_zero_of_ae_zero (by have := hc_ge ⟨0, hr1⟩; omega)
        (ae_eq_zero_of_integral_pow_eq_zero (by omega)
          (fun ω ↦ pow_two_mul_nonneg m (Z i ω)) (hZ_int2m i hi) (h_zero_i i hi)), abs_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hr1⟩ : Fin r)) h_factor0]
    positivity
  have hc_le (j : Fin r) : c j ≤ 2 * m := by
    rw [← hc_sum]
    exact Finset.single_le_sum (fun j' _ ↦ Nat.zero_le (c j')) (Finset.mem_univ j)
  let w₁ (k : ℕ) : ℝ := (2 * (m : ℝ) - (k : ℝ)) / (2 * (m : ℝ) - 2)
  let w₂ (k : ℕ) : ℝ := ((k : ℝ) - 2) / (2 * (m : ℝ) - 2)
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hD : 0 < 2 * (m : ℝ) - 2 := by linarith
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have h_factor_le (j : Fin r) :
      ∑ i ∈ s, |∫ ω, (Z i ω) ^ (c j) ∂μ| ≤ S₂ ^ (w₁ (c j)) * S₂ₘ ^ (w₂ (c j)) := by
    have hcj2 : (2 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hc_ge j
    have hcj2m : (c j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hc_le j
    have hw1_nn : 0 ≤ w₁ (c j) := div_nonneg (by linarith) hD.le
    have hw2_nn : 0 ≤ w₂ (c j) := div_nonneg (by linarith) hD.le
    have hw_s : w₁ (c j) + w₂ (c j) = 1 := by
      dsimp [w₁, w₂]
      rw [← add_div, div_eq_iff hD.ne']
      ring
    calc
      ∑ i ∈ s, |∫ ω, (Z i ω) ^ (c j) ∂μ|
        ≤ ∑ i ∈ s, ∫ ω, |Z i ω| ^ (c j) ∂μ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa only [Real.norm_eq_abs, abs_pow] using
            norm_integral_le_integral_norm (μ := μ) (fun ω ↦ (Z i ω) ^ (c j))
      _ ≤ ∑ i ∈ s, (∫ ω, (Z i ω) ^ 2 ∂μ) ^ (w₁ (c j)) *
            (∫ ω, (Z i ω) ^ (2 * m) ∂μ) ^ (w₂ (c j)) :=
          Finset.sum_le_sum fun i hi ↦
            integral_abs_pow_le_rpow_mul_rpow hm2 (hc_ge j) (hc_le j)
              (hZ_int1 i hi) (hZ_int2m i hi)
      _ ≤ S₂ ^ (w₁ (c j)) * S₂ₘ ^ (w₂ (c j)) :=
          sum_rpow_mul_rpow_le s h_int2 h_int2m_nn hw1_nn hw2_nn hw_s
  have h_prod_le :
      ∏ j : Fin r, (∑ i ∈ s, |∫ ω, (Z i ω) ^ (c j) ∂μ|) ≤
        S₂ ^ (∑ j : Fin r, w₁ (c j)) * S₂ₘ ^ (∑ j : Fin r, w₂ (c j)) := by
    calc
      ∏ j : Fin r, (∑ i ∈ s, |∫ ω, (Z i ω) ^ (c j) ∂μ|)
        ≤ ∏ j : Fin r, (S₂ ^ (w₁ (c j)) * S₂ₘ ^ (w₂ (c j))) :=
          finset_prod_le_prod Finset.univ
            (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
            (fun j _ ↦ h_factor_le j)
      _ = (∏ j : Fin r, S₂ ^ (w₁ (c j))) * (∏ j : Fin r, S₂ₘ ^ (w₂ (c j))) :=
          Finset.prod_mul_distrib
      _ = S₂ ^ (∑ j : Fin r, w₁ (c j)) * S₂ₘ ^ (∑ j : Fin r, w₂ (c j)) := by
          rw [prod_rpow_eq_rpow_sum Finset.univ hS₂_pos,
            prod_rpow_eq_rpow_sum Finset.univ hS₂ₘ_pos]
  have hc_sumR : ∑ j : Fin r, (c j : ℝ) = 2 * (m : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) hc_sum
    simpa [Nat.cast_sum] using this
  let θ₁ : ℝ := ((r : ℝ) - 1) / ((m : ℝ) - 1)
  let θ₂ : ℝ := ((m : ℝ) - (r : ℝ)) / ((m : ℝ) - 1)
  have hsum_w₁ : ∑ j : Fin r, w₁ (c j) = (m : ℝ) * θ₁ := by
    dsimp [w₁, θ₁]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hc_sumR, ← mul_div_assoc,
      div_eq_div_iff hD.ne' hm1_pos.ne']
    ring
  have hsum_w₂ : ∑ j : Fin r, w₂ (c j) = θ₂ := by
    dsimp [w₂, θ₂]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hc_sumR, div_eq_div_iff hD.ne' hm1_pos.ne']
    ring
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hrmR : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
  have hθ₁_nn : 0 ≤ θ₁ := div_nonneg (by linarith) hm1_pos.le
  have hθ₂_nn : 0 ≤ θ₂ := div_nonneg (by linarith) hm1_pos.le
  have hθ_sum : θ₁ + θ₂ = 1 := by
    dsimp [θ₁, θ₂]
    rw [← add_div, div_eq_iff hm1_pos.ne']
    ring
  have hθ₁_le : θ₁ ≤ 1 := by linarith
  have hθ₂_le : θ₂ ≤ 1 := by linarith
  calc
    ∏ j : Fin r, (∑ i ∈ s, |∫ ω, (Z i ω) ^ (c j) ∂μ|)
      ≤ S₂ ^ ((m : ℝ) * θ₁) * S₂ₘ ^ θ₂ := by
        rwa [hsum_w₁, hsum_w₂] at h_prod_le
    _ = (S₂ ^ m) ^ θ₁ * S₂ₘ ^ θ₂ := by
        rw [Real.rpow_mul hS₂_pos.le, Real.rpow_natCast]
    _ ≤ θ₁ * S₂ ^ m + θ₂ * S₂ₘ :=
        Real.geom_mean_le_arith_mean2_weighted hθ₁_nn hθ₂_nn
          (pow_nonneg hS₂_pos.le m) hS₂ₘ_pos.le hθ_sum
    _ ≤ S₂ ^ m + S₂ₘ := by
        have hpow_nn : 0 ≤ S₂ ^ m := pow_nonneg hS₂_pos.le m
        nlinarith

private lemma sum_Icc_pow_two_mul_le_rosenthalEvenConst (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, (r : ℝ) ^ (2 * m) ≤ rosenthalEvenConst m := by
  calc
    ∑ r ∈ Finset.Icc 1 m, (r : ℝ) ^ (2 * m)
      ≤ ∑ _ ∈ Finset.Icc 1 m, (m : ℝ) ^ (2 * m) :=
        Finset.sum_le_sum fun r hr ↦ pow_le_pow_left₀ (Nat.cast_nonneg r)
          (by exact_mod_cast (Finset.mem_Icc.mp hr).2) (2 * m)
    _ = ((Finset.Icc 1 m).card : ℝ) * (m : ℝ) ^ (2 * m) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (m : ℝ) * (m : ℝ) ^ (2 * m) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ ((2 ^ (2 * m) : ℕ) : ℝ) * (m : ℝ) ^ (2 * m) := by
        gcongr
        exact_mod_cast (Nat.le_mul_of_pos_left m zero_lt_two).trans Nat.lt_two_pow_self.le
    _ = rosenthalEvenConst m := by
        rw [rosenthalEvenConst_def, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
          Nat.cast_mul, Nat.cast_ofNat]

private lemma sum_good_quot_prod_le {α : Type*} [Fintype α] {m : ℕ} (f : α → ℕ → ℝ)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (h_prod_le : ∀ (r : ℕ), 1 ≤ r → r ≤ m → ∀ (c : Fin r → ℕ),
      ∑ j : Fin r, c j = 2 * m → (∀ j : Fin r, 2 ≤ c j) →
      ∏ j : Fin r, (∑ a : α, f a (c j)) ≤ B) :
    ∑ r : ↥(Finset.Icc 1 m),
      ∑ q : ↥(Finset.univ.filter fun q : Fin (2 * m) → Fin r.val ↦
          ∀ j : Fin r.val, 2 ≤ (Finset.univ.filter (fun u ↦ q u = j)).card),
        ∑ v : Fin r.val → α,
          (∏ j : Fin r.val, f (v j) (Finset.univ.filter (fun u ↦ q.val u = j)).card) ≤
      (∑ r ∈ Finset.Icc 1 m, (r : ℝ) ^ (2 * m)) * B := by
  rw [← Finset.sum_coe_sort (Finset.Icc 1 m), Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  let GoodQ : Finset (Fin (2 * m) → Fin r.val) :=
    Finset.univ.filter (fun q ↦ ∀ j : Fin r.val, 2 ≤ (Finset.univ.filter (fun u ↦ q u = j)).card)
  have hr1 : 1 ≤ r.val := (Finset.mem_Icc.mp r.property).1
  have hrm : r.val ≤ m := (Finset.mem_Icc.mp r.property).2
  have h_inner (q : ↥GoodQ) :
      ∑ v : Fin r.val → α,
        (∏ j : Fin r.val, f (v j) (Finset.univ.filter (fun u ↦ q.val u = j)).card) ≤ B := by
    rw [← Fintype.prod_sum (fun (j : Fin r.val) (a : α) ↦
      f a (Finset.univ.filter (fun u ↦ q.val u = j)).card)]
    have hc_sum : ∑ j : Fin r.val, (Finset.univ.filter (fun u ↦ q.val u = j)).card = 2 * m := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := q.val) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    exact h_prod_le r.val hr1 hrm (fun j ↦ (Finset.univ.filter (fun u ↦ q.val u = j)).card)
      hc_sum ((Finset.mem_filter.mp q.property).2)
  calc
    ∑ q : ↥GoodQ, ∑ v : Fin r.val → α,
        (∏ j : Fin r.val, f (v j) (Finset.univ.filter (fun u ↦ q.val u = j)).card)
      ≤ ∑ _ : ↥GoodQ, B := Finset.sum_le_sum fun q _ ↦ h_inner q
    _ = (GoodQ.card : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ ((r.val ^ (2 * m) : ℕ) : ℝ) * B :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ GoodQ).trans_eq (by simp)) hB_nn
    _ = (r.val : ℝ) ^ (2 * m) * B := by rw [Nat.cast_pow]

private lemma sum_no_singleton_word_le {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 1 ≤ m) (f : α → ℕ → ℝ) (hf_nn : ∀ a k, 0 ≤ f a k) (hf0 : ∀ a, f a 0 = 1)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (h_prod_le : ∀ (r : ℕ), 1 ≤ r → r ≤ m → ∀ (c : Fin r → ℕ),
      ∑ j : Fin r, c j = 2 * m → (∀ j : Fin r, 2 ≤ c j) →
      ∏ j : Fin r, (∑ a : α, f a (c j)) ≤ B) :
    ∑ w ∈ Finset.univ.filter
        (fun w : Fin (2 * m) → α ↦ ∀ a : α, (Finset.univ.filter (fun u ↦ w u = a)).card ≠ 1),
      (∏ a : α, f a (Finset.univ.filter (fun u ↦ w u = a)).card) ≤
      rosenthalEvenConst m * B := by
  let fiber (w : Fin (2 * m) → α) (a : α) : Finset (Fin (2 * m)) :=
    Finset.univ.filter (fun u ↦ w u = a)
  let mult (w : Fin (2 * m) → α) (a : α) : ℕ := (fiber w a).card
  let W₀ : Finset (Fin (2 * m) → α) := Finset.univ.filter (fun w ↦ ∀ a : α, mult w a ≠ 1)
  let firstPos (w : Fin (2 * m) → α) (u : Fin (2 * m)) : Fin (2 * m) :=
    (fiber w (w u)).min' ⟨u, by simp [fiber]⟩
  have h_w_firstPos (w : Fin (2 * m) → α) (u : Fin (2 * m)) : w (firstPos w u) = w u :=
    (Finset.mem_filter.mp (Finset.min'_mem (fiber w (w u)) ⟨u, by simp [fiber]⟩)).2
  have h_firstPos_eq_iff (w : Fin (2 * m) → α) (u₁ u₂ : Fin (2 * m)) :
      firstPos w u₁ = firstPos w u₂ ↔ w u₁ = w u₂ :=
    ⟨fun h ↦ by rw [← h_w_firstPos w u₁, h, h_w_firstPos w u₂],
      fun h ↦ by dsimp [firstPos]; congr 2⟩
  let firstSet (w : Fin (2 * m) → α) : Finset (Fin (2 * m)) := Finset.univ.image (firstPos w)
  have h_firstPos_idem (w : Fin (2 * m) → α) {x : Fin (2 * m)} (hx : x ∈ firstSet w) :
      firstPos w x = x := by
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact (h_firstPos_eq_iff w (firstPos w u) u).mpr (h_w_firstPos w u)
  let firstCard (w : Fin (2 * m) → α) : ℕ := (firstSet w).card
  let firstIso (w : Fin (2 * m) → α) : Fin (firstCard w) ≃o ↥(firstSet w) :=
    (firstSet w).orderIsoOfFin rfl
  let firstQuot (w : Fin (2 * m) → α) (u : Fin (2 * m)) : Fin (firstCard w) :=
    (firstIso w).symm ⟨firstPos w u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
  let firstVal (w : Fin (2 * m) → α) (j : Fin (firstCard w)) : α := w (firstIso w j).val
  have h_factor (w : Fin (2 * m) → α) (u : Fin (2 * m)) : firstVal w (firstQuot w u) = w u := by
    dsimp [firstVal, firstQuot]; rw [(firstIso w).apply_symm_apply]; exact h_w_firstPos w u
  have h_firstVal_inj (w : Fin (2 * m) → α) : Function.Injective (firstVal w) := fun j₁ j₂ hj ↦ by
    have hfp := (h_firstPos_eq_iff w _ _).mpr hj
    rw [h_firstPos_idem w (firstIso w j₁).property,
      h_firstPos_idem w (firstIso w j₂).property] at hfp
    exact (firstIso w).injective (Subtype.ext hfp)
  have h_image_firstVal (w : Fin (2 * m) → α) :
      Finset.univ.image (firstVal w) = Finset.univ.image w := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨(firstIso w j).val, hj⟩, fun ⟨u, hu⟩ ↦ ⟨firstQuot w u, hu ▸ h_factor w u⟩⟩
  have h_fiber_quot (w : Fin (2 * m) → α) (j : Fin (firstCard w)) :
      Finset.univ.filter (fun u ↦ firstQuot w u = j) = fiber w (firstVal w j) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber, firstQuot,
      (firstIso w).symm_apply_eq, Subtype.ext_iff]
    rw [← h_firstPos_eq_iff w u (firstIso w j).val, h_firstPos_idem w (firstIso w j).property]
  let GoodQ (r : ℕ) : Finset (Fin (2 * m) → Fin r) :=
    Finset.univ.filter (fun q ↦ ∀ j : Fin r, 2 ≤ (Finset.univ.filter (fun u ↦ q u = j)).card)
  let Idx := Σ r : ↥(Finset.Icc 1 m), ↥(GoodQ r.val) × (Fin r.val → α)
  let weight (idx : Idx) : ℝ :=
    ∏ j : Fin idx.1.val, f (idx.2.2 j) (Finset.univ.filter (fun u ↦ idx.2.1.val u = j)).card
  have h_good_quot {w : Fin (2 * m) → α} (hw : w ∈ W₀) : firstQuot w ∈ GoodQ (firstCard w) := by
    simp only [GoodQ, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    rw [h_fiber_quot w j]
    change 2 ≤ mult w (firstVal w j)
    have h1 : 1 ≤ mult w (firstVal w j) :=
      Finset.card_pos.mpr ⟨(firstIso w j).val, by simp [fiber, firstVal]⟩
    have hne1 : mult w (firstVal w j) ≠ 1 := (Finset.mem_filter.mp hw).2 (firstVal w j)
    omega
  have h_card_mem {w : Fin (2 * m) → α} (hw : w ∈ W₀) : firstCard w ∈ Finset.Icc 1 m := by
    have h1 : 1 ≤ firstCard w := Finset.card_pos.mpr
      ⟨firstPos w ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have h2r_le : 2 * firstCard w ≤ 2 * m := calc
      2 * firstCard w = ∑ _ : Fin (firstCard w), 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin (firstCard w), (Finset.univ.filter (fun u ↦ firstQuot w u = j)).card :=
          Finset.sum_le_sum fun j _ ↦ (Finset.mem_filter.mp (h_good_quot hw)).2 j
      _ = (Finset.univ : Finset (Fin (2 * m))).card := by
          simpa using (Finset.card_eq_sum_card_fiberwise
            (f := firstQuot w) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)).symm
      _ = 2 * m := by simp
    exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  let Φ (w' : ↥W₀) : Idx :=
    ⟨⟨firstCard w'.val, h_card_mem w'.property⟩, ⟨⟨firstQuot w'.val, h_good_quot w'.property⟩,
      firstVal w'.val⟩⟩
  have hΦ_leftInv (w' : ↥W₀) : (fun u ↦ (Φ w').2.2 ((Φ w').2.1.val u)) = w'.val :=
    funext (h_factor w'.val)
  have hΦ_inj : Function.Injective Φ :=
    fun w₁ w₂ h ↦ Subtype.ext (by rw [← hΦ_leftInv w₁, h, hΦ_leftInv w₂])
  have hΦ_weight (w' : ↥W₀) : ∏ a : α, f a (mult w'.val a) = weight (Φ w') := by
    have h_sub :
        ∏ a ∈ Finset.univ.image w'.val, f a (mult w'.val a) = ∏ a : α, f a (mult w'.val a) := by
      refine Finset.prod_subset (Finset.subset_univ _) fun a _ ha_not ↦ ?_
      have h_m0 : mult w'.val a = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun u _ hu ↦ ha_not (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩))
      rw [h_m0, hf0]
    rw [← h_sub, ← h_image_firstVal w'.val,
      Finset.prod_image (fun j₁ _ j₂ _ hj ↦ h_firstVal_inj w'.val hj)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp [weight, Φ]; rw [h_fiber_quot w'.val j]
  have h_le_Idx : ∑ w ∈ W₀, ∏ a : α, f a (mult w a) ≤ ∑ idx : Idx, weight idx := by
    rw [← Finset.sum_coe_sort W₀]
    simp_rw [hΦ_weight]
    rw [← Finset.sum_image (f := weight) (g := Φ) (fun x _ y _ hxy ↦ hΦ_inj hxy)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun idx _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf_nn _ _)
  have h_Idx_bound : ∑ idx : Idx, weight idx ≤ (∑ r ∈ Finset.Icc 1 m, (r : ℝ) ^ (2 * m)) * B := by
    rw [Fintype.sum_sigma]; simp_rw [Fintype.sum_prod_type]
    exact sum_good_quot_prod_le f hB_nn h_prod_le
  exact h_le_Idx.trans (h_Idx_bound.trans
    (mul_le_mul_of_nonneg_right (sum_Icc_pow_two_mul_le_rosenthalEvenConst m) hB_nn))

/-- **Even-order Rosenthal inequality**: for an independent family `Z : ι → Ω → ℝ` on a
probability space `(Ω, μ)`, any integer `m ≥ 1`, and any finite index set `s : Finset ι` such
that `Z i` and `Z i ^ (2 * m)` are `μ`-integrable with `∫ ω, Z i ω ∂μ = 0` for all `i ∈ s`,
`∫ ω, (∑ i ∈ s, Z i ω) ^ (2 * m) ∂μ ≤
  rosenthalEvenConst m * ((∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ) ^ m +
    ∑ i ∈ s, ∫ ω, (Z i ω) ^ (2 * m) ∂μ)`. -/
theorem integral_sum_pow_two_mul_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ}
    (hZ_indep : iIndepFun Z μ) {m : ℕ} (hm : 1 ≤ m) (s : Finset ι)
    (hZ_int1 : ∀ i ∈ s, Integrable (Z i) μ)
    (hZ_int2m : ∀ i ∈ s, Integrable (fun ω ↦ (Z i ω) ^ (2 * m)) μ)
    (hZ_zero : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0) :
    ∫ ω, (∑ i ∈ s, Z i ω) ^ (2 * m) ∂μ ≤
      rosenthalEvenConst m *
        ((∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ) ^ m +
          ∑ i ∈ s, ∫ ω, (Z i ω) ^ (2 * m) ∂μ) := by
  classical
  let fiber (w : Fin (2 * m) → s) (i : s) : Finset (Fin (2 * m)) :=
    Finset.univ.filter (fun u ↦ w u = i)
  let mult (w : Fin (2 * m) → s) (i : s) : ℕ := (fiber w i).card
  have h_expand_pt (ω : Ω) :
      (∑ i ∈ s, Z i ω) ^ (2 * m) = ∑ w : Fin (2 * m) → s, ∏ u : Fin (2 * m), Z (w u).val ω := by
    rw [← Finset.sum_coe_sort s (fun i ↦ Z i ω), Fintype.sum_pow]
  have h_word_group (w : Fin (2 * m) → s) (ω : Ω) :
      ∏ u : Fin (2 * m), Z (w u).val ω = ∏ i : s, (Z i.val ω) ^ (mult w i) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := w) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    calc
      ∏ u ∈ fiber w i, Z (w u).val ω
        = ∏ _ ∈ fiber w i, Z i.val ω :=
          Finset.prod_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
      _ = (Z i.val ω) ^ (mult w i) := Finset.prod_const _
  have hZ_sub_indep : iIndepFun (fun i : s ↦ Z i.val) μ :=
    hZ_indep.precomp Subtype.val_injective
  have hZ_sub_meas (i : s) : AEMeasurable (Z i.val) μ :=
    (hZ_int1 i.val i.property).aemeasurable
  have h_word_int_eq (w : Fin (2 * m) → s) :
      ∫ ω, (∏ u : Fin (2 * m), Z (w u).val ω) ∂μ =
        ∏ i : s, ∫ ω, (Z i.val ω) ^ (mult w i) ∂μ := by
    simp_rw [h_word_group w]
    exact hZ_sub_indep.integral_fun_prod_comp hZ_sub_meas
      (fun i ↦ (measurable_id.pow_const (mult w i)).aestronglyMeasurable)
  let W₀ : Finset (Fin (2 * m) → s) :=
    Finset.univ.filter (fun w ↦ ∀ i : s, mult w i ≠ 1)
  have h_sum_W₀ :
      ∫ ω, (∑ i ∈ s, Z i ω) ^ (2 * m) ∂μ ≤
        ∑ w ∈ W₀, ∏ i : s, |∫ ω, (Z i.val ω) ^ (mult w i) ∂μ| := by
    simp_rw [h_expand_pt]
    rw [integral_finsetSum Finset.univ (fun w _ ↦ integrable_word_prod hm hZ_int1 hZ_int2m w)]
    simp_rw [h_word_int_eq]
    have h_vanish :
        ∑ w : Fin (2 * m) → s, (∏ i : s, ∫ ω, (Z i.val ω) ^ (mult w i) ∂μ) =
          ∑ w ∈ W₀, (∏ i : s, ∫ ω, (Z i.val ω) ^ (mult w i) ∂μ) := by
      refine (Finset.sum_subset (Finset.subset_univ W₀) fun w _ hw_not ↦ ?_).symm
      simp only [W₀, Finset.mem_filter, Finset.mem_univ, true_and] at hw_not
      push Not at hw_not
      obtain ⟨i, hi1⟩ := hw_not
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simpa [hi1] using hZ_zero i.val i.property
    rw [h_vanish]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    calc
      ∏ i : s, ∫ ω, (Z i.val ω) ^ (mult w i) ∂μ
        ≤ |∏ i : s, ∫ ω, (Z i.val ω) ^ (mult w i) ∂μ| := le_abs_self _
      _ = ∏ i : s, |∫ ω, (Z i.val ω) ^ (mult w i) ∂μ| := by
          simp_rw [← Real.norm_eq_abs, norm_prod]
  refine h_sum_W₀.trans (sum_no_singleton_word_le hm
    (fun (i : s) k ↦ |∫ ω, (Z i.val ω) ^ k ∂μ|)
    (fun _ _ ↦ abs_nonneg _)
    (fun _ ↦ by simp)
    (add_nonneg (pow_nonneg (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _) m)
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ pow_two_mul_nonneg m _))
    fun r hr1 hrm c hc_sum hc_ge ↦ ?_)
  have h_coe_eq (j : Fin r) :
      ∑ i : s, |∫ ω, (Z i.val ω) ^ (c j) ∂μ| = ∑ i ∈ s, |∫ ω, (Z i ω) ^ (c j) ∂μ| :=
    Finset.sum_coe_sort s (fun i ↦ |∫ ω, (Z i ω) ^ (c j) ∂μ|)
  simp_rw [h_coe_eq]
  exact prod_sum_abs_integral_pow_le hm hr1 hrm s hZ_int1 hZ_int2m c hc_sum hc_ge

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness for `integral_sum_pow_two_mul_le`: on the nontrivial product space
`Fin 2 → Bool`, for any `m ≥ 1` there exist a probability measure `μ` and two independent centered
integrable Rademacher random variables `Z : Fin 2 → (Fin 2 → Bool) → ℝ` satisfying every
hypothesis of `integral_sum_pow_two_mul_le` with strictly positive `(2 * m)`-th moment of their
sum. -/
private theorem exists_nontrivial_rosenthal_witness {m : ℕ} (hm : 1 ≤ m) :
    ∃ (μ : Measure (Fin 2 → Bool)) (Z : Fin 2 → (Fin 2 → Bool) → ℝ),
      IsProbabilityMeasure μ ∧
      Nontrivial (Fin 2 → Bool) ∧
      iIndepFun Z μ ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), Integrable (Z i) μ) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), Integrable (fun ω ↦ (Z i ω) ^ (2 * m)) μ) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, Z i ω ∂μ = 0) ∧
      0 < ∫ ω, (∑ i ∈ (Finset.univ : Finset (Fin 2)), Z i ω) ^ (2 * m) ∂μ ∧
      ∫ ω, (∑ i ∈ (Finset.univ : Finset (Fin 2)), Z i ω) ^ (2 * m) ∂μ ≤
        rosenthalEvenConst m *
          ((∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, (Z i ω) ^ 2 ∂μ) ^ m +
            ∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, (Z i ω) ^ (2 * m) ∂μ) := by
  let ν : Measure Bool :=
    (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, _root_.add_apply, _root_.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), ENNReal.smul_def, smul_eq_mul, mul_one]
    rw [← ENNReal.coe_add]
    norm_num
  let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ ν)
  let step : Bool → ℝ := fun b ↦ if b then 1 else -1
  let Z : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ step (ω i)
  have hZ_indep : iIndepFun Z μ :=
    iIndepFun_pi (fun _ ↦ (measurable_of_finite step).aemeasurable)
  have hZ_int1 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), Integrable (Z i) μ :=
    fun _ _ ↦ Integrable.of_finite
  have hZ_int2m :
      ∀ i ∈ (Finset.univ : Finset (Fin 2)), Integrable (fun ω ↦ (Z i ω) ^ (2 * m)) μ :=
    fun _ _ ↦ Integrable.of_finite
  have hZ_zero : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, Z i ω ∂μ = 0 := by
    intro i _
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ ν) i
    have hmap : ∫ ω, step (ω i) ∂μ = ∫ b, step b ∂(μ.map (fun ω : Fin 2 → Bool ↦ ω i)) :=
      (integral_map (measurable_pi_apply i).aemeasurable
        (by fun_prop : AEStronglyMeasurable step _)).symm
    change ∫ ω, step (ω i) ∂μ = 0
    rw [hmap, hmp.map_eq, integral_fintype Integrable.of_finite]
    simp [measureReal_def, ν, step, ENNReal.smul_def]
  refine ⟨μ, Z, inferInstance, inferInstance, hZ_indep, hZ_int1, hZ_int2m, hZ_zero, ?_,
    integral_sum_pow_two_mul_le hZ_indep hm Finset.univ hZ_int1 hZ_int2m hZ_zero⟩
  rw [integral_fintype Integrable.of_finite]
  let ω₀ : Fin 2 → Bool := fun _ ↦ true
  have h_term_pos :
      0 < μ.real {ω₀} * (∑ i : Fin 2, Z i ω₀) ^ (2 * m) := by
    have hμ_ω₀ : μ {ω₀} = (2 : ℝ≥0∞)⁻¹ ^ 2 := by
      have hset : ({ω₀} : Set (Fin 2 → Bool)) = Set.univ.pi (fun _ ↦ {true}) := by
        ext ω
        simp [ω₀, funext_iff]
      rw [hset, Measure.pi_pi]
      simp [ν, ENNReal.smul_def]
    have hreal : 0 < μ.real {ω₀} := by
      rw [measureReal_def, hμ_ω₀, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    have hsum_pos : 0 < (∑ i : Fin 2, Z i ω₀) ^ (2 * m) := by
      have hsum_eq : ∑ i : Fin 2, Z i ω₀ = 2 := by
        norm_num [Z, step, ω₀, Fin.sum_univ_two]
      rw [hsum_eq]
      positivity
    exact mul_pos hreal hsum_pos
  refine lt_of_lt_of_le h_term_pos ?_
  simpa only [smul_eq_mul] using Finset.single_le_sum
    (f := fun ω : Fin 2 → Bool ↦ μ.real {ω} * (∑ i : Fin 2, Z i ω) ^ (2 * m))
    (fun ω _ ↦ mul_nonneg measureReal_nonneg (pow_two_mul_nonneg m _))
    (Finset.mem_univ ω₀)

end PaperLib.ProbabilityTheory
