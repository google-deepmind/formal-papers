module

public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Dependence.Copula.Sklar

/-!
# Hyperrectangle Volumes, Multivariate Copulas, and Canonical Bounds

This module defines axis-aligned hyperrectangle vertices `boxVertex`, alternating
inclusion–exclusion hyperrectangle `C`-volumes `hyperrectVol`, the multivariate `d`-copula predicate
`IsMultivariateCopula`, the bundled structure `MultivariateCopula d` with its concordance
`PartialOrder`, convex mixtures `MultivariateCopula.mix`, the canonical independence and
comonotonicity `d`-copulas (`indep`, `frechetUpper`), nontriviality witnesses, and the multivariate
Fréchet–Hoeffding lower-bound function `frechetLowerFun`.

## Main declarations

* `ProbabilityTheory.boxVertex`, `ProbabilityTheory.hyperrectVol`,
  `ProbabilityTheory.hyperrectVol_measureReal_sublevel`: hyperrectangle vertices, alternating
  hyperrectangle `C`-volume, and joint-CDF measure-volume identity.
* `ProbabilityTheory.IsMultivariateCopula`, `ProbabilityTheory.isMultivariateCopula_iff`,
  `ProbabilityTheory.MultivariateCopula`, `ProbabilityTheory.MultivariateCopula.instPartialOrder`,
  `ProbabilityTheory.MultivariateCopula.mix`: multivariate `d`-copula predicate, bundled structure,
  concordance order, and convex mixtures.
* `ProbabilityTheory.MultivariateCopula.indep`,
  `ProbabilityTheory.MultivariateCopula.frechetUpper`, `ProbabilityTheory.frechetLowerFun`,
  `ProbabilityTheory.exists_isMultivariateCopula`,
  `ProbabilityTheory.exists_not_isMultivariateCopula`,
  `ProbabilityTheory.MultivariateCopula.exists_ne_of_two_le`,
  `ProbabilityTheory.MultivariateCopula.instNontrivial`,
  `ProbabilityTheory.MultivariateCopula.instNontrivialAddTwo`: canonical `d`-copulas, lower-bound
  function `W_d`, and non-vacuity/non-tautology witnesses.

## References

* Eric C. K. Cheung, Oscar Peralta, Jae-Kyung Woo, *Multivariate matrix-exponential affine
  mixtures and their applications in risk theory*, arXiv:2201.11122 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory

/-! ### 1. Hyperrectangle Volume, Multivariate Copulas, and Canonical Bounds -/

/-- The `S`-indexed vertex `v^{a,b}_S` of the axis-aligned box `[a, b] ⊆ [0, 1]ᵈ`, taking coordinate
`a i` for `i ∈ S` and `b i` for `i ∉ S`. -/
def boxVertex {d : ℕ} (a b : Fin d → unitInterval) (S : Finset (Fin d)) : Fin d → unitInterval :=
  fun i ↦ if i ∈ S then a i else b i

/-- Definitional unfolding of `boxVertex`. -/
theorem boxVertex_def {d : ℕ} (a b : Fin d → unitInterval) (S : Finset (Fin d)) :
    boxVertex a b S = fun i ↦ if i ∈ S then a i else b i := (rfl)

/-- Coordinatewise evaluation of `boxVertex`. -/
@[simp, grind =]
theorem boxVertex_apply {d : ℕ} (a b : Fin d → unitInterval) (S : Finset (Fin d)) (i : Fin d) :
    boxVertex a b S i = if i ∈ S then a i else b i := (rfl)

/-- The empty-set box vertex `boxVertex a b ∅` equals the upper corner `b`. -/
@[simp, grind =]
theorem boxVertex_empty {d : ℕ} (a b : Fin d → unitInterval) : boxVertex a b ∅ = b := by
  ext i; simp

/-- The full-set box vertex `boxVertex a b Finset.univ` equals the lower corner `a`. -/
@[simp, grind =]
theorem boxVertex_univ {d : ℕ} (a b : Fin d → unitInterval) : boxVertex a b Finset.univ = a := by
  ext i; simp

/-- The `d`-dimensional inclusion–exclusion `C`-volume
`V_C([a, b]) = ∑_{S ⊆ [d]} (-1)^{|S|} C(v^{a,b}_S)` of `[a, b] ⊆ [0, 1]ᵈ`. -/
def hyperrectVol {d : ℕ} (C : (Fin d → unitInterval) → ℝ) (a b : Fin d → unitInterval) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * C (boxVertex a b S)

/-- Definitional unfolding of `hyperrectVol`. -/
theorem hyperrectVol_def {d : ℕ} (C : (Fin d → unitInterval) → ℝ) (a b : Fin d → unitInterval) :
    hyperrectVol C a b = ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * C (boxVertex a b S) := (rfl)

/-- Predicate asserting that `C : (Fin d → unitInterval) → ℝ` is a `d`-dimensional copula:
grounded whenever any coordinate is `0`, having uniform one-dimensional marginals when all other
coordinates equal `1`, and `d`-increasing (`0 ≤ hyperrectVol C a b` whenever `a ≤ b`). -/
def IsMultivariateCopula (d : ℕ) (C : (Fin d → unitInterval) → ℝ) : Prop :=
  (∀ u : Fin d → unitInterval, (∃ i : Fin d, u i = 0) → C u = 0) ∧
    (∀ (i : Fin d) (t : unitInterval), C (Function.update 1 i t) = t) ∧
    (∀ ⦃a b : Fin d → unitInterval⦄, a ≤ b → 0 ≤ hyperrectVol C a b)

/-- Unfolded equivalence for `IsMultivariateCopula d C`. -/
@[simp, grind =]
theorem isMultivariateCopula_iff {d : ℕ} {C : (Fin d → unitInterval) → ℝ} :
    IsMultivariateCopula d C ↔
      (∀ u : Fin d → unitInterval, (∃ i : Fin d, u i = 0) → C u = 0) ∧
        (∀ (i : Fin d) (t : unitInterval), C (Function.update 1 i t) = t) ∧
        (∀ ⦃a b : Fin d → unitInterval⦄, a ≤ b → 0 ≤ hyperrectVol C a b) := Iff.rfl

/-- A bundled **multivariate `d`-copula** on `Fin d → unitInterval`, i.e., a grounded,
`d`-increasing function with uniform one-dimensional marginals. -/
structure MultivariateCopula (d : ℕ) where
  /-- The underlying function `(Fin d → unitInterval) → ℝ`. -/
  toFun : (Fin d → unitInterval) → ℝ
  /-- Groundedness whenever at least one coordinate vanishes. -/
  grounded' : ∀ u : Fin d → unitInterval, (∃ i : Fin d, u i = 0) → toFun u = 0
  /-- Uniform one-dimensional marginals along coordinate axes with remaining coordinates `1`. -/
  uniform_margin' : ∀ (i : Fin d) (t : unitInterval), toFun (Function.update 1 i t) = t
  /-- Nonnegative hyperrectangle `C`-volume on every axis-aligned box `[a, b]` with `a ≤ b`. -/
  hyperrectVol_nonneg' : ∀ ⦃a b : Fin d → unitInterval⦄, a ≤ b → 0 ≤ hyperrectVol toFun a b

/-- Non-tautology witness: for every `d ≥ 1` (`[NeZero d]`), there exists a `[0, 1]`-valued
function on `Fin d → unitInterval` that is not a `d`-copula. -/
theorem exists_not_isMultivariateCopula (d : ℕ) [NeZero d] :
    ∃ f : (Fin d → unitInterval) → ℝ, (∀ u, f u ∈ Set.Icc 0 1) ∧ ¬ IsMultivariateCopula d f :=
  ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun hf ↦ one_ne_zero (hf.1 0 ⟨⟨0, NeZero.pos d⟩, rfl⟩)⟩

/-- Hyperrectangle volume of the joint CDF of a `d`-tuple of measurable random variables equals the
measure of the rectangular event `{ω | ∀ i, a i < Y i ω ∧ Y i ω ≤ b i}`. -/
theorem hyperrectVol_measureReal_sublevel {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {d : ℕ} (Y : Fin d → α → ℝ) (hY : ∀ i, Measurable (Y i))
    {a b : Fin d → unitInterval} (hab : a ≤ b) :
    hyperrectVol (fun u : Fin d → unitInterval ↦ μ.real {ω : α | ∀ i : Fin d, Y i ω ≤ u i}) a b =
      μ.real {ω : α | ∀ i : Fin d, (a i : ℝ) < Y i ω ∧ Y i ω ≤ b i} := by
  let Ω : Set α := {ω : α | ∀ i : Fin d, Y i ω ≤ b i}
  let s (i : Fin d) : Set α := Ω ∩ {ω : α | Y i ω ≤ a i}
  have hΩ_meas : MeasurableSet Ω := by
    rw [show Ω = ⋂ i : Fin d, {ω | Y i ω ≤ b i} by ext; simp [Ω]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hY i) measurable_const
  have hs_meas (i : Fin d) : MeasurableSet (s i) :=
    hΩ_meas.inter (measurableSet_le (hY i) measurable_const)
  have hdiff : {ω : α | ∀ i : Fin d, (a i : ℝ) < Y i ω ∧ Y i ω ≤ b i} =
      Ω \ ⋃ i ∈ (Finset.univ : Finset (Fin d)), s i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      Set.mem_inter_iff, Ω, s, not_exists, not_and, not_le]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).2, fun i _ ↦ (h i).1⟩, fun ⟨hb, ha⟩ i ↦ ⟨ha i hb, hb i⟩⟩
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin d)), s i) ⊆ Ω :=
    Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left
  have hmeas_u : MeasurableSet (⋃ i ∈ (Finset.univ : Finset (Fin d)), s i) :=
    Finset.measurableSet_biUnion _ fun i _ ↦ hs_meas i
  rw [hdiff, measureReal_sdiff hsub hmeas_u,
    measureReal_biUnion_eq_sum_powerset (fun i _ ↦ hs_meas i), hyperrectVol_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin d)))]
  have h0 : (-1 : ℝ) ^ (∅ : Finset (Fin d)).card *
      μ.real {ω : α | ∀ i : Fin d, Y i ω ≤ boxVertex a b ∅ i} = μ.real Ω := by
    simp [Ω]
  rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  have hfilt : (Finset.univ : Finset (Fin d)).powerset.filter (·.Nonempty) =
      Finset.univ.erase (∅ : Finset (Fin d)) := by
    ext S; simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hS)
  have hset : {ω : α | ∀ i : Fin d, Y i ω ≤ boxVertex a b S i} = ⋂ i ∈ S, s i := by
    ext ω
    simp only [Set.mem_ofPred_eq, boxVertex_apply, Set.mem_iInter, s, Set.mem_inter_iff, Ω]
    refine ⟨fun h i hi ↦ ⟨fun j ↦ ?_, by simpa [hi] using h i⟩, fun h i ↦ ?_⟩
    · by_cases hj : j ∈ S
      · have hj_le : Y j ω ≤ a j := by simpa [hj] using h j
        exact hj_le.trans (Subtype.coe_le_coe.mpr (hab j))
      · simpa [hj] using h j
    · by_cases hi : i ∈ S
      · simpa [hi] using (h i hi).2
      · obtain ⟨j, hj⟩ := hSne; simpa [hi] using (h j hj).1 i
  rw [hset, pow_succ]; ring

namespace MultivariateCopula

/-- Underlying function projection of a bundled `d`-copula for coercion. -/
@[coe] def coeFn {d : ℕ} (C : MultivariateCopula d) : (Fin d → unitInterval) → ℝ := C.toFun

/-- Coercion of a bundled `d`-copula to `(Fin d → unitInterval) → ℝ`. -/
instance instCoeFun {d : ℕ} : CoeFun (MultivariateCopula d) (fun _ ↦ (Fin d → unitInterval) → ℝ) :=
  ⟨coeFn⟩

/-- Coercion of `MultivariateCopula.toFun` agrees with function application. -/
@[simp, grind =]
theorem toFun_eq_coe {d : ℕ} (C : MultivariateCopula d) : C.toFun = C := (rfl)

/-- Two `d`-copulas are equal iff they agree pointwise on `Fin d → unitInterval`. -/
@[ext]
theorem ext {d : ℕ} {C₁ C₂ : MultivariateCopula d} (h : ∀ u, C₁ u = C₂ u) : C₁ = C₂ := by
  cases C₁; cases C₂; congr; ext u; exact h u

/-- Every bundled `MultivariateCopula d` satisfies `IsMultivariateCopula d`. -/
theorem isMultivariateCopula {d : ℕ} (C : MultivariateCopula d) : IsMultivariateCopula d C :=
  ⟨C.grounded', C.uniform_margin', C.hyperrectVol_nonneg'⟩

/-- Construct a bundled `MultivariateCopula d` from a function satisfying `IsMultivariateCopula`. -/
def ofIsMultivariateCopula {d : ℕ} (C : (Fin d → unitInterval) → ℝ)
    (hC : IsMultivariateCopula d C) : MultivariateCopula d :=
  ⟨C, hC.1, hC.2.1, hC.2.2⟩

/-- Pointwise evaluation of `MultivariateCopula.ofIsMultivariateCopula`. -/
@[simp, grind =]
theorem ofIsMultivariateCopula_apply {d : ℕ} (C : (Fin d → unitInterval) → ℝ)
    (hC : IsMultivariateCopula d C) (u : Fin d → unitInterval) :
    ofIsMultivariateCopula C hC u = C u := (rfl)

/-- Groundedness of a `d`-copula whenever a coordinate `u i = 0`. -/
theorem map_eq_zero_of_apply_eq_zero {d : ℕ} (C : MultivariateCopula d) {u : Fin d → unitInterval}
    {i : Fin d} (hi : u i = 0) : C u = 0 :=
  C.grounded' u ⟨i, hi⟩

/-- Every `d`-copula (`d ≥ 1`) vanishes at the origin `0`. -/
@[simp, grind =]
theorem map_zero {d : ℕ} [NeZero d] (C : MultivariateCopula d) : C 0 = 0 :=
  C.map_eq_zero_of_apply_eq_zero (i := ⟨0, NeZero.pos d⟩) rfl

/-- Updating any coordinate of `u` to `0` yields `C (Function.update u i 0) = 0`. -/
@[simp, grind =]
theorem map_update_zero {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) (i : Fin d) :
    C (Function.update u i 0) = 0 :=
  C.map_eq_zero_of_apply_eq_zero (i := i) (Function.update_self i 0 u)

/-- Uniform one-dimensional marginals: `C (Function.update 1 i t) = t`. -/
@[simp, grind =]
theorem uniform_margin {d : ℕ} (C : MultivariateCopula d) (i : Fin d) (t : unitInterval) :
    C (Function.update 1 i t) = t := C.uniform_margin' i t

/-- Every `d`-copula (`d ≥ 1`) takes the value `1` at the unit corner `1`. -/
@[simp, grind =]
theorem map_one {d : ℕ} [NeZero d] (C : MultivariateCopula d) : C 1 = 1 := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  simpa [Function.update_eq_self i₀ (1 : Fin d → unitInterval)] using C.uniform_margin i₀ 1

/-- Every axis-aligned box `[a, b]` with `a ≤ b` has nonnegative `C`-volume. -/
theorem hyperrectVol_nonneg {d : ℕ} (C : MultivariateCopula d) {a b : Fin d → unitInterval}
    (hab : a ≤ b) : 0 ≤ hyperrectVol C a b :=
  C.hyperrectVol_nonneg' hab

/-- The **concordance partial order** on `d`-copulas: `C₁ ≤ C₂` iff `C₁ u ≤ C₂ u` pointwise. -/
instance instPartialOrder {d : ℕ} : PartialOrder (MultivariateCopula d) where
  le C₁ C₂ := ∀ u, C₁ u ≤ C₂ u
  le_refl C u := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ u := (h₁₂ u).trans (h₂₃ u)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun u ↦ le_antisymm (h₁₂ u) (h₂₁ u)

/-- Pointwise characterization of the concordance order on `MultivariateCopula d`. -/
@[simp, grind =]
theorem le_def {d : ℕ} {C₁ C₂ : MultivariateCopula d} : C₁ ≤ C₂ ↔ ∀ u, C₁ u ≤ C₂ u := Iff.rfl

/-- Convex mixture `(1 - t) C₁ + t C₂` of two `d`-copulas for `t ∈ unitInterval`. -/
def mix {d : ℕ} (t : unitInterval) (C₁ C₂ : MultivariateCopula d) : MultivariateCopula d where
  toFun u := (1 - (t : ℝ)) * C₁ u + (t : ℝ) * C₂ u
  grounded' := fun u ⟨i, hi⟩ ↦ by
    simp [C₁.map_eq_zero_of_apply_eq_zero hi, C₂.map_eq_zero_of_apply_eq_zero hi]
  uniform_margin' i s := by simp; ring
  hyperrectVol_nonneg' a b hab := by
    have hlin : hyperrectVol (fun u ↦ (1 - (t : ℝ)) * C₁ u + (t : ℝ) * C₂ u) a b =
        (1 - (t : ℝ)) * hyperrectVol C₁ a b + (t : ℝ) * hyperrectVol C₂ a b := by
      simp only [hyperrectVol_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun S _ ↦ by ring
    rw [hlin]
    exact add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg t) (C₁.hyperrectVol_nonneg hab))
      (mul_nonneg (unitInterval.nonneg t) (C₂.hyperrectVol_nonneg hab))

/-- Pointwise evaluation of `MultivariateCopula.mix`. -/
@[simp, grind =]
theorem mix_apply {d : ℕ} (t : unitInterval) (C₁ C₂ : MultivariateCopula d)
    (u : Fin d → unitInterval) :
    mix t C₁ C₂ u = (1 - (t : ℝ)) * C₁ u + (t : ℝ) * C₂ u := (rfl)

private lemma hyperrectVol_prod_coe {d : ℕ} (a b : Fin d → unitInterval) :
    hyperrectVol (fun u : Fin d → unitInterval ↦ ∏ i : Fin d, (u i : ℝ)) a b =
      ∏ i : Fin d, ((b i : ℝ) - a i) := by
  rw [Finset.prod_sub (fun i ↦ (b i : ℝ)) (fun i ↦ (a i : ℝ)) Finset.univ, hyperrectVol_def,
    Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsplit := (Finset.prod_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun i : Fin d ↦ (boxVertex a b S i : ℝ))).symm
  rw [mul_assoc]
  congr 1; rw [hsplit]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i hi ↦ by rw [Finset.mem_sdiff] at hi; simp [hi.2])
    (Finset.prod_congr rfl fun i hi ↦ by simp [hi])

/-- The **`d`-dimensional independence (product) copula** `Π_d(u) = ∏ i, u i`. -/
def indep (d : ℕ) : MultivariateCopula d where
  toFun u := ∏ i : Fin d, (u i : ℝ)
  grounded' := fun u ⟨i, hi⟩ ↦ Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  uniform_margin' i t := Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim) |>.trans (by simp)
  hyperrectVol_nonneg' a b hab := by
    rw [hyperrectVol_prod_coe]
    exact Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)

/-- Pointwise evaluation of `MultivariateCopula.indep`. -/
@[simp, grind =]
theorem indep_apply {d : ℕ} (u : Fin d → unitInterval) :
    indep d u = ∏ i : Fin d, (u i : ℝ) := (rfl)

/-- The hyperrectangle volume of `indep d` on `[a, b]` is the product `∏ i, (b i - a i)`. -/
@[simp]
theorem hyperrectVol_indep {d : ℕ} (a b : Fin d → unitInterval) :
    hyperrectVol (indep d) a b = ∏ i : Fin d, ((b i : ℝ) - a i) :=
  hyperrectVol_prod_coe a b

/-- The **`d`-dimensional Fréchet–Hoeffding upper-bound (comonotonicity) copula**
`M_d(u) = min_{i ∈ [d]} u_i` for `d ≥ 1` (`[NeZero d]`). -/
def frechetUpper (d : ℕ) [NeZero d] : MultivariateCopula d where
  toFun u := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)
  grounded' := fun u ⟨i, hi⟩ ↦ le_antisymm
    ((Finset.inf'_le (fun j ↦ (u j : ℝ)) (Finset.mem_univ i)).trans_eq (by simp [hi]))
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ unitInterval.nonneg (u j))
  uniform_margin' i t := le_antisymm
    ((Finset.inf'_le (fun j : Fin d ↦ ((Function.update (1 : Fin d → unitInterval) i t j :
      unitInterval) : ℝ)) (Finset.mem_univ i)).trans_eq (by simp))
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ by
      rcases eq_or_ne j i with rfl | hji <;> simp [*, unitInterval.le_one t])
  hyperrectVol_nonneg' a b hab := by
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hrep : (fun u : Fin d → unitInterval ↦
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) =
        fun u ↦ μ.real {ω : ℝ | ∀ i : Fin d, ω ≤ u i} := by
      ext u
      let m := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)
      have hm0 : 0 ≤ m :=
        (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ unitInterval.nonneg (u i)
      have hm1 : m ≤ 1 :=
        (Finset.inf'_le (fun i ↦ (u i : ℝ)) (Finset.mem_univ ⟨0, NeZero.pos d⟩)).trans
          (unitInterval.le_one _)
      have hmeas : MeasurableSet {ω : ℝ | ∀ i : Fin d, ω ≤ u i} := by
        have heq : {ω : ℝ | ∀ i : Fin d, ω ≤ u i} = ⋂ i : Fin d, Set.Iic (u i : ℝ) := by ext ω; simp
        rw [heq]; exact MeasurableSet.iInter fun _ ↦ measurableSet_Iic
      rw [measureReal_restrict_apply hmeas]
      have hset : {ω : ℝ | ∀ i : Fin d, ω ≤ u i} ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 m := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
        exact ⟨fun ⟨hω, h0, _⟩ ↦
          ⟨h0, (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ hω i⟩,
          fun ⟨h0, hle⟩ ↦
            ⟨fun i ↦ hle.trans (Finset.inf'_le (fun j ↦ (u j : ℝ)) (Finset.mem_univ i)),
              h0, hle.trans hm1⟩⟩
      rw [hset, Real.volume_real_Ioc_of_le hm0, sub_zero]
    rw [hrep, hyperrectVol_measureReal_sublevel μ (fun _ ω ↦ ω) (fun _ ↦ measurable_id) hab]
    exact measureReal_nonneg

/-- Pointwise evaluation of `MultivariateCopula.frechetUpper`. -/
@[simp, grind =]
theorem frechetUpper_apply {d : ℕ} [NeZero d] (u : Fin d → unitInterval) :
    frechetUpper d u = Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ) := (rfl)

/-- For every `d ≥ 2` (`[NeZero d]`), the independence and comonotonicity `d`-copulas are strictly
distinct (`indep d ≠ frechetUpper d`). -/
theorem indep_ne_frechetUpper {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    indep d ≠ frechetUpper d := fun hEq ↦ by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hval := congrArg (fun C : MultivariateCopula d ↦ C (fun _ ↦ half)) hEq
  simp only [indep_apply, frechetUpper_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.inf'_const, half] at hval
  rcases Nat.exists_eq_add_of_le hd with ⟨k, rfl⟩
  have hpow : (1 / 2 : ℝ) ^ (2 + k) ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]

/-- Non-vacuity witness: for every `d ≥ 2`, there exist two distinct `d`-copulas. -/
theorem exists_ne_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₁ C₂ : MultivariateCopula d, C₁ ≠ C₂ :=
  let _ : NeZero d := ⟨by omega⟩
  ⟨indep d, frechetUpper d, indep_ne_frechetUpper hd⟩

/-- `MultivariateCopula d` is nontrivial whenever `[Fact (2 ≤ d)]`. -/
instance instNontrivial {d : ℕ} [Fact (2 ≤ d)] : Nontrivial (MultivariateCopula d) :=
  let _ : NeZero d := ⟨by have := Fact.out (p := 2 ≤ d); omega⟩
  ⟨⟨indep d, frechetUpper d, indep_ne_frechetUpper Fact.out⟩⟩

/-- `MultivariateCopula (d + 2)` is unconditionally nontrivial. -/
instance instNontrivialAddTwo {d : ℕ} : Nontrivial (MultivariateCopula (d + 2)) :=
  ⟨⟨indep (d + 2), frechetUpper (d + 2), indep_ne_frechetUpper (by omega)⟩⟩

end MultivariateCopula

/-- Non-vacuity witness: for every dimension `d : ℕ`, there exists a function satisfying
`IsMultivariateCopula d`. -/
theorem exists_isMultivariateCopula (d : ℕ) :
    ∃ f : (Fin d → unitInterval) → ℝ, IsMultivariateCopula d f :=
  ⟨MultivariateCopula.indep d, (MultivariateCopula.indep d).isMultivariateCopula⟩

/-- The **multivariate Fréchet–Hoeffding lower-bound function**
`W_d(u) = max((∑_{i=1}^d u_i) - (d - 1), 0)` on `Fin d → unitInterval`. -/
def frechetLowerFun (d : ℕ) (u : Fin d → unitInterval) : ℝ :=
  max ((∑ i : Fin d, (u i : ℝ)) - ((d : ℝ) - 1)) 0

/-- Definitional unfolding of `frechetLowerFun`. -/
theorem frechetLowerFun_def (d : ℕ) (u : Fin d → unitInterval) :
    frechetLowerFun d u = max ((∑ i : Fin d, (u i : ℝ)) - ((d : ℝ) - 1)) 0 := (rfl)

/-- Nonnegativity of `frechetLowerFun d`. -/
@[simp]
theorem frechetLowerFun_nonneg (d : ℕ) (u : Fin d → unitInterval) :
    0 ≤ frechetLowerFun d u := le_max_right _ _

/-- Evaluation `frechetLowerFun d 1 = 1` at the unit corner `1`. -/
@[simp, grind =]
theorem frechetLowerFun_one {d : ℕ} : frechetLowerFun d 1 = 1 := by
  simp only [frechetLowerFun_def, Pi.one_apply, Set.Icc.coe_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sub_sub_cancel, max_eq_left (zero_le_one' ℝ)]

/-- Groundedness of `frechetLowerFun d` whenever any coordinate `u i = 0`. -/
theorem frechetLowerFun_eq_zero_of_apply_eq_zero {d : ℕ} (u : Fin d → unitInterval)
    {i : Fin d} (hi : u i = 0) : frechetLowerFun d u = 0 := by
  rw [frechetLowerFun_def, max_eq_right_iff]
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i
  have herase : ∑ j ∈ Finset.univ.erase i, (u j : ℝ) ≤ (d : ℝ) - 1 := by
    refine (Finset.sum_le_sum fun j _ ↦ unitInterval.le_one (u j)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hd1, Nat.cast_one]
  have hsum := Finset.sum_erase_add Finset.univ (fun j ↦ (u j : ℝ)) (Finset.mem_univ i)
  rw [hi, Set.Icc.coe_zero, add_zero] at hsum
  linarith

/-- Uniform one-dimensional marginals of `frechetLowerFun d`. -/
@[simp, grind =]
theorem frechetLowerFun_update_one {d : ℕ} (i : Fin d) (t : unitInterval) :
    frechetLowerFun d (Function.update 1 i t) = t := by
  rw [frechetLowerFun_def]
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i
  have hsum : (∑ j : Fin d, ((Function.update (1 : Fin d → unitInterval) i t j :
      unitInterval) : ℝ)) = ((d : ℝ) - 1) + t := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    have hc : (∑ j ∈ Finset.univ.erase i,
        ((Function.update (1 : Fin d → unitInterval) i t j : unitInterval) : ℝ)) =
        ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; rfl
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hd1, Nat.cast_one]
  rw [hsum, add_sub_cancel_left, max_eq_left (unitInterval.nonneg t)]

end ProbabilityTheory
