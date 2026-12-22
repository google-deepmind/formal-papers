module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.Analysis.Polynomial.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.MahlerMeasure
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Polynomial Root Separation, Mahler's Inequality, and Lehmer's Mahler Measure Conjecture

This module defines the Euclidean root separation `Polynomial.rootSeparation` and the absolute
root separation `Polynomial.absRootSeparation` of a complex polynomial `f : ℂ[X]` on top of
`Polynomial.mahlerMeasure` and `Polynomial.discr`, proves their basic invariance and extremality
properties, establishes Mahler's strict root-separation lower bound over `ℂ[X]` and `ℤ[X]` together
with the discriminant upper bound on `Polynomial.rootSeparation`, and states Lehmer's Mahler
measure conjecture `Polynomial.LehmerMahlerConjecture` alongside its equivalence to the monic
formulation.

## Main declarations

* `Polynomial.rootSeparation`, `Polynomial.rootSeparation_def`,
  `Polynomial.absRootSeparation`, `Polynomial.absRootSeparation_def`.
* `Polynomial.rootSeparation_zero`, `Polynomial.rootSeparation_C`,
  `Polynomial.rootSeparation_C_mul`, `Polynomial.rootSeparation_neg`,
  `Polynomial.rootSeparation_comp_neg`, `Polynomial.rootSeparation_nonneg`,
  `Polynomial.rootSeparation_eq_zero_of_ncard_le_one`, `Polynomial.rootSeparation_pos_iff`,
  `Polynomial.Separable.rootSeparation_pos`, `Polynomial.rootSeparation_le_norm_sub`,
  `Polynomial.exists_isRoot_norm_sub_eq_rootSeparation`, `Polynomial.le_rootSeparation_iff`,
  `Polynomial.Monic.rootSeparation_le_two_mul_mahlerMeasure`.
* `Polynomial.absRootSeparation_zero`, `Polynomial.absRootSeparation_C`,
  `Polynomial.absRootSeparation_C_mul`, `Polynomial.absRootSeparation_nonneg`,
  `Polynomial.absRootSeparation_le_abs_norm_sub_norm`,
  `Polynomial.exists_isRoot_abs_norm_sub_eq_absRootSeparation`,
  `Polynomial.absRootSeparation_le_rootSeparation_of_injOn_norm`.
* `Polynomial.Separable.rootSeparation_pow_le_norm_discr`,
  `Polynomial.Monic.rootSeparation_le_rpow_mahlerMeasure_two_div`,
  `Polynomial.Separable.mahler_lower_bound_rootSeparation`,
  `Polynomial.mahler_lower_bound_rootSeparation_int`,
  `Polynomial.rootSeparation_X_sq_sub_one`, `Polynomial.mahler_lower_bound_X_sq_sub_one`.
* `Polynomial.LehmerMahlerConjecture`, `Polynomial.lehmerMahlerConjecture_def`,
  `Polynomial.lehmerMahlerConjecture_iff`, `Polynomial.lehmerMahlerConjecture_iff_monic`.

## References

* Greg Knapp, Chi Hoi Yip, *Upper Bounds on Polynomial Root Separation*, arXiv:2410.01126 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Polynomial

/-! ### Root separation and absolute root separation -/

/-- The Euclidean root separation of `f : ℂ[X]`: the minimum distance `‖α - β‖` over distinct
complex roots `α ≠ β` in `f.rootSet ℂ` (empty for `f = 0`), defaulting to `0` when `f.rootSet ℂ`
contains fewer than two elements. -/
def rootSeparation (f : ℂ[X]) : ℝ :=
  sInf {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, α ≠ β ∧ d = ‖α - β‖}

/-- Defining formula for `Polynomial.rootSeparation`. -/
theorem rootSeparation_def (f : ℂ[X]) :
    f.rootSeparation =
      sInf {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, α ≠ β ∧ d = ‖α - β‖} := by
  rfl

/-- The absolute root separation of `f : ℂ[X]`: the minimum modulus difference `|‖α‖ - ‖β‖|` over
complex roots `α, β ∈ f.rootSet ℂ` with `‖α‖ ≠ ‖β‖`, defaulting to `0` when no such pair exists. -/
def absRootSeparation (f : ℂ[X]) : ℝ :=
  sInf {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ‖α‖ ≠ ‖β‖ ∧ d = |‖α‖ - ‖β‖|}

/-- Defining formula for `Polynomial.absRootSeparation`. -/
theorem absRootSeparation_def (f : ℂ[X]) :
    f.absRootSeparation =
      sInf {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ‖α‖ ≠ ‖β‖ ∧ d = |‖α‖ - ‖β‖|} := by
  rfl

private lemma finite_rootDistSet (f : ℂ[X]) :
    {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, α ≠ β ∧ d = ‖α - β‖}.Finite := by
  classical
  refine ((f.roots.toFinset.offDiag.image fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) : Set ℝ).toFinite.subset ?_
  rintro d ⟨α, hα, β, hβ, hne, rfl⟩
  rw [Finset.coe_image, Set.mem_image]
  refine ⟨(α, β), ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_offDiag, Multiset.mem_toFinset, Multiset.mem_toFinset]
  rw [mem_rootSet] at hα hβ
  exact ⟨(mem_roots hα.1).mpr hα.2, (mem_roots hβ.1).mpr hβ.2, hne⟩

private lemma finite_absRootDistSet (f : ℂ[X]) :
    {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ‖α‖ ≠ ‖β‖ ∧ d = |‖α‖ - ‖β‖|}.Finite := by
  classical
  refine (((f.roots.toFinset ×ˢ f.roots.toFinset).image
    fun p : ℂ × ℂ ↦ |‖p.1‖ - ‖p.2‖|) : Set ℝ).toFinite.subset ?_
  rintro d ⟨α, hα, β, hβ, _, rfl⟩
  rw [Finset.coe_image, Set.mem_image]
  refine ⟨(α, β), ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_product, Multiset.mem_toFinset, Multiset.mem_toFinset]
  rw [mem_rootSet] at hα hβ
  exact ⟨(mem_roots hα.1).mpr hα.2, (mem_roots hβ.1).mpr hβ.2⟩

private lemma bddBelow_rootDistSet (f : ℂ[X]) :
    BddBelow {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, α ≠ β ∧ d = ‖α - β‖} := by
  refine ⟨0, ?_⟩
  rintro d ⟨α, -, β, -, -, rfl⟩
  exact norm_nonneg _

private lemma bddBelow_absRootDistSet (f : ℂ[X]) :
    BddBelow {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ‖α‖ ≠ ‖β‖ ∧ d = |‖α‖ - ‖β‖|} := by
  refine ⟨0, ?_⟩
  rintro d ⟨α, -, β, -, -, rfl⟩
  exact abs_nonneg _

private lemma csInf_mem_of_finite {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    sInf s ∈ s := by
  let t : Finset ℝ := hfin.toFinset
  have hs : (t : Set ℝ) = s := hfin.coe_toFinset
  have hne' : t.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hm_mem : t.min' hne' ∈ s := hs ▸ t.mem_coe.mpr (t.min'_mem hne')
  have hm_lb : ∀ x ∈ s, t.min' hne' ≤ x := fun x hx ↦ t.min'_le x (hfin.mem_toFinset.mpr hx)
  have heq : sInf s = t.min' hne' :=
    le_antisymm (csInf_le ⟨t.min' hne', hm_lb⟩ hm_mem) (le_csInf hne hm_lb)
  exact heq ▸ hm_mem

private lemma rootSeparation_eq_of_rootSet_eq {f g : ℂ[X]} (h : f.rootSet ℂ = g.rootSet ℂ) :
    f.rootSeparation = g.rootSeparation := by simp only [rootSeparation_def, h]

private lemma absRootSeparation_eq_of_rootSet_eq {f g : ℂ[X]} (h : f.rootSet ℂ = g.rootSet ℂ) :
    f.absRootSeparation = g.absRootSeparation := by simp only [absRootSeparation_def, h]

@[simp, grind =]
theorem rootSeparation_zero : (0 : ℂ[X]).rootSeparation = 0 := by simp [rootSeparation_def]

@[simp, grind =]
theorem rootSeparation_C (c : ℂ) : (C c).rootSeparation = 0 := by
  simp [rootSeparation_def, rootSet_C]

/-- Nonzero scalar multiplication preserves `Polynomial.rootSeparation`. -/
theorem rootSeparation_C_mul {c : ℂ} (hc : c ≠ 0) (f : ℂ[X]) :
    (C c * f).rootSeparation = f.rootSeparation :=
  rootSeparation_eq_of_rootSet_eq (by ext z; simp [mem_rootSet, hc])

@[simp, grind =]
theorem rootSeparation_neg (f : ℂ[X]) : (-f).rootSeparation = f.rootSeparation := by
  simpa using rootSeparation_C_mul (c := -1) (by norm_num) f

/-- Substituting `-X` negates all roots and preserves `Polynomial.rootSeparation`. -/
theorem rootSeparation_comp_neg (f : ℂ[X]) : (f.comp (-X)).rootSeparation = f.rootSeparation := by
  rw [rootSeparation_def, rootSeparation_def]; congr 1; ext d
  have hcomp_zero : f.comp (-X) = 0 ↔ f = 0 :=
    ⟨fun h ↦ by simpa [comp_assoc] using congrArg (fun p : ℂ[X] ↦ p.comp (-X)) h,
      fun h ↦ by simp [h]⟩
  have hmem : ∀ z : ℂ, z ∈ (f.comp (-X)).rootSet ℂ ↔ -z ∈ f.rootSet ℂ := fun z ↦ by
    simp [mem_rootSet, hcomp_zero, eval_comp]
  constructor
  · rintro ⟨α, hα, β, hβ, hne, rfl⟩
    refine ⟨-α, (hmem α).mp hα, -β, (hmem β).mp hβ, fun h ↦ hne (neg_inj.mp h), ?_⟩
    rw [show -α - -β = -(α - β) by ring, norm_neg]
  · rintro ⟨α, hα, β, hβ, hne, rfl⟩
    refine ⟨-α, (hmem (-α)).mpr (by simpa using hα), -β, (hmem (-β)).mpr (by simpa using hβ),
      fun h ↦ hne (neg_inj.mp h), ?_⟩
    rw [show -α - -β = -(α - β) by ring, norm_neg]

/-- Root separation is always nonnegative. -/
theorem rootSeparation_nonneg (f : ℂ[X]) : 0 ≤ f.rootSeparation := by
  rw [rootSeparation_def]; exact Real.sInf_nonneg fun d ⟨_, _, _, _, _, hd⟩ ↦ hd ▸ norm_nonneg _

/-- When `f.rootSet ℂ` has at most one element, `f.rootSeparation = 0`. -/
theorem rootSeparation_eq_zero_of_ncard_le_one {f : ℂ[X]} (h : (f.rootSet ℂ).ncard ≤ 1) :
    f.rootSeparation = 0 := by
  rw [rootSeparation_def]
  have : Finite (f.rootSet ℂ) := (f.rootSet ℂ).toFinite
  have hsub : (f.rootSet ℂ).Subsingleton := Set.ncard_le_one_iff_subsingleton.mp h
  suffices hs : {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, α ≠ β ∧ d = ‖α - β‖} = ∅ by
    simp [hs]
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro α hα β hβ hne
  exact (hne (hsub hα hβ)).elim

/-- For any distinct roots `α ≠ β` of nonzero `f : ℂ[X]`, `f.rootSeparation ≤ ‖α - β‖`. -/
theorem rootSeparation_le_norm_sub {f : ℂ[X]} (hf : f ≠ 0) {α β : ℂ} (hα : f.IsRoot α)
    (hβ : f.IsRoot β) (hne : α ≠ β) : f.rootSeparation ≤ ‖α - β‖ :=
  csInf_le (bddBelow_rootDistSet f)
    ⟨α, mem_rootSet.mpr ⟨hf, hα⟩, β, mem_rootSet.mpr ⟨hf, hβ⟩, hne, rfl⟩

/-- When `f` has at least two distinct complex roots, `f.rootSeparation` is attained by a pair of
distinct roots of `f`. -/
theorem exists_isRoot_norm_sub_eq_rootSeparation {f : ℂ[X]} (h : 2 ≤ (f.rootSet ℂ).ncard) :
    ∃ α β : ℂ, f.IsRoot α ∧ f.IsRoot β ∧ α ≠ β ∧ ‖α - β‖ = f.rootSeparation := by
  have : Finite (f.rootSet ℂ) := (f.rootSet ℂ).toFinite
  have hnotsub : ¬ (f.rootSet ℂ).Subsingleton := fun hs ↦ by
    have hle := Set.ncard_le_one_iff_subsingleton.mpr hs
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.mp hnotsub
  have hne : {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, α ≠ β ∧ d = ‖α - β‖}.Nonempty :=
    ⟨‖u - v‖, u, hu, v, hv, huv, rfl⟩
  rcases csInf_mem_of_finite (finite_rootDistSet f) hne with ⟨α, hα, β, hβ, hαβ, hd⟩
  rw [mem_rootSet] at hα hβ
  exact ⟨α, β, hα.2, hβ.2, hαβ, hd.symm⟩

/-- `f.rootSeparation > 0` if and only if `f.rootSet ℂ` has at least two elements. -/
theorem rootSeparation_pos_iff {f : ℂ[X]} :
    0 < f.rootSeparation ↔ 2 ≤ (f.rootSet ℂ).ncard := by
  constructor
  · intro hpos
    by_contra hlt
    have h0 := rootSeparation_eq_zero_of_ncard_le_one (f := f) (by omega)
    linarith
  · intro hcard
    obtain ⟨α, β, -, -, hne, hd⟩ := exists_isRoot_norm_sub_eq_rootSeparation hcard
    rw [← hd]
    exact norm_sub_pos_iff.mpr hne

/-- Every separable polynomial `f : ℂ[X]` of degree `n ≥ 2` has strictly positive root
separation. -/
theorem Separable.rootSeparation_pos {f : ℂ[X]} (hsep : f.Separable) (hn : 2 ≤ f.natDegree) :
    0 < f.rootSeparation := by
  rw [rootSeparation_pos_iff]
  have hsplits : (f.map (algebraMap ℂ ℂ)).Splits := IsAlgClosed.splits _
  have hcard : Fintype.card (f.rootSet ℂ) = f.natDegree :=
    Polynomial.card_rootSet_eq_natDegree hsep hsplits
  rw [Set.ncard_eq_toFinset_card' (f.rootSet ℂ), Set.toFinset_card]
  omega

/-- Universal lower-bound characterization of `Polynomial.rootSeparation` when `2 ≤ |Z(f)|`. -/
theorem le_rootSeparation_iff {f : ℂ[X]} (h : 2 ≤ (f.rootSet ℂ).ncard) {B : ℝ} :
    B ≤ f.rootSeparation ↔ ∀ α β : ℂ, f.IsRoot α → f.IsRoot β → α ≠ β → B ≤ ‖α - β‖ := by
  have hf : f ≠ 0 := by
    intro h0
    simp [h0] at h
  constructor
  · intro hB α β hα hβ hne
    exact hB.trans (rootSeparation_le_norm_sub hf hα hβ hne)
  · intro hB
    obtain ⟨α, β, hα, hβ, hne, hd⟩ := exists_isRoot_norm_sub_eq_rootSeparation h
    rw [← hd]
    exact hB α β hα hβ hne

/-- Triangle-inequality upper bound `sep(f) ≤ 2 M(f)` for every monic `f : ℂ[X]`. -/
theorem Monic.rootSeparation_le_two_mul_mahlerMeasure {f : ℂ[X]} (hf : f.Monic) :
    f.rootSeparation ≤ 2 * f.mahlerMeasure := by
  by_cases hcard : 2 ≤ (f.rootSet ℂ).ncard
  · obtain ⟨α, β, hα, hβ, hne, hd⟩ := exists_isRoot_norm_sub_eq_rootSeparation hcard
    have hα_mem : α ∈ f.roots := (mem_roots hf.ne_zero).mpr hα
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hα_mem
    have hβ_mem : β ∈ s := by
      have hβ' : β ∈ α ::ₘ s := hs ▸ (mem_roots hf.ne_zero).mpr hβ
      rcases Multiset.mem_cons.mp hβ' with rfl | hβs
      · exact (hne rfl).elim
      · exact hβs
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hβ_mem
    have hprod_ge : 1 ≤ (t.map fun z : ℂ ↦ max 1 ‖z‖).prod :=
      Multiset.one_le_prod fun x hx ↦ by
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
        exact le_max_left 1 ‖z‖
    have hM : max 1 ‖α‖ * max 1 ‖β‖ ≤ f.mahlerMeasure := by
      rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hf.leadingCoeff, norm_one, one_mul, hs, ht]
      simp only [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hprod_ge
    calc
      f.rootSeparation = ‖α - β‖ := hd.symm
      _ ≤ 2 * max 1 ‖α‖ * max 1 ‖β‖ := norm_sub_le_two_mul_max_one_mul_max_one α β
      _ = 2 * (max 1 ‖α‖ * max 1 ‖β‖) := by ring
      _ ≤ 2 * f.mahlerMeasure := by gcongr
  · rw [rootSeparation_eq_zero_of_ncard_le_one (by omega)]
    exact mul_nonneg zero_le_two f.mahlerMeasure_nonneg

@[simp, grind =]
theorem absRootSeparation_zero : (0 : ℂ[X]).absRootSeparation = 0 := by
  simp [absRootSeparation_def]

@[simp, grind =]
theorem absRootSeparation_C (c : ℂ) : (C c).absRootSeparation = 0 := by
  simp [absRootSeparation_def, rootSet_C]

/-- Nonzero scalar multiplication preserves `Polynomial.absRootSeparation`. -/
theorem absRootSeparation_C_mul {c : ℂ} (hc : c ≠ 0) (f : ℂ[X]) :
    (C c * f).absRootSeparation = f.absRootSeparation := by
  apply absRootSeparation_eq_of_rootSet_eq
  ext z
  simp [mem_rootSet, hc]

/-- Absolute root separation is always nonnegative. -/
theorem absRootSeparation_nonneg (f : ℂ[X]) : 0 ≤ f.absRootSeparation := by
  rw [absRootSeparation_def]
  exact Real.sInf_nonneg fun d ⟨_, _, _, _, _, hd⟩ ↦ hd ▸ abs_nonneg _

/-- For any roots `α, β` of nonzero `f : ℂ[X]` with `‖α‖ ≠ ‖β‖`,
`f.absRootSeparation ≤ |‖α‖ - ‖β‖|`. -/
theorem absRootSeparation_le_abs_norm_sub_norm {f : ℂ[X]} (hf : f ≠ 0) {α β : ℂ}
    (hα : f.IsRoot α) (hβ : f.IsRoot β) (hne : ‖α‖ ≠ ‖β‖) :
    f.absRootSeparation ≤ |‖α‖ - ‖β‖| :=
  csInf_le (bddBelow_absRootDistSet f)
    ⟨α, mem_rootSet.mpr ⟨hf, hα⟩, β, mem_rootSet.mpr ⟨hf, hβ⟩, hne, rfl⟩

/-- When `f` has two complex roots of distinct moduli, `f.absRootSeparation` is attained. -/
theorem exists_isRoot_abs_norm_sub_eq_absRootSeparation {f : ℂ[X]}
    (h : ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ‖α‖ ≠ ‖β‖) :
    ∃ α β : ℂ, f.IsRoot α ∧ f.IsRoot β ∧ ‖α‖ ≠ ‖β‖ ∧ |‖α‖ - ‖β‖| = f.absRootSeparation := by
  rcases h with ⟨u, hu, v, hv, huv⟩
  have hne :
      {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ‖α‖ ≠ ‖β‖ ∧ d = |‖α‖ - ‖β‖|}.Nonempty :=
    ⟨|‖u‖ - ‖v‖|, u, hu, v, hv, huv, rfl⟩
  rcases csInf_mem_of_finite (finite_absRootDistSet f) hne with ⟨α, hα, β, hβ, hαβ, hd⟩
  rw [mem_rootSet] at hα hβ
  exact ⟨α, β, hα.2, hβ.2, hαβ, hd.symm⟩

/-- When all distinct roots in `f.rootSet ℂ` have distinct moduli (`Set.InjOn norm (f.rootSet ℂ)`),
`f.absRootSeparation ≤ f.rootSeparation`. -/
theorem absRootSeparation_le_rootSeparation_of_injOn_norm {f : ℂ[X]}
    (hinj : Set.InjOn norm (f.rootSet ℂ)) :
    f.absRootSeparation ≤ f.rootSeparation := by
  by_cases hcard : 2 ≤ (f.rootSet ℂ).ncard
  · have hf : f ≠ 0 := by intro h0; simp [h0] at hcard
    obtain ⟨α, β, hα, hβ, hne, hd⟩ := exists_isRoot_norm_sub_eq_rootSeparation hcard
    have hnorm_ne : ‖α‖ ≠ ‖β‖ := fun heq ↦
      hne (hinj (mem_rootSet.mpr ⟨hf, hα⟩) (mem_rootSet.mpr ⟨hf, hβ⟩) heq)
    calc
      f.absRootSeparation ≤ |‖α‖ - ‖β‖| := absRootSeparation_le_abs_norm_sub_norm hf hα hβ hnorm_ne
      _ ≤ ‖α - β‖ := abs_norm_sub_norm_le α β
      _ = f.rootSeparation := hd
  · have : Finite (f.rootSet ℂ) := (f.rootSet ℂ).toFinite
    have hsub : (f.rootSet ℂ).Subsingleton :=
      Set.ncard_le_one_iff_subsingleton.mp (by omega)
    have h0 : f.absRootSeparation = 0 := by
      rw [absRootSeparation_def]
      suffices hs :
          {d : ℝ | ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ‖α‖ ≠ ‖β‖ ∧ d = |‖α‖ - ‖β‖|} = ∅ by
        simp [hs]
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro α hα β hβ hne
      exact (hne (congrArg norm (hsub hα hβ))).elim
    rw [h0]
    exact f.rootSeparation_nonneg

/-! ### Mahler's discriminant and strict root-separation bounds -/

private lemma norm_det_le_prod_row_l2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M.det‖ ≤ ∏ i : Fin n, √(∑ j : Fin n, ‖M i j‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦ WithLp.toLp 2 (M i)
  have hmat : b.toBasis.toMatrix v = M.transpose := by
    ext i j
    simp [b, v, Module.Basis.toMatrix_apply]
  have hdet : b.toBasis.det v = M.det := by
    rw [Module.Basis.det_apply, hmat, Matrix.det_transpose]
  calc
    ‖M.det‖ = ‖b.toBasis.det v‖ := by rw [hdet]
    _ ≤ ∏ i : Fin n, ‖v i‖ := b.norm_det_le_prod_norm v
    _ = ∏ i : Fin n, √(∑ j : Fin n, ‖M i j‖ ^ 2) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [v, EuclideanSpace.norm_eq]

private lemma three_mul_sum_range_sq_lt_cube {n : ℕ} (hn : 1 ≤ n) :
    3 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 < (n : ℝ) ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast at ih ⊢
    nlinarith

private lemma strict_norm_det_vandermonde_lt_of_inj {n : ℕ} (hn : 2 ≤ n) {r : Fin n → ℂ}
    (hinj : Function.Injective r) {i j : Fin n} (hij : i ≠ j) :
    √3 * ‖(Matrix.vandermonde r).det‖ <
      ‖r i - r j‖ * (n : ℝ) ^ (((n : ℝ) + 2) / 2) * ∏ m : Fin n, max 1 ‖r m‖ ^ (n - 1) := by
  wlog hnorm : ‖r j‖ ≤ ‖r i‖ generalizing i j
  · rw [norm_sub_rev]
    exact this hij.symm (le_of_not_ge hnorm)
  let V := Matrix.vandermonde r
  let V' := V.updateRow i (V i + (-1 : ℂ) • V j)
  have hdet_eq : V'.det = V.det := Matrix.det_updateRow_add_smul_self V hij (-1)
  let μ : Fin n → ℝ := fun m ↦ max 1 ‖r m‖ ^ (n - 1)
  have hμ_pos : ∀ m, 0 < μ m := fun m ↦ pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  let W : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun m k ↦
    if m = i then (∑ s ∈ Finset.range (k : ℕ), r i ^ s * r j ^ ((k : ℕ) - 1 - s)) / (μ i : ℂ)
    else r m ^ (k : ℕ) / (μ m : ℂ)
  let d : Fin n → ℂ := fun m ↦ (if m = i then r i - r j else 1) * (μ m : ℂ)
  have hVW : V' = Matrix.diagonal d * W := by
    ext m k
    have hμm : (μ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ_pos m).ne'
    by_cases hmi : m = i
    · subst hmi
      simp only [V', V, d, W, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        neg_one_mul, ← sub_eq_add_neg, Matrix.vandermonde_apply, Matrix.diagonal_mul, ↓reduceIte,
        Matrix.of_apply]
      rw [mul_assoc, mul_div_cancel₀ _ hμm, mul_comm (r m - r j), geom_sum₂_mul]
    · simp [V', V, d, W, hmi, Matrix.diagonal_mul, mul_div_cancel₀ _ hμm]
  have hprod_d : ∏ m : Fin n, d m = (r i - r j) * ∏ m : Fin n, (μ m : ℂ) := by
    simp only [d, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hrow_other : ∀ m : Fin n, m ≠ i → ∑ k : Fin n, ‖W m k‖ ^ 2 ≤ n := fun m hmi ↦ by
    have hterm : ∀ k : Fin n, ‖W m k‖ ^ 2 ≤ 1 := fun k ↦ by
      simp only [W, Matrix.of_apply, hmi, ↓reduceIte]
      have hr_le : ‖r m ^ (k : ℕ)‖ ≤ μ m := by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖r m‖) _).trans
          (pow_le_pow_right₀ (le_max_left 1 ‖r m‖) (Nat.le_sub_one_of_lt k.isLt))
      have hle1 : ‖r m ^ (k : ℕ) / (μ m : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_of_nonneg (hμ_pos m).le]
        exact (div_le_one (hμ_pos m)).mpr hr_le
      nlinarith [norm_nonneg (r m ^ (k : ℕ) / (μ m : ℂ))]
    calc
      ∑ k : Fin n, ‖W m k‖ ^ 2 ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = n := by simp
  have hrow_i : √3 * √(∑ k : Fin n, ‖W i k‖ ^ 2) < √((n : ℝ) ^ 3) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hentry : ∀ k : Fin n, ‖W i k‖ ≤ (k : ℕ) := fun k ↦ by
      simp only [W, Matrix.of_apply, ↓reduceIte, norm_div, Complex.norm_of_nonneg (hμ_pos i).le]
      rw [div_le_iff₀ (hμ_pos i)]
      calc
        ‖∑ s ∈ Finset.range (k : ℕ), r i ^ s * r j ^ ((k : ℕ) - 1 - s)‖
          ≤ ∑ s ∈ Finset.range (k : ℕ), ‖r i ^ s * r j ^ ((k : ℕ) - 1 - s)‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ Finset.range (k : ℕ), μ i := Finset.sum_le_sum fun s hs ↦ by
            rw [Finset.mem_range] at hs
            calc
              ‖r i ^ s * r j ^ ((k : ℕ) - 1 - s)‖
                = ‖r i‖ ^ s * ‖r j‖ ^ ((k : ℕ) - 1 - s) := by rw [norm_mul, norm_pow, norm_pow]
              _ ≤ ‖r i‖ ^ s * ‖r i‖ ^ ((k : ℕ) - 1 - s) := by gcongr
              _ = ‖r i‖ ^ ((k : ℕ) - 1) := by rw [← pow_add, show s + (k - 1 - s) = k - 1 by omega]
              _ ≤ max 1 ‖r i‖ ^ ((k : ℕ) - 1) :=
                pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖r i‖) _
              _ ≤ μ i := pow_le_pow_right₀ (le_max_left 1 ‖r i‖) (by have := k.isLt; omega)
        _ = (k : ℕ) * μ i := by simp
    calc
      3 * ∑ k : Fin n, ‖W i k‖ ^ 2 ≤ 3 * ∑ k : Fin n, ((k : ℕ) : ℝ) ^ 2 := by
        gcongr with k; exact hentry k
      _ = 3 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) ^ 2) n]
      _ < (n : ℝ) ^ 3 := three_mul_sum_range_sq_lt_cube (by omega)
  have hexp_eq : √((n : ℝ) ^ 3) * (√(n : ℝ)) ^ (n - 1) = (n : ℝ) ^ (((n : ℝ) + 2) / 2) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    refine (sq_eq_sq₀ (by positivity) (Real.rpow_nonneg hn_pos.le _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (n - 1) 2, pow_mul,
      Real.sq_sqrt hn_pos.le, ← pow_add, show 3 + (n - 1) = n + 2 by omega]
    symm
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
      show ((n : ℝ) + 2) / 2 * (2 : ℕ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hW_det : √3 * ‖W.det‖ < (n : ℝ) ^ (((n : ℝ) + 2) / 2) := by
    have hn_sqrt_pos : 0 < ∏ _m ∈ Finset.univ.erase i, √(n : ℝ) :=
      Finset.prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    calc
      √3 * ‖W.det‖ ≤ √3 * ∏ m : Fin n, √(∑ k : Fin n, ‖W m k‖ ^ 2) := by
        gcongr; exact norm_det_le_prod_row_l2 W
      _ = (√3 * √(∑ k : Fin n, ‖W i k‖ ^ 2)) *
            ∏ m ∈ Finset.univ.erase i, √(∑ k : Fin n, ‖W m k‖ ^ 2) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_assoc]
      _ ≤ (√3 * √(∑ k : Fin n, ‖W i k‖ ^ 2)) * ∏ _m ∈ Finset.univ.erase i, √(n : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        gcongr with m hm
        exact hrow_other m (Finset.ne_of_mem_erase hm)
      _ < √((n : ℝ) ^ 3) * ∏ _m ∈ Finset.univ.erase i, √(n : ℝ) :=
        mul_lt_mul_of_pos_right hrow_i hn_sqrt_pos
      _ = (n : ℝ) ^ (((n : ℝ) + 2) / 2) := by simp [hexp_eq]
  have hV_det : ‖V.det‖ = ‖r i - r j‖ * (∏ m : Fin n, μ m) * ‖W.det‖ := by
    rw [← hdet_eq, hVW, Matrix.det_mul, Matrix.det_diagonal, hprod_d, norm_mul, norm_mul, norm_prod]
    congr 2
    exact Finset.prod_congr rfl fun m _ ↦ Complex.norm_of_nonneg (hμ_pos m).le
  have hdiff_pos : 0 < ‖r i - r j‖ := norm_sub_pos_iff.mpr fun h ↦ hij (hinj h)
  have hprod_pos : 0 < ∏ m : Fin n, μ m := Finset.prod_pos fun m _ ↦ hμ_pos m
  calc
    √3 * ‖V.det‖ = ‖r i - r j‖ * (√3 * ‖W.det‖) * ∏ m : Fin n, μ m := by rw [hV_det]; ring
    _ < ‖r i - r j‖ * (n : ℝ) ^ (((n : ℝ) + 2) / 2) * ∏ m : Fin n, μ m :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hW_det hdiff_pos) hprod_pos

/-- For any monic separable polynomial `f : ℂ[X]` of degree `n`,
`f.rootSeparation ^ (n * (n - 1)) ≤ ‖f.discr‖`. -/
theorem Separable.rootSeparation_pow_le_norm_discr {f : ℂ[X]} (hsep : f.Separable)
    (hf : f.Monic) :
    f.rootSeparation ^ (f.natDegree * (f.natDegree - 1)) ≤ ‖f.discr‖ := by
  set n := f.natDegree
  have hcard : (f.map (algebraMap ℂ ℂ)).natDegree = Fintype.card (Fin n) := by simp [n]
  obtain ⟨r, hr⟩ := (exists_isRootEnumeration_iff_splits hcard).mpr
    (by simpa using IsAlgClosed.splits f)
  have hroots : f.roots = Finset.univ.val.map r := by simpa using isRootEnumeration_iff.mp hr
  have hinj : Function.Injective r := by
    have hnodup : f.roots.Nodup := nodup_roots hsep
    rw [hroots] at hnodup
    exact Multiset.nodup_map_iff_inj_on Finset.univ.nodup |>.mp hnodup
      |> fun h i j hij ↦ h i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  have hdiscr : f.discr = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2 := by
    simpa [hroots] using hf.discr_eq_prod_roots_sub_sq (L := ℂ) (by simpa using hroots)
  have hroot_mem : ∀ i : Fin n, f.IsRoot (r i) := fun i ↦ by
    have hi : r i ∈ f.roots := by rw [hroots]; exact Multiset.mem_map_of_mem r (Finset.mem_univ i)
    exact (mem_roots hf.ne_zero).mp hi
  have hpair_le : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i, f.rootSeparation ^ 2 ≤ ‖r i - r j‖ ^ 2 := by
    intro i j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact pow_le_pow_left₀ f.rootSeparation_nonneg
      (rootSeparation_le_norm_sub hf.ne_zero (hroot_mem i) (hroot_mem j) (hinj.ne hij)) 2
  have hsum_card : (∑ i : Fin n, (Finset.Ioi i).card) * 2 = n * (n - 1) := by
    have h1 : ∑ i : Fin n, (Finset.Ioi i).card = ∑ k ∈ Finset.range n, (n - 1 - k) := by
      have hcard_i : ∀ i : Fin n, (Finset.Ioi i).card = n - 1 - (i : ℕ) := fun i ↦ by simp
      simp_rw [hcard_i]
      exact Fin.sum_univ_eq_sum_range (fun k ↦ n - 1 - k) n
    have h2 : ∑ k ∈ Finset.range n, (n - 1 - k) = ∑ k ∈ Finset.range n, k :=
      Finset.sum_range_reflect id n
    rw [h1, h2, Finset.sum_range_id_mul_two]
  rw [hdiscr, norm_prod]
  calc
    f.rootSeparation ^ (n * (n - 1))
      = (f.rootSeparation ^ 2) ^ (∑ i : Fin n, (Finset.Ioi i).card) := by
          rw [← hsum_card, mul_comm, pow_mul]
    _ = ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, f.rootSeparation ^ 2 := by
          simp [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖(r i - r j) ^ 2‖ := by
          gcongr with i _ j hj
          rw [norm_pow]
          exact hpair_le i j hj
    _ = ∏ i : Fin n, ‖∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖ := by
          refine Finset.prod_congr rfl fun i _ ↦ (norm_prod _ _).symm

/-- Discriminant upper bound on root separation: for monic separable `f : ℂ[X]` of degree `n ≥ 2`,
`f.rootSeparation ≤ n ^ (1 / (n - 1)) * f.mahlerMeasure ^ (2 / n)`. -/
theorem Monic.rootSeparation_le_rpow_mahlerMeasure_two_div {f : ℂ[X]} (hf : f.Monic)
    (hsep : f.Separable) (hn : 2 ≤ f.natDegree) :
    f.rootSeparation ≤
      (f.natDegree : ℝ) ^ (1 / ((f.natDegree : ℝ) - 1)) *
        f.mahlerMeasure ^ (2 / (f.natDegree : ℝ)) := by
  set n := f.natDegree
  have hpow : f.rootSeparation ^ (n * (n - 1)) ≤ (n : ℝ) ^ n * f.mahlerMeasure ^ (2 * n - 2) :=
    (hsep.rootSeparation_pow_le_norm_discr hf).trans
      (norm_discr_le_pow_mul_mahlerMeasure_pow hf.ne_zero (by omega) rfl)
  have hM_pos : 0 < f.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hf.ne_zero
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hexp_pos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hrhs_pow :
      ((n : ℝ) ^ (1 / ((n : ℝ) - 1)) * f.mahlerMeasure ^ (2 / (n : ℝ))) ^ (n * (n - 1)) =
        (n : ℝ) ^ n * f.mahlerMeasure ^ (2 * n - 2) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_mul hM_pos.le]
    have he1 : 1 / ((n : ℝ) - 1) * ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      field_simp [hnm1_pos.ne']
    have he2 : 2 / (n : ℝ) * ((n * (n - 1) : ℕ) : ℝ) = ((2 * n - 2 : ℕ) : ℝ) := by
      have h2n : 2 * (n - 1) = 2 * n - 2 := by omega
      rw [Nat.cast_mul, ← h2n, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hn_pos.ne']
    rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast]
  exact le_of_pow_le_pow_left₀ hexp_pos.ne' (by positivity) (hpow.trans_eq hrhs_pow.symm)

/-- **Mahler's strict root-separation lower bound** (Mahler, 1964): for every separable polynomial
`f : ℂ[X]` of degree `n ≥ 2`,
`√(3 * ‖f.discr‖) / (n ^ ((n + 2) / 2) * f.mahlerMeasure ^ (n - 1)) < f.rootSeparation`. -/
theorem Separable.mahler_lower_bound_rootSeparation {f : ℂ[X]} (hsep : f.Separable)
    (hn : 2 ≤ f.natDegree) :
    Real.sqrt (3 * ‖f.discr‖) /
        ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
          f.mahlerMeasure ^ (f.natDegree - 1)) <
      f.rootSeparation := by
  set n := f.natDegree
  have hf : f ≠ 0 := fun h0 ↦ by
    have h0' : n = 0 := by simp [n, h0]
    omega
  have hcard : (f.map (algebraMap ℂ ℂ)).natDegree = Fintype.card (Fin n) := by simp [n]
  obtain ⟨r, hr⟩ := (exists_isRootEnumeration_iff_splits hcard).mpr
    (by simpa using IsAlgClosed.splits f)
  have hroots : f.roots = Finset.univ.val.map r := by simpa using isRootEnumeration_iff.mp hr
  have hinj : Function.Injective r := by
    have hnodup : f.roots.Nodup := nodup_roots hsep
    rw [hroots] at hnodup
    exact Multiset.nodup_map_iff_inj_on Finset.univ.nodup |>.mp hnodup
      |> fun h i j hij ↦ h i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  have hncard : 2 ≤ (f.rootSet ℂ).ncard := rootSeparation_pos_iff.mp (hsep.rootSeparation_pos hn)
  obtain ⟨α, β, hα, hβ, hne, hd⟩ := exists_isRoot_norm_sub_eq_rootSeparation hncard
  obtain ⟨i, rfl⟩ : α ∈ Set.range r := hr.range_eq_rootSet ▸ mem_rootSet.mpr ⟨hf, hα⟩
  obtain ⟨j, rfl⟩ : β ∈ Set.range r := hr.range_eq_rootSet ▸ mem_rootSet.mpr ⟨hf, hβ⟩
  have hij : i ≠ j := fun h ↦ hne (congrArg r h)
  have hdiscr_vand :
      ‖f.discr‖ = ‖f.leadingCoeff‖ ^ (2 * n - 2) * ‖(Matrix.vandermonde r).det‖ ^ 2 := by
    have hf_fac : f = C f.leadingCoeff * ∏ m : Fin n, (X - C (r m)) := by
      simpa using hr.map_eq_C_mul_prod_X_sub_C (by simp [n])
    have hprod_deg : (∏ m : Fin n, (X - C (r m))).natDegree = n := by simp
    conv_lhs => rw [hf_fac]
    rw [TauCeti.discr_C_mul f.leadingCoeff (leadingCoeff_ne_zero.mpr hf), hprod_deg, norm_mul,
      norm_pow, discr_prod_X_sub_C, Matrix.det_vandermonde, norm_prod, norm_prod, ← Finset.prod_pow]
    congr 1; refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [norm_prod, norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun b _ ↦ by rw [norm_pow, norm_sub_rev]
  have hsqrt_discr :
      Real.sqrt (3 * ‖f.discr‖) =
        ‖f.leadingCoeff‖ ^ (n - 1) * (√3 * ‖(Matrix.vandermonde r).det‖) := by
    rw [Real.sqrt_mul (by norm_num), hdiscr_vand, show 2 * n - 2 = (n - 1) * 2 by omega, pow_mul,
      ← mul_pow, Real.sqrt_sq (by positivity)]; ring
  have hM : f.mahlerMeasure ^ (n - 1) =
      ‖f.leadingCoeff‖ ^ (n - 1) * ∏ m : Fin n, max 1 ‖r m‖ ^ (n - 1) := by
    have hM0 : f.mahlerMeasure = ‖f.leadingCoeff‖ * ∏ m : Fin n, max 1 ‖r m‖ := by
      rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hroots, Multiset.map_map]; rfl
    rw [hM0, mul_pow, Finset.prod_pow]
  have hlc_pos : 0 < ‖f.leadingCoeff‖ ^ (n - 1) :=
    pow_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hf)) _
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (((n : ℝ) + 2) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hM_pos : 0 < f.mahlerMeasure ^ (n - 1) := pow_pos (mahlerMeasure_pos_of_ne_zero hf) _
  rw [div_lt_iff₀ (mul_pos hn_pos hM_pos), ← hd, hsqrt_discr, hM]
  calc
    ‖f.leadingCoeff‖ ^ (n - 1) * (√3 * ‖(Matrix.vandermonde r).det‖)
      < ‖f.leadingCoeff‖ ^ (n - 1) *
          (‖r i - r j‖ * (n : ℝ) ^ (((n : ℝ) + 2) / 2) * ∏ m : Fin n, max 1 ‖r m‖ ^ (n - 1)) :=
        mul_lt_mul_of_pos_left (strict_norm_det_vandermonde_lt_of_inj hn hinj hij) hlc_pos
    _ = ‖r i - r j‖ *
          ((n : ℝ) ^ (((n : ℝ) + 2) / 2) *
            (‖f.leadingCoeff‖ ^ (n - 1) * ∏ m : Fin n, max 1 ‖r m‖ ^ (n - 1))) := by ring

/-- **Mahler's strict root-separation lower bound over `ℤ[X]`** (Mahler, 1964): for `f : ℤ[X]` of
degree `n ≥ 2` whose complexification `f.map (Int.castRingHom ℂ)` is separable,
`√3 / (n ^ ((n + 2) / 2) * M(f_ℂ) ^ (n - 1)) < sep(f_ℂ)`. -/
theorem mahler_lower_bound_rootSeparation_int {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℂ)).Separable) (hn : 2 ≤ f.natDegree) :
    Real.sqrt 3 /
        ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
          (f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (f.natDegree - 1)) <
      (f.map (Int.castRingHom ℂ)).rootSeparation := by
  set fC := f.map (Int.castRingHom ℂ)
  have hdeg : fC.natDegree = f.natDegree := natDegree_map_eq_of_injective Int.cast_injective f
  have hfC_ne : fC ≠ 0 := fun h0 ↦ by
    have h0' : f.natDegree = 0 := by simpa [h0] using hdeg.symm
    omega
  have hdiscr_map : fC.discr = (f.discr : ℂ) := by
    simpa using discr_map_of_natDegree_eq (Int.castRingHom ℂ) hdeg
  have hdiscr_ne : f.discr ≠ 0 := fun h0 ↦
    (discr_ne_zero_iff hfC_ne).mpr hsep (by rw [hdiscr_map, h0, Int.cast_zero])
  have hdiscr_ge_one : (1 : ℝ) ≤ ‖fC.discr‖ := by
    rw [hdiscr_map, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hdiscr_ne
  have hden_pos :
      0 < (fC.natDegree : ℝ) ^ (((fC.natDegree : ℝ) + 2) / 2) *
        fC.mahlerMeasure ^ (fC.natDegree - 1) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      (pow_pos (mahlerMeasure_pos_of_ne_zero hfC_ne) _)
  have hle :
      Real.sqrt 3 /
          ((fC.natDegree : ℝ) ^ (((fC.natDegree : ℝ) + 2) / 2) *
            fC.mahlerMeasure ^ (fC.natDegree - 1)) ≤
        Real.sqrt (3 * ‖fC.discr‖) /
          ((fC.natDegree : ℝ) ^ (((fC.natDegree : ℝ) + 2) / 2) *
            fC.mahlerMeasure ^ (fC.natDegree - 1)) :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hden_pos.le
  rw [← hdeg]
  exact hle.trans_lt (hsep.mahler_lower_bound_rootSeparation (hdeg ▸ hn))

/-- Exact evaluation `sep(X ^ 2 - 1) = 2`. -/
theorem rootSeparation_X_sq_sub_one : (X ^ 2 - 1 : ℂ[X]).rootSeparation = 2 := by
  have hfac : (X ^ 2 - 1 : ℂ[X]) = (X - 1) * (X + 1) := by ring
  have hne : (X ^ 2 - 1 : ℂ[X]) ≠ 0 := by
    rw [← C_1]
    exact X_pow_sub_C_ne_zero (by decide) 1
  have hr1 : (X ^ 2 - 1 : ℂ[X]).IsRoot 1 := by simp [IsRoot]
  have hr2 : (X ^ 2 - 1 : ℂ[X]).IsRoot (-1) := by simp [IsRoot]
  have hroot_iff : ∀ z : ℂ, (X ^ 2 - 1 : ℂ[X]).IsRoot z ↔ z = 1 ∨ z = -1 := by
    intro z
    rw [hfac, IsRoot.def, eval_mul, mul_eq_zero, eval_sub, eval_add, eval_X, eval_one,
      sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hcard : 2 ≤ ((X ^ 2 - 1 : ℂ[X]).rootSet ℂ).ncard := by
    have : Finite ((X ^ 2 - 1 : ℂ[X]).rootSet ℂ) := ((X ^ 2 - 1 : ℂ[X]).rootSet ℂ).toFinite
    by_contra hlt
    have hsub := Set.ncard_le_one_iff_subsingleton.mp (by omega :
      ((X ^ 2 - 1 : ℂ[X]).rootSet ℂ).ncard ≤ 1)
    have h1m1 := hsub (mem_rootSet.mpr ⟨hne, hr1⟩) (mem_rootSet.mpr ⟨hne, hr2⟩)
    norm_num at h1m1
  refine le_antisymm ?_ ?_
  · calc
      (X ^ 2 - 1 : ℂ[X]).rootSeparation ≤ ‖(1 : ℂ) - (-1)‖ :=
        rootSeparation_le_norm_sub hne hr1 hr2 (by norm_num)
      _ = 2 := by norm_num
  · rw [le_rootSeparation_iff hcard]
    intro α β hα hβ hαβ
    rcases (hroot_iff α).mp hα with rfl | rfl <;> rcases (hroot_iff β).mp hβ with rfl | rfl
    · exact (hαβ rfl).elim
    · norm_num
    · norm_num
    · exact (hαβ rfl).elim

/-- Concrete check of Mahler's lower bound on `X ^ 2 - 1`: `√3 / 4 < 2 = sep(X ^ 2 - 1)`. -/
theorem mahler_lower_bound_X_sq_sub_one :
    Real.sqrt 3 / 4 < (X ^ 2 - 1 : ℂ[X]).rootSeparation := by
  rw [rootSeparation_X_sq_sub_one]
  have h3 : Real.sqrt 3 < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ### Lehmer's Mahler measure conjecture -/

/-- **Lehmer's Mahler measure conjecture** (Lehmer, 1933): there exists an absolute constant
`μ > 1` such that every irreducible polynomial `f : ℤ[X]` of degree at least `2` that is not
associated in `ℤ[X]` to any cyclotomic polynomial `cyclotomic m ℤ` has Mahler measure at least
`μ`. -/
def LehmerMahlerConjecture : Prop :=
  ∃ μ : ℝ, 1 < μ ∧ ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    (∀ m : ℕ, ¬ Associated f (cyclotomic m ℤ)) →
    μ ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure

/-- Defining formula for `Polynomial.LehmerMahlerConjecture`. -/
theorem lehmerMahlerConjecture_def :
    LehmerMahlerConjecture =
      (∃ μ : ℝ, 1 < μ ∧ ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
        (∀ m : ℕ, ¬ Associated f (cyclotomic m ℤ)) →
        μ ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  rfl

@[simp, grind =]
theorem lehmerMahlerConjecture_iff :
    LehmerMahlerConjecture ↔
      ∃ μ : ℝ, 1 < μ ∧ ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
        (∀ m : ℕ, ¬ Associated f (cyclotomic m ℤ)) →
        μ ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rfl

/-- Equivalence of `Polynomial.LehmerMahlerConjecture` with its restriction to monic irreducible
integer polynomials `f ≠ cyclotomic m ℤ` of degree at least `2`. -/
theorem lehmerMahlerConjecture_iff_monic :
    LehmerMahlerConjecture ↔
      ∃ μ : ℝ, 1 < μ ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → 2 ≤ f.natDegree →
        (∀ m : ℕ, f ≠ cyclotomic m ℤ) →
        μ ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [lehmerMahlerConjecture_iff]
  constructor
  · rintro ⟨μ, hμ, H⟩
    refine ⟨μ, hμ, fun f hf_monic hf_irr hdeg hncyc ↦ H f hf_irr hdeg fun m hassoc ↦ ?_⟩
    rcases hassoc with ⟨u, hu⟩
    have hdeg_u : (u : ℤ[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit u.isUnit
    have hu_eq : (u : ℤ[X]) = C ((u : ℤ[X]).coeff 0) := eq_C_of_natDegree_eq_zero hdeg_u
    have hc0 : (u : ℤ[X]).coeff 0 = 1 := by
      have hlc := congrArg leadingCoeff hu
      rw [(cyclotomic.monic m ℤ).leadingCoeff, leadingCoeff_mul, hf_monic.leadingCoeff,
        one_mul, hu_eq, leadingCoeff_C] at hlc
      exact hlc
    have hu1 : (u : ℤ[X]) = 1 := by rw [hu_eq, hc0, C_1]
    rw [hu1, mul_one] at hu
    exact hncyc m hu
  · rintro ⟨μ₀, hμ₀, H⟩
    refine ⟨min μ₀ 2, lt_min hμ₀ one_lt_two, fun g hg_irr hdeg hncyc ↦ ?_⟩
    have hg_ne : g ≠ 0 := hg_irr.ne_zero
    have hlc_ne : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg_ne
    by_cases hlc2 : 2 ≤ |g.leadingCoeff|
    · have hle_lc : (2 : ℝ) ≤ ‖(g.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
        have hdeg_map : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
          natDegree_map_eq_of_injective Int.cast_injective g
        rw [leadingCoeff, hdeg_map, coeff_map, eq_intCast, ← leadingCoeff, Complex.norm_intCast]
        exact_mod_cast hlc2
      exact (min_le_right μ₀ 2).trans
        (hle_lc.trans (leadingCoeff_le_mahlerMeasure (g.map (Int.castRingHom ℂ))))
    · have habs1 : |g.leadingCoeff| = 1 := by
        have hpos : 1 ≤ |g.leadingCoeff| := Int.one_le_abs hlc_ne
        omega
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs1 with h1 | hm1
      · have hg_monic : g.Monic := h1
        exact (min_le_left μ₀ 2).trans
          (H g hg_monic hg_irr hdeg fun m heq ↦ hncyc m (heq ▸ Associated.refl g))
      · have hneg_monic : (-g).Monic := by rw [Monic.def, leadingCoeff_neg, hm1, neg_neg]
        have hneg_irr : Irreducible (-g) := by
          refine ⟨fun hu ↦ hg_irr.not_isUnit (by simpa using hu.neg), fun a b hab ↦ ?_⟩
          rcases hg_irr.isUnit_or_isUnit (by linear_combination (norm := ring) -hab : g = -a * b)
            with ha | hb
          · exact Or.inl (by simpa using ha.neg)
          · exact Or.inr hb
        have hneg_deg : 2 ≤ (-g).natDegree := by simpa using hdeg
        have hneg_ncyc : ∀ m : ℕ, -g ≠ cyclotomic m ℤ := fun m heq ↦
          hncyc m ⟨-1, by simp [← heq]⟩
        have hmahler_neg :
            ((-g).map (Int.castRingHom ℂ)).mahlerMeasure =
              (g.map (Int.castRingHom ℂ)).mahlerMeasure := by
          have hmul : -(g.map (Int.castRingHom ℂ)) = C (-1 : ℂ) * g.map (Int.castRingHom ℂ) := by
            simp
          rw [Polynomial.map_neg, hmul, mahlerMeasure_mul, mahlerMeasure_const, norm_neg,
            norm_one, one_mul]
        exact (min_le_left μ₀ 2).trans
          (hmahler_neg ▸ H (-g) hneg_monic hneg_irr hneg_deg hneg_ncyc)

end Polynomial

end
