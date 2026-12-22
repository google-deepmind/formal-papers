module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Finset.Sort

/-!
# Planar Point–Curve Incidences and 1-Intersecting Curve Families

Establishes the planar point–curve incidence counter `ContinuousMap.pointCurveIncidences` on
`(ℝ × ℝ) × C(ℝ, ℝ)` and proves the Szemerédi–Trotter incidence theorem for 1-intersecting
families of continuous function graphs under standard Lean axioms via Székely's Crossing Lemma
argument built on `SimpleGraph.ncard_edgeSet_pow_three_le_pairCrossingNumber`. Also establishes
one-intersection criteria for translates of strictly convex functions and their order-isomorphic
inverses.

## Main declarations

- **Point–curve incidence counting API**: `ContinuousMap.pointCurveIncidences`,
  `ContinuousMap.pointCurveIncidences_def`, `ContinuousMap.pointCurveIncidences_empty_left`,
  `ContinuousMap.pointCurveIncidences_empty_right`,
  `ContinuousMap.pointCurveIncidences_singleton_left`,
  `ContinuousMap.pointCurveIncidences_singleton_right`,
  `ContinuousMap.pointCurveIncidences_eq_sum_curves`,
  `ContinuousMap.pointCurveIncidences_eq_sum_points`,
  `ContinuousMap.pointCurveIncidences_mono`,
  `ContinuousMap.pointCurveIncidences_le_card_mul_card`.
- **1-intersecting curve Szemerédi–Trotter theorem and witnesses (under standard Lean axioms)**:
  `ContinuousMap.pointCurveIncidences_le_szemerediTrotter`,
  `ContinuousMap.exists_pointCurveIncidences_witness`,
  `ContinuousMap.exists_curve_counterexample_without_subsingleton`.
- **Strict convexity and 1-intersecting curve families**:
  `StrictConvexOn.strictMono_sub_translate`, `StrictConvexOn.subsingleton_eq_translate`,
  `StrictConvexOn.strictConcaveOn_orderIso_symm`,
  `StrictConvexOn.strictAnti_orderIso_symm_sub`,
  `StrictConvexOn.subsingleton_add_orderIso_symm_eq`.

## References

* Oliver Roche-Newton, Audie Warren, *A convex set with a rich difference*, arXiv:2208.03258
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ContinuousMap

/-! ### 1. Point–Curve Incidence Counting API -/

section IncidenceAPI

/-- Number of incidences between a finite planar point set `P` and a finite family of continuous
functions `F : Finset C(ℝ, ℝ)`, counting `{(p, f) ∈ P ×ˢ F | f p.1 = p.2}`. -/
noncomputable def pointCurveIncidences (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ)) : ℕ := by
  classical exact ((P ×ˢ F).filter fun pf ↦ pf.2 pf.1.1 = pf.1.2).card

/-- Definitional expansion of `ContinuousMap.pointCurveIncidences`. -/
theorem pointCurveIncidences_def
    [DecidablePred fun pf : (ℝ × ℝ) × C(ℝ, ℝ) ↦ pf.2 pf.1.1 = pf.1.2]
    (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ)) :
    pointCurveIncidences P F = ((P ×ˢ F).filter fun pf ↦ pf.2 pf.1.1 = pf.1.2).card := by
  unfold pointCurveIncidences; congr 1; ext pf; simp

@[simp, grind =]
theorem pointCurveIncidences_empty_left (F : Finset C(ℝ, ℝ)) :
    pointCurveIncidences ∅ F = 0 := by
  classical simp [pointCurveIncidences_def]

@[simp, grind =]
theorem pointCurveIncidences_empty_right (P : Finset (ℝ × ℝ)) :
    pointCurveIncidences P ∅ = 0 := by
  classical simp [pointCurveIncidences_def]

/-- Fiber-sum expansion of `pointCurveIncidences` summing over continuous curves `f ∈ F`. -/
theorem pointCurveIncidences_eq_sum_curves (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ))
    [∀ f : C(ℝ, ℝ), DecidablePred fun p : ℝ × ℝ ↦ f p.1 = p.2] :
    pointCurveIncidences P F = ∑ f ∈ F, (P.filter fun p ↦ f p.1 = p.2).card := by
  classical
  rw [pointCurveIncidences_def, Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [Finset.card_filter]

/-- Fiber-sum expansion of `pointCurveIncidences` summing over planar points `p ∈ P`. -/
theorem pointCurveIncidences_eq_sum_points (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ))
    [∀ p : ℝ × ℝ, DecidablePred fun f : C(ℝ, ℝ) ↦ f p.1 = p.2] :
    pointCurveIncidences P F = ∑ p ∈ P, (F.filter fun f ↦ f p.1 = p.2).card := by
  classical
  rw [pointCurveIncidences_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_filter]

@[simp, grind =]
theorem pointCurveIncidences_singleton_left (p : ℝ × ℝ) (F : Finset C(ℝ, ℝ))
    [DecidablePred fun f : C(ℝ, ℝ) ↦ f p.1 = p.2] :
    pointCurveIncidences {p} F = (F.filter fun f ↦ f p.1 = p.2).card := by
  classical
  rw [pointCurveIncidences_eq_sum_points, Finset.sum_singleton]; congr 1; ext f; simp

@[simp, grind =]
theorem pointCurveIncidences_singleton_right (P : Finset (ℝ × ℝ)) (f : C(ℝ, ℝ))
    [DecidablePred fun p : ℝ × ℝ ↦ f p.1 = p.2] :
    pointCurveIncidences P {f} = (P.filter fun p ↦ f p.1 = p.2).card := by
  classical
  rw [pointCurveIncidences_eq_sum_curves, Finset.sum_singleton]; congr 1; ext p; simp

/-- Monotonicity of `pointCurveIncidences` in both arguments. -/
theorem pointCurveIncidences_mono {P₁ P₂ : Finset (ℝ × ℝ)} {F₁ F₂ : Finset C(ℝ, ℝ)}
    (hP : P₁ ⊆ P₂) (hF : F₁ ⊆ F₂) :
    pointCurveIncidences P₁ F₁ ≤ pointCurveIncidences P₂ F₂ := by
  classical
  rw [pointCurveIncidences_def, pointCurveIncidences_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hP hF))

/-- Trivial product upper bound $I(P, F) \le |P| |F|$. -/
theorem pointCurveIncidences_le_card_mul_card (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ)) :
    pointCurveIncidences P F ≤ P.card * F.card := by
  classical
  rw [pointCurveIncidences_def, ← Finset.card_product]; exact Finset.card_filter_le _ _

end IncidenceAPI

/-! ### 2. Szemerédi–Trotter Theorem for 1-Intersecting Continuous Curves -/

section CurveSzemerediTrotter

open scoped unitInterval

private noncomputable def toComplex (p : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm p

private lemma toComplex_injective : Function.Injective toComplex :=
  Complex.equivRealProdCLM.symm.injective

private noncomputable def curveArc (f : C(ℝ, ℝ)) (p q : ℝ × ℝ)
    (hp : f p.1 = p.2) (hq : f q.1 = q.2) :
    _root_.Path (toComplex p) (toComplex q) where
  toFun t := toComplex ((1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1,
    f ((1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1))
  continuous_toFun := by
    refine Complex.equivRealProdCLM.symm.continuous.comp ?_
    have hcoord : Continuous fun t : unitInterval ↦ (1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1 :=
      ((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
        (continuous_subtypeVal.mul continuous_const)
    exact hcoord.prodMk (f.continuous.comp hcoord)
  source' := by simp [hp]
  target' := by simp [hq]

private lemma curveArc_congr_curve {f₁ f₂ : C(ℝ, ℝ)} (hf : f₁ = f₂) {p q : ℝ × ℝ}
    (hp₁ : f₁ p.1 = p.2) (hq₁ : f₁ q.1 = q.2) (hp₂ : f₂ p.1 = p.2) (hq₂ : f₂ q.1 = q.2) :
    curveArc f₁ p q hp₁ hq₁ = curveArc f₂ p q hp₂ hq₂ := by
  subst hf; rfl

private lemma curveArc_injective (f : C(ℝ, ℝ)) {p q : ℝ × ℝ}
    (hp : f p.1 = p.2) (hq : f q.1 = q.2) (hpq : p.1 ≠ q.1) :
    Function.Injective (curveArc f p q hp hq) := by
  intro s t hst
  have hfst : (1 - (s : ℝ)) * p.1 + (s : ℝ) * q.1 =
      (1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1 :=
    congrArg Prod.fst (toComplex_injective hst)
  have hmul : ((s : ℝ) - (t : ℝ)) * (q.1 - p.1) = 0 := by linarith
  have hsub : (s : ℝ) = (t : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hpq.symm))
  exact Subtype.ext hsub

private lemma mem_curveArc_image_Ioo_iff (f : C(ℝ, ℝ)) {p q : ℝ × ℝ}
    (hp : f p.1 = p.2) (hq : f q.1 = q.2) (hpq : p.1 ≠ q.1) (z : ℂ) :
    z ∈ curveArc f p q hp hq '' Set.Ioo (0 : unitInterval) 1 ↔
      ∃ x : ℝ, min p.1 q.1 < x ∧ x < max p.1 q.1 ∧ z = toComplex (x, f x) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    refine ⟨(1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1, ?_, ?_, rfl⟩
    · rcases lt_or_gt_of_ne hpq with hlt | hgt
      · rw [min_eq_left hlt.le]; nlinarith
      · rw [min_eq_right hgt.le]; nlinarith
    · rcases lt_or_gt_of_ne hpq with hlt | hgt
      · rw [max_eq_right hlt.le]; nlinarith
      · rw [max_eq_left hgt.le]; nlinarith
  · rintro ⟨x, hmin, hmax, rfl⟩
    have ht_mem : (x - p.1) / (q.1 - p.1) ∈ Set.Ioo (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · rw [min_eq_left hlt.le] at hmin
        rw [max_eq_right hlt.le] at hmax
        have hden : 0 < q.1 - p.1 := sub_pos.mpr hlt
        exact ⟨div_pos (sub_pos.mpr hmin) hden, (div_lt_one hden).mpr (sub_lt_sub_right hmax p.1)⟩
      · rw [min_eq_right hgt.le] at hmin
        rw [max_eq_left hgt.le] at hmax
        have hden : 0 < p.1 - q.1 := sub_pos.mpr hgt
        have heq : (x - p.1) / (q.1 - p.1) = (p.1 - x) / (p.1 - q.1) := by
          rw [← neg_div_neg_eq]; ring_nf
        rw [heq]
        exact ⟨div_pos (sub_pos.mpr hmax) hden, (div_lt_one hden).mpr (sub_lt_sub_left hmin p.1)⟩
    refine ⟨⟨(x - p.1) / (q.1 - p.1), ⟨ht_mem.1.le, ht_mem.2.le⟩⟩, ht_mem, ?_⟩
    have hne : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hx : (1 - (x - p.1) / (q.1 - p.1)) * p.1 + (x - p.1) / (q.1 - p.1) * q.1 = x := by
      field_simp; ring
    change toComplex ((1 - (x - p.1) / (q.1 - p.1)) * p.1 + (x - p.1) / (q.1 - p.1) * q.1,
      f ((1 - (x - p.1) / (q.1 - p.1)) * p.1 + (x - p.1) / (q.1 - p.1) * q.1)) =
      toComplex (x, f x)
    rw [hx]

private noncomputable def sortedOnCurve (P : Finset (ℝ × ℝ)) (f : C(ℝ, ℝ)) : List (ℝ × ℝ) := by
  classical
  let xs : Finset ℝ := (P.filter fun p ↦ f p.1 = p.2).image Prod.fst
  exact xs.sort.map fun x ↦ (x, f x)

private lemma sortedOnCurve_spec (P : Finset (ℝ × ℝ)) (f : C(ℝ, ℝ)) :
    (∀ p, p ∈ sortedOnCurve P f ↔ p ∈ P ∧ f p.1 = p.2) ∧
      (sortedOnCurve P f).length =
        (by classical exact (P.filter fun p ↦ f p.1 = p.2).card) ∧
      (sortedOnCurve P f).Pairwise (fun p q ↦ p.1 < q.1) := by
  classical
  let S : Finset (ℝ × ℝ) := P.filter fun p ↦ f p.1 = p.2
  let xs : Finset ℝ := S.image Prod.fst
  have hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := fun p hp q hq h ↦
    Prod.ext h ((Finset.mem_filter.mp hp).2.symm.trans (h ▸ (Finset.mem_filter.mp hq).2))
  refine ⟨fun p ↦ ?_, ?_, ?_⟩
  · simp only [sortedOnCurve, List.mem_map, Finset.mem_sort, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨q, ⟨hqP, hqf⟩, rfl⟩, rfl⟩
      have hq : (q.1, f q.1) = q := Prod.ext rfl hqf
      rw [hq]
      exact ⟨hqP, hqf⟩
    · rintro ⟨hpP, hpf⟩
      exact ⟨p.1, ⟨p, ⟨hpP, hpf⟩, rfl⟩, Prod.ext rfl hpf⟩
  · rw [sortedOnCurve, List.length_map, Finset.length_sort, Finset.card_image_of_injOn hinj]
  · rw [sortedOnCurve, List.pairwise_map]
    exact xs.sortedLT_sort.pairwise

private noncomputable def consecCurveEdges (P : Finset (ℝ × ℝ)) (f : C(ℝ, ℝ)) :
    Set (Sym2 {p : ℝ × ℝ // p ∈ P}) :=
  {e | ∃ (i : ℕ) (hi : i + 1 < (sortedOnCurve P f).length),
    let a := (sortedOnCurve P f)[i]'(Nat.lt_of_succ_lt hi)
    let b := (sortedOnCurve P f)[i + 1]'hi
    ∃ (ha : a ∈ P) (hb : b ∈ P), e = s(⟨a, ha⟩, ⟨b, hb⟩)}

private lemma consecCurveEdges_endpoints_mem {P : Finset (ℝ × ℝ)} {f : C(ℝ, ℝ)}
    {u v : {p : ℝ × ℝ // p ∈ P}} (he : s(u, v) ∈ consecCurveEdges P f) :
    f u.val.1 = u.val.2 ∧ f v.val.1 = v.val.2 ∧ u.val.1 ≠ v.val.1 ∧
      ∀ w : {p : ℝ × ℝ // p ∈ P}, f w.val.1 = w.val.2 →
        ¬ (min u.val.1 v.val.1 < w.val.1 ∧ w.val.1 < max u.val.1 v.val.1) := by
  obtain ⟨hmem, -, hpw_list⟩ := sortedOnCurve_spec P f
  rcases he with ⟨i, hi, _, _, heq⟩
  set L := sortedOnCurve P f
  set a := L[i]'(Nat.lt_of_succ_lt hi); set b := L[i + 1]'hi
  have haL : f a.1 = a.2 := ((hmem a).mp (List.getElem_mem _)).2
  have hbL : f b.1 = b.2 := ((hmem b).mp (List.getElem_mem _)).2
  have hpw := List.pairwise_iff_getElem.mp hpw_list
  have hab_lt : a.1 < b.1 := hpw i (i + 1) _ hi (Nat.lt_succ_self i)
  have hno : ∀ w : {p : ℝ × ℝ // p ∈ P}, f w.val.1 = w.val.2 →
      ¬ (a.1 < w.val.1 ∧ w.val.1 < b.1) := by
    intro w hw ⟨h1, h2⟩
    obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp ((hmem w.val).mpr ⟨w.property, hw⟩)
    have hki : i < k := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
      · exact lt_irrefl _ (hwk ▸ h1)
      · exact lt_asymm h1 (hwk ▸ hpw k i hk (Nat.lt_of_succ_lt hi) hlt)
    have hkj : k < i + 1 := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
      · exact lt_irrefl _ (hwk ▸ h2)
      · exact lt_asymm h2 (hwk ▸ hpw (i + 1) k hi hk hlt)
    omega
  rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hu1 : u.val = a := congrArg Subtype.val hu; have hv1 : v.val = b := congrArg Subtype.val hv
    refine ⟨hu1 ▸ haL, hv1 ▸ hbL, hu1 ▸ hv1 ▸ hab_lt.ne, fun w hw ↦ ?_⟩
    rw [hu1, hv1, min_eq_left hab_lt.le, max_eq_right hab_lt.le]; exact hno w hw
  · have hu1 : u.val = b := congrArg Subtype.val hu; have hv1 : v.val = a := congrArg Subtype.val hv
    refine ⟨hu1 ▸ hbL, hv1 ▸ haL, hu1 ▸ hv1 ▸ hab_lt.ne', fun w hw ↦ ?_⟩
    rw [hu1, hv1, min_eq_right hab_lt.le, max_eq_left hab_lt.le]; exact hno w hw

private lemma ncard_consecCurveEdges (P : Finset (ℝ × ℝ)) (f : C(ℝ, ℝ))
    [DecidablePred fun p : ℝ × ℝ ↦ f p.1 = p.2] :
    (consecCurveEdges P f).ncard = (P.filter fun p ↦ f p.1 = p.2).card - 1 := by
  obtain ⟨hmem, hlen, hpw_list⟩ := sortedOnCurve_spec P f
  have hlen' : (sortedOnCurve P f).length = (P.filter fun p ↦ f p.1 = p.2).card := by
    rw [hlen]; congr 1; ext p; simp
  rw [← hlen']
  let g : Fin ((sortedOnCurve P f).length - 1) → Sym2 {p : ℝ × ℝ // p ∈ P} := fun i ↦
    let hi : i.val + 1 < (sortedOnCurve P f).length := by omega
    let a := (sortedOnCurve P f)[i.val]'(Nat.lt_of_succ_lt hi)
    let b := (sortedOnCurve P f)[i.val + 1]'hi
    s(⟨a, ((hmem a).mp (List.getElem_mem _)).1⟩, ⟨b, ((hmem b).mp (List.getElem_mem _)).1⟩)
  have hrange : consecCurveEdges P f = Set.range g := by
    ext e; constructor
    · rintro ⟨i, hi, _, _, rfl⟩; exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, by omega, _, _, rfl⟩
  have hpw := List.pairwise_iff_getElem.mp hpw_list
  have hginj : Function.Injective g := by
    intro i j hij
    have hi : i.val + 1 < (sortedOnCurve P f).length := by omega
    have hj : j.val + 1 < (sortedOnCurve P f).length := by omega
    have h1 := hpw i.val (i.val + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self _)
    have h2 := hpw j.val (j.val + 1) (Nat.lt_of_succ_lt hj) hj (Nat.lt_succ_self _)
    rcases Sym2.eq_iff.mp hij with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have ha' : (sortedOnCurve P f)[i.val]'(Nat.lt_of_succ_lt hi) =
          (sortedOnCurve P f)[j.val]'(Nat.lt_of_succ_lt hj) := congrArg Subtype.val ha
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact (ne_of_lt (hpw i.val j.val _ _ hlt) (congrArg Prod.fst ha')).elim
      · exact heq
      · exact (ne_of_lt (hpw j.val i.val _ _ hgt) (congrArg Prod.fst ha'.symm)).elim
    · have ha' : (sortedOnCurve P f)[i.val]'(Nat.lt_of_succ_lt hi) =
          (sortedOnCurve P f)[j.val + 1]'hj := congrArg Subtype.val ha
      have hb' : (sortedOnCurve P f)[i.val + 1]'hi =
          (sortedOnCurve P f)[j.val]'(Nat.lt_of_succ_lt hj) := congrArg Subtype.val hb
      rw [ha', hb'] at h1; exact (lt_asymm h1 h2).elim
  rw [hrange, Set.ncard_range_of_injective hginj, Nat.card_eq_fintype_card, Fintype.card_fin]

private noncomputable def curveIncidenceGraph (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ)) :
    SimpleGraph {p : ℝ × ℝ // p ∈ P} where
  Adj u v := ∃ f ∈ F, s(u, v) ∈ consecCurveEdges P f
  symm := ⟨fun _ _ ⟨f, hf, he⟩ ↦ ⟨f, hf, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨_, _, he⟩ ↦ (consecCurveEdges_endpoints_mem he).2.2.1 rfl⟩

private lemma curveIncidenceGraph_edgeSet (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ)) :
    (curveIncidenceGraph P F).edgeSet =
      ⋃ f ∈ (F : Set C(ℝ, ℝ)), consecCurveEdges P f := by
  ext e; induction e using Sym2.ind with | _ u v => simp [curveIncidenceGraph]

private lemma consecCurveEdges_disjoint {P : Finset (ℝ × ℝ)} {f₁ f₂ : C(ℝ, ℝ)}
    (hsub : Set.Subsingleton {x : ℝ | f₁ x = f₂ x}) :
    Disjoint (consecCurveEdges P f₁) (consecCurveEdges P f₂) := by
  rw [Set.disjoint_left]; intro e he₁ he₂
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨hu₁, hv₁, huv, -⟩ := consecCurveEdges_endpoints_mem he₁
  obtain ⟨hu₂, hv₂, -, -⟩ := consecCurveEdges_endpoints_mem he₂
  exact huv (hsub (hu₁.trans hu₂.symm) (hv₁.trans hv₂.symm))

private lemma ncard_edgeSet_curveIncidenceGraph (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ))
    (hF : ∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ ≠ f₂ → Set.Subsingleton {x : ℝ | f₁ x = f₂ x}) :
    pointCurveIncidences P F ≤ (curveIncidenceGraph P F).edgeSet.ncard + F.card := by
  classical
  have hsum : (curveIncidenceGraph P F).edgeSet.ncard =
      ∑ f ∈ F, (consecCurveEdges P f).ncard := by
    rw [curveIncidenceGraph_edgeSet]
    have hdisj : (F : Set C(ℝ, ℝ)).PairwiseDisjoint (consecCurveEdges P) :=
      fun f₁ h₁ f₂ h₂ hne ↦ consecCurveEdges_disjoint (hF f₁ h₁ f₂ h₂ hne)
    have hfin : ∀ f ∈ F, (consecCurveEdges P f).Finite := fun _ _ ↦ Set.toFinite _
    clear hF
    induction F using Finset.induction_on with
    | empty => simp
    | @insert f F' hnot ih =>
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hnot]
      have hdisj_ins : Disjoint (consecCurveEdges P f)
          (⋃ f' ∈ (F' : Set C(ℝ, ℝ)), consecCurveEdges P f') :=
        Set.disjoint_iUnion₂_right.mpr fun f' hf' ↦ hdisj (Finset.mem_insert_self f F')
          (Finset.mem_insert_of_mem hf') (fun h ↦ hnot (h ▸ hf'))
      rw [Set.ncard_union_eq hdisj_ins (hfin f (Finset.mem_insert_self _ _))
        (Set.Finite.biUnion (Finset.finite_toSet F') fun f' hf' ↦
          hfin f' (Finset.mem_insert_of_mem hf'))]
      rw [ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
        (fun f' hf' ↦ hfin f' (Finset.mem_insert_of_mem hf'))]
  rw [pointCurveIncidences_eq_sum_curves, hsum, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  rw [ncard_consecCurveEdges P f]; omega

private noncomputable def edgeCurve (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ))
    (e : Sym2 {p : ℝ × ℝ // p ∈ P}) : C(ℝ, ℝ) := by
  classical
  exact if h : ∃ f ∈ F, e ∈ consecCurveEdges P f then Classical.choose h
    else ContinuousMap.const ℝ 0

private lemma edgeCurve_mem {P : Finset (ℝ × ℝ)} {F : Finset C(ℝ, ℝ)}
    {u v : {p : ℝ × ℝ // p ∈ P}} (h : (curveIncidenceGraph P F).Adj u v) :
    edgeCurve P F s(u, v) ∈ F := by
  classical
  have h' : ∃ f ∈ F, s(u, v) ∈ consecCurveEdges P f := h
  simp only [edgeCurve, h', ↓reduceDIte]
  exact (Classical.choose_spec h').1

private lemma edgeCurve_consec {P : Finset (ℝ × ℝ)} {F : Finset C(ℝ, ℝ)}
    {u v : {p : ℝ × ℝ // p ∈ P}} (h : (curveIncidenceGraph P F).Adj u v) :
    s(u, v) ∈ consecCurveEdges P (edgeCurve P F s(u, v)) := by
  classical
  have h' : ∃ f ∈ F, s(u, v) ∈ consecCurveEdges P f := h
  simp only [edgeCurve, h', ↓reduceDIte]
  exact (Classical.choose_spec h').2

private noncomputable def curveDrawingArc (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ))
    {u v : {p : ℝ × ℝ // p ∈ P}} (h : (curveIncidenceGraph P F).Adj u v) :
    _root_.Path (toComplex u.val) (toComplex v.val) :=
  curveArc (edgeCurve P F s(u, v)) u.val v.val
    (consecCurveEdges_endpoints_mem (edgeCurve_consec h)).1
    (consecCurveEdges_endpoints_mem (edgeCurve_consec h)).2.1

private lemma curveDrawingArc_symm (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ))
    {u v : {p : ℝ × ℝ // p ∈ P}} (h : (curveIncidenceGraph P F).Adj u v) :
    curveDrawingArc P F h.symm = (curveDrawingArc P F h).symm := by
  ext t
  have hswap : edgeCurve P F s(v, u) = edgeCurve P F s(u, v) := by rw [Sym2.eq_swap]
  have hcoord : (1 - (1 - (t : ℝ))) * u.val.1 + (1 - (t : ℝ)) * v.val.1 =
      (1 - (t : ℝ)) * v.val.1 + (t : ℝ) * u.val.1 := by ring
  change toComplex ((1 - (t : ℝ)) * v.val.1 + (t : ℝ) * u.val.1,
      edgeCurve P F s(v, u) ((1 - (t : ℝ)) * v.val.1 + (t : ℝ) * u.val.1)) =
    toComplex ((1 - (1 - (t : ℝ))) * u.val.1 + (1 - (t : ℝ)) * v.val.1,
      edgeCurve P F s(u, v) ((1 - (1 - (t : ℝ))) * u.val.1 + (1 - (t : ℝ)) * v.val.1))
  rw [hswap, hcoord]

private lemma curveDrawingArc_eq_curveArc {P : Finset (ℝ × ℝ)} {F : Finset C(ℝ, ℝ)}
    {u v : {p : ℝ × ℝ // p ∈ P}} (h : (curveIncidenceGraph P F).Adj u v)
    {f : C(ℝ, ℝ)} (hf : edgeCurve P F s(u, v) = f)
    (hu : f u.val.1 = u.val.2) (hv : f v.val.1 = v.val.2) :
    curveDrawingArc P F h = curveArc f u.val v.val hu hv :=
  curveArc_congr_curve hf _ _ hu hv

private lemma eq_endpoints_of_shared_open_interval {a₁ b₁ a₂ b₂ x : ℝ}
    (hx₁ : min a₁ b₁ < x ∧ x < max a₁ b₁) (hx₂ : min a₂ b₂ < x ∧ x < max a₂ b₂)
    (hnot₁ : ¬ (min a₁ b₁ < a₂ ∧ a₂ < max a₁ b₁) ∧ ¬ (min a₁ b₁ < b₂ ∧ b₂ < max a₁ b₁))
    (hnot₂ : ¬ (min a₂ b₂ < a₁ ∧ a₁ < max a₂ b₂) ∧ ¬ (min a₂ b₂ < b₁ ∧ b₁ < max a₂ b₂)) :
    min a₁ b₁ = min a₂ b₂ ∧ max a₁ b₁ = max a₂ b₂ := by
  have hmin_not : ∀ {u₁ v₁ u₂ v₂ y : ℝ},
      min u₁ v₁ < y → y < max u₁ v₁ → min u₂ v₂ < y →
      ¬ (min u₁ v₁ < u₂ ∧ u₂ < max u₁ v₁) → ¬ (min u₁ v₁ < v₂ ∧ v₂ < max u₁ v₁) →
      ¬ (min u₁ v₁ < min u₂ v₂) := by
    intro u₁ v₁ u₂ v₂ y _ hy1 hy2 hu hv hlt
    have hlt2 : min u₂ v₂ < max u₁ v₁ := lt_trans hy2 hy1
    rcases le_total u₂ v₂ with h | h
    · rw [min_eq_left h] at hlt hlt2; exact hu ⟨hlt, hlt2⟩
    · rw [min_eq_right h] at hlt hlt2; exact hv ⟨hlt, hlt2⟩
  have hmax_not : ∀ {u₁ v₁ u₂ v₂ y : ℝ},
      min u₁ v₁ < y → y < max u₁ v₁ → y < max u₂ v₂ →
      ¬ (min u₁ v₁ < u₂ ∧ u₂ < max u₁ v₁) → ¬ (min u₁ v₁ < v₂ ∧ v₂ < max u₁ v₁) →
      ¬ (max u₂ v₂ < max u₁ v₁) := by
    intro u₁ v₁ u₂ v₂ y hy1 _ hy2 hu hv hgt
    have hgt1 : min u₁ v₁ < max u₂ v₂ := lt_trans hy1 hy2
    rcases le_total u₂ v₂ with h | h
    · rw [max_eq_right h] at hgt1 hgt; exact hv ⟨hgt1, hgt⟩
    · rw [max_eq_left h] at hgt1 hgt; exact hu ⟨hgt1, hgt⟩
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy (min a₁ b₁) (min a₂ b₂) with hlt | heq | hgt
    · exact (hmin_not hx₁.1 hx₁.2 hx₂.1 hnot₁.1 hnot₁.2 hlt).elim
    · exact heq
    · exact (hmin_not hx₂.1 hx₂.2 hx₁.1 hnot₂.1 hnot₂.2 hgt).elim
  · rcases lt_trichotomy (max a₁ b₁) (max a₂ b₂) with hlt | heq | hgt
    · exact (hmax_not hx₂.1 hx₂.2 hx₁.2 hnot₂.1 hnot₂.2 hlt).elim
    · exact heq
    · exact (hmax_not hx₁.1 hx₁.2 hx₂.2 hnot₁.1 hnot₁.2 hgt).elim

private lemma disjoint_open_curveArc_same_curve {P : Finset (ℝ × ℝ)} {f : C(ℝ, ℝ)}
    {u₁ v₁ u₂ v₂ : {p : ℝ × ℝ // p ∈ P}}
    (he₁ : s(u₁, v₁) ∈ consecCurveEdges P f) (he₂ : s(u₂, v₂) ∈ consecCurveEdges P f)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hu₁ : f u₁.val.1 = u₁.val.2) (hv₁ : f v₁.val.1 = v₁.val.2)
    (hu₂ : f u₂.val.1 = u₂.val.2) (hv₂ : f v₂.val.1 = v₂.val.2) :
    Disjoint
      (curveArc f u₁.val v₁.val hu₁ hv₁ '' Set.Ioo (0 : unitInterval) 1)
      (curveArc f u₂.val v₂.val hu₂ hv₂ '' Set.Ioo (0 : unitInterval) 1) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  obtain ⟨_, _, huv₁, hno₁⟩ := consecCurveEdges_endpoints_mem he₁
  obtain ⟨_, _, huv₂, hno₂⟩ := consecCurveEdges_endpoints_mem he₂
  rcases (mem_curveArc_image_Ioo_iff f hu₁ hv₁ huv₁ z).mp hz₁ with ⟨x₁, h1min, h1max, rfl⟩
  rcases (mem_curveArc_image_Ioo_iff f hu₂ hv₂ huv₂ _).mp hz₂ with ⟨x₂, h2min, h2max, hz_eq⟩
  have hx_eq : x₁ = x₂ := congrArg Prod.fst (toComplex_injective hz_eq)
  subst hx_eq
  obtain ⟨hmin_eq, hmax_eq⟩ := eq_endpoints_of_shared_open_interval ⟨h1min, h1max⟩ ⟨h2min, h2max⟩
    ⟨hno₁ u₂ hu₂, hno₁ v₂ hv₂⟩ ⟨hno₂ u₁ hu₁, hno₂ v₁ hv₁⟩
  have hmk : ∀ {p q : {p : ℝ × ℝ // p ∈ P}}, f p.val.1 = p.val.2 → f q.val.1 = q.val.2 →
      p.val.1 = q.val.1 → p = q := fun hp hq h ↦
    Subtype.ext (Prod.ext h (hp.symm.trans (h ▸ hq)))
  rcases le_total u₁.val.1 v₁.val.1 with h1 | h1 <;>
    rcases le_total u₂.val.1 v₂.val.1 with h2 | h2
  · exact hne (Sym2.eq_iff.mpr (Or.inl
      ⟨hmk hu₁ hu₂ (by simpa [min_eq_left h1, min_eq_left h2] using hmin_eq),
       hmk hv₁ hv₂ (by simpa [max_eq_right h1, max_eq_right h2] using hmax_eq)⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr
      ⟨hmk hu₁ hv₂ (by simpa [min_eq_left h1, min_eq_right h2] using hmin_eq),
       hmk hv₁ hu₂ (by simpa [max_eq_right h1, max_eq_left h2] using hmax_eq)⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr
      ⟨hmk hu₁ hv₂ (by simpa [max_eq_left h1, max_eq_right h2] using hmax_eq),
       hmk hv₁ hu₂ (by simpa [min_eq_right h1, min_eq_left h2] using hmin_eq)⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inl
      ⟨hmk hu₁ hu₂ (by simpa [max_eq_left h1, max_eq_left h2] using hmax_eq),
       hmk hv₁ hv₂ (by simpa [min_eq_right h1, min_eq_right h2] using hmin_eq)⟩))

private lemma isGoodDrawing_curveIncidenceGraph (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ))
    (hF : ∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ ≠ f₂ → Set.Subsingleton {x : ℝ | f₁ x = f₂ x}) :
    (curveIncidenceGraph P F).IsGoodDrawing (fun p ↦ toComplex p.val)
      (fun _ _ h ↦ curveDrawingArc P F h) := by
  have hν : Function.Injective (fun p : {p : ℝ × ℝ // p ∈ P} ↦ toComplex p.val) :=
    toComplex_injective.comp Subtype.val_injective
  refine ⟨hν, fun u v h ↦ curveArc_injective _ _ _
    (consecCurveEdges_endpoints_mem (edgeCurve_consec h)).2.2.1, ?_, ?_, ?_⟩
  · intro u v h; dsimp only; rw [curveDrawingArc_symm, _root_.Path.symm_range]
  · intro u v h w hmem
    set f := edgeCurve P F s(u, v)
    obtain ⟨hu, hv, huv, hno⟩ := consecCurveEdges_endpoints_mem (edgeCurve_consec h)
    rcases (mem_curveArc_image_Ioo_iff f hu hv huv (toComplex w.val)).mp hmem with
      ⟨x, hmin, hmax, hwx⟩
    have hw_eq : w.val = (x, f x) := toComplex_injective hwx
    have hwx1 : w.val.1 = x := congrArg Prod.fst hw_eq
    have hfw : f w.val.1 = w.val.2 := by rw [hwx1]; exact (congrArg Prod.snd hw_eq).symm
    exact hno w hfw ⟨hwx1 ▸ hmin, hwx1 ▸ hmax⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne ⟨w, hw₁, hw₂⟩
    dsimp only
    set f₁ := edgeCurve P F s(u₁, v₁)
    set f₂ := edgeCurve P F s(u₂, v₂)
    obtain ⟨hu₁, hv₁, huv₁, -⟩ := consecCurveEdges_endpoints_mem (edgeCurve_consec h₁)
    obtain ⟨hu₂, hv₂, huv₂, -⟩ := consecCurveEdges_endpoints_mem (edgeCurve_consec h₂)
    by_cases heq_f : f₁ = f₂
    · have he₂ : s(u₂, v₂) ∈ consecCurveEdges P f₁ := heq_f ▸ edgeCurve_consec h₂
      have hu₂' : f₁ u₂.val.1 = u₂.val.2 := heq_f ▸ hu₂
      have hv₂' : f₁ v₂.val.1 = v₂.val.2 := heq_f ▸ hv₂
      rw [curveDrawingArc_eq_curveArc h₂ heq_f.symm hu₂' hv₂']
      exact disjoint_open_curveArc_same_curve (edgeCurve_consec h₁) he₂ hne hu₁ hv₁ hu₂' hv₂'
    · rw [Set.disjoint_left]; intro z hz₁ hz₂
      rcases (mem_curveArc_image_Ioo_iff f₁ hu₁ hv₁ huv₁ z).mp hz₁ with ⟨x₁, h1min, h1max, rfl⟩
      rcases (mem_curveArc_image_Ioo_iff f₂ hu₂ hv₂ huv₂ _).mp hz₂ with ⟨x₂, h2min, h2max, hz_eq⟩
      have hpair : (x₁, f₁ x₁) = (x₂, f₂ x₂) := toComplex_injective hz_eq
      have hx12 : x₁ = x₂ := congrArg Prod.fst hpair
      have hfx : f₁ x₁ = f₂ x₁ := (congrArg Prod.snd hpair).trans (congrArg f₂ hx12.symm)
      have hfw₁ : f₁ w.val.1 = w.val.2 := by
        rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> assumption
      have hfw₂ : f₂ w.val.1 = w.val.2 := by
        rcases Sym2.mem_iff.mp hw₂ with rfl | rfl <;> assumption
      have hxw : x₁ = w.val.1 :=
        hF f₁ (edgeCurve_mem h₁) f₂ (edgeCurve_mem h₂) heq_f hfx (hfw₁.trans hfw₂.symm)
      rw [hxw] at h1min h1max
      rcases le_total u₁.val.1 v₁.val.1 with hle | hle <;>
        rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
      · rw [min_eq_left hle] at h1min; exact lt_irrefl _ h1min
      · rw [max_eq_right hle] at h1max; exact lt_irrefl _ h1max
      · rw [max_eq_left hle] at h1max; exact lt_irrefl _ h1max
      · rw [min_eq_right hle] at h1min; exact lt_irrefl _ h1min

private lemma eq_edges_of_same_crossing_curves {P : Finset (ℝ × ℝ)} {F : Finset C(ℝ, ℝ)}
    (hF : ∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ ≠ f₂ → Set.Subsingleton {x : ℝ | f₁ x = f₂ x})
    {u₁ v₁ r₁ s₁ u₂ v₂ r₂ s₂ : {p : ℝ × ℝ // p ∈ P}}
    (huv₁ : (curveIncidenceGraph P F).Adj u₁ v₁) (hrs₁ : (curveIncidenceGraph P F).Adj r₁ s₁)
    (huv₂ : (curveIncidenceGraph P F).Adj u₂ v₂) (hrs₂ : (curveIncidenceGraph P F).Adj r₂ s₂)
    (hf₁_eq : edgeCurve P F s(u₁, v₁) = edgeCurve P F s(u₂, v₂))
    (hf₂_eq : edgeCurve P F s(r₁, s₁) = edgeCurve P F s(r₂, s₂))
    (hf_ne : edgeCurve P F s(u₁, v₁) ≠ edgeCurve P F s(r₁, s₁))
    {w₁ w₂ : ℂ}
    (hw₁u : w₁ ∈ curveDrawingArc P F huv₁ '' Set.Ioo (0 : unitInterval) 1)
    (hw₁r : w₁ ∈ curveDrawingArc P F hrs₁ '' Set.Ioo (0 : unitInterval) 1)
    (hw₂u : w₂ ∈ curveDrawingArc P F huv₂ '' Set.Ioo (0 : unitInterval) 1)
    (hw₂r : w₂ ∈ curveDrawingArc P F hrs₂ '' Set.Ioo (0 : unitInterval) 1) :
    s(u₁, v₁) = s(u₂, v₂) ∧ s(r₁, s₁) = s(r₂, s₂) := by
  set f₁ := edgeCurve P F s(u₁, v₁)
  set f₂ := edgeCurve P F s(r₁, s₁)
  obtain ⟨hu₁, hv₁, huv₁_ne, -⟩ := consecCurveEdges_endpoints_mem (edgeCurve_consec huv₁)
  obtain ⟨hr₁, hs₁, hrs₁_ne, -⟩ := consecCurveEdges_endpoints_mem (edgeCurve_consec hrs₁)
  obtain ⟨hu₂, hv₂, huv₂_ne, -⟩ := consecCurveEdges_endpoints_mem (edgeCurve_consec huv₂)
  obtain ⟨hr₂, hs₂, hrs₂_ne, -⟩ := consecCurveEdges_endpoints_mem (edgeCurve_consec hrs₂)
  rcases (mem_curveArc_image_Ioo_iff f₁ hu₁ hv₁ huv₁_ne w₁).mp hw₁u with ⟨x₁, _, _, rfl⟩
  rcases (mem_curveArc_image_Ioo_iff f₂ hr₁ hs₁ hrs₁_ne _).mp hw₁r with ⟨y₁, _, _, hw₁_eq⟩
  rcases (mem_curveArc_image_Ioo_iff _ hu₂ hv₂ huv₂_ne w₂).mp hw₂u with ⟨x₂, _, _, rfl⟩
  rcases (mem_curveArc_image_Ioo_iff _ hr₂ hs₂ hrs₂_ne _).mp hw₂r with ⟨y₂, _, _, hw₂_eq⟩
  have hp₁ : (x₁, f₁ x₁) = (y₁, f₂ y₁) := toComplex_injective hw₁_eq
  have hp₂ : (x₂, edgeCurve P F s(u₂, v₂) x₂) = (y₂, edgeCurve P F s(r₂, s₂) y₂) :=
    toComplex_injective hw₂_eq
  have hx₁_eq : x₁ = y₁ := congrArg Prod.fst hp₁
  have hfy₁ : f₁ x₁ = f₂ y₁ := congrArg Prod.snd hp₁
  have hx₂_eq : x₂ = y₂ := congrArg Prod.fst hp₂
  have hfy₂ : edgeCurve P F s(u₂, v₂) x₂ = edgeCurve P F s(r₂, s₂) y₂ := congrArg Prod.snd hp₂
  have hfx₁ : f₁ x₁ = f₂ x₁ := hfy₁.trans (congrArg f₂ hx₁_eq.symm)
  have hfx₂ : f₁ x₂ = f₂ x₂ := by
    calc f₁ x₂ = edgeCurve P F s(u₂, v₂) x₂ := congrArg (fun g : C(ℝ, ℝ) ↦ g x₂) hf₁_eq
      _ = edgeCurve P F s(r₂, s₂) y₂ := hfy₂
      _ = f₂ y₂ := congrArg (fun g : C(ℝ, ℝ) ↦ g y₂) hf₂_eq.symm
      _ = f₂ x₂ := congrArg f₂ hx₂_eq.symm
  have hx12 : x₁ = x₂ :=
    hF f₁ (edgeCurve_mem huv₁) f₂ (edgeCurve_mem hrs₁) hf_ne hfx₁ hfx₂
  have hw_eq : toComplex (x₂, edgeCurve P F s(u₂, v₂) x₂) = toComplex (x₁, f₁ x₁) := by
    rw [hx12, ← hf₁_eq]
  have hu₂' : f₁ u₂.val.1 = u₂.val.2 := hf₁_eq ▸ hu₂
  have hv₂' : f₁ v₂.val.1 = v₂.val.2 := hf₁_eq ▸ hv₂
  have hr₂' : f₂ r₂.val.1 = r₂.val.2 := hf₂_eq ▸ hr₂
  have hs₂' : f₂ s₂.val.1 = s₂.val.2 := hf₂_eq ▸ hs₂
  have harch_u₂ : curveDrawingArc P F huv₂ = curveArc f₁ u₂.val v₂.val hu₂' hv₂' :=
    curveDrawingArc_eq_curveArc huv₂ hf₁_eq.symm hu₂' hv₂'
  have harch_r₂ : curveDrawingArc P F hrs₂ = curveArc f₂ r₂.val s₂.val hr₂' hs₂' :=
    curveDrawingArc_eq_curveArc hrs₂ hf₂_eq.symm hr₂' hs₂'
  have he_u₂ : s(u₂, v₂) ∈ consecCurveEdges P f₁ := by
    rw [hf₁_eq]; exact edgeCurve_consec huv₂
  have he_r₂ : s(r₂, s₂) ∈ consecCurveEdges P f₂ := by
    rw [hf₂_eq]; exact edgeCurve_consec hrs₂
  refine ⟨?_, ?_⟩
  · by_contra hne_e
    have hw₂u' : toComplex (x₁, f₁ x₁) ∈
        curveArc f₁ u₂.val v₂.val hu₂' hv₂' '' Set.Ioo (0 : unitInterval) 1 := by
      rw [← hw_eq, ← harch_u₂]; exact hw₂u
    exact Set.disjoint_left.mp (disjoint_open_curveArc_same_curve
      (edgeCurve_consec huv₁) he_u₂ hne_e hu₁ hv₁ hu₂' hv₂')
      hw₁u hw₂u'
  · by_contra hne_e
    have hw₂r' : toComplex (x₁, f₁ x₁) ∈
        curveArc f₂ r₂.val s₂.val hr₂' hs₂' '' Set.Ioo (0 : unitInterval) 1 := by
      rw [← hw_eq, ← harch_r₂]; exact hw₂r
    exact Set.disjoint_left.mp (disjoint_open_curveArc_same_curve
      (edgeCurve_consec hrs₁) he_r₂ hne_e hr₁ hs₁ hr₂' hs₂')
      hw₁r hw₂r'

private lemma two_mul_card_sym2_offDiag_le {α : Type*} (S : Finset α) :
    2 * (by classical exact ((S.offDiag).image fun p ↦ s(p.1, p.2)).card) ≤ S.card ^ 2 := by
  classical
  let target : Finset (Sym2 α) := (S.offDiag).image fun p ↦ s(p.1, p.2)
  have hfib : ∑ e ∈ target, (S.offDiag.filter fun p ↦ s(p.1, p.2) = e).card =
      S.offDiag.card :=
    (Finset.sum_card_fiberwise_eq_card_filter _ _ _).trans (by
      rw [Finset.filter_true_of_mem]
      intro p hp; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hle : 2 * target.card ≤ S.offDiag.card := by
    rw [← hfib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he ↦ ?_
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp he
    have hne : a ≠ b := (Finset.mem_offDiag.mp hp).2.2
    have hsub : ({(a, b), (b, a)} : Finset _) ⊆
        S.offDiag.filter fun p ↦ s(p.1, p.2) = s(a, b) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hp, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨(Finset.mem_offDiag.mp hp).2.1, (Finset.mem_offDiag.mp hp).1, hne.symm⟩,
          Sym2.eq_swap⟩
    have hpair : ({(a, b), (b, a)} : Finset _).card = 2 :=
      Finset.card_pair (fun h ↦ hne (congrArg Prod.fst h))
    calc 2 = ({(a, b), (b, a)} : Finset _).card := hpair.symm
      _ ≤ (S.offDiag.filter fun p ↦ s(p.1, p.2) = s(a, b)).card := Finset.card_le_card hsub
  have hoff : S.offDiag.card ≤ S.card ^ 2 := by
    rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
  exact hle.trans hoff

private lemma pairCrossingCount_curveIncidenceGraph_le
    (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ))
    (hF : ∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ ≠ f₂ → Set.Subsingleton {x : ℝ | f₁ x = f₂ x}) :
    2 * (curveIncidenceGraph P F).pairCrossingCount (fun p ↦ toComplex p.val)
      (fun _ _ h ↦ curveDrawingArc P F h) ≤ F.card ^ 2 := by
  classical
  set G := curveIncidenceGraph P F
  set ν : {p : ℝ × ℝ // p ∈ P} → ℂ := fun p ↦ toComplex p.val
  set γ : ∀ ⦃u v : {p : ℝ × ℝ // p ∈ P}⦄, G.Adj u v → _root_.Path (ν u) (ν v) :=
    fun _ _ h ↦ curveDrawingArc P F h
  set C : Set (Sym2 (Sym2 {p : ℝ × ℝ // p ∈ P})) := {q | G.EdgePairCrosses ν γ q}
  set target : Finset (Sym2 C(ℝ, ℝ)) := (F.offDiag).image fun p ↦ s(p.1, p.2)
  have hdisj_same : ∀ {u₁ v₁ u₂ v₂ : {p : ℝ × ℝ // p ∈ P}}
      (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      edgeCurve P F s(u₁, v₁) = edgeCurve P F s(u₂, v₂) → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (γ h₁ '' Set.Ioo (0 : unitInterval) 1)
        (γ h₂ '' Set.Ioo (0 : unitInterval) 1) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ heq hne
    obtain ⟨hu₁, hv₁, _, _⟩ := consecCurveEdges_endpoints_mem (edgeCurve_consec h₁)
    obtain ⟨hu₂, hv₂, _, _⟩ := consecCurveEdges_endpoints_mem (edgeCurve_consec h₂)
    have hu₂' : edgeCurve P F s(u₁, v₁) u₂.val.1 = u₂.val.2 := heq ▸ hu₂
    have hv₂' : edgeCurve P F s(u₁, v₁) v₂.val.1 = v₂.val.2 := heq ▸ hv₂
    have harch : γ h₂ = curveArc (edgeCurve P F s(u₁, v₁)) u₂.val v₂.val hu₂' hv₂' :=
      curveDrawingArc_eq_curveArc h₂ heq.symm hu₂' hv₂'
    rw [harch]
    exact disjoint_open_curveArc_same_curve
      (edgeCurve_consec h₁) (heq.symm ▸ edgeCurve_consec h₂) hne hu₁ hv₁ hu₂' hv₂'
  have hmap_mem : ∀ q ∈ C, Sym2.map (edgeCurve P F) q ∈ (target : Set (Sym2 C(ℝ, ℝ))) := by
    rintro q ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, z, hz₁, hz₂⟩
    have hf₁_mem : edgeCurve P F s(u₁, v₁) ∈ F := edgeCurve_mem h₁
    have hf_ne : edgeCurve P F s(u₁, v₁) ≠ edgeCurve P F s(u₂, v₂) := fun heq ↦
      Set.disjoint_left.mp (hdisj_same h₁ h₂ heq hne) hz₁ hz₂
    simp only [target, Finset.mem_coe, Finset.mem_image, Finset.mem_offDiag, Sym2.map_mk]
    exact ⟨(edgeCurve P F s(u₁, v₁), edgeCurve P F s(u₂, v₂)),
      ⟨hf₁_mem, edgeCurve_mem h₂, hf_ne⟩, rfl⟩
  have hmap_inj : Set.InjOn (Sym2.map (edgeCurve P F)) C := by
    rintro _ ⟨a₁, b₁, c₁, d₁, hab₁, hcd₁, rfl, hne₁, z₁, hz₁a, hz₁c⟩
      _ ⟨a₂, b₂, c₂, d₂, hab₂, hcd₂, rfl, hne₂, z₂, hz₂a, hz₂c⟩ heq
    have hne_f₁ : edgeCurve P F s(a₁, b₁) ≠ edgeCurve P F s(c₁, d₁) := fun h ↦
      Set.disjoint_left.mp (hdisj_same hab₁ hcd₁ h hne₁) hz₁a hz₁c
    simp only [Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨he₁, he₂⟩ :=
        eq_edges_of_same_crossing_curves hF hab₁ hcd₁ hab₂ hcd₂ h1 h2 hne_f₁
          hz₁a hz₁c hz₂a hz₂c
      rw [he₁, he₂]
    · obtain ⟨he₁, he₂⟩ :=
        eq_edges_of_same_crossing_curves hF hab₁ hcd₁ hcd₂ hab₂ h1 h2 hne_f₁
          hz₁a hz₁c hz₂c hz₂a
      rw [he₁, he₂, Sym2.eq_swap]
  have hC_le : C.ncard ≤ target.card := by
    rw [← Set.ncard_coe_finset, ← hmap_inj.ncard_image]
    exact Set.ncard_le_ncard (Set.image_subset_iff.mpr hmap_mem) (Finset.finite_toSet target)
  have htarget_card : 2 * target.card ≤ F.card ^ 2 := two_mul_card_sym2_offDiag_le F
  rw [SimpleGraph.pairCrossingCount_def]
  change 2 * C.ncard ≤ F.card ^ 2
  omega

/-- **Szemerédi–Trotter Theorem for 1-Intersecting Continuous Curve Families** (in Lean with
standard axioms, via Székely's Crossing Lemma proof): for any finite planar point set
`P : Finset (ℝ × ℝ)` and finite family `F : Finset C(ℝ, ℝ)` of continuous functions any two
distinct members of which agree at most at one real number,
$$I(P, F) \le 4 |P|^{2/3} |F|^{2/3} + 4 |P| + |F|.$$ -/
theorem pointCurveIncidences_le_szemerediTrotter
    (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ))
    (hF : ∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ ≠ f₂ → Set.Subsingleton {x : ℝ | f₁ x = f₂ x}) :
    (pointCurveIncidences P F : ℝ) ≤
      4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (F.card : ℝ) ^ (2 / 3 : ℝ) +
        4 * (P.card : ℝ) + (F.card : ℝ) := by
  set G := curveIncidenceGraph P F
  have hV : Nat.card {p : ℝ × ℝ // p ∈ P} = P.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hI_le : pointCurveIncidences P F ≤ G.edgeSet.ncard + F.card :=
    ncard_edgeSet_curveIncidenceGraph P F hF
  by_cases hsparse : G.edgeSet.ncard < 4 * P.card
  · have hreal : (pointCurveIncidences P F : ℝ) ≤ 4 * (P.card : ℝ) + (F.card : ℝ) := by
      exact_mod_cast (show pointCurveIncidences P F ≤ 4 * P.card + F.card by omega)
    have hnonneg : 0 ≤ 4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (F.card : ℝ) ^ (2 / 3 : ℝ) := by
      positivity
    linarith
  · push Not at hsparse
    have hcross_lemma : G.edgeSet.ncard ^ 3 ≤ 64 * G.pairCrossingNumber * P.card ^ 2 := by
      rw [← hV]
      exact SimpleGraph.ncard_edgeSet_pow_three_le_pairCrossingNumber G (hV.symm ▸ hsparse)
    have hcr_le : 2 * G.pairCrossingNumber ≤ F.card ^ 2 :=
      (Nat.mul_le_mul_left 2 (isGoodDrawing_curveIncidenceGraph P F hF).pairCrossingNumber_le).trans
        (pairCrossingCount_curveIncidenceGraph_le P F hF)
    have hcube_nat : G.edgeSet.ncard ^ 3 ≤ 32 * F.card ^ 2 * P.card ^ 2 := by
      have h2 : 2 * G.edgeSet.ncard ^ 3 ≤ 2 * (32 * F.card ^ 2 * P.card ^ 2) := by
        calc 2 * G.edgeSet.ncard ^ 3
            ≤ 2 * (64 * G.pairCrossingNumber * P.card ^ 2) := Nat.mul_le_mul_left 2 hcross_lemma
          _ = 64 * (2 * G.pairCrossingNumber) * P.card ^ 2 := by ring
          _ ≤ 64 * F.card ^ 2 * P.card ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hcr_le)
          _ = 2 * (32 * F.card ^ 2 * P.card ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by decide)
    have hcube_real : (G.edgeSet.ncard : ℝ) ^ 3 ≤
        (4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (F.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
      have h32 : (G.edgeSet.ncard : ℝ) ^ 3 ≤ 32 * (F.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2 := by
        exact_mod_cast hcube_nat
      have hrhs : (4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (F.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
          64 * (P.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 := by
        have hP : ((P.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (P.card : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have hF' : ((F.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (F.card : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        rw [mul_pow, mul_pow, hP, hF']; norm_num
      rw [hrhs]; nlinarith [sq_nonneg (P.card : ℝ), sq_nonneg (F.card : ℝ)]
    have hE_le : (G.edgeSet.ncard : ℝ) ≤
        4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (F.card : ℝ) ^ (2 / 3 : ℝ) := by
      by_contra hgt; push Not at hgt
      have : (4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (F.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 <
          (G.edgeSet.ncard : ℝ) ^ 3 := pow_lt_pow_left₀ hgt (by positivity) (by decide)
      linarith
    have hI_real : (pointCurveIncidences P F : ℝ) ≤ (G.edgeSet.ncard : ℝ) + (F.card : ℝ) := by
      exact_mod_cast hI_le
    linarith [show (0 : ℝ) ≤ 4 * (P.card : ℝ) by positivity]

end CurveSzemerediTrotter

/-! ### 3. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Nontrivial witness for `pointCurveIncidences_le_szemerediTrotter`: two distinct planar points
`{(0, 0), (1, 1)}` and two distinct nonlinear continuous curves `x ↦ x ^ 2` and `x ↦ x ^ 2 + x`
meeting only at `x = 0`, realizing `pointCurveIncidences P F = 3`. -/
theorem exists_pointCurveIncidences_witness :
    ∃ (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ)),
      P.card = 2 ∧ F.card = 2 ∧
        (∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ ≠ f₂ → Set.Subsingleton {x : ℝ | f₁ x = f₂ x}) ∧
        pointCurveIncidences P F = 3 := by
  classical
  let p₁ : ℝ × ℝ := (0, 0)
  let p₂ : ℝ × ℝ := (1, 1)
  have hp_ne : p₁ ≠ p₂ := fun h ↦ by
    have : (0 : ℝ) = 1 := congrArg Prod.fst h
    norm_num at this
  let f₁ : C(ℝ, ℝ) := ⟨fun x ↦ x ^ 2, by fun_prop⟩
  let f₂ : C(ℝ, ℝ) := ⟨fun x ↦ x ^ 2 + x, by fun_prop⟩
  have hf_ne : f₁ ≠ f₂ := fun h ↦ by
    have : f₁ 1 = f₂ 1 := congrArg (fun f : C(ℝ, ℝ) ↦ f 1) h
    simp [f₁, f₂] at this
  have hsub12 : Set.Subsingleton {x : ℝ | f₁ x = f₂ x} := by
    intro x hx y hy
    simp only [Set.mem_ofPred_eq, f₁, f₂, ContinuousMap.coe_mk] at hx hy
    have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    exact hx0.trans hy0.symm
  refine ⟨{p₁, p₂}, {f₁, f₂}, Finset.card_pair hp_ne, Finset.card_pair hf_ne, ?_, ?_⟩
  · intro g₁ hg₁ g₂ hg₂ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg₁ hg₂
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · exact (hne rfl).elim
    · exact hsub12
    · exact fun x hx y hy ↦ hsub12 hx.symm hy.symm
    · exact (hne rfl).elim
  · rw [pointCurveIncidences_eq_sum_curves, Finset.sum_pair hf_ne]
    have h1 : ({p₁, p₂} : Finset (ℝ × ℝ)).filter (fun p ↦ f₁ p.1 = p.2) = {p₁, p₂} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> simp [f₁, p₁, p₂]
    have h2 : ({p₁, p₂} : Finset (ℝ × ℝ)).filter (fun p ↦ f₂ p.1 = p.2) = {p₁} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun h ↦ ⟨Or.inl h, by simp [h, f₂, p₁]⟩⟩
      rintro ⟨rfl | rfl, hp⟩
      · rfl
      · simp [f₂, p₂] at hp
    rw [h1, h2, Finset.card_pair hp_ne, Finset.card_singleton]

/-- Hypothesis-sharpness witness showing that the 1-intersection hypothesis `Set.Subsingleton`
cannot be omitted from `pointCurveIncidences_le_szemerediTrotter`: `27` points on the horizontal
axis and `27` distinct polynomial curves vanishing at all `27` points achieve `729` incidences,
strictly exceeding `4 * 27 ^ (2/3) * 27 ^ (2/3) + 4 * 27 + 27 = 459`. -/
theorem exists_curve_counterexample_without_subsingleton :
    ∃ (P : Finset (ℝ × ℝ)) (F : Finset C(ℝ, ℝ)),
      0 < P.card ∧ 0 < F.card ∧
        ¬ (∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ ≠ f₂ → Set.Subsingleton {x : ℝ | f₁ x = f₂ x}) ∧
        pointCurveIncidences P F = P.card * F.card ∧
        4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (F.card : ℝ) ^ (2 / 3 : ℝ) +
          4 * (P.card : ℝ) + (F.card : ℝ) < (pointCurveIncidences P F : ℝ) := by
  classical
  let mkPt : ℕ → ℝ × ℝ := fun i ↦ ((i : ℝ), (0 : ℝ))
  obtain ⟨g, hg_eq⟩ : ∃ g : ℝ → ℝ, g = fun x ↦ ∏ i ∈ Finset.range 27, (x - (i : ℝ)) := ⟨_, rfl⟩
  have hg_cont : Continuous g := by rw [hg_eq]; fun_prop
  let mkCurve : ℕ → C(ℝ, ℝ) := fun k ↦
    ⟨fun x ↦ (k : ℝ) * g x, continuous_const.mul hg_cont⟩
  obtain ⟨P, hP_eq⟩ : ∃ P : Finset (ℝ × ℝ), P = (Finset.range 27).image mkPt := ⟨_, rfl⟩
  obtain ⟨F, hF_eq⟩ : ∃ F : Finset C(ℝ, ℝ), F = (Finset.range 27).image mkCurve := ⟨_, rfl⟩
  have hP_inj : Set.InjOn mkPt (Finset.range 27 : Set ℕ) := by
    intro i _ j _ hij
    exact Nat.cast_injective (congrArg Prod.fst hij)
  have hP_card : P.card = 27 := by
    rw [hP_eq, Finset.card_image_of_injOn hP_inj, Finset.card_range]
  have hg_neg_one : g (-1) ≠ 0 := by
    rw [hg_eq]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hmk_apply : ∀ k : ℕ, ∀ x : ℝ, mkCurve k x = (k : ℝ) * g x := fun _ _ ↦ rfl
  have hF_inj : Set.InjOn mkCurve (Finset.range 27 : Set ℕ) := by
    intro k₁ _ k₂ _ hk
    have hval : mkCurve k₁ (-1) = mkCurve k₂ (-1) :=
      congrArg (fun f : C(ℝ, ℝ) ↦ f (-1)) hk
    rw [hmk_apply, hmk_apply] at hval
    exact Nat.cast_injective (mul_right_cancel₀ hg_neg_one hval)
  have hF_card : F.card = 27 := by
    rw [hF_eq, Finset.card_image_of_injOn hF_inj, Finset.card_range]
  have hinc_all : ∀ p ∈ P, ∀ f ∈ F, f p.1 = p.2 := by
    intro p hp f hf
    rw [hP_eq] at hp
    rw [hF_eq] at hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
    have hg0 : g (i : ℝ) = 0 := by
      rw [hg_eq]
      exact Finset.prod_eq_zero hi (sub_self (i : ℝ))
    change mkCurve k (i : ℝ) = (0 : ℝ)
    rw [hmk_apply, hg0, mul_zero]
  have hfilt : (P ×ˢ F).filter (fun pf ↦ pf.2 pf.1.1 = pf.1.2) = P ×ˢ F :=
    Finset.filter_true_of_mem fun pf hpf ↦
      hinc_all pf.1 (Finset.mem_product.mp hpf).1 pf.2 (Finset.mem_product.mp hpf).2
  have hinc_card : pointCurveIncidences P F = P.card * F.card := by
    rw [pointCurveIncidences_def, hfilt, Finset.card_product]
  have hnot_sub :
      ¬ (∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ ≠ f₂ → Set.Subsingleton {x : ℝ | f₁ x = f₂ x}) := by
    intro hsub
    have h0_mem : 0 ∈ Finset.range 27 := Finset.mem_range.mpr (by decide)
    have h1_mem : 1 ∈ Finset.range 27 := Finset.mem_range.mpr (by decide)
    have hf0 : mkCurve 0 ∈ F := hF_eq ▸ Finset.mem_image_of_mem mkCurve h0_mem
    have hf1 : mkCurve 1 ∈ F := hF_eq ▸ Finset.mem_image_of_mem mkCurve h1_mem
    have hne : mkCurve 0 ≠ mkCurve 1 := fun h ↦ by
      have : (0 : ℕ) = 1 := hF_inj h0_mem h1_mem h
      omega
    have hp0 : mkPt 0 ∈ P := hP_eq ▸ Finset.mem_image_of_mem mkPt h0_mem
    have hp1 : mkPt 1 ∈ P := hP_eq ▸ Finset.mem_image_of_mem mkPt h1_mem
    have h00 : mkCurve 0 (0 : ℝ) = mkCurve 1 (0 : ℝ) := by
      have h := (hinc_all (mkPt 0) hp0 (mkCurve 0) hf0).trans
        (hinc_all (mkPt 0) hp0 (mkCurve 1) hf1).symm
      rwa [show (mkPt 0).1 = (0 : ℝ) from Nat.cast_zero] at h
    have h11 : mkCurve 0 (1 : ℝ) = mkCurve 1 (1 : ℝ) := by
      have h := (hinc_all (mkPt 1) hp1 (mkCurve 0) hf0).trans
        (hinc_all (mkPt 1) hp1 (mkCurve 1) hf1).symm
      rwa [show (mkPt 1).1 = (1 : ℝ) from Nat.cast_one] at h
    have h01 : (0 : ℝ) = 1 := hsub (mkCurve 0) hf0 (mkCurve 1) hf1 hne h00 h11
    norm_num at h01
  refine ⟨P, F, by omega, by omega, hnot_sub, hinc_card, ?_⟩
  rw [hinc_card, hP_card, hF_card]
  have h27 : ((27 : ℕ) : ℝ) ^ (2 / 3 : ℝ) = 9 := by
    have hpow : ((27 : ℕ) : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h27]
  norm_num

end Witnesses

end ContinuousMap

/-! ### 4. Strict Convexity and 1-Intersecting Curve Families -/

namespace StrictConvexOn

/-- If `f : ℝ → ℝ` is strictly convex on `ℝ` and `u₁ < u₂`, then `x ↦ f (x - u₁) - f (x - u₂)`
is strictly monotone. -/
theorem strictMono_sub_translate {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {u₁ u₂ : ℝ} (hu : u₁ < u₂) :
    StrictMono fun x : ℝ ↦ f (x - u₁) - f (x - u₂) := by
  intro x₁ x₂ hx
  set a := x₁ - u₂
  set b := x₁ - u₁
  set c := x₂ - u₂
  set d := x₂ - u₁
  have hab : a < b := by linarith
  have hcd : c < d := by linarith
  have hac : a < c := by linarith
  have hbd : b < d := by linarith
  have had : a < d := lt_trans hab hbd
  have h1 : (f b - f a) / (b - a) < (f d - f a) / (d - a) :=
    hf.secant_strict_mono (Set.mem_univ a) (Set.mem_univ b) (Set.mem_univ d)
      hab.ne' had.ne' hbd
  have h2 : (f a - f d) / (a - d) < (f c - f d) / (c - d) :=
    hf.secant_strict_mono (Set.mem_univ d) (Set.mem_univ a) (Set.mem_univ c)
      had.ne hcd.ne hac
  have h2' : (f d - f a) / (d - a) < (f d - f c) / (d - c) := by
    have ha_eq : (f a - f d) / (a - d) = (f d - f a) / (d - a) := by
      rw [← neg_div_neg_eq]; ring_nf
    have hc_eq : (f c - f d) / (c - d) = (f d - f c) / (d - c) := by
      rw [← neg_div_neg_eq]; ring_nf
    linarith
  have hslope : (f b - f a) / (b - a) < (f d - f c) / (d - c) := lt_trans h1 h2'
  have hden_eq : d - c = b - a := by ring
  have hden_pos : 0 < b - a := sub_pos.mpr hab
  rw [hden_eq] at hslope
  exact (div_lt_div_iff_of_pos_right hden_pos).mp hslope

/-- If `f : ℝ → ℝ` is strictly convex on `ℝ` and `u₁ ≠ u₂`, then any two horizontal translates
`x ↦ f (x - u₁)` and `x ↦ f (x - u₂) + c` agree at most at one point. -/
theorem subsingleton_eq_translate {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {u₁ u₂ : ℝ} (hu : u₁ ≠ u₂) (c : ℝ) :
    Set.Subsingleton {x : ℝ | f (x - u₁) - f (x - u₂) = c} := by
  intro x₁ hx₁ x₂ hx₂
  simp only [Set.mem_ofPred_eq] at hx₁ hx₂
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · exact (hf.strictMono_sub_translate hlt).injective (hx₁.trans hx₂.symm)
  · have hneg : f (x₁ - u₂) - f (x₁ - u₁) = f (x₂ - u₂) - f (x₂ - u₁) := by linarith
    exact (hf.strictMono_sub_translate hgt).injective hneg

/-- The inverse of a strictly convex order automorphism `e : ℝ ≃o ℝ` is strictly concave on
`ℝ`. -/
theorem strictConcaveOn_orderIso_symm (e : ℝ ≃o ℝ) (he : StrictConvexOn ℝ Set.univ e) :
    StrictConcaveOn ℝ Set.univ e.symm :=
  e.strictConcaveOn_symm he

/-- If `e : ℝ ≃o ℝ` is strictly convex on `ℝ`, `C : ℝ`, and `a₁ < a₂`, then the difference
`x ↦ e.symm (C - e (x - a₁)) - e.symm (C - e (x - a₂))` is strictly antitone. -/
theorem strictAnti_orderIso_symm_sub (e : ℝ ≃o ℝ) (he : StrictConvexOn ℝ Set.univ e)
    (C : ℝ) {a₁ a₂ : ℝ} (ha : a₁ < a₂) :
    StrictAnti fun x : ℝ ↦ e.symm (C - e (x - a₁)) - e.symm (C - e (x - a₂)) := by
  intro x₁ x₂ hx
  set a' := C - e (x₂ - a₁)
  set b' := C - e (x₂ - a₂)
  set c' := C - e (x₁ - a₁)
  set d' := C - e (x₁ - a₂)
  have hab' : a' < b' := sub_lt_sub_left (e.strictMono (by linarith)) C
  have hcd' : c' < d' := sub_lt_sub_left (e.strictMono (by linarith)) C
  have hac' : a' < c' := sub_lt_sub_left (e.strictMono (by linarith)) C
  have hbd' : b' < d' := sub_lt_sub_left (e.strictMono (by linarith)) C
  have had' : a' < d' := lt_trans hab' hbd'
  have hconc : StrictConcaveOn ℝ Set.univ e.symm := he.strictConcaveOn_orderIso_symm e
  have h1 : (e.symm d' - e.symm a') / (d' - a') < (e.symm b' - e.symm a') / (b' - a') :=
    hconc.secant_strict_mono (Set.mem_univ a') (Set.mem_univ b') (Set.mem_univ d')
      hab'.ne' had'.ne' hbd'
  have h2 : (e.symm c' - e.symm d') / (c' - d') < (e.symm a' - e.symm d') / (a' - d') :=
    hconc.secant_strict_mono (Set.mem_univ d') (Set.mem_univ a') (Set.mem_univ c')
      had'.ne hcd'.ne hac'
  have h2' : (e.symm d' - e.symm c') / (d' - c') < (e.symm d' - e.symm a') / (d' - a') := by
    have hc_eq : (e.symm c' - e.symm d') / (c' - d') =
        (e.symm d' - e.symm c') / (d' - c') := by
      rw [← neg_div_neg_eq]; ring_nf
    have ha_eq : (e.symm a' - e.symm d') / (a' - d') =
        (e.symm d' - e.symm a') / (d' - a') := by
      rw [← neg_div_neg_eq]; ring_nf
    linarith
  have hslope : (e.symm d' - e.symm c') / (d' - c') <
      (e.symm b' - e.symm a') / (b' - a') := lt_trans h2' h1
  have hgap_lt : d' - c' < b' - a' := by
    have hmono := he.strictMono_sub_translate ha hx
    dsimp only at hmono
    dsimp only [a', b', c', d']
    linarith
  have hdc_pos : 0 < d' - c' := sub_pos.mpr hcd'
  have hba_pos : 0 < b' - a' := lt_trans hdc_pos hgap_lt
  have hnum_pos : 0 < e.symm d' - e.symm c' := sub_pos.mpr (e.symm.strictMono hcd')
  have hdiv_lt : (e.symm d' - e.symm c') / (b' - a') <
      (e.symm d' - e.symm c') / (d' - c') :=
    div_lt_div_of_pos_left hnum_pos hdc_pos hgap_lt
  have hsame_den : (e.symm d' - e.symm c') / (b' - a') <
      (e.symm b' - e.symm a') / (b' - a') := lt_trans hdiv_lt hslope
  have hnum_lt : e.symm d' - e.symm c' < e.symm b' - e.symm a' :=
    (div_lt_div_iff_of_pos_right hba_pos).mp hsame_den
  dsimp only
  linarith

/-- For a strictly convex order automorphism `e : ℝ ≃o ℝ` and constant `C : ℝ`, distinct
parameter pairs `(a₁, b₁) ≠ (a₂, b₂)` yield 1-intersecting curves
`x ↦ bᵢ + e.symm (C - e (x - aᵢ))`. -/
theorem subsingleton_add_orderIso_symm_eq (e : ℝ ≃o ℝ) (he : StrictConvexOn ℝ Set.univ e)
    (C : ℝ) {a₁ b₁ a₂ b₂ : ℝ} (hab : (a₁, b₁) ≠ (a₂, b₂)) :
    Set.Subsingleton {x : ℝ | b₁ + e.symm (C - e (x - a₁)) = b₂ + e.symm (C - e (x - a₂))} := by
  intro x₁ hx₁ x₂ hx₂
  simp only [Set.mem_ofPred_eq] at hx₁ hx₂
  by_cases ha_eq : a₁ = a₂
  · subst ha_eq
    have hb_ne : b₁ ≠ b₂ := fun hb ↦ hab (Prod.ext rfl hb)
    exact (hb_ne (by linarith)).elim
  · rcases lt_or_gt_of_ne ha_eq with hlt | hgt
    · have h1 : e.symm (C - e (x₁ - a₁)) - e.symm (C - e (x₁ - a₂)) = b₂ - b₁ := by linarith
      have h2 : e.symm (C - e (x₂ - a₁)) - e.symm (C - e (x₂ - a₂)) = b₂ - b₁ := by linarith
      exact (he.strictAnti_orderIso_symm_sub e C hlt).injective (h1.trans h2.symm)
    · have h1 : e.symm (C - e (x₁ - a₂)) - e.symm (C - e (x₁ - a₁)) = b₁ - b₂ := by linarith
      have h2 : e.symm (C - e (x₂ - a₂)) - e.symm (C - e (x₂ - a₁)) = b₁ - b₂ := by linarith
      exact (he.strictAnti_orderIso_symm_sub e C hgt).injective (h1.trans h2.symm)

end StrictConvexOn
