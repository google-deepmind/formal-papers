module

public import PaperLib.GroupTheory.Braid.HurwitzAction.Orbit
public import TauCeti.GroupTheory.Perm.Coxeter

import PaperLib.Combinatorics.CoxeterPoset.ChamberInterval
import PaperLib.GroupTheory.Coxeter.ReflectionSubgroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.GroupTheory.Coxeter.Dihedral
import TauCeti.GroupTheory.Coxeter.Restriction
import TauCeti.GroupTheory.Coxeter.StrongExchange

/-!
# Transitive Hurwitz Action on Reflection Factorizations of Parabolic Coxeter Elements

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
an arbitrary type `B`. A *parabolic Coxeter element* is a product `cs.wordProd l` where
`l : List B` has pairwise distinct letters (`l.Nodup`). This module proves the
Baumeister–Dyer–Stump–Wegener / Igusa–Schiffler transitivity theorem: the Hurwitz action of
`TauCeti.BraidGroup l.length` on `l.length`-tuples of reflections multiplying to `cs.wordProd l`
is transitive, and every such tuple is Hurwitz equivalent to `fun i ↦ cs.simple (l.get i)`.

## Main declarations

* `CoxeterSystem.isReduced_of_nodup`: every duplicate-free word in `B` is reduced.
* `CoxeterSystem.exists_mul_mul_length_lt_of_isReflection_ne`: Dyer's two-reflection length-drop
  lemma for distinct right reflection inversions `a ≠ b` of `x`.
* `CoxeterSystem.length_le_of_monodromyProd_eq_wordProd`: any reflection factorization of a
  parabolic Coxeter element `cs.wordProd l` (`l.Nodup`) has length at least `l.length`.
* `CoxeterSystem.hurwitzEquiv_simple_of_monodromyProd_eq_wordProd`: every `l.length`-tuple of
  reflections multiplying to `cs.wordProd l` (`l.Nodup`) is Hurwitz equivalent to
  `fun i ↦ cs.simple (l.get i)`.
* `CoxeterSystem.hurwitzEquiv_of_monodromyProd_eq_wordProd`: Hurwitz transitivity on the set of
  `l.length`-tuples of reflections multiplying to `cs.wordProd l` (`l.Nodup`).
* `CoxeterSystem.exists_mul_mul_length_lt_permThree`,
  `CoxeterSystem.hurwitzEquiv_permThree_coxeter`, and
  `CoxeterSystem.hurwitzEquiv_permFour_parabolic`: nontrivial witnesses on
  `TauCeti.permCoxeterSystem 3` and `TauCeti.permCoxeterSystem 4`.
-/

public section

namespace CoxeterSystem

open PaperLib.GroupTheory.Braid

/-! ### Duplicate-free words and reducedness -/

section NodupReduced

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every word `l : List B` with pairwise distinct letters is reduced in `cs`. -/
theorem isReduced_of_nodup {l : List B} (hl : l.Nodup) : cs.IsReduced l := by
  induction l with
  | nil => simp [IsReduced]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hnot : ¬ cs.IsLeftDescent (cs.wordProd l) a := fun hd ↦ hl.1 <| by
      have hmem : cs.simple a ∈ cs.parabolic {x | x ∈ l} :=
        cs.simple_mem_parabolic_of_isLeftDescent (cs.wordProd_mem_parabolic fun _ hj ↦ hj) hd
      exact (cs.simple_mem_parabolic_iff.mp hmem)
    exact cs.isReduced_cons_of_not_isLeftDescent hnot (ih hl.2) rfl

end NodupReduced

/-! ### Dyer's two-reflection length-drop lemma -/

section DyerTwoReflection

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma posRoot_mem_span_pair_of_mem_closure {a b t : W} (ha : cs.IsReflection a)
    (hb : cs.IsReflection b) (ht : cs.IsReflection t)
    (htH : t ∈ Subgroup.closure ({a, b} : Set W)) :
    (cs.reflectionOfPosRoot.symm ⟨t, ht⟩).val ∈
      Submodule.span ℝ ({(cs.reflectionOfPosRoot.symm ⟨a, ha⟩).val,
        (cs.reflectionOfPosRoot.symm ⟨b, hb⟩).val} : Set (B →₀ ℝ)) := by
  set αa := cs.reflectionOfPosRoot.symm ⟨a, ha⟩
  set αb := cs.reflectionOfPosRoot.symm ⟨b, hb⟩
  set U : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ ({αa.val, αb.val} : Set (B →₀ ℝ))
  have hrefl_act {r : W} (hr : cs.IsReflection r) (x : B →₀ ℝ) :
      cs.geometricRepresentation r x =
        x - (2 * M.geometricForm (cs.reflectionOfPosRoot.symm ⟨r, hr⟩).val x) •
          (cs.reflectionOfPosRoot.symm ⟨r, hr⟩).val := by
    have hcoe : (cs.reflectionOfPosRoot (cs.reflectionOfPosRoot.symm ⟨r, hr⟩) : W) = r :=
      congrArg Subtype.val (cs.reflectionOfPosRoot.apply_symm_apply ⟨r, hr⟩)
    simpa only [hcoe] using cs.geometricRepresentation_reflectionOfPosRoot_apply
      (cs.reflectionOfPosRoot.symm ⟨r, hr⟩) x
  have hgen {r : W} (hr : cs.IsReflection r) (hrU : (cs.reflectionOfPosRoot.symm ⟨r, hr⟩).val ∈ U) :
      (∀ v ∈ U, cs.geometricRepresentation r v ∈ U) ∧
        (∀ x : B →₀ ℝ, cs.geometricRepresentation r x - x ∈ U) :=
    ⟨fun v hv ↦ by rw [hrefl_act hr]; exact U.sub_mem hv (U.smul_mem _ hrU),
     fun x ↦ by rw [hrefl_act hr, sub_sub_cancel_left]; exact U.neg_mem (U.smul_mem _ hrU)⟩
  have hmemU : (∀ v ∈ U, cs.geometricRepresentation t v ∈ U) ∧
      (∀ x : B →₀ ℝ, cs.geometricRepresentation t x - x ∈ U) := by
    refine Subgroup.closure_induction
      (p := fun g _ ↦ (∀ v ∈ U, cs.geometricRepresentation g v ∈ U) ∧
        (∀ x : B →₀ ℝ, cs.geometricRepresentation g x - x ∈ U))
      ?_ ⟨fun v hv ↦ by simpa using hv, fun x ↦ by simp⟩ ?_ ?_ htH
    · rintro g (rfl | rfl)
      exacts [hgen ha (Submodule.subset_span (by simp [αa])),
        hgen hb (Submodule.subset_span (by simp [αb]))]
    · intro g₁ g₂ _ _ ⟨hp₁, hd₁⟩ ⟨hp₂, hd₂⟩
      refine ⟨fun v hv ↦ by rw [map_mul, mul_apply_eq_comp]; exact hp₁ _ (hp₂ v hv), fun x ↦ ?_⟩
      have h : cs.geometricRepresentation (g₁ * g₂) x - x =
          cs.geometricRepresentation g₁ (cs.geometricRepresentation g₂ x - x) +
            (cs.geometricRepresentation g₁ x - x) := by
        rw [map_mul, mul_apply_eq_comp, map_sub]; abel
      rw [h]; exact U.add_mem (hp₁ _ (hd₂ x)) (hd₁ x)
    · intro g _ ⟨_, hd⟩
      have hsub (x : B →₀ ℝ) : x - cs.geometricRepresentation g⁻¹ x ∈ U := by
        simpa [Representation.self_inv_apply] using hd (cs.geometricRepresentation g⁻¹ x)
      exact ⟨fun v hv ↦ by
          rw [show cs.geometricRepresentation g⁻¹ v =
            v - (v - cs.geometricRepresentation g⁻¹ v) by abel]
          exact U.sub_mem hv (hsub v),
        fun x ↦ by
          rw [show cs.geometricRepresentation g⁻¹ x - x =
            -(x - cs.geometricRepresentation g⁻¹ x) by abel]
          exact U.neg_mem (hsub x)⟩
  set β := cs.reflectionOfPosRoot.symm ⟨t, ht⟩
  have hdiff := hmemU.2 β.val
  have hneg : cs.geometricRepresentation t β.val = -β.val := by
    rw [hrefl_act ht,
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp β.property).1]
    module
  rw [hneg] at hdiff
  have hsmul : (-2 : ℝ)⁻¹ • (-β.val - β.val) ∈ U := U.smul_mem _ hdiff
  rwa [show (-2 : ℝ)⁻¹ • (-β.val - β.val) = β.val by module] at hsmul

private lemma exists_nontrivial_linear_comb_three_in_span_pair {u v β₁ β₂ β₃ : B →₀ ℝ}
    (h1 : β₁ ∈ Submodule.span ℝ ({u, v} : Set (B →₀ ℝ)))
    (h2 : β₂ ∈ Submodule.span ℝ ({u, v} : Set (B →₀ ℝ)))
    (h3 : β₃ ∈ Submodule.span ℝ ({u, v} : Set (B →₀ ℝ))) :
    ∃ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧ c₁ • β₁ + c₂ • β₂ + c₃ • β₃ = 0 := by
  obtain ⟨x₁, y₁, hβ₁⟩ := Submodule.mem_span_pair.mp h1
  obtain ⟨x₂, y₂, hβ₂⟩ := Submodule.mem_span_pair.mp h2
  obtain ⟨x₃, y₃, hβ₃⟩ := Submodule.mem_span_pair.mp h3
  set d₁ := x₂ * y₃ - x₃ * y₂; set d₂ := x₃ * y₁ - x₁ * y₃; set d₃ := x₁ * y₂ - x₂ * y₁
  by_cases hd : d₁ ≠ 0 ∨ d₂ ≠ 0 ∨ d₃ ≠ 0
  · refine ⟨d₁, d₂, d₃, hd, ?_⟩
    rw [← hβ₁, ← hβ₂, ← hβ₃,
      show d₁ • (x₁ • u + y₁ • v) + d₂ • (x₂ • u + y₂ • v) + d₃ • (x₃ • u + y₃ • v) =
        (d₁ * x₁ + d₂ * x₂ + d₃ * x₃) • u + (d₁ * y₁ + d₂ * y₂ + d₃ * y₃) • v by module,
      show d₁ * x₁ + d₂ * x₂ + d₃ * x₃ = 0 by dsimp [d₁, d₂, d₃]; ring,
      show d₁ * y₁ + d₂ * y₂ + d₃ * y₃ = 0 by dsimp [d₁, d₂, d₃]; ring]; simp
  · push Not at hd
    by_cases hx₁ : x₁ ≠ 0
    · refine ⟨-x₂, x₁, 0, Or.inr (Or.inl hx₁), ?_⟩
      rw [← hβ₁, ← hβ₂,
        show (-x₂) • (x₁ • u + y₁ • v) + x₁ • (x₂ • u + y₂ • v) + (0 : ℝ) • β₃ =
          d₃ • v by dsimp [d₃]; module, hd.2.2, zero_smul]
    · by_cases hy₁ : y₁ ≠ 0
      · refine ⟨-y₂, y₁, 0, Or.inr (Or.inl hy₁), ?_⟩
        rw [← hβ₁, ← hβ₂,
          show (-y₂) • (x₁ • u + y₁ • v) + y₁ • (x₂ • u + y₂ • v) + (0 : ℝ) • β₃ =
            (-d₃) • u by dsimp [d₃]; module, hd.2.2, neg_zero, zero_smul]
      · push Not at hx₁ hy₁
        exact ⟨1, 0, 0, Or.inl one_ne_zero, by rw [← hβ₁, hx₁, hy₁]; simp⟩

private lemma not_canonical_triple_one_neg {H : Subgroup W} {s₁ s₂ s₃ : W}
    (hs₁ : s₁ ∈ cs.canonicalGenerators H) (hs₂ : s₂ ∈ cs.canonicalGenerators H)
    (hs₃ : s₃ ∈ cs.canonicalGenerators H) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : r < 0)
    (hcomb : p • (cs.reflectionOfPosRoot.symm ⟨s₁, (cs.mem_canonicalGenerators.mp hs₁).1⟩).val +
      q • (cs.reflectionOfPosRoot.symm ⟨s₂, (cs.mem_canonicalGenerators.mp hs₂).1⟩).val +
      r • (cs.reflectionOfPosRoot.symm ⟨s₃, (cs.mem_canonicalGenerators.mp hs₃).1⟩).val = 0) :
    False := by
  have h3c := cs.mem_canonicalGenerators.mp hs₃
  set β₁ := cs.reflectionOfPosRoot.symm ⟨s₁, (cs.mem_canonicalGenerators.mp hs₁).1⟩
  set β₂ := cs.reflectionOfPosRoot.symm ⟨s₂, (cs.mem_canonicalGenerators.mp hs₂).1⟩
  set β₃ := cs.reflectionOfPosRoot.symm ⟨s₃, h3c.1⟩
  have hβ₃ := cs.mem_posGeometricRoots.mp β₃.property
  have hcoe₃ : (cs.reflectionOfPosRoot β₃ : W) = s₃ :=
    congrArg Subtype.val (cs.reflectionOfPosRoot.apply_symm_apply ⟨s₃, h3c.1⟩)
  have hpos_of_ne {s : W} (hs : s ∈ cs.canonicalGenerators H) (hne : s ≠ s₃) :
      0 < cs.geometricRepresentation s₃
        (cs.reflectionOfPosRoot.symm ⟨s, (cs.mem_canonicalGenerators.mp hs).1⟩).val := by
    have hsc := cs.mem_canonicalGenerators.mp hs
    set β := cs.reflectionOfPosRoot.symm ⟨s, hsc.1⟩
    have hcoe : (cs.reflectionOfPosRoot β : W) = s :=
      congrArg Subtype.val (cs.reflectionOfPosRoot.apply_symm_apply ⟨s, hsc.1⟩)
    have hnotL : s ∉ cs.leftInversions s₃ := fun hL ↦
      hne (Set.mem_singleton_iff.mp (h3c.2.2 ▸ cs.mem_subLeftInversions.mpr ⟨hL, hsc.2.1⟩))
    have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff s₃).mpr
      (cs.mem_posGeometricRoots.mp β.property).1
    exact (cs.mem_posGeometricRoots.mp <|
      (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hroot).mpr fun hn ↦
        hnotL (hcoe ▸ (cs.mem_leftInversions_reflectionOfPosRoot_iff s₃ β).mpr
          (cs.mem_rootInversions.mpr ⟨β.property, by rwa [h3c.1.inv]⟩))).2
  have heq : (-r) • β₃.val = p • β₁.val + q • β₂.val := by
    linear_combination (norm := module) -hcomb
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, h0.2, zero_smul, zero_smul, add_zero] at heq
    exact (smul_pos (neg_pos.mpr hr) hβ₃.2).ne' heq
  have hneg₃ : cs.geometricRepresentation s₃ β₃.val = -β₃.val := by
    have h := cs.geometricRepresentation_reflectionOfPosRoot_apply β₃ β₃.val
    rw [hcoe₃, cs.geometricForm_self_of_mem_geometricRoots hβ₃.1] at h; rw [h]; module
  have hact := congrArg (cs.geometricRepresentation s₃) heq
  rw [map_smul, map_add, map_smul, map_smul, hneg₃] at hact
  have hlhs : (-r) • (-β₃.val) < 0 := by
    rw [smul_neg, neg_lt_zero]; exact smul_pos (neg_pos.mpr hr) hβ₃.2
  have hpos₁ := hpos_of_ne hs₁ h13; have hpos₂ := hpos_of_ne hs₂ h23
  have hrhs : 0 < p • cs.geometricRepresentation s₃ β₁.val +
      q • cs.geometricRepresentation s₃ β₂.val := by
    rcases hpq with hpne | hqne
    · exact add_pos_of_pos_of_nonneg (smul_pos (lt_of_le_of_ne hp hpne.symm) hpos₁)
        (smul_nonneg hq hpos₂.le)
    · exact add_pos_of_nonneg_of_pos (smul_nonneg hp hpos₁.le)
        (smul_pos (lt_of_le_of_ne hq hqne.symm) hpos₂)
  exact lt_asymm (hact ▸ hlhs) hrhs

private lemma canonicalGenerators_pair_le_two {a b : W} (ha : cs.IsReflection a)
    (hb : cs.IsReflection b) :
    ∃ s₁ s₂ : cs.canonicalGenerators (Subgroup.closure ({a, b} : Set W)),
      ∀ s : cs.canonicalGenerators (Subgroup.closure ({a, b} : Set W)), s = s₁ ∨ s = s₂ := by
  set H := Subgroup.closure ({a, b} : Set W)
  have hH : cs.IsReflectionSubgroup H :=
    cs.isReflectionSubgroup_iff_exists_subset.mpr
      ⟨{a, b}, by rintro x (rfl | rfl) <;> assumption, rfl⟩
  have hne : (cs.canonicalGenerators H).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hbot : H = ⊥ := by
      rw [← cs.closure_canonicalGenerators_eq hH, hempty, Subgroup.closure_empty]
    have ha_mem : a ∈ H := Subgroup.subset_closure (by simp)
    rw [hbot, Subgroup.mem_bot] at ha_mem
    exact cs.not_isReflection_one (ha_mem ▸ ha)
  obtain ⟨s₁, hs₁⟩ := hne
  by_cases hall : ∀ s : cs.canonicalGenerators H, s = ⟨s₁, hs₁⟩
  · exact ⟨⟨s₁, hs₁⟩, ⟨s₁, hs₁⟩, fun s ↦ Or.inl (hall s)⟩
  · push Not at hall; obtain ⟨s₂, hs₂_ne⟩ := hall
    refine ⟨⟨s₁, hs₁⟩, s₂, fun s₃ ↦ by_contra fun hnot ↦ ?_⟩
    push Not at hnot; rcases hnot with ⟨h31, h32⟩
    have h12 : s₁ ≠ s₂.val := fun h ↦ hs₂_ne (Subtype.ext h.symm)
    have h13 : s₁ ≠ s₃.val := fun h ↦ h31 (Subtype.ext h.symm)
    have h23 : s₂.val ≠ s₃.val := fun h ↦ h32 (Subtype.ext h.symm)
    have h1c := cs.mem_canonicalGenerators.mp hs₁
    have h2c := cs.mem_canonicalGenerators.mp s₂.property
    have h3c := cs.mem_canonicalGenerators.mp s₃.property
    set β₁ := (cs.reflectionOfPosRoot.symm ⟨s₁, h1c.1⟩).val
    set β₂ := (cs.reflectionOfPosRoot.symm ⟨s₂.val, h2c.1⟩).val
    set β₃ := (cs.reflectionOfPosRoot.symm ⟨s₃.val, h3c.1⟩).val
    obtain ⟨c₁', c₂', c₃', hcne', hcomb'⟩ := exists_nontrivial_linear_comb_three_in_span_pair
      (posRoot_mem_span_pair_of_mem_closure cs ha hb h1c.1 h1c.2.1)
      (posRoot_mem_span_pair_of_mem_closure cs ha hb h2c.1 h2c.2.1)
      (posRoot_mem_span_pair_of_mem_closure cs ha hb h3c.1 h3c.2.1)
    have ⟨c₁, c₂, c₃, hc1, hcne, hcomb⟩ : ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧
        (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧ c₁ • β₁ + c₂ • β₂ + c₃ • β₃ = 0 := by
      by_cases h : 0 ≤ c₁'
      · exact ⟨c₁', c₂', c₃', h, hcne', hcomb'⟩
      · exact ⟨-c₁', -c₂', -c₃', by linarith, Or.inl (by linarith),
          by linear_combination (norm := module) -hcomb'⟩
    have hno_nonneg {d₁ d₂ d₃ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃)
        (hdne : d₁ ≠ 0 ∨ d₂ ≠ 0 ∨ d₃ ≠ 0) (hsum : d₁ • β₁ + d₂ • β₂ + d₃ • β₃ = 0) : False := by
      have hp1 : 0 < β₁ :=
        (cs.mem_posGeometricRoots.mp (cs.reflectionOfPosRoot.symm ⟨s₁, h1c.1⟩).property).2
      have hp2 : 0 < β₂ :=
        (cs.mem_posGeometricRoots.mp (cs.reflectionOfPosRoot.symm ⟨s₂.val, h2c.1⟩).property).2
      have hp3 : 0 < β₃ :=
        (cs.mem_posGeometricRoots.mp (cs.reflectionOfPosRoot.symm ⟨s₃.val, h3c.1⟩).property).2
      have hpos : 0 < d₁ • β₁ + d₂ • β₂ + d₃ • β₃ := by
        rcases hdne with h | h | h
        · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
            (smul_pos (lt_of_le_of_ne hd₁ h.symm) hp1) (smul_nonneg hd₂ hp2.le))
            (smul_nonneg hd₃ hp3.le)
        · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
            (smul_nonneg hd₁ hp1.le) (smul_pos (lt_of_le_of_ne hd₂ h.symm) hp2))
            (smul_nonneg hd₃ hp3.le)
        · exact add_pos_of_nonneg_of_pos (add_nonneg (smul_nonneg hd₁ hp1.le)
            (smul_nonneg hd₂ hp2.le)) (smul_pos (lt_of_le_of_ne hd₃ h.symm) hp3)
      exact hpos.ne' hsum
    by_cases h2 : 0 ≤ c₂ <;> by_cases h3 : 0 ≤ c₃
    · exact hno_nonneg hc1 h2 h3 hcne hcomb
    · exact not_canonical_triple_one_neg cs hs₁ s₂.property s₃.property h13 h23 c₁ c₂ c₃ hc1 h2
        (by linarith) hcomb
    · exact not_canonical_triple_one_neg cs hs₁ s₃.property s₂.property h12 h23.symm c₁ c₃ c₂ hc1 h3
        (by linarith) (by linear_combination (norm := module) hcomb)
    · have hneg : (-c₁) • β₁ + (-c₂) • β₂ + (-c₃) • β₃ = 0 := by
        linear_combination (norm := module) -hcomb
      have h1p : 0 < c₁ := lt_of_le_of_ne hc1 fun h0 ↦
        hno_nonneg (by linarith) (by linarith) (by linarith) (Or.inr (Or.inl (by linarith))) hneg
      exact not_canonical_triple_one_neg cs s₂.property s₃.property hs₁ h12.symm h13.symm (-c₂)
          (-c₃) (-c₁)
        (by linarith) (by linarith) (by linarith) (by linear_combination (norm := module) hneg)

private lemma mem_leftInversions_reflectionSubgroupSystem_iff {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (u r : H) :
    r ∈ (cs.reflectionSubgroupSystem hH).leftInversions u ↔
        r.val ∈ cs.subLeftInversions H u.val := by
  set csH := cs.reflectionSubgroupSystem hH
  induction hn : csH.length u generalizing u with
  | zero => rw [csH.length_eq_zero_iff.mp hn]; simp [csH]
  | succ n ih =>
    obtain ⟨s, hs⟩ :=
      csH.exists_rightDescent_of_ne_one (mt csH.length_eq_zero_iff.mpr (by rw [hn]; omega))
    set u' := u * csH.simple s
    have hu_eq : u = u' * csH.simple s := by simp [u']
    have hnot := csH.isRightDescent_iff_not_isRightDescent_mul.mp hs
    have hu'_len : csH.length u' = n := by
      have := csH.isRightDescent_iff.mp hs; change csH.length u' + 1 = _ at this; omega
    have hle : csH.RightWeakLE u' u := by
      rw [csH.rightWeakLE_iff, hu_eq, inv_mul_cancel_left, csH.length_simple]
      exact (csH.not_isRightDescent_iff.mp hnot).symm
    have hL : csH.leftInversions u = insert (u' * csH.simple s * u'⁻¹) (csH.leftInversions u') := by
      rw [csH.leftInversions_eq_union_of_rightWeakLE hle, hu_eq, inv_mul_cancel_left,
        csH.leftInversions_simple, Set.image_singleton, Set.union_comm, Set.singleton_union]
    have hR_step : cs.subLeftInversions H u.val =
        symmDiff (cs.subLeftInversions H u'.val) {u'.val * s.val * u'.val⁻¹} := by
      have hu1_eq : u.val = u'.val * s.val := by
        have h := congrArg Subtype.val hu_eq
        rwa [Subgroup.coe_mul, cs.reflectionSubgroupSystem_simple] at h
      rw [hu1_eq]; exact cs.subLeftInversions_mul_mem_canonicalGenerators u'.property s.property
    have hnotMem : u'.val * s.val * u'.val⁻¹ ∉ cs.subLeftInversions H u'.val := fun hmem ↦ by
      have hdiff : symmDiff (cs.subLeftInversions H u'.val) {u'.val * s.val * u'.val⁻¹} =
          cs.subLeftInversions H u'.val \ {u'.val * s.val * u'.val⁻¹} := by
        ext x; simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_sdiff]
        exact ⟨fun h ↦ h.elim id fun ⟨heq, hn'⟩ ↦ absurd (heq ▸ hmem) hn', Or.inl⟩
      have hcard := Set.ncard_sdiff_singleton_add_one hmem (cs.finite_subLeftInversions H u'.val)
      rw [← hdiff, ← hR_step, ← cs.reflectionSubgroupSystem_length hH u,
        ← cs.reflectionSubgroupSystem_length hH u'] at hcard
      change csH.length u + 1 = csH.length u' at hcard; omega
    have hR : cs.subLeftInversions H u.val =
        insert (u'.val * s.val * u'.val⁻¹) (cs.subLeftInversions H u'.val) := by
      rw [hR_step, (Set.disjoint_singleton_right.mpr hnotMem).symmDiff_eq_sup,
        Set.union_comm, Set.singleton_union]
    rw [hL, hR, Set.mem_insert_iff, Set.mem_insert_iff, ih u' hu'_len]
    refine or_congr ?_ Iff.rfl
    rw [Subtype.ext_iff, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      cs.reflectionSubgroupSystem_simple]

private lemma alternatingWord_sublist_of_lt {I : Type*} (i j : I) :
    ∀ {k m : ℕ}, k < m →
      (CoxeterSystem.alternatingWord i j k).Sublist (CoxeterSystem.alternatingWord i j m) ∧
      (CoxeterSystem.alternatingWord j i k).Sublist (CoxeterSystem.alternatingWord i j m)
  | _, m, hkm => by
    induction m with
    | zero => omega
    | succ m ih =>
      have hstep : (CoxeterSystem.alternatingWord i j m).Sublist
          (CoxeterSystem.alternatingWord i j (m + 1)) := by
        rw [CoxeterSystem.alternatingWord_succ']; exact List.sublist_cons_self _ _
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkm) with rfl | hlt
      · refine ⟨hstep, ?_⟩
        rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append]
        exact List.sublist_append_left _ _
      · exact ⟨(ih hlt).1.trans hstep, (ih hlt).2.trans hstep⟩

private lemma bruhatLE_of_length_lt_of_rank_two {I G : Type*} [Group G] {N : CoxeterMatrix I}
    (cs' : CoxeterSystem N G) {s₁ s₂ : I} (hcover : ∀ s : I, s = s₁ ∨ s = s₂)
    {g h : G} (hlt : cs'.length g < cs'.length h) : cs'.BruhatLE g h := by
  obtain ⟨ωh, hωh, rfl⟩ := cs'.exists_isReduced h
  obtain ⟨ωg, hωg, rfl⟩ := cs'.exists_isReduced g
  have hlen : ωg.length < ωh.length := by rwa [← hωg.eq, ← hωh.eq]
  rcases cs'.eq_alternatingWord_or_of_isReduced hωh (fun s _ ↦ hcover s) with hωh' | hωh' <;>
    rcases cs'.eq_alternatingWord_or_of_isReduced hωg (fun s _ ↦ hcover s) with hωg' | hωg'
  exacts [cs'.bruhatLE_wordProd_of_sublist hωh
      (hωg' ▸ hωh' ▸ (alternatingWord_sublist_of_lt s₁ s₂ hlen).1),
    cs'.bruhatLE_wordProd_of_sublist hωh
      (hωg' ▸ hωh' ▸ (alternatingWord_sublist_of_lt s₁ s₂ hlen).2),
    cs'.bruhatLE_wordProd_of_sublist hωh
      (hωg' ▸ hωh' ▸ (alternatingWord_sublist_of_lt s₂ s₁ hlen).2),
    cs'.bruhatLE_wordProd_of_sublist hωh
      (hωg' ▸ hωh' ▸ (alternatingWord_sublist_of_lt s₂ s₁ hlen).1)]

private lemma exists_eq_simple_mul_pow_of_mem_rightInvSeq_alternatingWord
    {I G : Type*} [Group G] {N : CoxeterMatrix I} (cs' : CoxeterSystem N G) (i j : I) :
    ∀ (m : ℕ) {t : G}, t ∈ cs'.rightInvSeq (CoxeterSystem.alternatingWord i j m) →
      ∃ r < m, t = cs'.simple j * (cs'.simple i * cs'.simple j) ^ r
  | 0, _, ht => by simp [CoxeterSystem.alternatingWord] at ht
  | m + 1, t, ht => by
    rw [CoxeterSystem.alternatingWord_succ'] at ht
    simp only [CoxeterSystem.rightInvSeq, List.mem_cons] at ht
    rcases ht with rfl | htail
    · refine ⟨m, Nat.lt_succ_self m, ?_⟩
      have hsemi (d : ℕ) : SemiconjBy (cs'.simple j) ((cs'.simple i * cs'.simple j) ^ d)
          ((cs'.simple j * cs'.simple i) ^ d) :=
        SemiconjBy.pow_right (by simp only [SemiconjBy, mul_assoc]) d
      have hinv_u : (cs'.simple i * cs'.simple j)⁻¹ = cs'.simple j * cs'.simple i := by
        rw [mul_inv_rev, cs'.inv_simple, cs'.inv_simple]
      rw [cs'.prod_alternatingWord_eq_mul_pow]
      rcases Nat.even_or_odd m with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · simp only [Even.add_self, ↓reduceIte, one_mul, show (d + d) / 2 = d by omega,
          ← inv_pow, hinv_u]
        rw [← (hsemi d).eq, mul_assoc, ← pow_add]
      · simp only [show ¬ Even (2 * d + 1) by simp, ↓reduceIte,
          show (2 * d + 1) / 2 = d by omega, mul_inv_rev, cs'.inv_simple, ← inv_pow, hinv_u]
        set u := cs'.simple i * cs'.simple j
        calc (cs'.simple j * cs'.simple i) ^ d * cs'.simple j * cs'.simple i *
              (cs'.simple j * u ^ d)
            = ((cs'.simple j * cs'.simple i) ^ d * cs'.simple j) * u * u ^ d := by
                simp only [u, mul_assoc]
          _ = cs'.simple j * (u ^ d * (u ^ 1 * u ^ d)) := by
                rw [← (hsemi d).eq, pow_one]; simp only [mul_assoc]
          _ = cs'.simple j * u ^ (2 * d + 1) := by
                rw [← pow_add, ← pow_add]; congr 2; omega
    · obtain ⟨r, hr, rfl⟩ :=
        exists_eq_simple_mul_pow_of_mem_rightInvSeq_alternatingWord cs' i j m htail
      exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩

private lemma length_mul_pow_inv_lt_alternatingWord {I G : Type*} [Group G] {N : CoxeterMatrix I}
    (cs' : CoxeterSystem N G) (i j : I) {k δ : ℕ} (hδ_pos : 0 < δ) (hδ_lt : δ < k) :
    cs'.length (cs'.wordProd (CoxeterSystem.alternatingWord i j k) *
      (cs'.simple j * cs'.simple i) ^ δ) < k := by
  set u := cs'.simple i * cs'.simple j
  have hu_inv : cs'.simple j * cs'.simple i = u⁻¹ := by
    rw [mul_inv_rev, cs'.inv_simple, cs'.inv_simple]
  have hcancel (a b : ℕ) : u ^ a * (u⁻¹) ^ b =
      if b ≤ a then u ^ (a - b) else (u⁻¹) ^ (b - a) := by
    split_ifs with hba
    · calc u ^ a * (u⁻¹) ^ b = u ^ (a - b) * (u ^ b * (u⁻¹) ^ b) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hba]
        _ = u ^ (a - b) := by simp
    · calc u ^ a * (u⁻¹) ^ b = (u ^ a * (u⁻¹) ^ a) * (u⁻¹) ^ (b - a) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_not_ge hba)]
        _ = (u⁻¹) ^ (b - a) := by simp
  have hbound (p q : I) (n : ℕ) (hn : n < k) :
      cs'.length (cs'.wordProd (CoxeterSystem.alternatingWord p q n)) < k :=
    (cs'.length_wordProd_le _).trans_lt (by rwa [CoxeterSystem.length_alternatingWord])
  rw [cs'.prod_alternatingWord_eq_mul_pow, hu_inv]
  rcases Nat.even_or_odd k with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · simp only [Even.add_self, ↓reduceIte, one_mul, show (d + d) / 2 = d by omega]
    change cs'.length (u ^ d * u⁻¹ ^ δ) < d + d
    rw [hcancel d δ]; split_ifs with hδd
    · simpa [cs'.prod_alternatingWord_eq_mul_pow, u] using hbound i j (2 * (d - δ)) (by omega)
    · rw [← hu_inv]
      simpa [cs'.prod_alternatingWord_eq_mul_pow] using hbound j i (2 * (δ - d)) (by omega)
  · simp only [show ¬ Even (2 * d + 1) by simp, ↓reduceIte,
      show (2 * d + 1) / 2 = d by omega, mul_assoc]
    change cs'.length (cs'.simple j * (u ^ d * u⁻¹ ^ δ)) < 2 * d + 1
    rw [hcancel d δ]; split_ifs with hδd
    · simpa [cs'.prod_alternatingWord_eq_mul_pow, show ¬ Even (2 * (d - δ) + 1) by simp,
        show (2 * (d - δ) + 1) / 2 = d - δ by omega, u] using
        hbound i j (2 * (d - δ) + 1) (by omega)
    · rw [← hu_inv]
      have hsub : cs'.simple j * (cs'.simple j * cs'.simple i) ^ (δ - d) =
          cs'.simple i * (cs'.simple j * cs'.simple i) ^ (δ - d - 1) := by
        conv_lhs => rw [show δ - d = (δ - d - 1) + 1 by omega, pow_succ', ← mul_assoc,
          ← mul_assoc, cs'.simple_mul_simple_self, one_mul]
      rw [hsub]
      simpa [cs'.prod_alternatingWord_eq_mul_pow, show ¬ Even (2 * (δ - d - 1) + 1) by simp,
        show (2 * (δ - d - 1) + 1) / 2 = δ - d - 1 by omega] using
        hbound j i (2 * (δ - d - 1) + 1) (by omega)

private lemma rank_two_exists_mul_mul_length_lt {I G : Type*} [Group G] {N : CoxeterMatrix I}
    (cs' : CoxeterSystem N G) {s₁ s₂ : I} (hcover : ∀ s : I, s = s₁ ∨ s = s₂)
    {h a b : G} (hab : a ≠ b) (ha : cs'.IsRightInversion h a) (hb : cs'.IsRightInversion h b) :
    cs'.length (h * a * b) < cs'.length h ∨ cs'.length (h * b * a) < cs'.length h := by
  have haux (i j : I)
      (hprod : cs'.wordProd (CoxeterSystem.alternatingWord i j (cs'.length h)) = h) :
      cs'.length (h * a * b) < cs'.length h ∨ cs'.length (h * b * a) < cs'.length h := by
    obtain ⟨ra, hra, ha_eq⟩ := exists_eq_simple_mul_pow_of_mem_rightInvSeq_alternatingWord cs' i j _
      (cs'.mem_rightInvSeq_of_isRightInversion _ (hprod.symm ▸ ha))
    obtain ⟨rb, hrb, hb_eq⟩ := exists_eq_simple_mul_pow_of_mem_rightInvSeq_alternatingWord cs' i j _
      (cs'.mem_rightInvSeq_of_isRightInversion _ (hprod.symm ▸ hb))
    have hmul {p q : ℕ} (hqp : q < p) :
        (cs'.simple j * (cs'.simple i * cs'.simple j) ^ p) *
          (cs'.simple j * (cs'.simple i * cs'.simple j) ^ q) =
        (cs'.simple j * cs'.simple i) ^ (p - q) := by
      have hsemi : SemiconjBy (cs'.simple j) ((cs'.simple i * cs'.simple j) ^ p)
          ((cs'.simple j * cs'.simple i) ^ p) :=
        SemiconjBy.pow_right (by simp only [SemiconjBy, mul_assoc]) p
      have hinv : (cs'.simple j * cs'.simple i) ^ q * (cs'.simple i * cs'.simple j) ^ q = 1 := by
        rw [show cs'.simple j * cs'.simple i = (cs'.simple i * cs'.simple j)⁻¹ by
          rw [mul_inv_rev, cs'.inv_simple, cs'.inv_simple], inv_pow, inv_mul_cancel]
      calc cs'.simple j * (cs'.simple i * cs'.simple j) ^ p *
            (cs'.simple j * (cs'.simple i * cs'.simple j) ^ q)
          = ((cs'.simple j * (cs'.simple i * cs'.simple j) ^ p) * cs'.simple j) *
              (cs'.simple i * cs'.simple j) ^ q := by simp only [mul_assoc]
        _ = (cs'.simple j * cs'.simple i) ^ p * (cs'.simple i * cs'.simple j) ^ q := by
            rw [hsemi.eq]; simp only [mul_assoc, cs'.simple_mul_simple_cancel_left]
        _ = (cs'.simple j * cs'.simple i) ^ (p - q) *
              ((cs'.simple j * cs'.simple i) ^ q * (cs'.simple i * cs'.simple j) ^ q) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hqp.le]
        _ = (cs'.simple j * cs'.simple i) ^ (p - q) := by rw [hinv, mul_one]
    have hne : ra ≠ rb := fun heq ↦ hab (ha_eq.trans (heq ▸ hb_eq.symm))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right; rw [mul_assoc, hb_eq, ha_eq, hmul hlt, ← hprod]
      simpa only [hprod] using length_mul_pow_inv_lt_alternatingWord cs' i j
        (Nat.sub_pos_of_lt hlt) (lt_of_le_of_lt (Nat.sub_le rb ra) hrb)
    · left; rw [mul_assoc, ha_eq, hb_eq, hmul hgt, ← hprod]
      simpa only [hprod] using length_mul_pow_inv_lt_alternatingWord cs' i j
        (Nat.sub_pos_of_lt hgt) (lt_of_le_of_lt (Nat.sub_le ra rb) hra)
  obtain ⟨ω, hω, hω_prod⟩ := cs'.exists_isReduced h
  have hlen : ω.length = cs'.length h := hω_prod ▸ hω.eq.symm
  rcases cs'.eq_alternatingWord_or_of_isReduced hω (fun s _ ↦ hcover s) with hω' | hω'
  exacts [haux s₁ s₂ (hlen ▸ hω' ▸ hω_prod.symm), haux s₂ s₁ (hlen ▸ hω' ▸ hω_prod.symm)]

/-- **Dyer's two-reflection length-drop lemma**: if `a` and `b` are distinct reflections of `cs`
that both shorten `x` on the right (`cs.length (x * a) < cs.length x` and
`cs.length (x * b) < cs.length x`), then either `cs.length (x * a * b) < cs.length x` or
`cs.length (x * b * a) < cs.length x`. -/
theorem exists_mul_mul_length_lt_of_isReflection_ne {x a b : W}
    (ha : cs.IsReflection a) (hb : cs.IsReflection b) (hab : a ≠ b)
    (hxa : cs.length (x * a) < cs.length x) (hxb : cs.length (x * b) < cs.length x) :
    cs.length (x * a * b) < cs.length x ∨ cs.length (x * b * a) < cs.length x := by
  classical
  set H := Subgroup.closure ({a, b} : Set W)
  have hH : cs.IsReflectionSubgroup H :=
    cs.isReflectionSubgroup_iff_exists_subset.mpr
      ⟨{a, b}, by rintro r (rfl | rfl) <;> assumption, rfl⟩
  set csH := cs.reflectionSubgroupSystem hH
  have hcoset : ∃ n : ℕ, ∃ y : W, (∃ g : H, x = y * g.val) ∧ cs.length y = n :=
    ⟨cs.length x, x, ⟨1, by simp⟩, rfl⟩
  obtain ⟨y, ⟨h, hxh⟩, hylen⟩ := Nat.find_spec hcoset
  have hy_sub_empty : cs.subLeftInversions H y⁻¹ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_
    have hrm := cs.mem_subLeftInversions.mp hr
    have hmin : cs.length y ≤ cs.length (y * r) := by
      rw [hylen]; exact Nat.find_min' hcoset
        ⟨y * r, ⟨⟨r, hrm.2⟩⁻¹ * h, by rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc,
          mul_inv_cancel_left, ← hxh]⟩, rfl⟩
    exact hmin.not_gt ((cs.isLeftInversion_inv_iff (w := y)).mp
      (cs.mem_leftInversions.mp hrm.1)).2
  have hstep_iff (g r : H) (hr : csH.IsReflection r) :
      csH.length (g * r) < csH.length g ↔
          cs.length (y * g.val * r.val) < cs.length (y * g.val) := by
    have hsub : cs.subLeftInversions H (y * g.val)⁻¹ = cs.subLeftInversions H g.val⁻¹ := by
      rw [mul_inv_rev, cs.subLeftInversions_mul
          (inv_mem g.property) y⁻¹, hy_sub_empty, Set.image_empty]
      simp [symmDiff]
    have hr1 : cs.IsReflection r.val := (cs.reflectionSubgroupSystem_isReflection_iff hH r).mp hr
    calc csH.length (g * r) < csH.length g
        ↔ csH.IsRightInversion g r := ⟨fun hlt ↦ ⟨hr, hlt⟩, fun hR ↦ hR.2⟩
      _ ↔ r.val ∈ cs.subLeftInversions H g.val⁻¹ := by
            rw [← csH.isLeftInversion_inv_iff, ← csH.mem_leftInversions,
              mem_leftInversions_reflectionSubgroupSystem_iff cs hH g⁻¹ r, Subgroup.coe_inv]
      _ ↔ r.val ∈ cs.leftInversions (y * g.val)⁻¹ := by
            rw [← hsub]; exact ⟨fun hm ↦ (cs.mem_subLeftInversions.mp hm).1,
              fun hL ↦ cs.mem_subLeftInversions.mpr ⟨hL, r.property⟩⟩
      _ ↔ cs.length (y * g.val * r.val) < cs.length (y * g.val) := by
            rw [cs.mem_leftInversions, cs.isLeftInversion_inv_iff]
            exact ⟨fun hR ↦ hR.2, fun hlt ↦ ⟨hr1, hlt⟩⟩
  have hbruhat_lt {g₁ g₂ : H} (hle : csH.BruhatLE g₁ g₂) (hne : g₁ ≠ g₂) :
      cs.length (y * g₁.val) < cs.length (y * g₂.val) := by
    have hstep_inv {v₁ v₂ : H} (hs : csH.BruhatStep v₁ v₂) :
        cs.length (y * (v₁⁻¹).val) < cs.length (y * (v₂⁻¹).val) := by
      rcases csH.bruhatStep_iff.mp hs with ⟨r, hr, rfl, hlt⟩
      have hdrop : csH.length ((r * v₁)⁻¹ * r) < csH.length (r * v₁)⁻¹ := by
        rw [csH.length_inv (r * v₁), mul_inv_rev, hr.inv, mul_assoc, hr.mul_self, mul_one,
          csH.length_inv]
        exact hlt
      have h1 := (hstep_iff (r * v₁)⁻¹ r hr).mp hdrop
      have hcancel : y * ((r * v₁)⁻¹ : H).val * r.val = y * (v₁⁻¹ : H).val := by
        rw [mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, hr.inv, mul_assoc, mul_assoc,
          ((cs.reflectionSubgroupSystem_isReflection_iff hH r).mp hr).mul_self, mul_one]
      rwa [hcancel] at h1
    have hchain {v₁ v₂ : H} (hle' : Relation.ReflTransGen csH.BruhatStep v₁ v₂) :
        cs.length (y * (v₁⁻¹).val) ≤ cs.length (y * (v₂⁻¹).val) := by
      induction hle' with
      | refl => exact le_rfl
      | tail _ hs ih => exact ih.trans (hstep_inv hs).le
    obtain hinv_eq | ⟨v, hs, hv⟩ :=
      Relation.ReflTransGen.cases_head (csH.bruhatLE_iff_reflTransGen.mp hle.inv)
    · exact absurd (inv_injective hinv_eq) hne
    · simpa only [inv_inv] using (hstep_inv hs).trans_le (hchain hv)
  let aH : H := ⟨a, Subgroup.subset_closure (by simp)⟩
  let bH : H := ⟨b, Subgroup.subset_closure (by simp)⟩
  have haH_refl : csH.IsReflection aH := (cs.reflectionSubgroupSystem_isReflection_iff hH aH).mpr ha
  have hbH_refl : csH.IsReflection bH := (cs.reflectionSubgroupSystem_isReflection_iff hH bH).mpr hb
  have haH_R : csH.IsRightInversion h aH :=
    ⟨haH_refl, (hstep_iff h aH haH_refl).mpr (by simpa [hxh] using hxa)⟩
  have hbH_R : csH.IsRightInversion h bH :=
    ⟨hbH_refl, (hstep_iff h bH hbH_refl).mpr (by simpa [hxh] using hxb)⟩
  obtain ⟨s₁, s₂, hcover⟩ := canonicalGenerators_pair_le_two cs ha hb
  rcases rank_two_exists_mul_mul_length_lt csH hcover (fun heq ↦ hab (congrArg Subtype.val heq))
      haH_R hbH_R with hlt1 | hlt2
  · left
    simpa [hxh, mul_assoc] using hbruhat_lt (bruhatLE_of_length_lt_of_rank_two csH hcover hlt1)
      (fun heq ↦ lt_irrefl _ (heq ▸ hlt1))
  · right
    simpa [hxh, mul_assoc] using hbruhat_lt (bruhatLE_of_length_lt_of_rank_two csH hcover hlt2)
      (fun heq ↦ lt_irrefl _ (heq ▸ hlt2))

end DyerTwoReflection

/-! ### Extended reflection representation and reflection-length lower bound -/

section ExtendedRepresentation

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private noncomputable def extReflection (M : CoxeterMatrix B) (i : B) :
    Module.End ℝ ((B →₀ ℝ) × (B → ℝ)) where
  toFun p := (M.geometricReflection i p.1 - (p.2 i) • Finsupp.single i 1, p.2)
  map_add' p q := Prod.ext (by simp [map_add, add_smul]; module) rfl
  map_smul' c p := Prod.ext (by simp [map_smul, smul_sub]) rfl

private lemma extReflection_apply (M : CoxeterMatrix B) (i : B) (v : B →₀ ℝ) (f : B → ℝ) :
    extReflection M i (v, f) = (M.geometricReflection i v - (f i) • Finsupp.single i 1, f) := rfl

private lemma extReflection_mul_pow_apply (M : CoxeterMatrix B) (i j : B) (v : B →₀ ℝ)
    (f : B → ℝ) (n : ℕ) :
    ((extReflection M i * extReflection M j) ^ n) (v, f) =
      (((M.geometricReflection i * M.geometricReflection j) ^ n) v +
        ∑ r ∈ Finset.range n,
          ((M.geometricReflection i * M.geometricReflection j) ^ r)
            (-(f j) • M.geometricReflection i (Finsupp.single j 1) -
              (f i) • Finsupp.single i 1), f) := by
  set T := M.geometricReflection i * M.geometricReflection j
  set w₀ := -(f j) • M.geometricReflection i (Finsupp.single j 1) - (f i) • Finsupp.single i 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, extReflection_apply,
      extReflection_apply]
    refine Prod.ext ?_ rfl
    have hstep (u : B →₀ ℝ) :
        M.geometricReflection i (M.geometricReflection j u - f j • Finsupp.single j 1) -
          f i • Finsupp.single i 1 = T u + w₀ := by
      simp only [T, w₀, mul_apply_eq_comp, map_sub, map_smul]; module
    have hsum : ∑ r ∈ Finset.range n, T ((T ^ r) w₀) =
        ∑ r ∈ Finset.range n, (T ^ (r + 1)) w₀ :=
      Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ', mul_apply_eq_comp]; rfl
    rw [hstep, map_add, map_sum, Finset.sum_range_succ', pow_succ', mul_apply_eq_comp,
      pow_zero, one_apply_eq_self, hsum]; module

private lemma sum_pow_geometricReflection_eq_zero (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    (hM : M i j ≠ 0) (w₀ : B →₀ ℝ)
    (hw₀ : w₀ ∈
      Submodule.span ℝ ({Finsupp.single i (1 : ℝ), Finsupp.single j 1} : Set (B →₀ ℝ))) :
    ∑ r ∈ Finset.range (M i j),
      ((M.geometricReflection i * M.geometricReflection j) ^ r) w₀ = 0 := by
  set m := M i j; have hm2 : 2 ≤ m := by have := M.off_diagonal i j hij; omega
  set T := M.geometricReflection i * M.geometricReflection j
  set U := Submodule.span ℝ ({Finsupp.single i (1 : ℝ), Finsupp.single j 1} : Set (B →₀ ℝ))
  set S := ∑ r ∈ Finset.range m, (T ^ r) w₀
  have hTS : T S = S := add_right_cancel <| by
    have h1 : T S + w₀ = ∑ r ∈ Finset.range (m + 1), (T ^ r) w₀ := by
      rw [Finset.sum_range_succ', pow_zero, one_apply_eq_self, map_sum]
      exact congrArg (· + w₀) (Finset.sum_congr rfl fun r _ ↦ by
        rw [pow_succ', mul_apply_eq_comp]; rfl)
    rw [h1, Finset.sum_range_succ, M.isLiftable_geometricReflection i j, one_apply_eq_self]
  have hU_pres (k : B) (hk : k = i ∨ k = j) {v : B →₀ ℝ} (hv : v ∈ U) :
      M.geometricReflection k v ∈ U := by
    rw [M.geometricReflection_apply]
    exact U.sub_mem hv (U.smul_mem _ (Submodule.subset_span (by rcases hk with rfl | rfl <;> simp)))
  have hpow_mem (r : ℕ) : (T ^ r) w₀ ∈ U := by
    induction r with
    | zero => simpa using hw₀
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact hU_pres i (Or.inl rfl) (hU_pres j (Or.inr rfl) ih)
  have hS_mem : S ∈ U := U.sum_mem fun r _ ↦ hpow_mem r
  obtain ⟨a, b, hSab⟩ := Submodule.mem_span_pair.mp hS_mem
  have hsmul_eq : (2 * M.geometricForm (Finsupp.single j 1) S) • Finsupp.single j (1 : ℝ) =
      (2 * M.geometricForm (Finsupp.single i 1) S) • Finsupp.single i (1 : ℝ) := by
    have h := congrArg (M.geometricReflection i) hTS
    have hmul : M.geometricReflection i (T S) = M.geometricReflection j S := by
      change (M.geometricReflection i * M.geometricReflection i) (M.geometricReflection j S) = _
      rw [M.geometricReflection_mul_self, one_apply_eq_self]
    rw [hmul, M.geometricReflection_apply, M.geometricReflection_apply] at h
    exact sub_right_inj.mp h
  have hfi : M.geometricForm (Finsupp.single i 1) S = 0 := by
    have := congrArg (fun v : B →₀ ℝ ↦ v i) hsmul_eq
    simp only [smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij,
      smul_eq_mul, mul_zero, mul_one] at this; linarith
  have hfj : M.geometricForm (Finsupp.single j 1) S = 0 := by
    have := congrArg (fun v : B →₀ ℝ ↦ v j) hsmul_eq
    simp only [smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij.symm,
      smul_eq_mul, mul_zero, mul_one] at this; linarith
  set c := Real.cos (Real.pi / m)
  have heq1 : a - b * c = 0 := by
    rw [← hSab, map_add, map_smul, map_smul, M.geometricForm_single_self,
      M.geometricForm_single_single] at hfi
    simp only [smul_eq_mul, one_mul, mul_one] at hfi; dsimp only [c, m]; linarith
  have heq2 : b - a * c = 0 := by
    rw [← hSab, map_add, map_smul, map_smul, M.geometricForm_single_self,
      M.geometricForm_single_single, M.symmetric j i] at hfj
    simp only [smul_eq_mul, one_mul, mul_one] at hfj; dsimp only [c, m]; linarith
  have hangle_pos : 0 < Real.pi / m := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hangle_le : Real.pi / m ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hm2)
  have hc_lt_one : c < 1 := by
    simpa [c] using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hangle_pos.le, hangle_le.trans (by linarith [Real.pi_pos])⟩ hangle_pos
  have hc_nonneg : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hangle_le⟩
  have ha0 : a = 0 :=
    (mul_eq_zero.mp (by linear_combination heq1 + c * heq2 : a * (1 - c * c) = 0)).resolve_right
      (by nlinarith)
  rw [← hSab, ha0, show b = 0 by rw [ha0] at heq2; linarith]; simp

private lemma isLiftable_extReflection (M : CoxeterMatrix B) : M.IsLiftable (extReflection M) := by
  intro i j
  by_cases hij : i = j
  · subst hij; rw [M.diagonal, pow_one]
    refine LinearMap.ext fun ⟨v, f⟩ ↦ ?_
    rw [mul_apply_eq_comp, extReflection_apply, extReflection_apply, one_apply_eq_self]
    refine Prod.ext ?_ rfl
    simp only [map_sub, map_smul, M.geometricReflection_apply_single_self]
    rw [show M.geometricReflection i (M.geometricReflection i v) = v by
      simpa using LinearMap.congr_fun (M.geometricReflection_mul_self i) v]; module
  · by_cases hM : M i j = 0
    · rw [hM, pow_zero]
    · refine LinearMap.ext fun ⟨v, f⟩ ↦ ?_
      rw [extReflection_mul_pow_apply, M.isLiftable_geometricReflection i j,
        one_apply_eq_self, one_apply_eq_self]
      have hw₀ : -(f j) • M.geometricReflection i (Finsupp.single j 1) -
          (f i) • Finsupp.single i 1 ∈
          Submodule.span ℝ ({Finsupp.single i (1 : ℝ), Finsupp.single j 1} : Set (B →₀ ℝ)) := by
        rw [M.geometricReflection_apply]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      rw [sum_pow_geometricReflection_eq_zero M hij hM _ hw₀, add_zero]

private noncomputable def extRep (cs : CoxeterSystem M W) :
    Representation ℝ W ((B →₀ ℝ) × (B → ℝ)) :=
  cs.lift ⟨extReflection M, isLiftable_extReflection M⟩

private lemma extRep_simple (cs : CoxeterSystem M W) (i : B) :
    extRep cs (cs.simple i) = extReflection M i :=
  cs.lift_apply_simple (isLiftable_extReflection M) i

private lemma extRep_wordProd_apply_of_notMem (cs : CoxeterSystem M W) {ω : List B} {v : B →₀ ℝ}
    {f : B → ℝ} (hf : ∀ i ∈ ω, f i = 0) :
    extRep cs (cs.wordProd ω) (v, f) = (cs.geometricRepresentation (cs.wordProd ω) v, f) := by
  induction ω generalizing v with
  | nil => simp
  | cons i ω ih =>
    rw [cs.wordProd_cons, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      ih fun j hj ↦ hf j (List.mem_cons_of_mem i hj), extRep_simple, extReflection_apply,
      hf i List.mem_cons_self, cs.geometricRepresentation_simple]; simp

private lemma geometricRepresentation_wordProd_apply_of_notMem (cs : CoxeterSystem M W)
    {ω : List B} {j : B} (hj : j ∉ ω) (v : B →₀ ℝ) :
    cs.geometricRepresentation (cs.wordProd ω) v j = v j := by
  induction ω generalizing v with
  | nil => simp
  | cons i ω ih =>
    rw [cs.wordProd_cons, map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple,
      M.geometricReflection_apply_apply_of_ne (fun h ↦ hj (by rw [h]; exact List.mem_cons_self)),
      ih (fun h ↦ hj (List.mem_cons_of_mem i h))]

private lemma range_extRep_monodromyProd_sub_one_le (cs : CoxeterSystem M W) :
    ∀ {k : ℕ} (t : Fin k → W), (∀ j, cs.IsReflection (t j)) →
      ∃ u : Fin k → (B →₀ ℝ) × (B → ℝ),
        LinearMap.range (extRep cs (HurwitzAction.monodromyProd t) - 1) ≤
          Submodule.span ℝ (Set.range u)
  | 0, _, _ => ⟨Fin.elim0, by simp [HurwitzAction.monodromyProd_zero]⟩
  | k + 1, t, ht => by
    obtain ⟨g, i, hgi⟩ := ht 0
    have hu₀ : LinearMap.range (extRep cs (t 0) - 1) ≤
        Submodule.span ℝ ({extRep cs g (Finsupp.single i 1, 0)} : Set ((B →₀ ℝ) × (B → ℝ))) := by
      rintro _ ⟨p, rfl⟩
      have hconj : extRep cs (t 0) - 1 =
          extRep cs g * (extRep cs (cs.simple i) - 1) * extRep cs g⁻¹ := by
        rw [hgi]; simp [mul_sub, sub_mul, ← map_mul]
      rw [hconj, mul_apply_eq_comp, mul_apply_eq_comp]
      rcases hq : extRep cs g⁻¹ p with ⟨v, f⟩
      have hdiff : (extRep cs (cs.simple i) - 1) (v, f) =
          (-(2 * M.geometricForm (Finsupp.single i 1) v + f i)) •
            (Finsupp.single i (1 : ℝ), (0 : B → ℝ)) := by
        ext x
        · simp only [LinearMap.sub_apply, one_apply_eq_self, extRep_simple, extReflection_apply,
            M.geometricReflection_apply, Prod.fst_sub, Prod.smul_fst, FunLike.coe_sub,
            FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        · simp [extRep_simple, extReflection_apply]
      rw [hdiff, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨u_tail, hu_tail⟩ := range_extRep_monodromyProd_sub_one_le cs
      (fun j : Fin k ↦ t j.succ) (fun j ↦ ht j.succ)
    refine ⟨Fin.cons (extRep cs g (Finsupp.single i 1, 0)) u_tail, ?_⟩
    rw [HurwitzAction.monodromyProd_succ]
    have hmul : LinearMap.range (extRep cs (t 0 *
        HurwitzAction.monodromyProd (fun j : Fin k ↦ t j.succ)) - 1) ≤
        LinearMap.range (extRep cs (t 0) - 1) ⊔
          LinearMap.range (extRep cs (HurwitzAction.monodromyProd
            (fun j : Fin k ↦ t j.succ)) - 1) := by
      rintro _ ⟨p, rfl⟩
      rw [show (extRep cs (t 0 *
          HurwitzAction.monodromyProd (fun j : Fin k ↦ t j.succ)) - 1) p =
        (extRep cs (t 0) - 1) (extRep cs
          (HurwitzAction.monodromyProd (fun j : Fin k ↦ t j.succ)) p) +
        (extRep cs (HurwitzAction.monodromyProd (fun j : Fin k ↦ t j.succ)) - 1) p by
          simp [map_mul]]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
    exact hmul.trans (sup_le
      (hu₀.trans (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨0, rfl⟩)))
      (hu_tail.trans (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.succ, rfl⟩))))

/-- **Reflection-length lower bound for parabolic Coxeter elements**: if `l : List B` has pairwise
distinct letters and `t : Fin k → W` is a tuple of reflections with monodromy product
`cs.wordProd l`, then `l.length ≤ k`. -/
theorem length_le_of_monodromyProd_eq_wordProd (cs : CoxeterSystem M W)
    {l : List B} (hl : l.Nodup) {k : ℕ} {t : Fin k → W}
    (ht : ∀ j, cs.IsReflection (t j))
    (hprod : HurwitzAction.monodromyProd t = cs.wordProd l) :
    l.length ≤ k := by
  classical
  obtain ⟨u, hu⟩ := range_extRep_monodromyProd_sub_one_le cs t ht
  rw [hprod] at hu
  have hinj := List.nodup_iff_injective_getElem.mp hl
  let v : Fin l.length → (B →₀ ℝ) × (B → ℝ) := fun r ↦
    (extRep cs (cs.wordProd l) - 1) (0, Pi.single (l[r.val]'r.isLt) (1 : ℝ))
  have hv_eval (r : Fin l.length) :
      v r = (-cs.geometricRepresentation (cs.wordProd (l.take r.val))
        (Finsupp.single (l[r.val]'r.isLt) 1), 0) := by
    let f : B → ℝ := Pi.single (l[r.val]'r.isLt) (1 : ℝ)
    have hf_ne {j : ℕ} (hj : j < l.length) (hne : j ≠ r.val) : f (l[j]'hj) = 0 :=
      Pi.single_eq_of_ne (fun heq ↦ hne (congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := r) heq))) _
    have hf_drop : ∀ b ∈ l.drop (r.val + 1), f b = 0 := fun b hb ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      rw [List.getElem_drop]; exact hf_ne (by rw [List.length_drop] at hj; omega) (by omega)
    have hf_take : ∀ b ∈ l.take r.val, f b = 0 := fun b hb ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      rw [List.getElem_take]; rw [List.length_take] at hj; exact hf_ne (by omega) (by omega)
    have hsplit : cs.wordProd l = cs.wordProd (l.take r.val) * cs.simple (l[r.val]'r.isLt) *
        cs.wordProd (l.drop (r.val + 1)) := by
      conv_lhs => rw [← List.take_append_drop r.val l, List.drop_eq_getElem_cons r.isLt]
      rw [cs.wordProd_append, cs.wordProd_cons, mul_assoc]
    have hact : extRep cs (cs.wordProd l) (0, f) =
        (-cs.geometricRepresentation (cs.wordProd (l.take r.val))
          (Finsupp.single (l[r.val]'r.isLt) 1), f) := by
      rw [hsplit, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        extRep_wordProd_apply_of_notMem cs hf_drop, map_zero, extRep_simple, extReflection_apply,
        map_zero, zero_sub, show f (l[r.val]'r.isLt) = 1 from Pi.single_eq_same _ _, one_smul,
        extRep_wordProd_apply_of_notMem cs hf_take, map_neg]
    change (extRep cs (cs.wordProd l) - 1) (0, f) = _
    rw [LinearMap.sub_apply, one_apply_eq_self, hact]; ext x <;> simp
  have hv_coord (r s : Fin l.length) :
      (r.val < s.val → (v r).1 (l[s.val]'s.isLt) = 0) ∧ (r = s →
          (v r).1 (l[s.val]'s.isLt) = -1) := by
    have hnot (hrs : r.val ≤ s.val) : l[s.val]'s.isLt ∉ l.take r.val := fun hmem ↦ by
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      rw [List.getElem_take] at hjeq; rw [List.length_take] at hj
      have hjl : j < l.length := by have := List.length_take_le' r.val l; omega
      have hval := congrArg Fin.val (hinj (a₁ := ⟨j, hjl⟩) (a₂ := s) hjeq)
      simp only at hval; omega
    refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
    · rw [hv_eval r, neg_apply,
        geometricRepresentation_wordProd_apply_of_notMem cs (hnot hlt.le)]
      have hne : l[s.val]'s.isLt ≠ l[r.val]'r.isLt := fun h ↦ by
        have := congrArg Fin.val (hinj (a₁ := s) (a₂ := r) h); omega
      simp [hne]
    · subst heq
      rw [hv_eval r, neg_apply,
        geometricRepresentation_wordProd_apply_of_notMem cs (hnot le_rfl)]; simp
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    suffices ∀ (d : ℕ) (r : Fin l.length), l.length - 1 - r.val = d → g r = 0 from
      fun r ↦ this _ r rfl
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro r hr
      let ev : ((B →₀ ℝ) × (B → ℝ)) →ₗ[ℝ] ℝ :=
        (FunLike.evalLinearMap ℝ (B →₀ ℝ) (l[r.val]'r.isLt)).comp
          (LinearMap.fst ℝ (B →₀ ℝ) (B → ℝ))
      have heval := congrArg ev hg
      rw [map_sum, map_zero] at heval
      have hterm : ∀ s ∈ Finset.univ, s ≠ r → ev (g s • v s) = 0 := fun s _ hsr ↦ by
        simp only [ev, LinearMap.comp_apply, LinearMap.fst_apply, FunLike.evalLinearMap_apply,
          Prod.smul_fst, smul_apply, smul_eq_mul]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hsr) with hlt | hgt
        · rw [(hv_coord s r).1 hlt, mul_zero]
        · rw [ih (l.length - 1 - s.val) (by omega) s rfl, zero_mul]
      rw [Finset.sum_eq_single r hterm (by simp)] at heval
      simp only [ev, LinearMap.comp_apply, LinearMap.fst_apply, FunLike.evalLinearMap_apply,
        Prod.smul_fst, smul_apply, smul_eq_mul, (hv_coord r r).2 rfl] at heval
      linarith
  have hli' : LinearIndependent ℝ (fun r : Fin l.length ↦
      (⟨v r, hu (LinearMap.mem_range_self _ _)⟩ : Submodule.span ℝ (Set.range u))) :=
    hli.of_comp (Submodule.span ℝ (Set.range u)).subtype
  have hfin : Module.Finite ℝ (Submodule.span ℝ (Set.range u)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range u)
  calc l.length = Fintype.card (Fin l.length) := (Fintype.card_fin _).symm
    _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) := hli'.fintype_card_le_finrank
    _ ≤ (Set.range u).toFinset.card := finrank_span_le_card (Set.range u)
    _ = (Finset.univ.image u).card := by rw [Set.toFinset_range]
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = k := Fintype.card_fin k

end ExtendedRepresentation

/-! ### Hurwitz transitivity on reflection factorizations of parabolic Coxeter elements -/

section ParabolicHurwitz

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private def partialProd {m : ℕ} (t : Fin m → W) (j : ℕ) : W := ((List.ofFn t).take j).prod

private lemma partialProd_succ {m : ℕ} (t : Fin m → W) {j : ℕ} (hj : j < m) :
    partialProd t (j + 1) = partialProd t j * t ⟨j, hj⟩ := by
  rw [partialProd, partialProd, List.take_add_one,
    List.getElem?_eq_getElem (by simpa using hj), Option.toList_some, List.prod_append,
    List.prod_singleton, List.getElem_ofFn]

private lemma partialProd_mul_drop {m : ℕ} (t : Fin m → W) (j : ℕ) :
    partialProd t j * ((List.ofFn t).drop j).prod = HurwitzAction.monodromyProd t := by
  rw [partialProd, ← List.prod_append, List.take_append_drop, HurwitzAction.monodromyProd_def]

private lemma partialProd_hurwitzGenFun_of_ne {m : ℕ} (i : Fin (m - 1)) (t : Fin m → W)
    {k : ℕ} (hk : k ≠ i.val + 1) :
    partialProd (HurwitzAction.hurwitzGenFun i t) k = partialProd t k := by
  have hi1 : i.val + 1 < m := by omega
  have htake_le (r : ℕ) (hr : r ≤ i.val) :
      partialProd (HurwitzAction.hurwitzGenFun i t) r = partialProd t r := by
    rw [partialProd, partialProd]; congr 1
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    rw [List.length_take, List.length_ofFn] at hj₁
    rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    exact HurwitzAction.hurwitzGenFun_of_ne i t (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega)
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact htake_le k (by omega)
  · suffices ∀ d : ℕ, partialProd (HurwitzAction.hurwitzGenFun i t) (i.val + 2 + d) =
        partialProd t (i.val + 2 + d) by
      simpa only [show i.val + 2 + (k - (i.val + 2)) = k by omega] using this (k - (i.val + 2))
    intro d
    induction d with
    | zero =>
      rw [add_zero, show i.val + 2 = (i.val + 1) + 1 by omega, partialProd_succ _ hi1,
        partialProd_succ _ (by omega), partialProd_succ t hi1, partialProd_succ t (by omega),
        htake_le i.val le_rfl]
      have hs : (⟨i.val, by omega⟩ : Fin m) = TauCeti.BraidGroup.strand i := Fin.ext (by simp)
      have hss : (⟨i.val + 1, hi1⟩ : Fin m) = TauCeti.BraidGroup.strandSucc i := Fin.ext (by simp)
      rw [hs, hss, HurwitzAction.hurwitzGenFun_strand,
        HurwitzAction.hurwitzGenFun_strandSucc]; group
    | succ d ih =>
      by_cases hlt' : i.val + 2 + d < m
      · rw [← add_assoc, partialProd_succ _ hlt', partialProd_succ t hlt', ih]
        congr 1; exact HurwitzAction.hurwitzGenFun_of_ne i t (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)
      · rw [partialProd, partialProd, List.take_of_length_le (by simp; omega),
          List.take_of_length_le (by simp; omega), ← HurwitzAction.monodromyProd_def,
          ← HurwitzAction.monodromyProd_def, HurwitzAction.monodromyProd_hurwitzGenFun]

private lemma partialProd_hurwitzGenInvFun_of_ne {m : ℕ} (i : Fin (m - 1)) (t : Fin m → W)
    {k : ℕ} (hk : k ≠ i.val + 1) :
    partialProd (HurwitzAction.hurwitzGenInvFun i t) k = partialProd t k := by
  simpa only [HurwitzAction.hurwitzGenFun_hurwitzGenInvFun] using
    (partialProd_hurwitzGenFun_of_ne i (HurwitzAction.hurwitzGenInvFun i t) hk).symm

private noncomputable def partialLengthSum {m : ℕ} (t : Fin m → W) : ℕ :=
  ∑ j ∈ Finset.range m, cs.length (partialProd t j)

private lemma partialLengthSum_lt_of_eq_of_ne {m : ℕ} {t t' : Fin m → W} {j : ℕ} (hj : j < m)
    (hne : ∀ k ≠ j, partialProd t' k = partialProd t k)
    (hlt : cs.length (partialProd t' j) < cs.length (partialProd t j)) :
    partialLengthSum cs t' < partialLengthSum cs t :=
  Finset.sum_lt_sum (fun k _ ↦ by
    by_cases hk : k = j
    · subst hk; exact hlt.le
    · rw [hne k hk]) ⟨j, Finset.mem_range.mpr hj, hlt⟩

private lemma length_mod_two_partialProd {m : ℕ} {t : Fin m → W}
    (ht : ∀ j, cs.IsReflection (t j)) :
    ∀ j ≤ m, cs.length (partialProd t j) % 2 = j % 2
  | 0, _ => by simp [partialProd]
  | j + 1, hj => by
    rw [partialProd_succ t (by omega)]
    have hpar := congrArg Multiplicative.toAdd
      (map_mul cs.lengthParity (partialProd t j) (t ⟨j, by omega⟩))
    rw [cs.lengthParity_eq_ofAdd_length, cs.lengthParity_eq_ofAdd_length,
      cs.lengthParity_eq_ofAdd_length, ← ofAdd_add] at hpar
    simp only [toAdd_ofAdd] at hpar
    have hodd : ((cs.length (t ⟨j, by omega⟩) : ℕ) : ZMod 2) = 1 := by
      rcases (ht ⟨j, by omega⟩).odd_length with ⟨d, hd⟩
      rw [hd]; push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    rw [hodd] at hpar
    have hdiv := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
      (by simpa [Nat.cast_add] using hpar :
        (cs.length (partialProd t j * t ⟨j, by omega⟩) : ZMod 2) =
          ((cs.length (partialProd t j) + 1 : ℕ) : ZMod 2))
    have := length_mod_two_partialProd ht j (by omega); omega

private lemma le_length_partialProd {l : List B} (hl : l.Nodup) {m : ℕ} (hlen : l.length = m)
    {t : Fin m → W} (ht : ∀ j, cs.IsReflection (t j))
    (hprod : HurwitzAction.monodromyProd t = cs.wordProd l) :
    ∀ j ≤ m, j ≤ cs.length (partialProd t j) := by
  intro j hj
  obtain ⟨ω, hω, hω_prod⟩ := cs.exists_isReduced (partialProd t j)
  let u : Fin (ω.length + (m - j)) → W := fun a ↦
    if h : a.val < ω.length then cs.simple (ω[a.val]'h) else t ⟨j + (a.val - ω.length), by omega⟩
  have hu_list : List.ofFn u = ω.map cs.simple ++ (List.ofFn t).drop j := by
    refine List.ext_getElem (by simp) fun idx h₁ _ ↦ ?_
    rw [List.getElem_ofFn]; dsimp only [u]; split_ifs with hlt
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_drop, List.getElem_ofFn]
      congr 1; ext; simp [List.length_map]
  have hu_prod : HurwitzAction.monodromyProd u = cs.wordProd l := by
    rw [HurwitzAction.monodromyProd_def, hu_list, List.prod_append, ← CoxeterSystem.wordProd,
      ← hω_prod, partialProd_mul_drop, hprod]
  have hbound := length_le_of_monodromyProd_eq_wordProd cs hl
    (fun a ↦ by dsimp only [u]; split_ifs; exacts [cs.isReflection_simple _, ht _]) hu_prod
  have hr_eq : ω.length = cs.length (partialProd t j) := hω_prod ▸ hω.eq.symm
  omega

private lemma partialProd_ne_adjacent {l : List B} (hl : l.Nodup) {m : ℕ} (hlen : l.length = m)
    {t : Fin m → W} (ht : ∀ j, cs.IsReflection (t j))
    (hprod : HurwitzAction.monodromyProd t = cs.wordProd l) (i : Fin (m - 1)) :
    t (TauCeti.BraidGroup.strand i) ≠ t (TauCeti.BraidGroup.strandSucc i) := by
  intro heq
  have hi2 := i.isLt; set j := i.val
  let u : Fin (m - 2) → W := fun a ↦
    if h : a.val < j then t ⟨a.val, by omega⟩ else t ⟨a.val + 2, by omega⟩
  have hu_list : List.ofFn u = (List.ofFn t).take j ++ (List.ofFn t).drop (j + 2) := by
    refine List.ext_getElem (by simp; omega) fun idx h₁ _ ↦ ?_
    rw [List.getElem_ofFn]; dsimp only [u]; split_ifs with hlt
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_drop, List.getElem_ofFn]
      simp only [List.length_take, List.length_ofFn, Nat.min_eq_left (by omega : j ≤ m)]
      congr 1; ext; dsimp; omega
  have hcancel : partialProd t (j + 2) = partialProd t j := by
    rw [show j + 2 = (j + 1) + 1 by omega, partialProd_succ t (by omega),
      partialProd_succ t (by omega),
      show (⟨j, by omega⟩ : Fin m) = TauCeti.BraidGroup.strand i from Fin.ext (by simp [j]),
      show (⟨j + 1, by omega⟩ : Fin m) = TauCeti.BraidGroup.strandSucc i from
        Fin.ext (by simp [j]),
      heq, mul_assoc, (ht _).mul_self, mul_one]
  have hu_prod : HurwitzAction.monodromyProd u = cs.wordProd l := by
    rw [HurwitzAction.monodromyProd_def, hu_list, List.prod_append, ← partialProd,
      ← hcancel, partialProd_mul_drop, hprod]
  have hbound := length_le_of_monodromyProd_eq_wordProd cs hl
    (fun a ↦ by dsimp only [u]; split_ifs <;> exact ht _) hu_prod
  omega

private lemma length_partialProd_eq_of_min {l : List B} (hl : l.Nodup) {m : ℕ} (hlen : l.length = m)
    {t : Fin m → W} (ht : ∀ j, cs.IsReflection (t j))
    (hprod : HurwitzAction.monodromyProd t = cs.wordProd l)
    (hmin : ∀ t' : Fin m → W, HurwitzAction.HurwitzEquiv t t' →
      partialLengthSum cs t ≤ partialLengthSum cs t') :
    ∀ j ≤ m, cs.length (partialProd t j) = j := by
  have hge := le_length_partialProd cs hl hlen ht hprod
  have hmod := length_mod_two_partialProd cs ht
  have hm_len : cs.length (partialProd t m) = m := by
    rw [partialProd, List.take_of_length_le (by simp), ← HurwitzAction.monodromyProd_def,
      hprod, (cs.isReduced_of_nodup hl).eq, hlen]
  by_contra hnot; push Not at hnot; obtain ⟨j₀, hj₀_le, hj₀_ne⟩ := hnot
  let Δ : ℕ → ℕ := fun j ↦ cs.length (partialProd t j) - j
  set Mmax := (Finset.range (m + 1)).sup Δ
  have hMmax_pos : 0 < Mmax := by
    have := hge j₀ hj₀_le
    exact (by dsimp only [Δ]; omega : 0 < Δ j₀).trans_le
      (Finset.le_sup (f := Δ) (Finset.mem_range.mpr (by omega)))
  set S := (Finset.range (m + 1)).filter (fun j ↦ Δ j = Mmax)
  have hS_ne : S.Nonempty := by
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup (Finset.range (m + 1))
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) Δ
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjeq.symm⟩⟩
  set j := S.max' hS_ne
  have hj_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem.1)
  have hΔj : Δ j = Mmax := hj_mem.2
  have hj_pos : 0 < j := by
    by_contra h0; have h := hΔj; rw [show j = 0 by omega] at h
    simp [Δ, partialProd] at h; omega
  have hj_lt : j < m := by
    by_contra hm'; have h := hΔj; rw [show j = m by omega] at h
    simp [Δ, hm_len] at h; omega
  have hΔ_prev : Δ (j - 1) ≤ Δ j :=
    hΔj ▸ Finset.le_sup (f := Δ) (Finset.mem_range.mpr (by omega))
  have hΔ_next_lt : Δ (j + 1) < Δ j := by
    have hle := Finset.le_sup (f := Δ) (Finset.mem_range.mpr (by omega : j + 1 < m + 1))
    have hne : Δ (j + 1) ≠ Mmax := fun heq ↦ by
      have := Finset.le_max' S (j + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩); omega
    omega
  have hprev_lt : cs.length (partialProd t (j - 1)) < cs.length (partialProd t j) := by
    have := hge (j - 1) (by omega); have := hge j hj_le; dsimp only [Δ] at hΔ_prev; omega
  have hnext_lt : cs.length (partialProd t (j + 1)) < cs.length (partialProd t j) := by
    have := hge (j + 1) (by omega); have := hge j hj_le
    have := hmod (j + 1) (by omega); have := hmod j hj_le; dsimp only [Δ] at hΔ_next_lt; omega
  let i : Fin (m - 1) := ⟨j - 1, by omega⟩
  have hi_eq : i.val + 1 = j := by dsimp [i]; omega
  set a := t (TauCeti.BraidGroup.strand i); set b := t (TauCeti.BraidGroup.strandSucc i)
  have hxa_eq : partialProd t j * a = partialProd t (j - 1) := by
    have h1 : partialProd t j = partialProd t (j - 1) * a := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, partialProd_succ t (by omega)]
      exact congrArg (partialProd t (j - 1) * ·) (congrArg t (Fin.ext (by simp [i])))
    rw [h1, mul_assoc, (ht _).mul_self, mul_one]
  have hxb_eq : partialProd t j * b = partialProd t (j + 1) := by
    rw [partialProd_succ t hj_lt]
    exact congrArg (partialProd t j * ·) (congrArg t (Fin.ext (by simp [i]; omega)))
  have hs : (⟨i.val, by omega⟩ : Fin m) = TauCeti.BraidGroup.strand i := Fin.ext (by simp)
  rcases cs.exists_mul_mul_length_lt_of_isReflection_ne (ht _) (ht _)
      (partialProd_ne_adjacent cs hl hlen ht hprod i) (hxa_eq.symm ▸ hprev_lt)
      (hxb_eq.symm ▸ hnext_lt) with h1 | h2
  · refine (hmin _ (HurwitzAction.hurwitzEquiv_iff.mpr
        ⟨(TauCeti.BraidGroup.sigma i)⁻¹,
          HurwitzAction.hurwitzHom_inv_sigma_apply i t⟩)).not_gt
      (partialLengthSum_lt_of_eq_of_ne cs (by omega)
        (fun k hk ↦ partialProd_hurwitzGenInvFun_of_ne i t hk) ?_)
    have hat : partialProd (HurwitzAction.hurwitzGenInvFun i t) (i.val + 1) =
        partialProd t (i.val + 1) * a * b := by
      rw [partialProd_succ _ (by omega), partialProd_hurwitzGenInvFun_of_ne i t (by omega), hs,
        HurwitzAction.hurwitzGenInvFun_strand, partialProd_succ t (by omega), hs,
        mul_assoc (partialProd t i.val), (ht _).mul_self, mul_one]
    rwa [hat, hi_eq]
  · refine (hmin _ (HurwitzAction.hurwitzEquiv_iff.mpr
        ⟨TauCeti.BraidGroup.sigma i, HurwitzAction.hurwitzHom_sigma_apply i t⟩)).not_gt
      (partialLengthSum_lt_of_eq_of_ne cs (by omega)
        (fun k hk ↦ partialProd_hurwitzGenFun_of_ne i t hk) ?_)
    have hat : partialProd (HurwitzAction.hurwitzGenFun i t) (i.val + 1) =
        partialProd t (i.val + 1) * b * a := by
      rw [partialProd_succ _ (by omega), partialProd_hurwitzGenFun_of_ne i t (by omega), hs,
        HurwitzAction.hurwitzGenFun_strand, partialProd_succ t (by omega), hs, (ht _).inv]
      dsimp only [a, b]; group
    rwa [hat, hi_eq]

private def slideTuple {n : ℕ} (l : List B) (hlen : l.length = n + 1)
    (k : ℕ) (hk : k < n + 1) (p : ℕ) (hp : p ≤ n) : Fin (n + 1) → W := fun j ↦
  if h1 : j.val < k then cs.simple (l[j.val]'(by omega))
  else if h2 : j.val < p then cs.simple (l[j.val + 1]'(by omega))
  else if j.val = p then
    (cs.wordProd ((l.drop (k + 1)).take (p - k)))⁻¹ * cs.simple (l[k]'(by omega)) *
      cs.wordProd ((l.drop (k + 1)).take (p - k))
  else cs.simple (l[j.val]'(by omega))

private lemma slideTuple_step {n : ℕ} (l : List B) (hlen : l.length = n + 1)
    (k : ℕ) (hk : k < n + 1) {p : ℕ} (hkp : k ≤ p) (hpn : p < n) :
    HurwitzAction.hurwitzGenFun (n := n + 1) ⟨p, by omega⟩
        (slideTuple cs l hlen k hk (p + 1) (by omega)) =
      slideTuple cs l hlen k hk p (by omega) := by
  let i : Fin ((n + 1) - 1) := ⟨p, by omega⟩
  change HurwitzAction.hurwitzGenFun i (slideTuple cs l hlen k hk (p + 1) (by omega)) =
    slideTuple cs l hlen k hk p (by omega)
  have hst : (TauCeti.BraidGroup.strand i).val = p := by simp [i]
  have hsst : (TauCeti.BraidGroup.strandSucc i).val = p + 1 := by simp [i]
  have htake : (l.drop (k + 1)).take (p + 1 - k) =
      (l.drop (k + 1)).take (p - k) ++ [l[p + 1]'(by omega)] := by
    rw [show p + 1 - k = (p - k) + 1 by omega, List.take_add_one,
      List.getElem?_eq_getElem (by rw [List.length_drop]; omega), Option.toList_some,
      List.getElem_drop]
    have hp1 : k + 1 + (p - k) = p + 1 := by omega
    simp only [hp1]
  ext j
  by_cases hj1 : j = TauCeti.BraidGroup.strand i
  · rw [hj1, HurwitzAction.hurwitzGenFun_strand]; unfold slideTuple
    simp only [hst, hsst, show ¬ p < k by omega, show ¬ p + 1 < k by omega,
      show p < p + 1 by omega, lt_irrefl, ↓reduceDIte, ↓reduceIte, htake,
      cs.wordProd_append, cs.wordProd_singleton, mul_inv_rev]; group
  · by_cases hj2 : j = TauCeti.BraidGroup.strandSucc i
    · rw [hj2, HurwitzAction.hurwitzGenFun_strandSucc]; unfold slideTuple
      simp only [hst, hsst, show ¬ p < k by omega, show ¬ p + 1 < k by omega,
        show p < p + 1 by omega, show ¬ p + 1 < p by omega, show p + 1 ≠ p by omega,
        ↓reduceDIte, ↓reduceIte]
    · rw [HurwitzAction.hurwitzGenFun_of_ne i _ hj1 hj2]
      have hjp : j.val ≠ p := fun h ↦ hj1 (Fin.ext (by rw [hst, h]))
      have hjp1 : j.val ≠ p + 1 := fun h ↦ hj2 (Fin.ext (by rw [hsst, h]))
      unfold slideTuple
      by_cases hjk : j.val < k
      · simp [hjk]
      · by_cases hjlt : j.val < p
        · simp [hjk, hjlt, show j.val < p + 1 by omega]
        · simp [hjk, hjlt, show ¬ j.val < p + 1 by omega, hjp, hjp1]

private lemma hurwitzEquiv_slideTuple {n : ℕ} (l : List B) (hlen : l.length = n + 1)
    (k : ℕ) (hk : k < n + 1) :
    ∀ d : ℕ, (hd : k + d ≤ n) →
      HurwitzAction.HurwitzEquiv (slideTuple cs l hlen k hk (k + d) hd)
        (slideTuple cs l hlen k hk k (by omega))
  | 0, _ => HurwitzAction.HurwitzEquiv.refl _
  | d + 1, hd =>
    HurwitzAction.HurwitzEquiv.trans
      (HurwitzAction.hurwitzEquiv_iff.mpr
        ⟨TauCeti.BraidGroup.sigma ⟨k + d, by omega⟩,
          (HurwitzAction.hurwitzHom_sigma_apply _ _).trans
            (slideTuple_step cs l hlen k hk (by omega) (by omega))⟩)
      (hurwitzEquiv_slideTuple l hlen k hk d (by omega))

private lemma hurwitzEquiv_simple_aux : ∀ (m : ℕ) {l : List B}, l.Nodup → (hlen : l.length = m) →
    ∀ {t : Fin m → W}, (∀ i, cs.IsReflection (t i)) →
    HurwitzAction.monodromyProd t = cs.wordProd l →
    HurwitzAction.HurwitzEquiv t (fun i : Fin m ↦ cs.simple (l[i.val]'(by omega)))
  | 0, _, _, _, _, _, _ => by
    convert HurwitzAction.HurwitzEquiv.refl _
  | n + 1, l, hl, hlen, t, ht, hprod => by
    classical
    have hex : ∃ s : ℕ, ∃ t' : Fin (n + 1) → W,
        HurwitzAction.HurwitzEquiv t t' ∧ partialLengthSum cs t' = s :=
      ⟨partialLengthSum cs t, t, HurwitzAction.HurwitzEquiv.refl t, rfl⟩
    obtain ⟨t', htt', htsum⟩ := Nat.find_spec hex
    have ht'_min : ∀ t'' : Fin (n + 1) → W, HurwitzAction.HurwitzEquiv t' t'' →
        partialLengthSum cs t' ≤ partialLengthSum cs t'' := fun t'' h'' ↦
      htsum ▸ Nat.find_min' hex ⟨t'', htt'.trans h'', rfl⟩
    have ht'_refl : ∀ i, cs.IsReflection (t' i) := by
      rcases HurwitzAction.hurwitzEquiv_iff.mp htt' with ⟨b, rfl⟩; intro j
      rcases isConj_iff.mp (HurwitzAction.isConj_hurwitzHom_apply b t j).symm with ⟨c, hc⟩
      exact hc ▸ (ht _).conj c
    have ht'_prod : HurwitzAction.monodromyProd t' = cs.wordProd l :=
      htt'.monodromyProd_eq.symm.trans hprod
    have hplen := length_partialProd_eq_of_min cs hl hlen ht'_refl ht'_prod ht'_min
    set g := t' (Fin.last n)
    have hlast : cs.wordProd l * g = partialProd t' n := by
      have htake_full : (List.ofFn t').take (n + 1) = List.ofFn t' :=
        List.take_of_length_le (by simp)
      rw [← ht'_prod, HurwitzAction.monodromyProd_def, ← htake_full]
      change partialProd t' (n + 1) * g = partialProd t' n
      rw [partialProd_succ t' (Nat.lt_succ_self n), mul_assoc,
        show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl,
        (ht'_refl (Fin.last n)).mul_self, mul_one]
    have hr_inv : cs.IsRightInversion (cs.wordProd l) g :=
      ⟨ht'_refl (Fin.last n), by
        rw [hlast, hplen n (Nat.le_succ n), (cs.isReduced_of_nodup hl).eq, hlen]
        exact Nat.lt_succ_self n⟩
    obtain ⟨k, hk_seq, hk_eq⟩ :=
      List.mem_iff_getElem.mp (cs.mem_rightInvSeq_of_isRightInversion l hr_inv)
    have hk : k < n + 1 := by rw [cs.length_rightInvSeq, hlen] at hk_seq; exact hk_seq
    have hdel : partialProd t' n = cs.wordProd (l.eraseIdx k) := by
      rw [← hlast, ← hk_eq, ← List.getD_eq_getElem (cs.rightInvSeq l) 1 hk_seq,
        cs.wordProd_mul_getD_rightInvSeq]
    have htk : g = (cs.wordProd (l.drop (k + 1)))⁻¹ * cs.simple (l[k]'(by omega)) *
        cs.wordProd (l.drop (k + 1)) := by
      rw [← hk_eq, cs.getElem_rightInvSeq l k (by omega), List.getElem?_eq_getElem (by omega)]; simp
    let tInit : Fin n → W := fun j ↦ t' j.castSucc
    have htInit_prod : HurwitzAction.monodromyProd tInit = cs.wordProd (l.eraseIdx k) := by
      have hlist : List.ofFn tInit = (List.ofFn t').take n :=
        List.ext_getElem (by simp) fun j _ _ ↦ by
          rw [List.getElem_ofFn, List.getElem_take, List.getElem_ofFn]; rfl
      rw [HurwitzAction.monodromyProd_def, hlist, ← partialProd, hdel]
    have herase_len : (l.eraseIdx k).length = n := by
      rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega
    have hIH := hurwitzEquiv_simple_aux n (hl.eraseIdx k) herase_len
      (fun j ↦ ht'_refl j.castSucc) htInit_prod
    let targetInit : Fin n → W := fun j ↦ cs.simple ((l.eraseIdx k)[j.val]'(by omega))
    have hstep1 : HurwitzAction.HurwitzEquiv t' (Fin.snoc targetInit g) := by
      have hsnoc_eq : Fin.snoc tInit g = t' := by
        ext j; refine Fin.lastCases (by rw [Fin.snoc_last]) (fun i ↦ by rw [Fin.snoc_castSucc]) j
      have hsnoc : HurwitzAction.HurwitzEquiv (Fin.snoc tInit g) (Fin.snoc targetInit g) := by
        cases n with
        | zero => convert HurwitzAction.HurwitzEquiv.refl _
        | succ _ => exact hIH.snoc g
      rwa [hsnoc_eq] at hsnoc
    have hslide_n : Fin.snoc targetInit g = slideTuple cs l hlen k hk n le_rfl := by
      have htake_full : (l.drop (k + 1)).take (n - k) = l.drop (k + 1) :=
        List.take_of_length_le (by rw [List.length_drop]; omega)
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_last]; unfold slideTuple
        simp only [Fin.val_last, show ¬ n < k by omega, lt_irrefl, ↓reduceDIte, ↓reduceIte,
          htake_full, htk]
      · rw [Fin.snoc_castSucc]; unfold slideTuple; dsimp only [targetInit]
        simp only [Fin.val_castSucc]
        by_cases hik : i.val < k
        · simp only [hik, ↓reduceDIte]; congr 1
          exact List.getElem_eraseIdx_of_lt (by omega) hik
        · simp only [hik, i.isLt, ↓reduceDIte]; congr 1
          exact List.getElem_eraseIdx_of_ge (by omega) (by omega)
    have hslide_k : slideTuple cs l hlen k hk k (by omega) =
        fun j : Fin (n + 1) ↦ cs.simple (l[j.val]'(by omega)) := by
      ext j; unfold slideTuple
      by_cases hjk : j.val < k
      · simp [hjk]
      · by_cases hjeq : j.val = k <;> simp [hjk, hjeq]
    have hstep2 : HurwitzAction.HurwitzEquiv
        (slideTuple cs l hlen k hk n le_rfl) (slideTuple cs l hlen k hk k (by omega)) := by
      have hkn : k + (n - k) = n := by omega
      have heq_t : slideTuple cs l hlen k hk (k + (n - k)) (by omega) =
          slideTuple cs l hlen k hk n le_rfl := by
        ext j; unfold slideTuple; simp only [hkn]
      exact heq_t ▸ hurwitzEquiv_slideTuple cs l hlen k hk (n - k) (by omega)
    exact htt'.trans (hslide_k ▸ (hslide_n ▸ hstep1).trans hstep2)

/-- **Baumeister–Dyer–Stump–Wegener / Igusa–Schiffler Hurwitz transitivity** (canonical target
form): for any list `l : List B` with pairwise distinct entries and any `l.length`-tuple of
reflections `t : Fin l.length → W` whose monodromy product equals the parabolic Coxeter element
`cs.wordProd l`, `t` is Hurwitz equivalent to `fun i ↦ cs.simple (l.get i)`. -/
theorem hurwitzEquiv_simple_of_monodromyProd_eq_wordProd
    {l : List B} (hl : l.Nodup) {t : Fin l.length → W}
    (ht : ∀ i, cs.IsReflection (t i))
    (hprod : HurwitzAction.monodromyProd t = cs.wordProd l) :
    HurwitzAction.HurwitzEquiv t (fun i ↦ cs.simple (l.get i)) :=
  hurwitzEquiv_simple_aux cs l.length hl rfl ht hprod

/-- **Baumeister–Dyer–Stump–Wegener / Igusa–Schiffler Hurwitz transitivity**: the Hurwitz action
of `TauCeti.BraidGroup l.length` on the set of `l.length`-tuples of reflections multiplying to a
parabolic Coxeter element `cs.wordProd l` (`l.Nodup`) is transitive. -/
theorem hurwitzEquiv_of_monodromyProd_eq_wordProd
    {l : List B} (hl : l.Nodup) {t₁ t₂ : Fin l.length → W}
    (ht₁ : ∀ i, cs.IsReflection (t₁ i)) (ht₂ : ∀ i, cs.IsReflection (t₂ i))
    (hprod₁ : HurwitzAction.monodromyProd t₁ = cs.wordProd l)
    (hprod₂ : HurwitzAction.monodromyProd t₂ = cs.wordProd l) :
    HurwitzAction.HurwitzEquiv t₁ t₂ :=
  (cs.hurwitzEquiv_simple_of_monodromyProd_eq_wordProd hl ht₁ hprod₁).trans
    (cs.hurwitzEquiv_simple_of_monodromyProd_eq_wordProd hl ht₂ hprod₂).symm

end ParabolicHurwitz

/-! ### Nontrivial witnesses on `Equiv.Perm (Fin 3)` and `Equiv.Perm (Fin 4)` -/

section Witnesses

/-- Nontrivial witness for `CoxeterSystem.exists_mul_mul_length_lt_of_isReflection_ne` on
`TauCeti.permCoxeterSystem 3`: the longest element `w₀ = s₀ s₁ s₀` has distinct right reflection
inversions `s₀` and `s₁`, and multiplying on the right by `s₀ * s₁` or `s₁ * s₀` strictly lowers
its Coxeter length. -/
theorem exists_mul_mul_length_lt_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    let x := cs.simple 0 * cs.simple 1 * cs.simple 0
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      cs.IsReflection (cs.simple 0) ∧ cs.IsReflection (cs.simple 1) ∧
      cs.simple 0 ≠ cs.simple 1 ∧
      cs.length (x * cs.simple 0) < cs.length x ∧
      cs.length (x * cs.simple 1) < cs.length x ∧
      (cs.length (x * cs.simple 0 * cs.simple 1) < cs.length x ∨
        cs.length (x * cs.simple 1 * cs.simple 0) < cs.length x) := by
  intro cs x
  have h01 : cs.simple 0 ≠ cs.simple 1 := fun h ↦ absurd (cs.simple_injective h) (by decide)
  have hl01 : cs.length (cs.simple 0 * cs.simple 1) = 2 := by
    simpa [cs.wordProd_cons] using (cs.isReduced_of_nodup (l := [0, 1]) (by decide)).eq
  have hl10 : cs.length (cs.simple 1 * cs.simple 0) = 2 := by
    simpa [cs.wordProd_cons] using (cs.isReduced_of_nodup (l := [1, 0]) (by decide)).eq
  have hbraid : x = cs.simple 1 * cs.simple 0 * cs.simple 1 := by
    have hpow : (cs.simple 0 * cs.simple 1) ^ 3 = 1 := by
      simpa [show CoxeterMatrix.A 2 0 1 = 3 by decide] using cs.simple_mul_simple_pow 0 1
    calc x = (x * (cs.simple 1 * cs.simple 0 * cs.simple 1)) *
            (cs.simple 1 * cs.simple 0 * cs.simple 1) := by
          simp only [mul_assoc, cs.simple_mul_simple_cancel_left, cs.simple_mul_simple_self,
            mul_one]
      _ = cs.simple 1 * cs.simple 0 * cs.simple 1 := by
          rw [show x * (cs.simple 1 * cs.simple 0 * cs.simple 1) = 1 by
            simpa [x, pow_succ, mul_assoc] using hpow, one_mul]
  have hx_len : cs.length x = 3 := by
    have hle : cs.length x ≤ 3 :=
      (by simp [x, cs.wordProd_cons, mul_assoc] : cs.wordProd [0, 1, 0] = x) ▸
        cs.length_wordProd_le [0, 1, 0]
    have hne1 : cs.length x ≠ 1 := fun h1 ↦ by
      obtain ⟨k, hk⟩ := cs.length_eq_one_iff.mp h1
      fin_cases k
      · exact h01 (by calc cs.simple 0 = cs.simple 0 * x * cs.simple 0 := by rw [hk]; simp
          _ = cs.simple 1 := by simp [x, mul_assoc])
      · have hsq : (cs.simple 0 * cs.simple 1) ^ 2 = 1 := by
          rw [show (cs.simple 0 * cs.simple 1) ^ 2 = x * cs.simple 1 by
            dsimp only [x]; rw [sq]; group, hk]
          exact cs.simple_mul_simple_self 1
        have hdvd := (cs.simple_mul_simple_pow_eq_one_iff 0 1 2).mp hsq
        rw [show CoxeterMatrix.A 2 0 1 = 3 by decide] at hdvd; omega
    have hrefl : cs.IsReflection x := ⟨cs.simple 0, 1, by simp [x]⟩
    rcases hrefl.odd_length with ⟨d, hd⟩; omega
  have hxa : cs.length (x * cs.simple 0) < cs.length x := by
    rw [show x * cs.simple 0 = cs.simple 0 * cs.simple 1 by simp [x, mul_assoc], hl01, hx_len]
    omega
  have hxb : cs.length (x * cs.simple 1) < cs.length x := by
    rw [show x * cs.simple 1 = cs.simple 1 * cs.simple 0 by rw [hbraid]; simp [mul_assoc],
      hl10, hx_len]
    omega
  exact ⟨inferInstance, cs.isReflection_simple 0, cs.isReflection_simple 1, h01, hxa, hxb,
    cs.exists_mul_mul_length_lt_of_isReflection_ne (cs.isReflection_simple 0)
      (cs.isReflection_simple 1) h01 hxa hxb⟩

/-- Nontrivial Hurwitz transitivity witness on `TauCeti.permCoxeterSystem 3`: the non-simple
reflection factorization `(s₀ s₁ s₀, s₀)` of the Coxeter element `s₀ s₁` is Hurwitz equivalent to
`(s₀, s₁)`. -/
theorem hurwitzEquiv_permThree_coxeter :
    let cs := TauCeti.permCoxeterSystem 3
    let t : Fin 2 → Equiv.Perm (Fin 3) := ![cs.simple 0 * cs.simple 1 * cs.simple 0, cs.simple 0]
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      t ≠ ![cs.simple 0, cs.simple 1] ∧
      HurwitzAction.HurwitzEquiv t ![cs.simple 0, cs.simple 1] := by
  intro cs t
  have ht : ∀ i : Fin 2, cs.IsReflection (t i) := fun i ↦ by
    fin_cases i; exacts [⟨cs.simple 0, 1, by simp [t]⟩, cs.isReflection_simple 0]
  have hprod : HurwitzAction.monodromyProd t = cs.wordProd [0, 1] := by
    rw [HurwitzAction.monodromyProd_two]; simp [t, cs.wordProd_cons, mul_assoc]
  have htarget : (fun i : Fin ([0, 1] : List (Fin 2)).length ↦
      cs.simple (([0, 1] : List (Fin 2)).get i)) = ![cs.simple 0, cs.simple 1] := by
    ext i; fin_cases i <;> rfl
  exact ⟨inferInstance, fun h ↦ absurd (cs.simple_injective (congrFun h 1)) (by decide),
    htarget ▸ cs.hurwitzEquiv_simple_of_monodromyProd_eq_wordProd
      (l := [0, 1]) (by decide) ht hprod⟩

/-- Nontrivial parabolic Hurwitz transitivity witness on `TauCeti.permCoxeterSystem 4`: the
reflection factorization `(s₀ s₁ s₀, s₂, s₀)` of the Coxeter element `s₀ s₁ s₂` is Hurwitz
equivalent to `(s₀, s₁, s₂)`. -/
theorem hurwitzEquiv_permFour_parabolic :
    let cs := TauCeti.permCoxeterSystem 4
    let t : Fin 3 → Equiv.Perm (Fin 4) :=
      ![cs.simple 0 * cs.simple 1 * cs.simple 0, cs.simple 2, cs.simple 0]
    Nontrivial (Equiv.Perm (Fin 4)) ∧
      t ≠ ![cs.simple 0, cs.simple 1, cs.simple 2] ∧
      HurwitzAction.HurwitzEquiv t ![cs.simple 0, cs.simple 1, cs.simple 2] := by
  intro cs t
  have ht : ∀ i : Fin 3, cs.IsReflection (t i) := fun i ↦ by
    fin_cases i
    exacts [⟨cs.simple 0, 1, by simp [t]⟩, cs.isReflection_simple 2, cs.isReflection_simple 0]
  have hcomm : cs.simple 2 * cs.simple 0 = cs.simple 0 * cs.simple 2 := by
    have hsq : (cs.simple 2 * cs.simple 0) ^ 2 = 1 := by
      have h := cs.simple_mul_simple_pow 2 0
      rwa [TauCeti.coxeterMatrixA_eq_two (Or.inr (by decide))] at h
    calc cs.simple 2 * cs.simple 0
        = (cs.simple 2 * cs.simple 0) ^ 2 * (cs.simple 0 * cs.simple 2) := by
          rw [sq]; simp only [mul_assoc, cs.simple_mul_simple_cancel_left,
            cs.simple_mul_simple_self, mul_one]
      _ = cs.simple 0 * cs.simple 2 := by rw [hsq, one_mul]
  have hprod : HurwitzAction.monodromyProd t = cs.wordProd [0, 1, 2] := by
    simp only [HurwitzAction.monodromyProd_succ, HurwitzAction.monodromyProd_zero,
      mul_one, t, cs.wordProd_cons, cs.wordProd_nil]; dsimp
    rw [hcomm]; simp only [mul_assoc, cs.simple_mul_simple_cancel_left]
  have htarget : (fun i : Fin ([0, 1, 2] : List (Fin 3)).length ↦
      cs.simple (([0, 1, 2] : List (Fin 3)).get i)) = ![cs.simple 0, cs.simple 1, cs.simple 2] := by
    ext i; fin_cases i <;> rfl
  exact ⟨inferInstance, fun h ↦ absurd (cs.simple_injective (congrFun h 2)) (by decide),
    htarget ▸ cs.hurwitzEquiv_simple_of_monodromyProd_eq_wordProd
      (l := [0, 1, 2]) (by decide) ht hprod⟩

end Witnesses

end CoxeterSystem
