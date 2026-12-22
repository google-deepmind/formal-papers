module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.LinearSystems
public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.UniversalShifted

import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Directions and `GL_k(ℤ)` Coordinate-Direction Reduction

This module proves the rational-direction and unimodular reduction steps for the directional
positivity obstruction of a Laurent submodule `M ⊆ (ℝ[x₁^{±1}, …, x_k^{±1}])^n`:

1. **Rational-direction theorem** (`PaperLib.exists_int_dir_bad_of_exists_real_dir_bad`): if `M`
   has a nonzero real bad direction `v₀ ∈ ℝ^k`, then `M` has a nonzero integer bad direction
   `w ∈ ℤ^k`.
2. **`GL_{k+1}(ℤ)` coordinate-direction reduction** (`PaperLib.laurentMatrixSubmodule`,
   `PaperLib.exists_gl_e0_bad_of_exists_real_dir_bad`,
   `PaperLib.exists_real_dir_bad_of_gl_e0_bad`): a `(k + 1)`-variable Laurent submodule `M` has a
   nonzero real bad direction iff there exist `A, B ∈ GL_{k+1}(ℤ)` with `A * B = 1` and
   `B * A = 1` such that for every shift `s : Fin n → ℝ`, the `x₀ ↦ 1` reduction of
   `In_{e₀, s}(A · M)` contains no positive Laurent tuple.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib

section RationalDirection

variable {k n : ℕ}

private lemma laurentInitialForm_smul_pos {c : ℝ} (hc : 0 < c) (v : Fin k → ℝ)
    (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    laurentInitialForm (c • v) f = laurentInitialForm v f := by
  have hwt : ∀ m : Fin k →₀ ℤ, laurentWeight (c • v) m = c * laurentWeight v m := by
    intro m
    simp only [laurentWeight_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  by_cases hf : f = 0
  · subst hf; simp [laurentInitialForm_zero]
  · have hdeg : laurentWeightedDeg (c • v) f = c * laurentWeightedDeg v f := by
      refine le_antisymm ?_ ?_
      · rw [laurentWeightedDeg_le_iff (c • v) hf]
        intro m hm
        rw [hwt m]
        exact mul_le_mul_of_nonneg_left (le_laurentWeightedDeg v hm) hc.le
      · obtain ⟨m, hm, heq⟩ := exists_mem_support_laurentWeight_eq v hf
        have hle := le_laurentWeightedDeg (c • v) hm
        rwa [hwt m, heq] at hle
    ext m
    rw [coeff_laurentInitialForm, coeff_laurentInitialForm, hwt m, hdeg]
    have hiff : c * laurentWeight v m = c * laurentWeightedDeg v f ↔
        laurentWeight v m = laurentWeightedDeg v f :=
      mul_right_inj' hc.ne'
    by_cases h : laurentWeight v m = laurentWeightedDeg v f
    · have h' := hiff.mpr h
      simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]
    · have h' := mt hiff.mp h
      simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]

/-- **Rational-direction theorem**: if a Laurent submodule `M` has a nonzero real bad direction
`v₀ : Fin k → ℝ` (no `f ∈ M` has all `v₀`-initial forms positive), it has a nonzero integer
bad direction `w : Fin k → ℤ`. -/
theorem exists_int_dir_bad_of_exists_real_dir_bad
    (M : Submodule (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
      (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)))
    (v₀ : Fin k → ℝ) (hv₀ : v₀ ≠ 0)
    (hbad : ¬ ∃ f ∈ M, ∀ i : Fin n,
      AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v₀ (f i))) :
    ∃ w : Fin k → ℤ, w ≠ 0 ∧
      ¬ ∃ f ∈ M, ∀ i : Fin n,
        AddMonoidAlgebra.IsPosLaurent (laurentInitialForm (fun j ↦ (w j : ℝ)) (f i)) := by
  classical
  -- Consider the additive subgroup `G = range (laurentWeight v₀) ⊆ ℝ`.
  let wtHom : (Fin k →₀ ℤ) →+ ℝ :=
    { toFun := laurentWeight v₀
      map_zero' := laurentWeight_zero v₀
      map_add' := laurentWeight_add v₀ }
  let G : AddSubgroup ℝ := wtHom.range
  rcases AddSubgroup.dense_or_isCyclic G with hdense | hcyc
  · -- Dense case: `v₀` has NO shift `s` with a positive tuple in `In_{v₀, s}(M)`.
    have hdense_range : Dense (Set.range (laurentWeight v₀)) := by
      simpa [G, wtHom, AddMonoidHom.coe_range] using hdense
    have hno_shift : ∀ s : Fin n → ℝ,
        ¬ ∃ g ∈ shiftedInitialSubmodule v₀ s M, AddMonoidAlgebra.IsPosLaurentTuple g := by
      rintro s ⟨g, hg, hgpos⟩
      exact hbad (exists_mem_forall_initialForm_pos_of_dense_range v₀ hdense_range M s g hg hgpos)
    obtain ⟨B₀, hB₀_sub, hB₀_gen⟩ := exists_finset_universal_shiftedInitial M
    -- Keep only nonzero elements of `B₀`.
    let B : Finset (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) := B₀.filter (· ≠ 0)
    have hB_gen : ∀ (v : Fin k → ℝ) (s : Fin n → ℝ),
        shiftedInitialSubmodule v s M =
          Submodule.span (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
            (tupleShiftedInitialForm v s '' (B : Set _)) := by
      intro v s
      rw [hB₀_gen v s]
      refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono (Finset.filter_subset _ _)))
      rw [Submodule.span_le]
      rintro _ ⟨b, hb, rfl⟩
      by_cases hb0 : b = 0
      · subst hb0; rw [tupleShiftedInitialForm_zero]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨b, Finset.mem_filter.mpr ⟨hb, hb0⟩, rfl⟩
    -- Support pairs `(i, m)` of each `b ∈ B`.
    let suppPairs :
        (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) → Finset (Fin n × (Fin k →₀ ℤ)) :=
      fun b ↦ Finset.univ.biUnion fun i : Fin n ↦
        (b i).coeff.support.image fun m ↦ (i, m)
    -- A face selection chooses a subset of `suppPairs b` for each `b ∈ B`.
    let FaceType := ∀ b : B, Finset (suppPairs b.val)
    let restrictTuple : ∀ (b : B), Finset (suppPairs b.val) →
        (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :=
      fun b F i ↦
        ∑ m ∈ (b.val i).coeff.support.filter
            (fun m ↦ ∃ hmem : (i, m) ∈ suppPairs b.val, ⟨(i, m), hmem⟩ ∈ F),
          AddMonoidAlgebra.single m ((b.val i).coeff m)
    let faceSubmodule : FaceType → Submodule (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
        (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :=
      fun F ↦ Submodule.span (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
        (Set.range fun b : B ↦ restrictTuple b (F b))
    -- Realizability of `F` at `(v, s)`: each `F b` is nonempty and equals the maximizing set.
    let faceRealized : FaceType → (Fin k → ℝ) → (Fin n → ℝ) → Prop :=
      fun F v s ↦ ∀ b : B, (F b).Nonempty ∧
        ∀ p : suppPairs b.val,
          (p ∈ F b → laurentWeight v p.val.2 + s p.val.1 = tupleShiftedDeg v s b.val) ∧
          (p ∉ F b → laurentWeight v p.val.2 + s p.val.1 < tupleShiftedDeg v s b.val)
    have hface_eq_sub : ∀ (F : FaceType) (v : Fin k → ℝ) (s : Fin n → ℝ),
        faceRealized F v s → faceSubmodule F = shiftedInitialSubmodule v s M := by
      intro F v s hreal
      rw [hB_gen v s]
      have hrange : Set.range (fun b : B ↦ restrictTuple b (F b)) =
          tupleShiftedInitialForm v s '' (B : Set _) := by
        ext g
        simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
        constructor
        · rintro ⟨b, rfl⟩
          refine ⟨b.val, b.property, ?_⟩
          funext i
          ext m
          rw [coeff_tupleShiftedInitialForm]
          simp only [restrictTuple, coeff_finset_sum_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply]
          by_cases hm : m ∈ (b.val i).coeff.support
          · have hmem : (i, m) ∈ suppPairs b.val :=
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hm⟩
            have hspec := (hreal b).2 ⟨(i, m), hmem⟩
            by_cases hF : ⟨(i, m), hmem⟩ ∈ F b
            · have heq := hspec.1 hF
              simp only [heq, ↓reduceIte]
              rw [Finset.sum_eq_single m]
              · simp
              · intro m' _ hne; simp [hne.symm]
              · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hm, hmem, hF⟩)).elim
            · have hlt := hspec.2 hF
              have hne_deg : laurentWeight v m + s i ≠ tupleShiftedDeg v s b.val := hlt.ne
              simp only [hne_deg, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun m' hm' ↦ ?_
              have hne : m' ≠ m := by
                rintro rfl
                exact hF (Finset.mem_filter.mp hm').2.choose_spec
              simp [hne.symm]
          · rw [Finsupp.notMem_support_iff.mp hm, ite_self]
            symm
            refine Finset.sum_eq_zero fun m' hm' ↦ ?_
            have hne : m' ≠ m := fun hEq ↦ hm (hEq ▸ (Finset.mem_filter.mp hm').1)
            simp [hne.symm]
        · rintro ⟨b, hb, rfl⟩
          refine ⟨⟨b, hb⟩, ?_⟩
          funext i
          ext m
          rw [coeff_tupleShiftedInitialForm]
          simp only [restrictTuple, coeff_finset_sum_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply]
          by_cases hm : m ∈ (b i).coeff.support
          · have hmem : (i, m) ∈ suppPairs b :=
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hm⟩
            have hspec := (hreal ⟨b, hb⟩).2 ⟨(i, m), hmem⟩
            by_cases hF : ⟨(i, m), hmem⟩ ∈ F ⟨b, hb⟩
            · have heq := hspec.1 hF
              simp only [heq, ↓reduceIte]
              rw [Finset.sum_eq_single m]
              · simp
              · intro m' _ hne; simp [hne.symm]
              · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hm, hmem, hF⟩)).elim
            · have hlt := hspec.2 hF
              have hne_deg : laurentWeight v m + s i ≠ tupleShiftedDeg v s b := hlt.ne
              simp only [hne_deg, ↓reduceIte]
              refine Finset.sum_eq_zero fun m' hm' ↦ ?_
              have hne : m' ≠ m := by
                rintro rfl
                exact hF (Finset.mem_filter.mp hm').2.choose_spec
              simp [hne.symm]
          · rw [Finsupp.notMem_support_iff.mp hm, ite_self]
            refine Finset.sum_eq_zero fun m' hm' ↦ ?_
            have hne : m' ≠ m := fun hEq ↦ hm (hEq ▸ (Finset.mem_filter.mp hm').1)
            simp [hne.symm]
      dsimp only [faceSubmodule]; rw [hrange]
    -- Every valid nonempty-everywhere face `F` corresponds to a `RatConeSpec k n`!
    let GoodFace := { F : FaceType // (∀ b : B, (F b).Nonempty) ∧
      ∃ g ∈ faceSubmodule F, AddMonoidAlgebra.IsPosLaurentTuple g }
    let specOf : GoodFace → RatConeSpec k n := fun ⟨F, hFne, _⟩ ↦
      let base : ∀ b : B, suppPairs b.val := fun b ↦ (hFne b).choose
      let eqList : List ((Fin n × (Fin k →₀ ℤ)) × (Fin n × (Fin k →₀ ℤ))) :=
        B.attach.toList.flatMap fun b ↦
          (F b).toList.map fun p ↦ (p.val, (base b).val)
      let gtList : List ((Fin n × (Fin k →₀ ℤ)) × (Fin n × (Fin k →₀ ℤ))) :=
        B.attach.toList.flatMap fun b ↦
          ((Finset.univ.filter fun p : suppPairs b.val ↦ p ∉ F b).toList).map
            fun p ↦ (p.val, (base b).val)
      { mEq := eqList.length
        mGt := gtList.length
        A := Matrix.of fun r j ↦
          let pair := eqList.get r
          (if j = pair.1.1 then (1 : ℚ) else 0) - (if j = pair.2.1 then 1 else 0)
        B := Matrix.of fun r j ↦
          let pair := eqList.get r
          ((pair.2.2 j - pair.1.2 j : ℤ) : ℚ)
        C := Matrix.of fun r j ↦
          let pair := gtList.get r
          (if j = pair.2.1 then (1 : ℚ) else 0) - (if j = pair.1.1 then 1 else 0)
        D := Matrix.of fun r j ↦
          let pair := gtList.get r
          ((pair.2.2 j - pair.1.2 j : ℤ) : ℚ) }
    have hspec_iff : ∀ (gf : GoodFace) (v : Fin k → ℝ),
        memRatCone (specOf gf) v ↔ ∃ s : Fin n → ℝ, faceRealized gf.val v s := by
      intro ⟨F, hFne, _⟩ v
      let base : ∀ b : B, suppPairs b.val := fun b ↦ (hFne b).choose
      have hbase_mem : ∀ b : B, base b ∈ F b := fun b ↦ (hFne b).choose_spec
      let eqList : List ((Fin n × (Fin k →₀ ℤ)) × (Fin n × (Fin k →₀ ℤ))) :=
        B.attach.toList.flatMap fun b ↦ (F b).toList.map fun p ↦ (p.val, (base b).val)
      let gtList : List ((Fin n × (Fin k →₀ ℤ)) × (Fin n × (Fin k →₀ ℤ))) :=
        B.attach.toList.flatMap fun b ↦
          ((Finset.univ.filter fun p : suppPairs b.val ↦ p ∉ F b).toList).map
            fun p ↦ (p.val, (base b).val)
      have hrowEq : ∀ (s : Fin n → ℝ) (r : Fin eqList.length),
          ((specOf ⟨F, hFne, ‹_›⟩).A.map (algebraMap ℚ ℝ) *ᵥ s) r =
            ((specOf ⟨F, hFne, ‹_›⟩).B.map (algebraMap ℚ ℝ) *ᵥ v) r ↔
          laurentWeight v (eqList.get r).1.2 + s (eqList.get r).1.1 =
            laurentWeight v (eqList.get r).2.2 + s (eqList.get r).2.1 := by
        intro s r
        let pair := eqList.get r
        have hLHS : ((specOf ⟨F, hFne, ‹_›⟩).A.map (algebraMap ℚ ℝ) *ᵥ s) r =
            s pair.1.1 - s pair.2.1 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, specOf, Matrix.of_apply,
            eq_ratCast, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, pair]
          have h1 : ∀ i₀ : Fin n,
              ∑ j : Fin n,
                (((if j = i₀ then (1 : ℚ) else 0) : ℚ) : ℝ) * s j = s i₀ := by
            intro i₀
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro j _ hj; simp [hj]
            · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
          rw [h1, h1]
        have hRHS : ((specOf ⟨F, hFne, ‹_›⟩).B.map (algebraMap ℚ ℝ) *ᵥ v) r =
            laurentWeight v pair.2.2 - laurentWeight v pair.1.2 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, specOf, Matrix.of_apply,
            eq_ratCast, laurentWeight_def, pair]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast; ring
        rw [hLHS, hRHS]
        constructor <;> intro h <;> linarith
      have hrowGt : ∀ (s : Fin n → ℝ) (r : Fin gtList.length),
          0 < ((specOf ⟨F, hFne, ‹_›⟩).C.map (algebraMap ℚ ℝ) *ᵥ s +
            (specOf ⟨F, hFne, ‹_›⟩).D.map (algebraMap ℚ ℝ) *ᵥ v) r ↔
          laurentWeight v (gtList.get r).1.2 + s (gtList.get r).1.1 <
            laurentWeight v (gtList.get r).2.2 + s (gtList.get r).2.1 := by
        intro s r
        let pair := gtList.get r
        have hC : ((specOf ⟨F, hFne, ‹_›⟩).C.map (algebraMap ℚ ℝ) *ᵥ s) r =
            s pair.2.1 - s pair.1.1 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, specOf, Matrix.of_apply,
            eq_ratCast, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, pair]
          have h1 : ∀ i₀ : Fin n,
              ∑ j : Fin n,
                (((if j = i₀ then (1 : ℚ) else 0) : ℚ) : ℝ) * s j = s i₀ := by
            intro i₀
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro j _ hj; simp [hj]
            · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
          rw [h1, h1]
        have hD : ((specOf ⟨F, hFne, ‹_›⟩).D.map (algebraMap ℚ ℝ) *ᵥ v) r =
            laurentWeight v pair.2.2 - laurentWeight v pair.1.2 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, specOf, Matrix.of_apply,
            eq_ratCast, laurentWeight_def, pair]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast; ring
        simp only [Pi.add_apply, hC, hD]
        constructor <;> intro h <;> linarith
      rw [memRatCone_def]
      constructor
      · rintro ⟨s, hEq, hGt⟩
        refine ⟨s, fun b ↦ ⟨hFne b, fun p ↦ ?_⟩⟩
        have hall_eq : ∀ q ∈ F b,
            laurentWeight v q.val.2 + s q.val.1 =
              laurentWeight v (base b).val.2 + s (base b).val.1 := by
          intro q hq
          have hmem : (q.val, (base b).val) ∈ eqList := by
            simp only [eqList, List.mem_flatMap, List.mem_map, Finset.mem_toList]
            exact ⟨b, Finset.mem_attach _ b, q, hq, rfl⟩
          obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
          have := (hrowEq s r).mp (congr_fun hEq r)
          rwa [hr] at this
        have hall_gt : ∀ q : suppPairs b.val, q ∉ F b →
            laurentWeight v q.val.2 + s q.val.1 <
              laurentWeight v (base b).val.2 + s (base b).val.1 := by
          intro q hq
          have hmem : (q.val, (base b).val) ∈ gtList := by
            simp only [gtList, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨b, Finset.mem_attach _ b, q, hq, rfl⟩
          obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
          have := (hrowGt s r).mp (hGt r)
          rwa [hr] at this
        have hdeg_b : tupleShiftedDeg v s b.val =
            laurentWeight v (base b).val.2 + s (base b).val.1 := by
          refine tupleShiftedDeg_eq_of_le_of_exists v s ?_ ?_
          · intro i m hm
            have hmem : (i, m) ∈ suppPairs b.val :=
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hm⟩
            by_cases hq : ⟨(i, m), hmem⟩ ∈ F b
            · exact (hall_eq _ hq).le
            · exact (hall_gt _ hq).le
          · have hbase_supp := (base b).property
            simp only [suppPairs, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_image] at hbase_supp
            obtain ⟨i, m, hm, heq⟩ := hbase_supp
            refine ⟨(base b).val.1, (base b).val.2, ?_, rfl⟩
            rw [← heq]; exact hm
        rw [hdeg_b]
        exact ⟨hall_eq p, hall_gt p⟩
      · rintro ⟨s, hreal⟩
        refine ⟨s, funext fun r ↦ (hrowEq s r).mpr ?_, fun r ↦ (hrowGt s r).mpr ?_⟩
        · have hmem : eqList.get r ∈ eqList := List.get_mem _ _
          simp only [eqList, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hmem
          obtain ⟨b, _, q, hq, heq⟩ := hmem
          rw [← heq]
          rw [((hreal b).2 q).1 hq, ((hreal b).2 (base b)).1 (hbase_mem b)]
        · have hmem : gtList.get r ∈ gtList := List.get_mem _ _
          simp only [gtList, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_filter,
            Finset.mem_univ, true_and] at hmem
          obtain ⟨b, _, q, hq, heq⟩ := hmem
          rw [← heq]
          rw [((hreal b).2 (base b)).1 (hbase_mem b)]
          exact ((hreal b).2 q).2 hq
    -- `v₀` avoids every `specOf gf`.
    have havoid : ∀ gf : GoodFace, ¬ memRatCone (specOf gf) v₀ := by
      intro gf hmem
      obtain ⟨s, hreal⟩ := (hspec_iff gf v₀).mp hmem
      have hsub := hface_eq_sub gf.val v₀ s hreal
      obtain ⟨g, hg, hgpos⟩ := gf.property.2
      exact hno_shift s ⟨g, hsub ▸ hg, hgpos⟩
    obtain ⟨w, hw_ne, hw_avoid⟩ := exists_int_avoid_rational_cones specOf v₀ hv₀ havoid
    refine ⟨w, hw_ne, ?_⟩
    rintro ⟨f, hfM, hfpos⟩
    let wR : Fin k → ℝ := fun j ↦ (w j : ℝ)
    -- Construct `s i := -laurentWeightedDeg wR (f i)` so `in_{wR, s}(f)` is positive.
    by_cases hn : n = 0
    · -- When `n = 0`, `M` already contains `0` which has vacuous positive initial forms at `v₀`!
      subst hn
      exact hbad ⟨0, M.zero_mem, fun i ↦ Fin.elim0 i⟩
    · have hne_n : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      let s : Fin n → ℝ := fun i ↦ -laurentWeightedDeg wR (f i)
      have hf_ne : ∀ i : Fin n, f i ≠ 0 := fun i h0 ↦
        (hfpos i).ne_zero (by rw [h0, laurentInitialForm_zero])
      have hdeg0 : tupleShiftedDeg wR s f = 0 := by
        refine tupleShiftedDeg_eq_of_le_of_exists wR s ?_ ?_
        · intro i m hm
          have := le_laurentWeightedDeg wR hm; simp only [s]; linarith
        · obtain ⟨i₀⟩ := hne_n
          obtain ⟨m₀, hm₀, heq₀⟩ := exists_mem_support_laurentWeight_eq wR (hf_ne i₀)
          exact ⟨i₀, m₀, hm₀, by simp only [s]; linarith⟩
      have hpos_in : AddMonoidAlgebra.IsPosLaurentTuple (tupleShiftedInitialForm wR s f) := by
        intro i
        have heq : tupleShiftedInitialForm wR s f i = laurentInitialForm wR (f i) := by
          ext m
          rw [coeff_tupleShiftedInitialForm, coeff_laurentInitialForm, hdeg0]
          have hiff : laurentWeight wR m + s i = 0 ↔
              laurentWeight wR m = laurentWeightedDeg wR (f i) := by
            simp only [s]; constructor <;> intro h <;> linarith
          by_cases hc : laurentWeight wR m = laurentWeightedDeg wR (f i)
          · have hc' := hiff.mpr hc
            simp only [hc', ↓reduceIte]; simp only [hc, ↓reduceIte]
          · have hc' := mt hiff.mp hc
            simp only [hc', ↓reduceIte]; simp only [hc, ↓reduceIte]
        rw [heq]; exact hfpos i
      -- Build the realized face `F` of `(wR, s)` on `B`.
      let F : FaceType := fun b ↦
        Finset.univ.filter fun p : suppPairs b.val ↦
          laurentWeight wR p.val.2 + s p.val.1 = tupleShiftedDeg wR s b.val
      have hF_real : faceRealized F wR s := by
        intro b
        have hb_ne : b.val ≠ 0 := (Finset.mem_filter.mp b.property).2
        obtain ⟨i₀, m₀, hm₀, heq₀⟩ := exists_mem_support_tupleShiftedDeg_eq wR s hb_ne
        have hmem₀ : (i₀, m₀) ∈ suppPairs b.val :=
          Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, Finset.mem_image_of_mem _ hm₀⟩
        refine ⟨⟨⟨(i₀, m₀), hmem₀⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq₀⟩⟩, fun p ↦ ?_⟩
        constructor
        · intro hp; exact (Finset.mem_filter.mp hp).2
        · intro hp
          have hne : laurentWeight wR p.val.2 + s p.val.1 ≠ tupleShiftedDeg wR s b.val :=
            fun hEq ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩)
          have hp_supp := p.property
          simp only [suppPairs, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image] at hp_supp
          obtain ⟨i, m, hm, heq⟩ := hp_supp
          have hle : laurentWeight wR p.val.2 + s p.val.1 ≤ tupleShiftedDeg wR s b.val := by
            rw [← heq]; exact le_tupleShiftedDeg wR s hm
          exact lt_of_le_of_ne hle hne
      have hF_sub := hface_eq_sub F wR s hF_real
      let gf : GoodFace :=
        ⟨F, fun b ↦ (hF_real b).1,
          ⟨tupleShiftedInitialForm wR s f,
            hF_sub.symm ▸ (by
              rw [shiftedInitialSubmodule_def]; exact Submodule.subset_span ⟨f, hfM, rfl⟩),
            hpos_in⟩⟩
      exact hw_avoid gf ((hspec_iff gf wR).mpr ⟨s, hF_real⟩)
  · -- Cyclic case: `v₀ = g • w` for some integer vector `w : Fin k → ℤ` and `g : ℝ`.
    obtain ⟨⟨g, _⟩, hg⟩ := hcyc.exists_generator
    have hex_z : ∀ j : Fin k, ∃ c : ℤ, (c : ℝ) * g = v₀ j := by
      intro j
      have hj_mem : v₀ j ∈ G := by
        refine ⟨Finsupp.single j 1, ?_⟩
        change laurentWeight v₀ (Finsupp.single j 1) = v₀ j
        simp [laurentWeight_def, Finsupp.single_apply]
      obtain ⟨c, hc⟩ := hg ⟨v₀ j, hj_mem⟩
      refine ⟨c, ?_⟩
      have hval := congr_arg Subtype.val hc
      simpa [zsmul_eq_mul] using hval
    let cvec : Fin k → ℤ := fun j ↦ Classical.choose (hex_z j)
    have hcvec_spec : ∀ j : Fin k, (cvec j : ℝ) * g = v₀ j :=
      fun j ↦ Classical.choose_spec (hex_z j)
    have hg_ne : g ≠ 0 := by
      intro h0
      apply hv₀
      ext j
      rw [← hcvec_spec j, h0, mul_zero]; rfl
    rcases lt_or_gt_of_ne hg_ne with hlt | hgt
    · let w : Fin k → ℤ := fun j ↦ -cvec j
      have hv_eq : v₀ = (-g) • (fun j : Fin k ↦ (w j : ℝ)) := by
        ext j
        simp only [w, Pi.smul_apply, smul_eq_mul, Int.cast_neg]
        rw [← hcvec_spec j]; ring
      have hw_ne : w ≠ 0 := by
        intro h0; apply hv₀; rw [hv_eq, h0]; ext j; simp
      refine ⟨w, hw_ne, ?_⟩
      rintro ⟨f, hfM, hfpos⟩
      apply hbad
      refine ⟨f, hfM, fun i ↦ ?_⟩
      rw [hv_eq, laurentInitialForm_smul_pos (neg_pos.mpr hlt)]
      exact hfpos i
    · have hv_eq : v₀ = g • (fun j : Fin k ↦ (cvec j : ℝ)) := by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← hcvec_spec j]; ring
      have hw_ne : cvec ≠ 0 := by
        intro h0; apply hv₀; rw [hv_eq, h0]; ext j; simp
      refine ⟨cvec, hw_ne, ?_⟩
      rintro ⟨f, hfM, hfpos⟩
      apply hbad
      refine ⟨f, hfM, fun i ↦ ?_⟩
      rw [hv_eq, laurentInitialForm_smul_pos hgt]
      exact hfpos i

end RationalDirection

section GLReduction

variable {k n : ℕ}

/-- Linear action of an integer matrix `A : Matrix (Fin k) (Fin k) ℤ` on Laurent exponents
`m ↦ A *ᵥ m`. -/
noncomputable def intMatrixExpHom (A : Matrix (Fin k) (Fin k) ℤ) :
    (Fin k →₀ ℤ) →+ (Fin k →₀ ℤ) where
  toFun m := Finsupp.equivFunOnFinite.symm (A *ᵥ (m : Fin k → ℤ))
  map_zero' := by ext i; simp
  map_add' m₁ m₂ := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

@[simp]
theorem intMatrixExpHom_apply (A : Matrix (Fin k) (Fin k) ℤ) (m : Fin k →₀ ℤ) (i : Fin k) :
    intMatrixExpHom A m i = ∑ j : Fin k, A i j * m j := by
  simp [intMatrixExpHom, Matrix.mulVec, dotProduct]

theorem intMatrixExpHom_comp (A B : Matrix (Fin k) (Fin k) ℤ) (m : Fin k →₀ ℤ) :
    intMatrixExpHom A (intMatrixExpHom B m) = intMatrixExpHom (A * B) m := by
  ext i
  simp only [intMatrixExpHom_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

@[simp]
theorem intMatrixExpHom_one (m : Fin k →₀ ℤ) :
    intMatrixExpHom (1 : Matrix (Fin k) (Fin k) ℤ) m = m := by
  ext i
  simp only [intMatrixExpHom_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [Ne.symm hne]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim

/-- Monomial ring endomorphism of `ℝ[x₀^{±1}, …, x_{k-1}^{±1}]` induced by an integer matrix `A`. -/
noncomputable def laurentMatrixRingHom (A : Matrix (Fin k) (Fin k) ℤ) :
    AddMonoidAlgebra ℝ (Fin k →₀ ℤ) →+* AddMonoidAlgebra ℝ (Fin k →₀ ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℝ (intMatrixExpHom A)

theorem laurentMatrixRingHom_single (A : Matrix (Fin k) (Fin k) ℤ)
    (m : Fin k →₀ ℤ) (r : ℝ) :
    laurentMatrixRingHom A (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single (intMatrixExpHom A m) r := by
  simp [laurentMatrixRingHom, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single]

theorem laurentMatrixRingHom_comp (A B : Matrix (Fin k) (Fin k) ℤ)
    (p : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    laurentMatrixRingHom A (laurentMatrixRingHom B p) = laurentMatrixRingHom (A * B) p := by
  classical
  have hsum : ∀ q : AddMonoidAlgebra ℝ (Fin k →₀ ℤ),
      q = ∑ m ∈ q.coeff.support, AddMonoidAlgebra.single m (q.coeff m) := by
    intro q
    ext m
    rw [coeff_finset_sum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : m ∈ q.coeff.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hne; simp [hne.symm]
      · intro hnot; exact (hnot hm).elim
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hm]
      intro b hb; simp [show m ≠ b from fun h ↦ hm (h.symm ▸ hb)]
  conv_lhs => rw [hsum p]
  conv_rhs => rw [hsum p]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [laurentMatrixRingHom_single, laurentMatrixRingHom_single, laurentMatrixRingHom_single,
    intMatrixExpHom_comp]

theorem laurentMatrixRingHom_one (p : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    laurentMatrixRingHom (1 : Matrix (Fin k) (Fin k) ℤ) p = p := by
  classical
  have hsum : p = ∑ m ∈ p.coeff.support, AddMonoidAlgebra.single m (p.coeff m) := by
    ext m
    rw [coeff_finset_sum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : m ∈ p.coeff.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hne; simp [hne.symm]
      · intro hnot; exact (hnot hm).elim
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hm]
      intro b hb; simp [show m ≠ b from fun h ↦ hm (h.symm ▸ hb)]
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [laurentMatrixRingHom_single, intMatrixExpHom_one]

theorem coeff_laurentMatrixRingHom_inv {A B : Matrix (Fin k) (Fin k) ℤ}
    (hBA : B * A = 1) (p : AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
    (m : Fin k →₀ ℤ) :
    (laurentMatrixRingHom A p).coeff (intMatrixExpHom A m) = p.coeff m := by
  have hinj : Function.Injective (intMatrixExpHom A) := fun m₁ m₂ h ↦ by
    have := congr_arg (intMatrixExpHom B) h
    rwa [intMatrixExpHom_comp, intMatrixExpHom_comp, hBA, intMatrixExpHom_one,
      intMatrixExpHom_one] at this
  change (Finsupp.mapDomain (intMatrixExpHom A) p.coeff) (intMatrixExpHom A m) = p.coeff m
  exact Finsupp.mapDomain_apply_of_injective hinj p.coeff m

theorem isPosLaurent_laurentMatrixRingHom_iff {A B : Matrix (Fin k) (Fin k) ℤ}
    (hAB : A * B = 1) (hBA : B * A = 1) (p : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    AddMonoidAlgebra.IsPosLaurent (laurentMatrixRingHom A p) ↔
      AddMonoidAlgebra.IsPosLaurent p := by
  have hbij : ∀ m : Fin k →₀ ℤ, intMatrixExpHom A (intMatrixExpHom B m) = m := fun m ↦ by
    rw [intMatrixExpHom_comp, hAB, intMatrixExpHom_one]
  have hinv : laurentMatrixRingHom B (laurentMatrixRingHom A p) = p := by
    rw [laurentMatrixRingHom_comp, hBA, laurentMatrixRingHom_one]
  constructor
  · rintro ⟨hnn, hne⟩
    refine ⟨fun m ↦ ?_, fun h0 ↦ hne (by rw [h0, map_zero])⟩
    rw [← coeff_laurentMatrixRingHom_inv hBA p m]
    exact hnn _
  · rintro ⟨hnn, hne⟩
    refine ⟨fun m ↦ ?_, fun h0 ↦ hne (by rw [← hinv, h0, map_zero])⟩
    rw [← hbij m, coeff_laurentMatrixRingHom_inv hBA p]
    exact hnn _

/-- Image of a Laurent submodule `M` under an integer monomial change of variables `A`. -/
noncomputable def laurentMatrixSubmodule
    (A : Matrix (Fin k) (Fin k) ℤ)
    (M : Submodule (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
      (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ))) :
    Submodule (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
      (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :=
  Submodule.span (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
    ((fun f : Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ) ↦
      fun i ↦ laurentMatrixRingHom A (f i)) ''
      (M : Set (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ))))

theorem mem_laurentMatrixSubmodule_iff {A B : Matrix (Fin k) (Fin k) ℤ}
    (hAB : A * B = 1)
    (M : Submodule (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
      (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)))
    (g : Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    g ∈ laurentMatrixSubmodule A M ↔
      ∃ f ∈ M, g = fun i ↦ laurentMatrixRingHom A (f i) := by
  constructor
  · intro hg
    dsimp only [laurentMatrixSubmodule] at hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, hf, rfl⟩
    · exact ⟨0, M.zero_mem, funext fun i ↦ by simp⟩
    · rintro _ _ _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
      exact ⟨f₁ + f₂, M.add_mem hf₁ hf₂, funext fun i ↦ by simp⟩
    · rintro q _ _ ⟨f, hf, rfl⟩
      refine ⟨laurentMatrixRingHom B q • f, M.smul_mem _ hf, funext fun i ↦ ?_⟩
      simp [laurentMatrixRingHom_comp, hAB, laurentMatrixRingHom_one]
  · rintro ⟨f, hf, rfl⟩
    dsimp only [laurentMatrixSubmodule]
    exact Submodule.subset_span ⟨f, hf, rfl⟩

private lemma laurentInitialForm_e0_laurentMatrixRingHom
    {A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hAB : A * B = 1) (hBA : B * A = 1) (p : AddMonoidAlgebra ℝ (Fin (k + 1) →₀ ℤ)) :
    laurentInitialForm (dirE0 k) (laurentMatrixRingHom A p) =
      laurentMatrixRingHom A (laurentInitialForm (fun j ↦ (A 0 j : ℝ)) p) := by
  let vA : Fin (k + 1) → ℝ := fun j ↦ (A 0 j : ℝ)
  have hwt : ∀ m : Fin (k + 1) →₀ ℤ,
      laurentWeight (dirE0 k) (intMatrixExpHom A m) = laurentWeight vA m := by
    intro m
    rw [laurentWeight_dirE0, intMatrixExpHom_apply, laurentWeight_def]
    simp only [vA, Int.cast_sum, Int.cast_mul]
  have hbij : ∀ m : Fin (k + 1) →₀ ℤ,
      intMatrixExpHom A (intMatrixExpHom B m) = m := fun m ↦ by
    rw [intMatrixExpHom_comp, hAB, intMatrixExpHom_one]
  by_cases hp : p = 0
  · subst hp; simp [laurentInitialForm_zero]
  · have hAp_ne : laurentMatrixRingHom A p ≠ 0 := fun h0 ↦ hp (by
      have := congr_arg (laurentMatrixRingHom B) h0
      rwa [laurentMatrixRingHom_comp, hBA, laurentMatrixRingHom_one, map_zero] at this)
    have hdeg : laurentWeightedDeg (dirE0 k) (laurentMatrixRingHom A p) =
        laurentWeightedDeg vA p := by
      refine le_antisymm ?_ ?_
      · rw [laurentWeightedDeg_le_iff (dirE0 k) hAp_ne]
        intro e he
        have he_supp : intMatrixExpHom B e ∈ p.coeff.support := by
          rw [Finsupp.mem_support_iff] at he ⊢
          rwa [← coeff_laurentMatrixRingHom_inv hBA p (intMatrixExpHom B e), hbij e]
        have hle := le_laurentWeightedDeg vA he_supp
        rwa [← hwt (intMatrixExpHom B e), hbij e] at hle
      · obtain ⟨m, hm, heq⟩ := exists_mem_support_laurentWeight_eq vA hp
        have hmA : intMatrixExpHom A m ∈ (laurentMatrixRingHom A p).coeff.support := by
          rw [Finsupp.mem_support_iff, coeff_laurentMatrixRingHom_inv hBA p m]
          exact Finsupp.mem_support_iff.mp hm
        have hle := le_laurentWeightedDeg (dirE0 k) hmA
        rwa [hwt m, heq] at hle
    ext e
    rw [← hbij e, coeff_laurentMatrixRingHom_inv hBA, coeff_laurentInitialForm,
      coeff_laurentInitialForm, hwt, hdeg, coeff_laurentMatrixRingHom_inv hBA]

/-- **`GL_{k+1}(ℤ)` coordinate-direction reduction (completeness)**: if a `(k + 1)`-variable
Laurent submodule `M` has a nonzero real bad direction, then there exist `A, B ∈ GL_{k+1}(ℤ)`
(`A * B = 1, B * A = 1`) such that for every shift `s : Fin n → ℝ`, the `x₀ ↦ 1` reduction of
reduction of `In_{e₀, s}(A · M)` contains no positive Laurent tuple. -/
theorem exists_gl_e0_bad_of_exists_real_dir_bad
    (M : Submodule (AddMonoidAlgebra ℝ (Fin (k + 1) →₀ ℤ))
      (Fin n → AddMonoidAlgebra ℝ (Fin (k + 1) →₀ ℤ)))
    (hbad : ∃ v : Fin (k + 1) → ℝ, v ≠ 0 ∧
      ¬ ∃ f ∈ M, ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v (f i))) :
    ∃ A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ,
      A * B = 1 ∧ B * A = 1 ∧
      ∀ s : Fin n → ℝ,
        ¬ ∃ h ∈ evalX0OneSubmodule
            (shiftedInitialSubmodule (dirE0 k) s (laurentMatrixSubmodule A M)),
          AddMonoidAlgebra.IsPosLaurentTuple h := by
  obtain ⟨v₀, hv₀, hv₀_bad⟩ := hbad
  obtain ⟨w, hw_ne, hw_bad⟩ := exists_int_dir_bad_of_exists_real_dir_bad M v₀ hv₀ hv₀_bad
  obtain ⟨A, B, d, hd_pos, hAB, hBA, hw_eq⟩ :=
    exists_intMatrix_inv_row0 (Nat.succ_pos k) w hw_ne
  refine ⟨A, B, hAB, hBA, ?_⟩
  intro s
  rw [← exists_pos_mem_shiftedInitialSubmodule_iff_evalX0One]
  intro hpos_shift
  have hex_e0 : ∃ g ∈ laurentMatrixSubmodule A M,
      ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm (dirE0 k) (g i)) :=
    (exists_mem_forall_initialForm_e0_pos_iff_exists_shift
      (laurentMatrixSubmodule A M)).mpr ⟨s, hpos_shift⟩
  obtain ⟨g, hg, hfpos⟩ := hex_e0
  obtain ⟨f, hfM, rfl⟩ := (mem_laurentMatrixSubmodule_iff hAB M g).mp hg
  apply hw_bad
  refine ⟨f, hfM, fun i ↦ ?_⟩
  have hpi := hfpos i
  rw [laurentInitialForm_e0_laurentMatrixRingHom hAB hBA,
    isPosLaurent_laurentMatrixRingHom_iff hAB hBA] at hpi
  have hwR : (fun j : Fin (k + 1) ↦ (w j : ℝ)) =
      (d : ℝ) • (fun j : Fin (k + 1) ↦ (A 0 j : ℝ)) := by
    ext j
    have hj := congr_fun hw_eq j
    simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
    rw [hj, Int.cast_mul]; rfl
  rw [hwR, laurentInitialForm_smul_pos (Int.cast_pos.mpr hd_pos)]
  exact hpi

/-- **`GL_{k+1}(ℤ)` coordinate-direction reduction (soundness)**: if `A, B ∈ GL_{k+1}(ℤ)`
(`A * B = 1, B * A = 1`) witness that `evalX0OneSubmodule (In_{e₀, s}(A · M))` has no positive
Laurent tuple for every shift `s : Fin n → ℝ`, then `M` has a nonzero real bad direction (namely
row `0` of `A`). -/
theorem exists_real_dir_bad_of_gl_e0_bad
    (M : Submodule (AddMonoidAlgebra ℝ (Fin (k + 1) →₀ ℤ))
      (Fin n → AddMonoidAlgebra ℝ (Fin (k + 1) →₀ ℤ)))
    (A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (hAB : A * B = 1) (hBA : B * A = 1)
    (hbad : ∀ s : Fin n → ℝ,
      ¬ ∃ h ∈ evalX0OneSubmodule
          (shiftedInitialSubmodule (dirE0 k) s (laurentMatrixSubmodule A M)),
        AddMonoidAlgebra.IsPosLaurentTuple h) :
    ∃ v : Fin (k + 1) → ℝ, v ≠ 0 ∧
      ¬ ∃ f ∈ M,
        ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v (f i)) := by
  let vA : Fin (k + 1) → ℝ := fun j ↦ (A 0 j : ℝ)
  have hvA_ne : vA ≠ 0 := by
    intro h0
    have h1 : (A * B) 0 0 = (1 : ℤ) := by rw [hAB]; simp
    rw [Matrix.mul_apply] at h1
    have hsum0 : ∑ j : Fin (k + 1), A 0 j * B j 0 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj : (A 0 j : ℝ) = 0 := congr_fun h0 j
        have hjZ : A 0 j = 0 := Int.cast_eq_zero.mp hj
        simp [hjZ]
    omega
  refine ⟨vA, hvA_ne, ?_⟩
  rintro ⟨f, hfM, hfpos⟩
  have hex_e0 : ∃ g ∈ laurentMatrixSubmodule A M,
      ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm (dirE0 k) (g i)) := by
    refine ⟨fun i ↦ laurentMatrixRingHom A (f i),
      (mem_laurentMatrixSubmodule_iff hAB M _).mpr ⟨f, hfM, rfl⟩, fun i ↦ ?_⟩
    rw [laurentInitialForm_e0_laurentMatrixRingHom hAB hBA,
      isPosLaurent_laurentMatrixRingHom_iff hAB hBA]
    exact hfpos i
  obtain ⟨s, hg_pos⟩ := (exists_mem_forall_initialForm_e0_pos_iff_exists_shift
    (laurentMatrixSubmodule A M)).mp hex_e0
  exact hbad s ((exists_pos_mem_shiftedInitialSubmodule_iff_evalX0One s _).mp hg_pos)

end GLReduction

end PaperLib
