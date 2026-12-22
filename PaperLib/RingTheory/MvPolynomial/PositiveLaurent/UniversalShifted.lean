module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.WeightOrder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Universal Shifted Initial-Form Basis

This module proves `PaperLib.exists_finset_universal_shiftedInitial`: every Laurent polynomial
submodule `M ⊆ (ℝ[x₁^{±1}, …, x_k^{±1}])^n` admits a finite subset `B₀ ⊆ M` whose shifted
initial forms `tupleShiftedInitialForm v s '' B₀` generate `shiftedInitialSubmodule v s M`
simultaneously for all directions `v : Fin k → ℝ` and all coordinate shifts `s : Fin n → ℝ`.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped MonomialOrder

namespace PaperLib

section UniversalShiftedBasis

variable {k n : ℕ}

/-- **Universal shifted initial-form basis theorem**: every Laurent submodule `M` admits a single
finite subset `B₀ ⊆ M` whose shifted initial forms generate `In_{v, s}(M)` simultaneously for all
directions `v : Fin k → ℝ` and ALL coordinate shifts `s : Fin n → ℝ`. -/
theorem exists_finset_universal_shiftedInitial
    (M : Submodule (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
      (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ))) :
    ∃ B₀ : Finset (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)),
      (∀ b ∈ B₀, b ∈ M) ∧
      ∀ (v : Fin k → ℝ) (s : Fin n → ℝ),
        shiftedInitialSubmodule v s M =
          Submodule.span (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
            (tupleShiftedInitialForm v s '' (B₀ : Set _)) := by
  classical
  -- Step 1: Polynomial submodule `M_poly` and bihomogeneous ideal `Ih`.
  let Mpoly : Submodule (MvPolynomial (Fin k) ℝ) (Fin n → MvPolynomial (Fin k) ℝ) :=
    { carrier := { f | polyToLaurentTuple f ∈ M }
      add_mem' := fun {f g} hf hg ↦ by
        have : polyToLaurentTuple (f + g) = polyToLaurentTuple f + polyToLaurentTuple g :=
          funext fun i ↦ by simp [polyToLaurentTuple_apply]
        rw [Set.mem_ofPred_eq, this]; exact M.add_mem hf hg
      zero_mem' := by
        have : polyToLaurentTuple (0 : Fin n → MvPolynomial (Fin k) ℝ) = 0 :=
          funext fun i ↦ by simp [polyToLaurentTuple_apply]
        rw [Set.mem_ofPred_eq, this]; exact M.zero_mem
      smul_mem' := fun q {f} hf ↦ by
        have : polyToLaurentTuple (q • f) = polyToLaurent k q • polyToLaurentTuple f :=
          funext fun i ↦ by simp [polyToLaurentTuple_apply]
        rw [Set.mem_ofPred_eq, this]; exact M.smul_mem _ hf }
  let gens : Set (MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) :=
    { P | ∃ f ∈ Mpoly, P = xHomog (toZLinear f) }
  let Ih : Ideal (MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) := Ideal.span gens
  -- Every `P ∈ Ih` is closed under taking bihomogeneous components, and has `zDegPart 0 P = 0`.
  have hIh_bihomog : ∀ P ∈ Ih, ∀ d e : ℕ, bihomogPart d e P ∈ Ih := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨f, hf, rfl⟩ d e
      obtain ⟨D, hD⟩ := xHomog_bihomog_of_isZLinear (isZLinear_toZLinear f)
      by_cases hde : d = D ∧ e = 1
      · have heq : bihomogPart d e (xHomog (toZLinear f)) = xHomog (toZLinear f) := by
          ext β
          rw [coeff_bihomogPart]
          by_cases hβ : β ∈ (xHomog (toZLinear f)).support
          · have := hD β hβ; simp [hde.1, hde.2, this.1, this.2]
          · rw [MvPolynomial.notMem_support_iff.mp hβ]; simp
        rw [heq]; exact Ideal.subset_span ⟨f, hf, rfl⟩
      · have heq : bihomogPart d e (xHomog (toZLinear f)) = 0 := by
          ext β
          rw [coeff_bihomogPart, AddMonoidAlgebra.coeff_zero, zero_apply]
          by_cases hβ : β ∈ (xHomog (toZLinear f)).support
          · have hβD := hD β hβ
            have hne : ¬ (txDeg β = d ∧ zDeg β = e) := fun h ↦
              hde ⟨h.1.symm.trans hβD.1, h.2.symm.trans hβD.2⟩
            simp [hne]
          · rw [MvPolynomial.notMem_support_iff.mp hβ]; simp
        rw [heq]; exact Ih.zero_mem
    · intro d e
      have : bihomogPart d e (0 : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) = 0 := by
        ext β; simp [coeff_bihomogPart]
      rw [this]; exact Ih.zero_mem
    · intro P Q _ _ ihP ihQ d e
      rw [bihomogPart_add]; exact Ih.add_mem (ihP d e) (ihQ d e)
    · intro Q P hP ihP d e
      -- Expand `P` as a finite sum of bihomogeneous pieces `bihomogPart d₀ e₀ P ∈ Ih`.
      let pairs : Finset (ℕ × ℕ) := P.support.image fun β ↦ (txDeg β, zDeg β)
      have hP_sum : P = ∑ pe ∈ pairs, bihomogPart pe.1 pe.2 P := by
        ext β
        rw [MvPolynomial.coeff_sum]
        by_cases hβ : β ∈ P.support
        · rw [Finset.sum_eq_single (txDeg β, zDeg β)]
          · simp [coeff_bihomogPart]
          · intro pe _ hne
            rw [coeff_bihomogPart]
            have hnot : ¬ (txDeg β = pe.1 ∧ zDeg β = pe.2) := fun h ↦
              hne (Prod.ext h.1.symm h.2.symm)
            simp [hnot]
          · intro hnot; exact (hnot (Finset.mem_image_of_mem _ hβ)).elim
        · rw [MvPolynomial.notMem_support_iff.mp hβ]
          symm
          refine Finset.sum_eq_zero fun pe _ ↦ ?_
          rw [coeff_bihomogPart, MvPolynomial.notMem_support_iff.mp hβ, ite_self]
      have hQP : bihomogPart d e (Q * P) =
          ∑ pe ∈ pairs, bihomogPart d e (Q * bihomogPart pe.1 pe.2 P) := by
        conv_lhs => rw [hP_sum, Finset.mul_sum]
        have hsum : ∀ s : Finset (ℕ × ℕ),
            bihomogPart d e (∑ pe ∈ s, Q * bihomogPart pe.1 pe.2 P) =
              ∑ pe ∈ s, bihomogPart d e (Q * bihomogPart pe.1 pe.2 P) := by
          intro s
          induction s using Finset.induction_on with
          | empty => ext β; simp [coeff_bihomogPart]
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, bihomogPart_add, ihs]
        exact hsum pairs
      rw [smul_eq_mul, hQP]
      refine Submodule.sum_mem _ fun pe _ ↦ ?_
      have hbi : ∀ β ∈ (bihomogPart pe.1 pe.2 P).support, txDeg β = pe.1 ∧ zDeg β = pe.2 :=
        fun β hβ ↦ ((mem_support_bihomogPart pe.1 pe.2 P β).mp hβ).2
      rw [bihomogPart_mul_of_bihomog hbi Q d e]
      split_ifs
      · exact Ih.mul_mem_left _ (ihP pe.1 pe.2)
      · exact Ih.zero_mem
  -- Every `P ∈ Ih` has `zDeg β ≥ 1` on its support, and `fromZLinear (dehomog (zDegPart 1 P))`
  -- lies in `Mpoly`!
  have hIh_zDeg_ge_one : ∀ P ∈ Ih, ∀ β ∈ P.support, 1 ≤ zDeg β := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨f, _, rfl⟩ β hβ
      obtain ⟨_, hD⟩ := xHomog_bihomog_of_isZLinear (isZLinear_toZLinear f)
      have := (hD β hβ).2; omega
    · intro β hβ; simp at hβ
    · intro P Q _ _ ihP ihQ β hβ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with h1 | h2
      · exact ihP β h1
      · exact ihQ β h2
    · intro Q P _ ihP β hβ
      rw [smul_eq_mul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hβ
      obtain ⟨xy, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
      have hy : xy.2 ∈ P.support :=
        MvPolynomial.mem_support_iff.mpr fun h0 ↦ hne (by rw [h0, mul_zero])
      have hadd := congr_arg zDeg (Finset.mem_antidiagonal.mp hxy)
      rw [zDeg_add] at hadd
      have := ihP xy.2 hy
      omega
  have hIh_zLinear_mem : ∀ P ∈ Ih,
      (∀ β ∈ P.support, zDeg β = 1) → fromZLinear (dehomog k n P) ∈ Mpoly := by
    -- Stronger statement: for ALL `P ∈ Ih`, `fromZLinear (dehomog k n (zDegPart 1 P)) ∈ Mpoly`.
    suffices hall : ∀ P ∈ Ih, fromZLinear (dehomog k n (zDegPart 1 P)) ∈ Mpoly by
      intro P hP h1
      have hEq : zDegPart 1 P = P := by
        ext β
        rw [coeff_zDegPart]
        by_cases hβ : β ∈ P.support
        · simp [h1 β hβ]
        · rw [MvPolynomial.notMem_support_iff.mp hβ, ite_self]
      simpa [hEq] using hall P hP
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨_, hD⟩ := xHomog_bihomog_of_isZLinear (isZLinear_toZLinear f)
      have h1 : zDegPart 1 (xHomog (toZLinear f)) = xHomog (toZLinear f) := by
        ext β
        rw [coeff_zDegPart]
        by_cases hβ : β ∈ (xHomog (toZLinear f)).support
        · simp [(hD β hβ).2]
        · rw [MvPolynomial.notMem_support_iff.mp hβ, ite_self]
      rw [h1, dehomog_xHomog, fromZLinear_toZLinear]
      exact hf
    · have h0 : zDegPart 1 (0 : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) = 0 := by
        ext β; simp [coeff_zDegPart]
      rw [h0, map_zero]
      have hf0 : fromZLinear (0 : MvPolynomial (Fin k ⊕ Fin n) ℝ) = 0 := fromZLinear_zero
      rw [hf0]; exact Mpoly.zero_mem
    · intro P Q _ _ ihP ihQ
      rw [zDegPart_add, map_add]
      have hadd : fromZLinear (dehomog k n (zDegPart 1 P) + dehomog k n (zDegPart 1 Q)) =
          fromZLinear (dehomog k n (zDegPart 1 P)) + fromZLinear (dehomog k n (zDegPart 1 Q)) := by
        -- Both summands are `IsZLinear`.
        have hz_dehom : ∀ R : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ,
            IsZLinear (dehomog k n (zDegPart 1 R)) := by
          intro R
          rw [isZLinear_iff]
          intro a ha
          rw [MvPolynomial.mem_support_iff, (zDegPart 1 R).as_sum, map_sum,
            MvPolynomial.coeff_sum] at ha
          obtain ⟨β, hβ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
          rw [dehomog_monomial, MvPolynomial.coeff_monomial] at hne
          split_ifs at hne with hEq
          · rw [hEq]
            have hβ1 : zDeg β = 1 := by
              rw [MvPolynomial.mem_support_iff, coeff_zDegPart] at hβ
              split_ifs at hβ with h
              · exact h
              · exact (hβ rfl).elim
            simpa [zDeg_def] using hβ1
          · exact (hne rfl).elim
        have hlin : toZLinear (fromZLinear (dehomog k n (zDegPart 1 P)) +
            fromZLinear (dehomog k n (zDegPart 1 Q))) =
            dehomog k n (zDegPart 1 P) + dehomog k n (zDegPart 1 Q) := by
          have : toZLinear (fromZLinear (dehomog k n (zDegPart 1 P)) +
              fromZLinear (dehomog k n (zDegPart 1 Q))) =
              toZLinear (fromZLinear (dehomog k n (zDegPart 1 P))) +
              toZLinear (fromZLinear (dehomog k n (zDegPart 1 Q))) := by
            exact toZLinear_add _ _
          rw [this, toZLinear_fromZLinear (hz_dehom P), toZLinear_fromZLinear (hz_dehom Q)]
        rw [← hlin, fromZLinear_toZLinear]
      rw [hadd]; exact Mpoly.add_mem ihP ihQ
    · intro Q P hP ihP
      -- Since every monomial of `P` has `zDeg ≥ 1`, `zDegPart 1 (Q * P)` splits cleanly.
      have hmul_z1 : zDegPart 1 (Q * P) = zDegPart 0 Q * zDegPart 1 P := by
        ext β
        rw [coeff_zDegPart]
        by_cases h1 : zDeg β = 1
        · simp only [h1, ↓reduceIte, MvPolynomial.coeff_mul]
          refine Finset.sum_congr rfl fun xy hxy ↦ ?_
          rw [coeff_zDegPart, coeff_zDegPart]
          by_cases hy : xy.2 ∈ P.support
          · have hxy_add := congr_arg zDeg (Finset.mem_antidiagonal.mp hxy)
            rw [zDeg_add, h1] at hxy_add
            have hy1 : 1 ≤ zDeg xy.2 := hIh_zDeg_ge_one P hP xy.2 hy
            by_cases hzy : zDeg xy.2 = 1
            · have hzx : zDeg xy.1 = 0 := by omega
              simp only [hzx, hzy, ↓reduceIte]
            · exfalso; omega
          · rw [MvPolynomial.notMem_support_iff.mp hy, ite_self, mul_zero, mul_zero]
        · simp only [h1, ↓reduceIte, MvPolynomial.coeff_mul]
          symm
          refine Finset.sum_eq_zero fun xy hxy ↦ ?_
          rw [coeff_zDegPart, coeff_zDegPart]
          split_ifs with hzx hzy
          · exfalso
            have hxy_add := congr_arg zDeg (Finset.mem_antidiagonal.mp hxy)
            rw [zDeg_add, hzx, hzy] at hxy_add
            exact h1 hxy_add.symm
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _
      rw [smul_eq_mul, hmul_z1, map_mul]
      have hQ0 : ∀ β ∈ (zDegPart 0 Q).support, zDeg β = 0 := by
        intro β hβ
        rw [MvPolynomial.mem_support_iff, coeff_zDegPart] at hβ
        split_ifs at hβ with h
        · exact h
        · exact (hβ rfl).elim
      have hP1_lin : IsZLinear (dehomog k n (zDegPart 1 P)) := by
        rw [isZLinear_iff]
        intro a ha
        rw [MvPolynomial.mem_support_iff, (zDegPart 1 P).as_sum, map_sum,
          MvPolynomial.coeff_sum] at ha
        obtain ⟨β, hβ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
        rw [dehomog_monomial, MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with hEq
        · rw [hEq]
          rw [MvPolynomial.mem_support_iff, coeff_zDegPart] at hβ
          split_ifs at hβ with h
          · simpa [zDeg_def] using h
          · exact (hβ rfl).elim
        · exact (hne rfl).elim
      rw [dehomog_eq_rename_dehomogZZero hQ0, ← toZLinear_fromZLinear hP1_lin,
        toZLinear_smul, fromZLinear_toZLinear]
      exact Mpoly.smul_mem _ ihP
  -- Step 2: Take a finite universal Gröbner basis `U` of `Ih` and split into bihomogeneous pieces.
  -- `Ubi`, which is still a finite bihomogeneous universal Gröbner basis of `Ih`.
  obtain ⟨U, hU0, hUGB⟩ := MonomialOrder.exists_finset_isUniversalGroebnerBasis Ih
  let Ubi : Finset (MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) :=
    U.biUnion fun u ↦ (u.support.image fun β ↦ (txDeg β, zDeg β)).image fun pe ↦
      bihomogPart pe.1 pe.2 u
  have hUbi_sub : (Ubi : Set (MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ)) ⊆ (Ih : Set _) := by
    intro b hb
    simp only [Finset.mem_coe, Ubi, Finset.mem_biUnion, Finset.mem_image] at hb
    obtain ⟨u, hu, ⟨d, e⟩, _, rfl⟩ := hb
    exact hIh_bihomog u ((hUGB (Classical.arbitrary _)).subset hu) d e
  have hUbi_bihomog :
      ∀ b ∈ Ubi, ∃ d e : ℕ, 1 ≤ e ∧ ∀ β ∈ b.support, txDeg β = d ∧ zDeg β = e := by
    intro b hb
    simp only [Ubi, Finset.mem_biUnion, Finset.mem_image] at hb
    obtain ⟨u, hu, ⟨d, e⟩, ⟨β₀, hβ₀, hpe⟩, rfl⟩ := hb
    have hβ₀_ge := hIh_zDeg_ge_one u ((hUGB (Classical.arbitrary _)).subset hu) β₀ hβ₀
    have he_eq : zDeg β₀ = e := congr_arg Prod.snd hpe
    refine ⟨d, e, by omega, fun β hβ ↦ ((mem_support_bihomogPart d e u β).mp hβ).2⟩
  have hUbi_UGB : MonomialOrder.IsUniversalGroebnerBasis (Ubi : Set _) Ih := by
    intro m
    refine MonomialOrder.IsGroebnerBasis.mk hUbi_sub ?_
    refine le_antisymm ?_ (Ideal.span_mono (Set.image_mono hUbi_sub))
    rw [(hUGB m).span_leadingTerm_image]
    refine Ideal.span_mono ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu0 : u ≠ 0 := hU0 u hu
    by_cases hdummy : False
    · exact hdummy.elim
    · let β₀ := m.degree u
      have hβ₀ : β₀ ∈ u.support := m.degree_mem_support hu0
      let b := bihomogPart (txDeg β₀) (zDeg β₀) u
      have hb_mem : b ∈ Ubi := by
        simp only [Ubi, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨u, hu, (txDeg β₀, zDeg β₀), ⟨β₀, hβ₀, rfl⟩, rfl⟩
      have hlt_eq : m.leadingTerm b = m.leadingTerm u := by
        have hdeg_b : m.degree b = β₀ := by
          have hb_ne : b ≠ 0 := by
            intro h0
            have := congr_arg (fun p ↦ p.coeff β₀) h0
            rw [coeff_bihomogPart] at this
            simp only [and_self, ↓reduceIte, AddMonoidAlgebra.coeff_zero,
              zero_apply] at this
            exact MvPolynomial.mem_support_iff.mp hβ₀ this
          refine m.toSyn.injective (le_antisymm ?_ ?_)
          · exact m.le_degree ((mem_support_bihomogPart _ _ u _).mp (m.degree_mem_support hb_ne)).1
          · exact m.le_degree ((mem_support_bihomogPart _ _ u β₀).mpr ⟨hβ₀, rfl, rfl⟩)
        rw [MonomialOrder.leadingTerm, MonomialOrder.leadingTerm, hdeg_b]
        congr 1
        rw [MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff, hdeg_b, coeff_bihomogPart]
        simp only [and_self, ↓reduceIte]
        rfl
      exact ⟨b, hb_mem, hlt_eq⟩
  -- Step 3: Keep the `z`-linear elements of `Ubi` and map them to `B₀ ⊆ M`.
  let Bh : Finset (MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) :=
    Ubi.filter fun b ↦ ∀ β ∈ b.support, zDeg β = 1
  let B₀ : Finset (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :=
    Bh.image fun b ↦ polyToLaurentTuple (fromZLinear (dehomog k n b))
  have hB₀_sub : ∀ b₀ ∈ B₀, b₀ ∈ M := by
    intro b₀ hb₀
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb₀
    have hb_mem := Finset.mem_filter.mp hb
    exact hIh_zLinear_mem b (hUbi_sub hb_mem.1) hb_mem.2
  refine ⟨B₀, hB₀_sub, fun v s ↦ ?_⟩
  rw [shiftedInitialSubmodule_def]
  refine le_antisymm ?_
    (Submodule.span_mono (Set.image_mono fun b₀ hb₀ ↦ hB₀_sub b₀ hb₀))
  -- Construct nonnegative weight `W` on `Option (Fin k) ⊕ Fin n` corresponding to `(v, s)`.
  let Cv' : ℝ := (insert (0 : ℝ) (Finset.univ.image fun j : Fin k ↦ -v j)).max'
    ⟨0, Finset.mem_insert_self _ _⟩
  let Cs' : ℝ := (insert (0 : ℝ) (Finset.univ.image fun i : Fin n ↦ -s i)).max'
    ⟨0, Finset.mem_insert_self _ _⟩
  have hCv_nn : 0 ≤ Cv' :=
    Finset.le_max' _ _ (Finset.mem_insert_self (0 : ℝ) _)
  have hCv_v : ∀ j : Fin k, 0 ≤ v j + Cv' := fun j ↦ by
    have hle : -v j ≤ Cv' := Finset.le_max' _ (-v j)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun j' ↦ -v j') (Finset.mem_univ j)))
    linarith
  have hCs_s : ∀ i : Fin n, 0 ≤ s i + Cs' := fun i ↦ by
    have hle : -s i ≤ Cs' := Finset.le_max' _ (-s i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun i' ↦ -s i') (Finset.mem_univ i)))
    linarith
  let W : Option (Fin k) ⊕ Fin n → ℝ := fun x ↦
    match x with
    | Sum.inl none => Cv'
    | Sum.inl (some j) => v j + Cv'
    | Sum.inr i => s i + Cs'
  have hW_nn : ∀ x, 0 ≤ W x := by
    rintro ((_ | j) | i)
    · exact hCv_nn
    · exact hCv_v j
    · exact hCs_s i
  let m₀ : MonomialOrder (Option (Fin k) ⊕ Fin n) := Classical.arbitrary _
  let mW : MonomialOrder (Option (Fin k) ⊕ Fin n) := realWeightOrder m₀ W hW_nn
  -- Key identity: for any `(t, x)`-homogeneous `z`-linear polynomial `b` of `(t, x)`-degree `D`,
  -- `fromZLinear (dehomog (realWeightInitialForm W b))` lifts to
  -- `tupleShiftedInitialForm v s (polyToLaurentTuple (fromZLinear (dehomog b)))`!
  have hinit_compat : ∀ (D : ℕ) (b : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ),
      (∀ β ∈ b.support, txDeg β = D ∧ zDeg β = 1) →
      polyToLaurentTuple (fromZLinear (dehomog k n (realWeightInitialForm W b))) =
        tupleShiftedInitialForm v s (polyToLaurentTuple (fromZLinear (dehomog k n b))) := by
    intro D b hb
    -- Helper: compute `realWeight W β` on any monomial with `txDeg β = D` and `zDeg β = 1`.
    have hwt_formula : ∀ β : Option (Fin k) ⊕ Fin n →₀ ℕ, txDeg β = D →
        ∀ i : Fin n, (∀ i' : Fin n, β (Sum.inr i') = if i' = i then 1 else 0) →
        realWeight W β =
          laurentWeight v (natToIntExp k
            (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ β (Sum.inl (some j)))) +
          s i + ((D : ℝ) * Cv' + Cs') := by
      intro β htx i hzi
      rw [realWeight_def]
      rw [Finsupp.sum_of_support_subset β (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
        Fintype.sum_sum_type, Fintype.sum_option]
      have hz_sum : ∑ i' : Fin n, (β (Sum.inr i') : ℝ) * W (Sum.inr i') = s i + Cs' := by
        rw [Finset.sum_eq_single i]
        · simp [W, hzi i]
        · intro i' _ hne; simp [hzi i', hne]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      rw [hz_sum, laurentWeight_def]
      have hD_cast : (D : ℝ) =
          (β (Sum.inl none) : ℝ) + ∑ j : Fin k, (β (Sum.inl (some j)) : ℝ) := by
        have := congr_arg (Nat.cast (R := ℝ)) htx
        simpa [txDeg_def, Nat.cast_add, Nat.cast_sum] using this.symm
      have hx_sum :
          ∑ j : Fin k, (β (Sum.inl (some j)) : ℝ) * W (Sum.inl (some j)) =
            (∑ j : Fin k, (β (Sum.inl (some j)) : ℝ) * v j) +
            (∑ j : Fin k, (β (Sum.inl (some j)) : ℝ)) * Cv' := by
        simp only [W, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      rw [hx_sum, hD_cast]
      have hlw : ∑ j : Fin k,
          v j * ((natToIntExp k
            (Finsupp.equivFunOnFinite.symm fun j' ↦ β (Sum.inl (some j'))) j : ℤ) : ℝ) =
            ∑ j : Fin k, (β (Sum.inl (some j)) : ℝ) * v j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [natToIntExp_apply, mul_comm]
      rw [hlw]
      simp only [W]
      ring
    -- Helper: unique reconstruction of `β` from `(i, m)` at fixed `(t, x)`-degree `D`.
    have hcoeff_dehom : ∀ (R : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ),
        (∀ β ∈ R.support, txDeg β = D ∧ zDeg β = 1) →
        ∀ (i : Fin n) (m : Fin k →₀ ℕ),
          (fromZLinear (dehomog k n R) i).coeff m =
            if (∑ j : Fin k, m j) ≤ D then
              R.coeff (Finsupp.single (Sum.inl none) (D - ∑ j : Fin k, m j) +
                Finsupp.mapDomain (Sum.map some id)
                  (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1))
            else 0 := by
      intro R hR i m
      let a₀ : Fin k ⊕ Fin n →₀ ℕ :=
        Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1
      have hR_lin : IsZLinear (dehomog k n R) := by
        rw [isZLinear_iff]
        intro a ha
        rw [MvPolynomial.mem_support_iff, R.as_sum, map_sum, MvPolynomial.coeff_sum] at ha
        obtain ⟨β, hβ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
        rw [dehomog_monomial, MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with hEq
        · rw [hEq]; simpa [zDeg_def] using (hR β hβ).2
        · exact (hne rfl).elim
      have hfrom_eq : (fromZLinear (dehomog k n R) i).coeff m = (dehomog k n R).coeff a₀ := by
        have := congr_arg (fun p ↦ p.coeff a₀) (toZLinear_fromZLinear hR_lin)
        rw [coeff_toZLinear] at this
        have ha₀_z : ∀ i' : Fin n, a₀ (Sum.inr i') = if i' = i then 1 else 0 := by
          intro i'
          simp only [a₀, add_apply]
          rw [Finsupp.mapDomain_of_notMem_range m (Sum.inr i')
            (by rintro ⟨j, hj⟩; cases hj), zero_add]
          simp only [Finsupp.single_apply, Sum.inr.injEq]
        have ha₀_x : (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ a₀ (Sum.inl j)) = m := by
          ext j
          simp only [a₀, Finsupp.coe_equivFunOnFinite_symm, add_apply,
            Finsupp.single_apply, Sum.inl_ne_inr, ↓reduceIte, add_zero]
          exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective m j
        rw [Finset.sum_eq_single i] at this
        · simpa [ha₀_z, ha₀_x] using this
        · intro i' _ hne
          have hnot : ¬ ∀ i'' : Fin n, a₀ (Sum.inr i'') = if i'' = i' then 1 else 0 := by
            intro hall; have := hall i; rw [ha₀_z i] at this; simp [Ne.symm hne] at this
          simp [hnot]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      rw [hfrom_eq]
      conv_lhs => rw [R.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      let β₀ : Option (Fin k) ⊕ Fin n →₀ ℕ :=
        Finsupp.single (Sum.inl none) (D - ∑ j : Fin k, m j) +
          Finsupp.mapDomain (Sum.map some id) a₀
      have hinj : Function.Injective (Sum.map (@some (Fin k)) (@id (Fin n))) :=
        Sum.map_injective.mpr ⟨Option.some_injective _, Function.injective_id⟩
      by_cases hmD : (∑ j : Fin k, m j) ≤ D
      · simp only [hmD, ↓reduceIte]
        have hβ₀_proj :
            (Finsupp.equivFunOnFinite.symm fun x : Fin k ⊕ Fin n ↦
              match x with
              | Sum.inl j => β₀ (Sum.inl (some j))
              | Sum.inr i' => β₀ (Sum.inr i')) = a₀ := by
          ext x
          cases x with
          | inl j =>
            simp only [Finsupp.coe_equivFunOnFinite_symm, β₀, add_apply,
              Finsupp.single_apply,
              show (Sum.inl (some j) : Option (Fin k) ⊕ Fin n) ≠ Sum.inl none by simp,
              ↓reduceIte, zero_add]
            exact Finsupp.mapDomain_apply_of_injective hinj a₀ (Sum.inl j)
          | inr i' =>
            simp only [Finsupp.coe_equivFunOnFinite_symm, β₀, add_apply,
              Finsupp.single_apply, Sum.inr_ne_inl, ↓reduceIte, zero_add]
            exact Finsupp.mapDomain_apply_of_injective hinj a₀ (Sum.inr i')
        by_cases hβ₀_mem : β₀ ∈ R.support
        · rw [Finset.sum_eq_single β₀]
          · rw [dehomog_monomial, MvPolynomial.coeff_monomial]
            exact ite_eq_left_iff.mpr fun h ↦ (h hβ₀_proj.symm).elim
          · intro β hβ hne
            rw [dehomog_monomial, MvPolynomial.coeff_monomial]
            have hne_p : (Finsupp.equivFunOnFinite.symm fun x : Fin k ⊕ Fin n ↦
                match x with
                | Sum.inl j => β (Sum.inl (some j))
                | Sum.inr i' => β (Sum.inr i')) ≠ a₀ := by
              intro hEq
              apply hne
              ext x
              cases x with
              | inl o =>
                cases o with
                | none =>
                  have htx_β := (hR β hβ).1
                  have hβ_x : ∀ j : Fin k, β (Sum.inl (some j)) = m j := by
                    intro j
                    have := congr_arg (fun f : Fin k ⊕ Fin n →₀ ℕ ↦ f (Sum.inl j)) hEq
                    simp only [Finsupp.coe_equivFunOnFinite_symm, a₀, add_apply,
                      Finsupp.single_apply, Sum.inl_ne_inr, ↓reduceIte, add_zero] at this
                    rwa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at this
                  have h0_map : (Finsupp.mapDomain (Sum.map some id) a₀) (Sum.inl none) = 0 :=
                    Finsupp.mapDomain_of_notMem_range _ _
                      (by rintro ⟨y, hy⟩; cases y <;> simp at hy)
                  simp only [β₀, add_apply, Finsupp.single_eq_same, h0_map, add_zero]
                  simp only [txDeg_def, hβ_x] at htx_β
                  omega
                | some j =>
                  have h1 := congr_arg (fun f : Fin k ⊕ Fin n →₀ ℕ ↦ f (Sum.inl j)) hEq
                  have h2 :=
                    congr_arg (fun f : Fin k ⊕ Fin n →₀ ℕ ↦ f (Sum.inl j)) hβ₀_proj
                  simpa using h1.trans h2.symm
              | inr i' =>
                have h1 := congr_arg (fun f : Fin k ⊕ Fin n →₀ ℕ ↦ f (Sum.inr i')) hEq
                have h2 :=
                  congr_arg (fun f : Fin k ⊕ Fin n →₀ ℕ ↦ f (Sum.inr i')) hβ₀_proj
                simpa using h1.trans h2.symm
            exact ite_eq_right_iff.mpr fun h ↦ (hne_p h.symm).elim
          · intro hnot; exact (hnot hβ₀_mem).elim
        · rw [MvPolynomial.notMem_support_iff.mp hβ₀_mem]
          refine Finset.sum_eq_zero fun β hβ ↦ ?_
          rw [dehomog_monomial, MvPolynomial.coeff_monomial]
          have hne_p : (Finsupp.equivFunOnFinite.symm fun x : Fin k ⊕ Fin n ↦
              match x with
              | Sum.inl j => β (Sum.inl (some j))
              | Sum.inr i' => β (Sum.inr i')) ≠ a₀ := by
            intro hEq
            have hβα : β = β₀ := by
              ext x
              cases x with
              | inl o =>
                cases o with
                | none =>
                  have htx_β := (hR β hβ).1
                  have hβ_x : ∀ j : Fin k, β (Sum.inl (some j)) = m j := by
                    intro j
                    have := congr_arg (fun f : Fin k ⊕ Fin n →₀ ℕ ↦ f (Sum.inl j)) hEq
                    simp only [Finsupp.coe_equivFunOnFinite_symm, a₀, add_apply,
                      Finsupp.single_apply, Sum.inl_ne_inr, ↓reduceIte, add_zero] at this
                    rwa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at this
                  have h0_map : (Finsupp.mapDomain (Sum.map some id) a₀) (Sum.inl none) = 0 :=
                    Finsupp.mapDomain_of_notMem_range _ _
                      (by rintro ⟨y, hy⟩; cases y <;> simp at hy)
                  simp only [β₀, add_apply, Finsupp.single_eq_same, h0_map, add_zero]
                  simp only [txDeg_def, hβ_x] at htx_β
                  omega
                | some j =>
                  have h1 := congr_arg (fun f : Fin k ⊕ Fin n →₀ ℕ ↦ f (Sum.inl j)) hEq
                  have h2 :=
                    congr_arg (fun f : Fin k ⊕ Fin n →₀ ℕ ↦ f (Sum.inl j)) hβ₀_proj
                  simpa using h1.trans h2.symm
              | inr i' =>
                have h1 := congr_arg (fun f : Fin k ⊕ Fin n →₀ ℕ ↦ f (Sum.inr i')) hEq
                have h2 :=
                  congr_arg (fun f : Fin k ⊕ Fin n →₀ ℕ ↦ f (Sum.inr i')) hβ₀_proj
                simpa using h1.trans h2.symm
            exact hβ₀_mem (hβα ▸ hβ)
          exact ite_eq_right_iff.mpr fun h ↦ (hne_p h.symm).elim
      · simp only [hmD, ↓reduceIte]
        refine Finset.sum_eq_zero fun β hβ ↦ ?_
        rw [dehomog_monomial, MvPolynomial.coeff_monomial]
        have hne_p : (Finsupp.equivFunOnFinite.symm fun x : Fin k ⊕ Fin n ↦
            match x with
            | Sum.inl j => β (Sum.inl (some j))
            | Sum.inr i' => β (Sum.inr i')) ≠ a₀ := by
          intro hEq
          have htx_β := (hR β hβ).1
          have hβ_x : ∀ j : Fin k, β (Sum.inl (some j)) = m j := by
            intro j
            have := congr_arg (fun f : Fin k ⊕ Fin n →₀ ℕ ↦ f (Sum.inl j)) hEq
            simp only [Finsupp.coe_equivFunOnFinite_symm, a₀, add_apply,
              Finsupp.single_apply, Sum.inl_ne_inr, ↓reduceIte, add_zero] at this
            rwa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at this
          simp only [txDeg_def, hβ_x] at htx_β
          exact hmD (by omega)
        exact ite_eq_right_iff.mpr fun h ↦ (hne_p h.symm).elim
    -- Now compare degrees and coefficients of both sides!
    by_cases hb0 : b = 0
    · subst hb0
      have h1 : realWeightInitialForm W (0 : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) = 0 :=
        realWeightInitialForm_zero W
      have h2 : fromZLinear (0 : MvPolynomial (Fin k ⊕ Fin n) ℝ) = 0 := fromZLinear_zero
      have h3 : polyToLaurentTuple (0 : Fin n → MvPolynomial (Fin k) ℝ) = 0 := by
        funext i; simp [polyToLaurentTuple_apply]
      simp [h1, h2, h3, tupleShiftedInitialForm_zero]
    · have hin_bihom :
          ∀ β ∈ (realWeightInitialForm W b).support, txDeg β = D ∧ zDeg β = 1 :=
        fun β hβ ↦ hb β ((mem_support_realWeightInitialForm W b β).mp hβ).1
      -- Relate `realWeightDeg W b` and `tupleShiftedDeg v s (polyToLaurentTuple fb)`.
      let fb : Fin n → MvPolynomial (Fin k) ℝ := fromZLinear (dehomog k n b)
      have hdeg_rel : realWeightDeg W b =
          tupleShiftedDeg v s (polyToLaurentTuple fb) + ((D : ℝ) * Cv' + Cs') := by
        symm
        have hle_b :
            ∀ (i : Fin n) (e : Fin k →₀ ℤ),
              e ∈ (polyToLaurentTuple fb i).coeff.support →
            laurentWeight v e + s i ≤ realWeightDeg W b - ((D : ℝ) * Cv' + Cs') := by
          intro i e he
          rw [Finsupp.mem_support_iff] at he
          by_cases hmem : e ∈ Set.range (natToIntExp k)
          · obtain ⟨m, rfl⟩ := hmem
            rw [polyToLaurentTuple_apply, coeff_polyToLaurent, hcoeff_dehom b hb i m] at he
            split_ifs at he with hmD
            · let β₀ := Finsupp.single (Sum.inl none) (D - ∑ j : Fin k, m j) +
                Finsupp.mapDomain (Sum.map some id)
                  (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1)
              have hβ₀_supp : β₀ ∈ b.support := MvPolynomial.mem_support_iff.mpr he
              have hle := le_realWeightDeg W hβ₀_supp
              have hβ₀_z : ∀ i' : Fin n, β₀ (Sum.inr i') = if i' = i then 1 else 0 := by
                intro i'
                have hinj : Function.Injective (Sum.map (@some (Fin k)) (@id (Fin n))) :=
                  Sum.map_injective.mpr ⟨Option.some_injective _, Function.injective_id⟩
                simp only [β₀, add_apply, Finsupp.single_apply, Sum.inr_ne_inl,
                  ↓reduceIte, zero_add]
                change (Finsupp.mapDomain (Sum.map some id)
                  (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1))
                  (Sum.map some id (Sum.inr i')) = _
                rw [Finsupp.mapDomain_apply_of_injective hinj, add_apply,
                  Finsupp.mapDomain_of_notMem_range m (Sum.inr i')
                    (by rintro ⟨j, hj⟩; cases hj),
                  zero_add]
                simp only [Finsupp.single_apply, Sum.inr.injEq]
              have hβ₀_x :
                  (Finsupp.equivFunOnFinite.symm
                    fun j : Fin k ↦ β₀ (Sum.inl (some j))) = m := by
                ext j
                have hinj : Function.Injective (Sum.map (@some (Fin k)) (@id (Fin n))) :=
                  Sum.map_injective.mpr ⟨Option.some_injective _, Function.injective_id⟩
                simp only [β₀, Finsupp.coe_equivFunOnFinite_symm, add_apply,
                  Finsupp.single_apply,
                  show (Sum.inl (some j) : Option (Fin k) ⊕ Fin n) ≠ Sum.inl none by simp,
                  ↓reduceIte, zero_add]
                change (Finsupp.mapDomain (Sum.map some id)
                  (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1))
                  (Sum.map some id (Sum.inl j)) = _
                rw [Finsupp.mapDomain_apply_of_injective hinj]
                simp only [add_apply, Finsupp.single_apply, Sum.inl_ne_inr,
                  ↓reduceIte, add_zero]
                exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective m j
              have hwt := hwt_formula β₀ (hb β₀ hβ₀_supp).1 i hβ₀_z
              rw [hβ₀_x] at hwt
              linarith
            · exact (he rfl).elim
          · rw [polyToLaurentTuple_apply] at he
            exact (he (coeff_polyToLaurent_eq_zero_of_neg _ hmem)).elim
        have hex_b :
            ∃ (i : Fin n) (e : Fin k →₀ ℤ),
              e ∈ (polyToLaurentTuple fb i).coeff.support ∧
            laurentWeight v e + s i = realWeightDeg W b - ((D : ℝ) * Cv' + Cs') := by
          obtain ⟨β, hβ, hβ_eq⟩ := exists_mem_support_realWeight_eq W hb0
          have hβ_bi := hb β hβ
          have hex_i :
              ∃ i : Fin n, ∀ i' : Fin n, β (Sum.inr i') = if i' = i then 1 else 0 := by
            have hex_pos : ∃ i₀ : Fin n, β (Sum.inr i₀) ≠ 0 := by
              by_contra hall; push Not at hall
              have : zDeg β = 0 := by rw [zDeg_def]; exact Finset.sum_eq_zero fun i _ ↦ hall i
              omega
            obtain ⟨i₀, hi₀⟩ := hex_pos
            refine ⟨i₀, fun i' ↦ ?_⟩
            have hle := Finset.single_le_sum (f := fun i : Fin n ↦ β (Sum.inr i))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
            have hi₀_eq : β (Sum.inr i₀) = 1 := by simp only [zDeg_def] at hβ_bi; omega
            by_cases h : i' = i₀
            · subst h; simp [hi₀_eq]
            · simp only [h, ↓reduceIte]
              have hpair : β (Sum.inr i₀) + β (Sum.inr i') ≤ zDeg β := by
                rw [zDeg_def]
                have hle2 := Finset.sum_le_sum_of_subset_of_nonneg
                  (f := fun i : Fin n ↦ β (Sum.inr i))
                  (Finset.subset_univ ({i₀, i'} : Finset (Fin n))) fun _ _ _ ↦ Nat.zero_le _
                rwa [Finset.sum_pair (Ne.symm h)] at hle2
              omega
          obtain ⟨i, hi⟩ := hex_i
          let m : Fin k →₀ ℕ :=
            Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ β (Sum.inl (some j))
          have hmD : (∑ j : Fin k, m j) ≤ D := by
            have := hβ_bi.1
            simp only [txDeg_def] at this
            have hm_sum : (∑ j : Fin k, m j) = ∑ j : Fin k, β (Sum.inl (some j)) := by
              refine Finset.sum_congr rfl fun j _ ↦ by simp [m]
            omega
          have hβ_eq_rec :
              Finsupp.single (Sum.inl none) (D - ∑ j : Fin k, m j) +
                Finsupp.mapDomain (Sum.map some id)
                  (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1) = β := by
            have hinj : Function.Injective (Sum.map (@some (Fin k)) (@id (Fin n))) :=
              Sum.map_injective.mpr ⟨Option.some_injective _, Function.injective_id⟩
            ext x
            cases x with
            | inl o =>
              cases o with
              | none =>
                have h0_map : (Finsupp.mapDomain (Sum.map some id)
                    (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1))
                    (Sum.inl none) = 0 :=
                  Finsupp.mapDomain_of_notMem_range _ _
                    (by rintro ⟨y, hy⟩; cases y <;> simp at hy)
                simp only [add_apply, Finsupp.single_eq_same, h0_map, add_zero]
                have htx := hβ_bi.1
                simp only [txDeg_def] at htx
                have hm_sum : (∑ j : Fin k, m j) = ∑ j : Fin k, β (Sum.inl (some j)) :=
                  Finset.sum_congr rfl fun j _ ↦ by simp [m]
                omega
              | some j =>
                simp only [add_apply, Finsupp.single_apply,
                  show (Sum.inl (some j) : Option (Fin k) ⊕ Fin n) ≠ Sum.inl none by simp,
                  ↓reduceIte, zero_add]
                change (Finsupp.mapDomain (Sum.map some id)
                  (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1))
                  (Sum.map some id (Sum.inl j)) = _
                rw [Finsupp.mapDomain_apply_of_injective hinj]
                simp only [add_apply, Finsupp.single_apply, Sum.inl_ne_inr, ↓reduceIte,
                  add_zero]
                rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective m j]
                simp [m]
            | inr i' =>
              simp only [add_apply, Finsupp.single_apply, Sum.inr_ne_inl, ↓reduceIte,
                zero_add]
              change (Finsupp.mapDomain (Sum.map some id)
                (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1))
                (Sum.map some id (Sum.inr i')) = β (Sum.inr i')
              rw [Finsupp.mapDomain_apply_of_injective hinj, add_apply,
                Finsupp.mapDomain_of_notMem_range m (Sum.inr i') (by rintro ⟨j, hj⟩; cases hj),
                zero_add, hi i']
              simp only [Finsupp.single_apply, Sum.inr.injEq]
          refine ⟨i, natToIntExp k m, ?_, ?_⟩
          · rw [Finsupp.mem_support_iff, polyToLaurentTuple_apply, coeff_polyToLaurent,
              hcoeff_dehom b hb i m]
            simp only [hmD, ↓reduceIte, hβ_eq_rec]
            exact MvPolynomial.mem_support_iff.mp hβ
          · have hwt := hwt_formula β hβ_bi.1 i hi
            linarith
        have htd := tupleShiftedDeg_eq_of_le_of_exists v s hle_b hex_b
        linarith
      -- Finally compare coefficients coordinatewise!
      funext i
      ext e
      rw [coeff_tupleShiftedInitialForm]
      by_cases hmem : e ∈ Set.range (natToIntExp k)
      · obtain ⟨m, rfl⟩ := hmem
        simp only [polyToLaurentTuple_apply, coeff_polyToLaurent]
        rw [hcoeff_dehom (realWeightInitialForm W b) hin_bihom i m, hcoeff_dehom b hb i m]
        by_cases hmD : (∑ j : Fin k, m j) ≤ D
        · simp only [hmD, ↓reduceIte, coeff_realWeightInitialForm]
          let β₀ := Finsupp.single (Sum.inl none) (D - ∑ j : Fin k, m j) +
            Finsupp.mapDomain (Sum.map some id)
              (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1)
          have hβ₀_tx : txDeg β₀ = D := by
            have hinj : Function.Injective (Sum.map (@some (Fin k)) (@id (Fin n))) :=
              Sum.map_injective.mpr ⟨Option.some_injective _, Function.injective_id⟩
            have h0 : (Finsupp.mapDomain (Sum.map some id)
                (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1))
                (Sum.inl none) = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨y, hy⟩; cases y <;> simp at hy)
            simp only [txDeg_def, β₀, add_apply, Finsupp.single_eq_same, h0, add_zero]
            have hsum : ∀ j : Fin k,
                (Finsupp.single (Sum.inl none : Option (Fin k) ⊕ Fin n)
                  (D - ∑ j' : Fin k, m j')) (Sum.inl (some j)) +
                (Finsupp.mapDomain (Sum.map some id)
                  (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1))
                  (Sum.inl (some j)) = m j := by
              intro j
              simp only [Finsupp.single_apply,
                show (Sum.inl (some j) : Option (Fin k) ⊕ Fin n) ≠ Sum.inl none by simp,
                ↓reduceIte, zero_add]
              change (Finsupp.mapDomain (Sum.map some id)
                (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1))
                (Sum.map some id (Sum.inl j)) = _
              rw [Finsupp.mapDomain_apply_of_injective hinj]
              simp only [add_apply, Finsupp.single_apply, Sum.inl_ne_inr,
                ↓reduceIte, add_zero]
              exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective m j
            simp only [hsum]; omega
          have hβ₀_z : ∀ i' : Fin n, β₀ (Sum.inr i') = if i' = i then 1 else 0 := by
            intro i'
            have hinj : Function.Injective (Sum.map (@some (Fin k)) (@id (Fin n))) :=
              Sum.map_injective.mpr ⟨Option.some_injective _, Function.injective_id⟩
            simp only [β₀, add_apply, Finsupp.single_apply, Sum.inr_ne_inl,
              ↓reduceIte, zero_add]
            change (Finsupp.mapDomain (Sum.map some id)
              (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1))
              (Sum.map some id (Sum.inr i')) = _
            rw [Finsupp.mapDomain_apply_of_injective hinj, add_apply,
              Finsupp.mapDomain_of_notMem_range m (Sum.inr i') (by rintro ⟨j, hj⟩; cases hj),
              zero_add]
            simp only [Finsupp.single_apply, Sum.inr.injEq]
          have hβ₀_x :
              (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ β₀ (Sum.inl (some j))) = m := by
            ext j
            have hinj : Function.Injective (Sum.map (@some (Fin k)) (@id (Fin n))) :=
              Sum.map_injective.mpr ⟨Option.some_injective _, Function.injective_id⟩
            simp only [β₀, Finsupp.coe_equivFunOnFinite_symm, add_apply,
              Finsupp.single_apply,
              show (Sum.inl (some j) : Option (Fin k) ⊕ Fin n) ≠ Sum.inl none by simp,
              ↓reduceIte, zero_add]
            change (Finsupp.mapDomain (Sum.map some id)
              (Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1))
              (Sum.map some id (Sum.inl j)) = _
            rw [Finsupp.mapDomain_apply_of_injective hinj]
            simp only [add_apply, Finsupp.single_apply, Sum.inl_ne_inr,
              ↓reduceIte, add_zero]
            exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective m j
          have hwt := hwt_formula β₀ hβ₀_tx i hβ₀_z
          rw [hβ₀_x] at hwt
          have hiff : realWeight W β₀ = realWeightDeg W b ↔
              laurentWeight v (natToIntExp k m) + s i =
                tupleShiftedDeg v s (polyToLaurentTuple fb) := by
            rw [hwt, hdeg_rel]; constructor <;> intro h <;> linarith
          change (if realWeight W β₀ = realWeightDeg W b then b.coeff β₀ else 0) =
            if laurentWeight v (natToIntExp k m) + s i =
              tupleShiftedDeg v s (polyToLaurentTuple fb) then b.coeff β₀ else 0
          by_cases hc : laurentWeight v (natToIntExp k m) + s i =
              tupleShiftedDeg v s (polyToLaurentTuple fb)
          · have hc' : realWeight W β₀ = realWeightDeg W b := hiff.mpr hc
            simp only [hc', hc, ↓reduceIte]
          · have hc' : realWeight W β₀ ≠ realWeightDeg W b := mt hiff.mp hc
            simp only [hc', hc, ↓reduceIte]
        · simp [hmD]
      · simp only [polyToLaurentTuple_apply, coeff_polyToLaurent_eq_zero_of_neg _ hmem, ite_self]
  -- Step 4: Show every `tupleShiftedInitialForm v s g` (`g ∈ M`) lies in the span of `B₀`.
  rw [Submodule.span_le]
  rintro _ ⟨g, hgM, rfl⟩
  obtain ⟨μ, f, hshift⟩ := exists_monomial_shift_to_poly g
  have hfMpoly : f ∈ Mpoly := by
    change polyToLaurentTuple f ∈ M
    rw [← hshift]
    exact M.smul_mem _ hgM
  -- Reduce to showing `tupleShiftedInitialForm v s (polyToLaurentTuple f)` lies in `span B₀`.
  suffices hpoly : tupleShiftedInitialForm v s (polyToLaurentTuple f) ∈
      Submodule.span (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
        (tupleShiftedInitialForm v s '' (B₀ : Set _)) by
    have hmul := Submodule.smul_mem _ (AddMonoidAlgebra.single (-natToIntExp k μ) (1 : ℝ)) hpoly
    rw [← hshift, tupleShiftedInitialForm_single_smul v s (natToIntExp k μ) one_ne_zero g,
      smul_smul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, one_smul] at hmul
    exact hmul
  let P : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ := xHomog (toZLinear f)
  have hP_mem : P ∈ Ih := Ideal.subset_span ⟨f, hfMpoly, rfl⟩
  obtain ⟨D_P, hP_bi⟩ := xHomog_bihomog_of_isZLinear (isZLinear_toZLinear f)
  have hinP_mem :
      realWeightInitialForm W P ∈ Ideal.span (realWeightInitialForm W '' (Ubi : Set _)) :=
    realWeightInitialForm_mem_span_of_isGroebnerBasis mW W
      (fun a b h ↦ realWeightOrder_lt_of_weight_lt m₀ W hW_nn h) (hUbi_UGB mW) P hP_mem
  -- Express `realWeightInitialForm W P = ∑ b ∈ Ubi, q b * realWeightInitialForm W b` and take
  -- `zDegPart 1`.
  have hinP_span :
      realWeightInitialForm W P ∈
        Submodule.span (MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ)
          ((Ubi.image (realWeightInitialForm W) : Finset _) : Set _) := by
    simpa [Finset.coe_image] using hinP_mem
  rw [Submodule.mem_span_finset] at hinP_span
  obtain ⟨c, _, hc_sum⟩ := hinP_span
  have hP_z1 : zDegPart 1 (realWeightInitialForm W P) = realWeightInitialForm W P := by
    ext β
    rw [coeff_zDegPart]
    by_cases hβ : β ∈ (realWeightInitialForm W P).support
    · simp [(hP_bi β ((mem_support_realWeightInitialForm W P β).mp hβ).1).2]
    · rw [MvPolynomial.notMem_support_iff.mp hβ, ite_self]
  -- Every `b ∈ Ubi` has pure `zDeg = e_b ≥ 1`, so only `b ∈ Bh` survive `zDegPart 1`.
  have hsum_z1 : ∀ S : Finset (MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ),
      zDegPart 1 (∑ r ∈ S, c r * r) = ∑ r ∈ S, zDegPart 1 (c r * r) := by
    intro S
    induction S using Finset.induction_on with
    | empty => ext β; simp [coeff_zDegPart]
    | insert a S ha ihS => rw [Finset.sum_insert ha, Finset.sum_insert ha, zDegPart_add, ihS]
  have hinP_eq : realWeightInitialForm W P =
      ∑ r ∈ Ubi.image (realWeightInitialForm W), zDegPart 1 (c r * r) := by
    rw [← hP_z1, ← hc_sum]
    simpa only [smul_eq_mul] using hsum_z1 (Ubi.image (realWeightInitialForm W))
  -- Map `hinP_eq` via `dehomog`, `fromZLinear`, and `polyToLaurentTuple`.
  have htarget_eq :
      tupleShiftedInitialForm v s (polyToLaurentTuple f) =
        polyToLaurentTuple (fromZLinear (dehomog k n (realWeightInitialForm W P))) := by
    have h := hinit_compat D_P P hP_bi
    rw [dehomog_xHomog, fromZLinear_toZLinear] at h
    exact h.symm
  rw [htarget_eq, hinP_eq, map_sum]
  -- Show each term `fromZLinear (dehomog (zDegPart 1 (c r * r)))` maps into the span of `B₀`.
  have hfrom_sum : ∀ (S : Finset (MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ)),
      (∀ r ∈ S, IsZLinear (dehomog k n (zDegPart 1 (c r * r)))) →
      polyToLaurentTuple (fromZLinear (∑ r ∈ S, dehomog k n (zDegPart 1 (c r * r)))) =
        ∑ r ∈ S, polyToLaurentTuple (fromZLinear (dehomog k n (zDegPart 1 (c r * r)))) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      funext i; simp [fromZLinear_zero, polyToLaurentTuple_apply]
    | insert a S ha ihS =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hS_lin : IsZLinear (∑ r ∈ S, dehomog k n (zDegPart 1 (c r * r))) := by
        rw [isZLinear_iff]
        intro x hx
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hx
        obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        exact isZLinear_iff.mp (hS r (Finset.mem_insert_of_mem hr)) x
          (MvPolynomial.mem_support_iff.mpr hne)
      have ha_lin := hS a (Finset.mem_insert_self _ _)
      have hadd : fromZLinear (dehomog k n (zDegPart 1 (c a * a)) +
          ∑ r ∈ S, dehomog k n (zDegPart 1 (c r * r))) =
          fromZLinear (dehomog k n (zDegPart 1 (c a * a))) +
          fromZLinear (∑ r ∈ S, dehomog k n (zDegPart 1 (c r * r))) := by
        have hlin : toZLinear (fromZLinear (dehomog k n (zDegPart 1 (c a * a))) +
            fromZLinear (∑ r ∈ S, dehomog k n (zDegPart 1 (c r * r)))) =
            dehomog k n (zDegPart 1 (c a * a)) +
            ∑ r ∈ S, dehomog k n (zDegPart 1 (c r * r)) := by
          have : toZLinear (fromZLinear (dehomog k n (zDegPart 1 (c a * a))) +
              fromZLinear (∑ r ∈ S, dehomog k n (zDegPart 1 (c r * r)))) =
              toZLinear (fromZLinear (dehomog k n (zDegPart 1 (c a * a)))) +
              toZLinear (fromZLinear (∑ r ∈ S, dehomog k n (zDegPart 1 (c r * r)))) := by
            exact toZLinear_add _ _
          rw [this, toZLinear_fromZLinear ha_lin, toZLinear_fromZLinear hS_lin]
        rw [← hlin, fromZLinear_toZLinear]
      rw [hadd]
      have hpt : ∀ x y : Fin n → MvPolynomial (Fin k) ℝ,
          polyToLaurentTuple (x + y) = polyToLaurentTuple x + polyToLaurentTuple y :=
        fun x y ↦ funext fun i ↦ by simp [polyToLaurentTuple_apply]
      rw [hpt, ihS fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)]
  rw [hfrom_sum]
  · refine Submodule.sum_mem _ fun r hr ↦ ?_
    obtain ⟨b, hbUbi, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨db, eb, heb_ge, hbi_b⟩ := hUbi_bihomog b hbUbi
    have hin_z : ∀ β ∈ (realWeightInitialForm W b).support, zDeg β = eb :=
      fun β hβ ↦ (hbi_b β ((mem_support_realWeightInitialForm W b β).mp hβ).1).2
    rw [zDegPart_one_mul_of_zDeg_ge_one heb_ge hin_z]
    split_ifs with heb1
    · have hb_Bh : b ∈ Bh :=
        Finset.mem_filter.mpr ⟨hbUbi, fun β hβ ↦ heb1 ▸ (hbi_b β hβ).2⟩
      have hQ0 : ∀ β ∈ (zDegPart 0 (c (realWeightInitialForm W b))).support, zDeg β = 0 := by
        intro β hβ
        rw [MvPolynomial.mem_support_iff, coeff_zDegPart] at hβ
        split_ifs at hβ with h
        · exact h
        · exact (hβ rfl).elim
      have hR1 : IsZLinear (dehomog k n (realWeightInitialForm W b)) := by
        rw [isZLinear_iff]
        intro a ha
        rw [MvPolynomial.mem_support_iff, (realWeightInitialForm W b).as_sum, map_sum,
          MvPolynomial.coeff_sum] at ha
        obtain ⟨β, hβ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
        rw [dehomog_monomial, MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with hEq
        · rw [hEq]; simpa [zDeg_def, heb1] using hin_z β hβ
        · exact (hne rfl).elim
      rw [map_mul, dehomog_eq_rename_dehomogZZero hQ0, ← toZLinear_fromZLinear hR1,
        toZLinear_smul, fromZLinear_toZLinear]
      have hsm : polyToLaurentTuple
          (dehomogZZero k n (zDegPart 0 (c (realWeightInitialForm W b))) •
          fromZLinear (dehomog k n (realWeightInitialForm W b))) =
          polyToLaurent k (dehomogZZero k n (zDegPart 0 (c (realWeightInitialForm W b)))) •
          polyToLaurentTuple (fromZLinear (dehomog k n (realWeightInitialForm W b))) :=
        funext fun i ↦ by simp [polyToLaurentTuple_apply]
      rw [hsm, hinit_compat db b (fun β hβ ↦ ⟨(hbi_b β hβ).1, heb1 ▸ (hbi_b β hβ).2⟩)]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, Finset.mem_image_of_mem _ hb_Bh, rfl⟩)
    · have h0 : polyToLaurentTuple (fromZLinear (dehomog k n 0)) = 0 := by
        funext i; simp [fromZLinear_zero, polyToLaurentTuple_apply]
      rw [h0]; exact Submodule.zero_mem _
  · intro r _
    rw [isZLinear_iff]
    intro a ha
    rw [MvPolynomial.mem_support_iff, (zDegPart 1 (c r * r)).as_sum, map_sum,
      MvPolynomial.coeff_sum] at ha
    obtain ⟨β, hβ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    rw [dehomog_monomial, MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hEq
    · rw [hEq]
      rw [MvPolynomial.mem_support_iff, coeff_zDegPart] at hβ
      split_ifs at hβ with h
      · simpa [zDeg_def] using h
      · exact (hβ rfl).elim
    · exact (hne rfl).elim

end UniversalShiftedBasis

end PaperLib
