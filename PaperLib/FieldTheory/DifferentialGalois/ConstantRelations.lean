module

public import PaperLib.FieldTheory.DifferentialGalois.Liouvillian
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Algebraic Relations Among Constants and Derivation Extensions in Characteristic Zero

This module establishes four foundational results in differential algebra:

1. **Kolchin's constant-ideal lemma**
   (`Derivation.exists_mvPolynomial_constantSubfield_aeval_eq_zero`,
   `Derivation.exists_transcendental_constantSubfield_of_aeval_constants_eq_zero`): if a nonzero
   multivariate polynomial over a differential field `(L, D_L)` vanishes at a tuple of constants
   in a differential extension `(E, D_E)`, scaling a chosen nonzero coefficient to `1` and applying
   `MvPolynomial.coeffDerivation` produces a nonzero polynomial over `D_L.constantSubfield`
   vanishing at those constants. Consequently, when the constants are algebraically independent
   over a subfield `M` of `L`, `D_L.constantSubfield` contains an element transcendental over `M`.
2. **Constant-generation descent**
   (`Derivation.adjoin_constantSubfield_eq_top_of_le_adjoin_constants`): if `(E, D_E)` is a
   differential intermediate field between `(M, D_M)` and `(F, D_F)` contained in `M(C)` for a set
   `C` of constants of `F`, then `E` is generated over `M` by `D_E.constantSubfield`.
3. **Algebraic closedness of constant subfields in characteristic zero**
   (`Derivation.isAlgClosed_iInf_constantSubfield`, `Derivation.isAlgClosed_constantSubfield`): if
   `M` is an algebraically closed field of characteristic zero, then the constant subfield
   `D_M.constantSubfield` of any derivation `D_M` on `M` (and more generally the common constant
   subfield `⨅ i, (D i).constantSubfield` of any family of derivations) is algebraically closed.
4. **Unique extension of derivations to algebraic field extensions in characteristic zero**
   (`Derivation.extendOfIsAlgebraic`, `Derivation.extendOfIsAlgebraic_apply`,
   `Derivation.extendOfIsAlgebraic_eq_zero`, `Derivation.extendOfIsAlgebraic_lie`,
   `Derivation.extendOfIsAlgebraicLieHom`): over a characteristic-zero field `K`, every
   `k`-derivation `D_K` extends uniquely to any algebraic field extension `L / K` via the
   minimal-polynomial formula
   `D_L(x) = -(D_K.polyMapCoeffs (minpoly K x))(x) / (minpoly K x)'(x)`, assembling into a
   `k`-Lie algebra homomorphism `Derivation k K K →ₗ⁅k⁆ Derivation k L L`.

## Main declarations

* `Derivation.exists_mvPolynomial_constantSubfield_aeval_eq_zero`
* `Derivation.exists_transcendental_constantSubfield_of_aeval_constants_eq_zero`
* `Derivation.adjoin_constantSubfield_eq_top_of_le_adjoin_constants`
* `Derivation.isAlgClosed_iInf_constantSubfield`, `Derivation.isAlgClosed_constantSubfield`
* `Derivation.extendOfIsAlgebraic`, `Derivation.extendOfIsAlgebraic_apply`,
  `Derivation.extendOfIsAlgebraic_algebraMap`, `Derivation.extendOfIsAlgebraic_unique`,
  `Derivation.extendOfIsAlgebraic_eq_zero`, `Derivation.extendOfIsAlgebraic_add`,
  `Derivation.extendOfIsAlgebraic_smul`, `Derivation.extendOfIsAlgebraic_lie`,
  `Derivation.extendOfIsAlgebraicLieHom`, `Derivation.extendOfIsAlgebraicLieHom_apply`

## References

* Partha Kumbhakar, Varadharaj Ravi Srinivasan, *A note on internality of certain differential
  systems*, arXiv:2509.02439 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped IntermediateField Polynomial

namespace Derivation

section KolchinConstantIdeal

variable {k L E σ : Type*} [CommSemiring k] [Field L] [Field E]
  [Algebra k L] [Algebra k E] [Algebra L E]

/-- **Kolchin's constant-ideal lemma** (Kolchin 1948, Section 14, Theorem 2): if a nonzero
multivariate polynomial over a differential field `(L, D_L)` vanishes at a family `c : σ → E` of
`D_E`-constants in a differential extension `(E, D_E)`, then there exists a nonzero polynomial
over `D_L.constantSubfield` vanishing at `c`. -/
theorem exists_mvPolynomial_constantSubfield_aeval_eq_zero
    {D_L : Derivation k L L} {D_E : Derivation k E E}
    (h_ext : ∀ a : L, D_E (algebraMap L E a) = algebraMap L E (D_L a))
    {c : σ → E} (hc : ∀ i : σ, D_E (c i) = 0)
    {P : MvPolynomial σ L} (hP0 : P ≠ 0) (hPc : MvPolynomial.aeval c P = 0) :
    ∃ Q : MvPolynomial σ D_L.constantSubfield, Q ≠ 0 ∧
      MvPolynomial.aeval c (MvPolynomial.map (algebraMap D_L.constantSubfield L) Q) = 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ P' : MvPolynomial σ L,
      P' ≠ 0 ∧ MvPolynomial.aeval c P' = 0 ∧ P'.support.card = n :=
    ⟨P.support.card, P, hP0, hPc, rfl⟩
  obtain ⟨P₀, hP₀_ne, hP₀_eval, hP₀_card⟩ := Nat.find_spec hex
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hP₀_ne
  have ha₀ : P₀.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  let P₁ : MvPolynomial σ L := MvPolynomial.C (P₀.coeff m₀)⁻¹ * P₀
  have hP₁_ne : P₁ ≠ 0 :=
    mul_ne_zero (MvPolynomial.C_ne_zero.mpr (inv_ne_zero ha₀)) hP₀_ne
  have hP₁_eval : MvPolynomial.aeval c P₁ = 0 := by
    simp [P₁, map_mul, hP₀_eval]
  have hP₁_supp : P₁.support = P₀.support := by
    ext m
    simp [P₁, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, inv_eq_zero, ha₀]
  have hP₁_m₀ : P₁.coeff m₀ = 1 := by
    simp [P₁, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ ha₀]
  let P₂ : MvPolynomial σ L := MvPolynomial.coeffDerivation σ D_L P₁
  have hP₂_eval : MvPolynomial.aeval c P₂ = 0 := by
    have h1 := congrArg D_E hP₁_eval
    rw [map_zero, apply_mvPolynomial_aeval h_ext c P₁] at h1
    have hsum : ∑ i ∈ P₁.vars, MvPolynomial.aeval c (MvPolynomial.pderiv i P₁) * D_E (c i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hc i, mul_zero]
    rwa [hsum, add_zero] at h1
  have hP₂_supp : P₂.support ⊆ P₁.support.erase m₀ := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_coeffDerivation] at hm
    rw [Finset.mem_erase, MvPolynomial.mem_support_iff]
    refine ⟨?_, fun h0 ↦ hm (by rw [h0, map_zero])⟩
    rintro rfl
    rw [hP₁_m₀, D_L.map_one_eq_zero] at hm
    exact hm rfl
  have hP₂_zero : P₂ = 0 := by
    by_contra hP₂_ne
    have hlt : P₂.support.card < P₀.support.card := by
      rw [← hP₁_supp]
      exact (Finset.card_le_card hP₂_supp).trans_lt (Finset.card_erase_lt_of_mem
        (hP₁_supp ▸ hm₀))
    exact (Nat.find_min' hex ⟨P₂, hP₂_ne, hP₂_eval, rfl⟩).not_gt (hP₀_card ▸ hlt)
  have hcoeff_const : ∀ m : σ →₀ ℕ, P₁.coeff m ∈ D_L.constantSubfield := fun m ↦ by
    rw [mem_constantSubfield_iff]
    simpa [P₂, MvPolynomial.coeff_coeffDerivation] using
      congrArg (fun q : MvPolynomial σ L ↦ q.coeff m) hP₂_zero
  let Q : MvPolynomial σ D_L.constantSubfield :=
    ∑ m ∈ P₁.support, MvPolynomial.monomial m ⟨P₁.coeff m, hcoeff_const m⟩
  have hQ_map : MvPolynomial.map (algebraMap D_L.constantSubfield L) Q = P₁ := by
    ext m
    simp only [Q, MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ P₁.support
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte]
        rfl
      · intro b _ hbm
        simp [hbm.symm]
      · intro hm'
        exact (hm' hm).elim
    · rw [Finset.sum_eq_zero]
      · simp [MvPolynomial.notMem_support_iff.mp hm]
      · intro b hb
        have hbm : b ≠ m := fun h ↦ hm (h ▸ hb)
        simp [hbm.symm]
  refine ⟨Q, fun hQ0 ↦ hP₁_ne (by rw [← hQ_map, hQ0, map_zero]), ?_⟩
  rwa [hQ_map]

/-- If a nonzero multivariate polynomial over `(L, D_L)` vanishes at a family `c : σ → E` of
`D_E`-constants that are algebraically independent over a subfield `M` of `L`, then
`D_L.constantSubfield` contains an element transcendental over `M`. -/
theorem exists_transcendental_constantSubfield_of_aeval_constants_eq_zero
    {M : Type*} [Field M] [Algebra M L] [Algebra M E] [IsScalarTower M L E]
    {D_L : Derivation k L L} {D_E : Derivation k E E}
    (h_ext : ∀ a : L, D_E (algebraMap L E a) = algebraMap L E (D_L a))
    {c : σ → E} (hc : ∀ i : σ, D_E (c i) = 0) (hind : AlgebraicIndependent M c)
    {P : MvPolynomial σ L} (hP0 : P ≠ 0) (hPc : MvPolynomial.aeval c P = 0) :
    ∃ u : D_L.constantSubfield, Transcendental M (u : L) := by
  classical
  obtain ⟨Q, hQ0, hQc⟩ :=
    exists_mvPolynomial_constantSubfield_aeval_eq_zero h_ext hc hP0 hPc
  by_contra! hall
  let M_alg := integralClosure M L
  have halg : ∀ m : σ →₀ ℕ, IsAlgebraic M ((Q.coeff m : D_L.constantSubfield) : L) :=
    fun m ↦ hall (Q.coeff m)
  let Q' : MvPolynomial σ M_alg :=
    ∑ m ∈ Q.support, MvPolynomial.monomial m
      ⟨(Q.coeff m : L), (halg m).isIntegral⟩
  have hQ'_map : MvPolynomial.map (algebraMap M_alg L) Q' =
      MvPolynomial.map (algebraMap D_L.constantSubfield L) Q := by
    ext m
    simp only [Q', MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ Q.support
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte]
        rfl
      · intro b _ hbm
        simp [hbm.symm]
      · intro hm'
        exact (hm' hm).elim
    · rw [Finset.sum_eq_zero]
      · simp [MvPolynomial.notMem_support_iff.mp hm]
      · intro b hb
        have hbm : b ≠ m := fun h ↦ hm (h ▸ hb)
        simp [hbm.symm]
  have hind' : AlgebraicIndependent M_alg c := hind.extendScalars_of_isIntegral M_alg
  have hQ'_zero : Q' = 0 := by
    refine (algebraicIndependent_iff_injective_aeval.mp hind') ?_
    have h1 : MvPolynomial.aeval c (MvPolynomial.map (algebraMap M_alg L) Q') =
        MvPolynomial.aeval c Q' := by
      induction Q' using MvPolynomial.induction_on with
      | C a =>
        simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
        exact (IsScalarTower.algebraMap_apply M_alg L E a).symm
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    rw [← h1, hQ'_map, hQc, map_zero]
  have hmap0 : MvPolynomial.map (algebraMap D_L.constantSubfield L) Q = 0 := by
    rw [← hQ'_map, hQ'_zero, map_zero]
  exact hQ0 (MvPolynomial.map_injective (algebraMap D_L.constantSubfield L)
    (algebraMap D_L.constantSubfield L).injective (by rw [hmap0, map_zero]))

end KolchinConstantIdeal

section ConstantGenerationDescent

variable {k M E F : Type*} [CommSemiring k] [Field M] [Field E] [Field F]
  [Algebra k M] [Algebra k E] [Algebra k F]
  [Algebra M E] [Algebra E F] [Algebra M F]
  [IsScalarTower k M E] [IsScalarTower M E F]

/-- **Constant-generation descent** (Kolchin 1973, Chapter II, §7, Corollary 2): if `(E, D_E)` is
a differential intermediate field between `(M, D_M)` and `(F, D_F)` contained in `M(C)` for a set
`C` of `D_F`-constants, then `E` is generated over `M` by `D_E.constantSubfield`. -/
theorem adjoin_constantSubfield_eq_top_of_le_adjoin_constants
    {D_M : Derivation k M M} {D_E : Derivation k E E} {D_F : Derivation k F F}
    (hME : ∀ a : M, D_E (algebraMap M E a) = algebraMap M E (D_M a))
    (hEF : ∀ a : E, D_F (algebraMap E F a) = algebraMap E F (D_E a))
    {C : Set F} (hC : ∀ c ∈ C, D_F c = 0)
    (hsub : ∀ z : E, algebraMap E F z ∈ IntermediateField.adjoin M C) :
    IntermediateField.adjoin M (D_E.constantSubfield : Set E) = ⊤ := by
  classical
  let L : IntermediateField M E := IntermediateField.adjoin M (D_E.constantSubfield : Set E)
  rw [eq_top_iff]
  intro z _
  have hL_diff : L.IsDifferentialIntermediateField D_E := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem u hu =>
      rw [mem_constantSubfield_iff.mp hu]
      exact L.zero_mem
    | algebraMap a =>
      rw [hME a]
      exact L.algebraMap_mem (D_M a)
    | add u v _ _ hu hv =>
      rw [map_add]
      exact L.add_mem hu hv
    | inv u huL hu =>
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hmul := D_E.leibniz u u⁻¹
        rw [mul_inv_cancel₀ hu0, D_E.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at hmul
        have hinv : D_E u⁻¹ = -(u⁻¹ * (u⁻¹ * D_E u)) := by
          have h1 : u⁻¹ * (u * D_E u⁻¹ + u⁻¹ * D_E u) = 0 := by rw [← hmul, mul_zero]
          have h2 : D_E u⁻¹ + u⁻¹ * (u⁻¹ * D_E u) = 0 := by
            calc D_E u⁻¹ + u⁻¹ * (u⁻¹ * D_E u)
                = (u⁻¹ * u) * D_E u⁻¹ + u⁻¹ * (u⁻¹ * D_E u) := by
                  rw [inv_mul_cancel₀ hu0, one_mul]
              _ = u⁻¹ * (u * D_E u⁻¹ + u⁻¹ * D_E u) := by ring
              _ = 0 := h1
          exact eq_neg_of_add_eq_zero_left h2
        rw [hinv]
        exact L.neg_mem (L.mul_mem (L.inv_mem huL) (L.mul_mem (L.inv_mem huL) hu))
    | mul u v huL hvL hu hv =>
      rw [D_E.leibniz, smul_eq_mul, smul_eq_mul]
      exact L.add_mem (L.mul_mem huL hv) (L.mul_mem hvL hu)
  let D_L : Derivation k L L := hL_diff.restrictDerivation
  have hLF : ∀ a : L, D_F (algebraMap L F a) = algebraMap L F (D_L a) := fun a ↦ by
    rw [IsScalarTower.algebraMap_apply L E F a, hEF,
      IsScalarTower.algebraMap_apply L E F (D_L a)]
    rfl
  have hz_adjoin : algebraMap E F z ∈ IntermediateField.adjoin L C := by
    have hsubL : ∀ x ∈ IntermediateField.adjoin M C, x ∈ IntermediateField.adjoin L C := by
      intro x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem c hc => exact IntermediateField.subset_adjoin L C hc
      | algebraMap a =>
        rw [IsScalarTower.algebraMap_apply M E F a]
        change algebraMap L F (algebraMap M L a) ∈ IntermediateField.adjoin L C
        exact (IntermediateField.adjoin L C).algebraMap_mem (algebraMap M L a)
      | add u v _ _ hu hv => exact (IntermediateField.adjoin L C).add_mem hu hv
      | inv u _ hu => exact (IntermediateField.adjoin L C).inv_mem hu
      | mul u v _ _ hu hv => exact (IntermediateField.adjoin L C).mul_mem hu hv
    exact hsubL _ (hsub z)
  obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp hz_adjoin
  by_cases hb0 : b = 0
  · rw [hb0, div_zero] at hab
    have hz0 : z = 0 := (algebraMap E F).injective (by rw [hab, map_zero])
    rw [hz0]
    exact L.zero_mem
  have hex_span : ∀ u ∈ Algebra.adjoin L C,
      ∃ (s : Finset D_F.constantSubring) (α : D_F.constantSubring → L),
        u = ∑ w ∈ s, algebraMap L F (α w) * (w : F) := by
    intro u hu
    refine Algebra.adjoin_induction
      (fun c hc ↦ ⟨{⟨c, mem_constantSubring_iff.mpr (hC c hc)⟩}, fun _ ↦ 1, by simp⟩)
      (fun a ↦ ⟨{1}, fun _ ↦ a, by simp⟩)
      (fun x y _ _ hx hy ↦ by
        obtain ⟨sx, αx, rfl⟩ := hx
        obtain ⟨sy, αy, rfl⟩ := hy
        refine ⟨sx ∪ sy, fun w ↦ (if w ∈ sx then αx w else 0) + (if w ∈ sy then αy w else 0), ?_⟩
        simp only [map_add, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun w hw ↦ by simp [hw]
          · intro w _ hwx; simp [hwx]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun w hw ↦ by simp [hw]
          · intro w _ hwy; simp [hwy])
      (fun x y _ _ hx hy ↦ by
        obtain ⟨sx, αx, rfl⟩ := hx
        obtain ⟨sy, αy, rfl⟩ := hy
        refine ⟨Finset.image₂ (· * ·) sx sy,
          fun w ↦ ∑ p ∈ sx ×ˢ sy, if p.1 * p.2 = w then αx p.1 * αy p.2 else 0, ?_⟩
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, ← Finset.sum_product']
        simp only [map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hmem : p.1 * p.2 ∈ Finset.image₂ (· * ·) sx sy :=
          Finset.mem_image₂_of_mem (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
        rw [Finset.sum_eq_single (p.1 * p.2)]
        · simp [mul_assoc, mul_left_comm, mul_comm]
        · intro w _ hne; simp [hne.symm]
        · intro hnot; exact (hnot hmem).elim)
      hu
  obtain ⟨sa, αa, ha_eq⟩ := hex_span a ha
  obtain ⟨sb, αb, hb_eq⟩ := hex_span b hb
  let S : Finset D_F.constantSubring := sa ∪ sb
  let α : D_F.constantSubring → L := fun w ↦ if w ∈ sa then αa w else 0
  let β : D_F.constantSubring → L := fun w ↦ if w ∈ sb then αb w else 0
  have ha_S : a = ∑ w ∈ S, algebraMap L F (α w) * (w : F) := by
    rw [ha_eq, ← Finset.sum_subset Finset.subset_union_left]
    · exact Finset.sum_congr rfl fun w hw ↦ by simp [α, hw]
    · intro w _ hwa; simp [α, hwa]
  have hb_S : b = ∑ w ∈ S, algebraMap L F (β w) * (w : F) := by
    rw [hb_eq, ← Finset.sum_subset Finset.subset_union_right]
    · exact Finset.sum_congr rfl fun w hw ↦ by simp [β, hw]
    · intro w _ hwb; simp [β, hwb]
  let _ : Algebra D_L.constantSubfield D_F.constantSubring := constantAlgebra hLF
  obtain ⟨T, hT_sub, hT_span, hT_li⟩ :=
    exists_linearIndependent D_L.constantSubfield (S : Set D_F.constantSubring)
  let _ : Fintype T := Set.Finite.fintype (S.finite_toSet.subset hT_sub)
  have hT_li_E : LinearIndependent E (fun w : T ↦ ((w : D_F.constantSubring) : F)) := by
    refine linearIndependent_constants_of_extends hEF
      (c := fun w : T ↦ (w : D_F.constantSubring)) ?_
    let _ : Algebra D_E.constantSubfield D_F.constantSubring := constantAlgebra hEF
    refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
    have hcoeff_L : ∀ j ∈ s, ∃ c₀ : D_L.constantSubfield, ((c₀ : L) : E) = (g j : E) :=
      fun j _ ↦ by
        have hjL : ((g j : D_E.constantSubfield) : E) ∈ L :=
          IntermediateField.subset_adjoin M _ (g j).property
        refine ⟨⟨⟨((g j : D_E.constantSubfield) : E), hjL⟩, mem_constantSubfield_iff.mpr ?_⟩, rfl⟩
        apply Subtype.ext
        exact mem_constantSubfield_iff.mp (g j).property
    choose g₀ hg₀ using hcoeff_L
    let g' : T → D_L.constantSubfield := fun j ↦ if hj : j ∈ s then g₀ j hj else 0
    have hg' : ∑ j ∈ s, g' j • (j : D_F.constantSubring) = 0 := by
      apply Subtype.ext
      have hval := congrArg Subtype.val hg
      push_cast at hval ⊢
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hval
      simp only [g', hj, ↓reduceDIte]
      change (constantRingHom hLF (g₀ j hj) * (j : D_F.constantSubring) : D_F.constantSubring).val =
        (constantRingHom hEF (g j) * (j : D_F.constantSubring) : D_F.constantSubring).val
      rw [Subring.coe_mul, Subring.coe_mul, coe_constantRingHom_apply, coe_constantRingHom_apply,
        IsScalarTower.algebraMap_apply L E F (g₀ j hj : L)]
      congr 2
      exact hg₀ j hj
    have hi0 := linearIndependent_iff'.mp hT_li s g' hg' i hi
    simp only [g', hi, ↓reduceDIte] at hi0
    apply Subtype.ext
    have hval0 := hg₀ i hi
    rw [hi0] at hval0
    simpa using hval0.symm
  have hspan_mem : ∀ w ∈ S,
      (w : D_F.constantSubring) ∈ Submodule.span D_L.constantSubfield
        (Set.range fun t : T ↦ (t : D_F.constantSubring)) := by
    intro w hw
    have hw' : w ∈ Submodule.span D_L.constantSubfield T := by
      rw [hT_span]
      exact Submodule.subset_span hw
    simpa [Subtype.range_val] using hw'
  have hex_coord : ∀ w ∈ S, ∃ γ : T → D_L.constantSubfield,
      (w : F) = ∑ t : T, algebraMap L F (γ t : L) * ((t : D_F.constantSubring) : F) := by
    intro w hw
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan_mem w hw)
    rw [Finsupp.sum_fintype] at hf
    · refine ⟨fun t ↦ f t, ?_⟩
      have hf' := congrArg Subtype.val hf
      push_cast at hf'
      rw [← hf']
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change ((constantRingHom hLF (f t) *
        (t : D_F.constantSubring) : D_F.constantSubring) : F) = _
      rw [Subring.coe_mul, coe_constantRingHom_apply]
    · intro t; exact zero_smul _ _
  choose γ hγ using hex_coord
  let A : T → L := fun t ↦ ∑ w ∈ S.attach, α w.val * (γ w.val w.property t : L)
  let B : T → L := fun t ↦ ∑ w ∈ S.attach, β w.val * (γ w.val w.property t : L)
  have ha_T : a = ∑ t : T, algebraMap L F (A t) * ((t : D_F.constantSubring) : F) := by
    rw [ha_S, ← Finset.sum_attach]
    simp only [A, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hγ w.val w.property, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hb_T : b = ∑ t : T, algebraMap L F (B t) * ((t : D_F.constantSubring) : F) := by
    rw [hb_S, ← Finset.sum_attach]
    simp only [B, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hγ w.val w.property, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hrel : ∑ t : T, (z * (B t : E) - (A t : E)) • ((t : D_F.constantSubring) : F) = 0 := by
    have hmul : algebraMap E F z * b = a := by rw [hab, div_mul_cancel₀ _ hb0]
    rw [ha_T, hb_T, Finset.mul_sum] at hmul
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hmul
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hmul
    rw [Algebra.smul_def, map_sub, map_mul, IsScalarTower.algebraMap_apply L E F (B t),
      IsScalarTower.algebraMap_apply L E F (A t), IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply]
    ring
  have hcoeff_zero := Fintype.linearIndependent_iff.mp hT_li_E
    (fun t : T ↦ z * (B t : E) - (A t : E)) hrel
  have hex_B : ∃ t₀ : T, B t₀ ≠ 0 := by
    by_contra! hBall
    apply hb0
    rw [hb_T]
    exact Finset.sum_eq_zero fun t _ ↦ by simp [hBall t]
  obtain ⟨t₀, ht₀⟩ := hex_B
  have hzt₀ : z * (B t₀ : E) = (A t₀ : E) := sub_eq_zero.mp (hcoeff_zero t₀)
  have hz_eq : z = (A t₀ / B t₀ : L) := by
    apply eq_div_of_mul_eq (Subtype.coe_ne_coe.mpr ht₀)
    exact hzt₀
  rw [hz_eq]
  exact (A t₀ / B t₀).property

end ConstantGenerationDescent

section AlgClosedConstantSubfield

/-- Over an algebraically closed field `M` of characteristic zero, the common constant subfield
`⨅ i, (D i).constantSubfield` of any family of derivations `D : ι → Derivation k M M` is
algebraically closed. -/
theorem isAlgClosed_iInf_constantSubfield {k M ι : Type*} [CommSemiring k] [Field M]
    [CharZero M] [IsAlgClosed M] [Algebra k M] (D : ι → Derivation k M M) :
    IsAlgClosed (⨅ i, (D i).constantSubfield : Subfield M) := by
  let C : Subfield M := ⨅ i, (D i).constantSubfield
  refine IsAlgClosed.of_exists_root C fun P _ hP_irr ↦ ?_
  have hP_deg : P.degree ≠ 0 := ne_of_gt (Polynomial.degree_pos_of_irreducible hP_irr)
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_aeval_eq_zero M P hP_deg
  let Q : M[X] := P.map (algebraMap C M)
  have hQ_eval : Polynomial.aeval θ Q = 0 := by simpa [Q] using hθ
  have hQ_sep : Q.Separable := hP_irr.separable.map
  have hQ'_ne : Polynomial.aeval θ (Polynomial.derivative Q) ≠ 0 :=
    hQ_sep.aeval_derivative_ne_zero hQ_eval
  have hDθ : ∀ i : ι, D i θ = 0 := fun i ↦ by
    let D' : Derivation ℤ M M :=
      { toFun := D i
        map_add' := (D i).map_add
        map_smul' := fun n x ↦ map_zsmul (D i) n x
        map_one_eq_zero' := (D i).map_one_eq_zero
        leibniz' := (D i).leibniz }
    have hQ_coeffs : D'.polyMapCoeffs Q = 0 := by
      ext n
      simp only [coeff_polyMapCoeffs, Polynomial.coeff_zero]
      change D i ((P.map (algebraMap C M)).coeff n) = 0
      rw [Polynomial.coeff_map]
      exact mem_constantSubfield_iff.mp (Subfield.mem_iInf.mp (P.coeff n).property i)
    have h1 := congrArg D' hQ_eval
    rw [map_zero, apply_aeval_eq_polyMapCoeffs D' D' (fun _ ↦ rfl) θ Q,
      hQ_coeffs, map_zero, zero_add] at h1
    have h1' : Polynomial.aeval θ (Polynomial.derivative Q) * D i θ = 0 := h1
    exact (mul_eq_zero.mp h1').resolve_left hQ'_ne
  have hθC : θ ∈ C := Subfield.mem_iInf.mpr fun i ↦ mem_constantSubfield_iff.mpr (hDθ i)
  refine ⟨⟨θ, hθC⟩, (algebraMap C M).injective ?_⟩
  rw [map_zero, ← Polynomial.eval₂_at_apply]
  exact hθ

/-- Over an algebraically closed field `M` of characteristic zero, the constant subfield
`D_M.constantSubfield` of any derivation `D_M : Derivation k M M` is algebraically closed. -/
theorem isAlgClosed_constantSubfield {k M : Type*} [CommSemiring k] [Field M]
    [CharZero M] [IsAlgClosed M] [Algebra k M] (D_M : Derivation k M M) :
    IsAlgClosed D_M.constantSubfield := by
  have h := isAlgClosed_iInf_constantSubfield (fun _ : Unit ↦ D_M)
  rwa [ciInf_const] at h

end AlgClosedConstantSubfield

section ExtendAlgebraicCharZero

variable {k K : Type*} [CommRing k] [Field K] [CharZero K] [Algebra k K]

section Aux

variable {L : Type*} [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]

omit [CommRing k] [CharZero K] [Algebra k K] [Algebra k L] [IsScalarTower k K L] in
private lemma coe_aeval_eq {E : IntermediateField K L} (u : E) (P : K[X]) :
    ((Polynomial.aeval u P : E) : L) = Polynomial.aeval (u : L) P :=
  (Polynomial.aeval_algHom_apply E.val u P).symm

private noncomputable def extendOfIsAlgebraicAux (D_K : Derivation k K K) (x : L) : L :=
  -(Polynomial.aeval x (D_K.polyMapCoeffs (minpoly K x))) /
    Polynomial.aeval x (Polynomial.derivative (minpoly K x))

omit [Algebra k L] [IsScalarTower k K L] in
private lemma poly_deriv_rel_of_aeval_eq_zero (D_K : Derivation k K K) {θ : L}
    (hθ : IsAlgebraic K θ) {R : K[X]} (hR : Polynomial.aeval θ R = 0) :
    Polynomial.aeval θ (D_K.polyMapCoeffs R) +
      Polynomial.aeval θ (Polynomial.derivative R) * extendOfIsAlgebraicAux D_K θ = 0 := by
  let M := minpoly K θ
  have hM_sep : M.Separable := (minpoly.irreducible hθ.isIntegral).separable
  have hM'θ : Polynomial.aeval θ (Polynomial.derivative M) ≠ 0 :=
    hM_sep.aeval_derivative_ne_zero (minpoly.aeval K θ)
  obtain ⟨Q, hRQ⟩ := minpoly.dvd K θ hR
  have hRM_poly : D_K.polyMapCoeffs R = D_K.polyMapCoeffs M * Q + M * D_K.polyMapCoeffs Q := by
    rw [hRQ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hRM' : Polynomial.derivative R =
      Polynomial.derivative M * Q + M * Polynomial.derivative Q := by
    rw [hRQ, Polynomial.derivative_mul]
  have hM_eval : Polynomial.aeval θ M = 0 := minpoly.aeval K θ
  have heval_poly : Polynomial.aeval θ (D_K.polyMapCoeffs R) =
      Polynomial.aeval θ (D_K.polyMapCoeffs M) * Polynomial.aeval θ Q := by
    simp [hRM_poly, hM_eval]
  have heval_deriv : Polynomial.aeval θ (Polynomial.derivative R) =
      Polynomial.aeval θ (Polynomial.derivative M) * Polynomial.aeval θ Q := by
    simp [hRM', hM_eval]
  rw [heval_poly, heval_deriv]
  change _ + _ * (-(Polynomial.aeval θ (D_K.polyMapCoeffs M)) /
    Polynomial.aeval θ (Polynomial.derivative M)) = 0
  field_simp [hM'θ]
  ring

private noncomputable def adjoinSimpleToPoly {θ : L} (hθ : IsAlgebraic K θ) :
    K⟮θ⟯ →ₗ[K] K[X] :=
  let pb := IntermediateField.adjoin.powerBasis hθ.isIntegral
  ∑ i : Fin pb.dim, (Polynomial.monomial i.val).comp (pb.basis.coord i)

omit [CharZero K] in
private lemma aeval_adjoinSimpleToPoly {θ : L} (hθ : IsAlgebraic K θ) (u : K⟮θ⟯) :
    Polynomial.aeval (IntermediateField.AdjoinSimple.gen K θ)
      (adjoinSimpleToPoly hθ u) = u := by
  let pb := IntermediateField.adjoin.powerBasis hθ.isIntegral
  simp only [adjoinSimpleToPoly, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    Polynomial.aeval_monomial]
  conv_rhs => rw [← pb.basis.sum_repr u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.Basis.coord_apply, Algebra.smul_def]
  congr 1
  exact (IntermediateField.adjoin.powerBasis_gen hθ.isIntegral ▸ pb.basis_eq_pow i).symm

private noncomputable def adjoinSimpleDerivation (D_K : Derivation k K K) {θ : L}
    (hθ : IsAlgebraic K θ) : Derivation k K⟮θ⟯ K⟮θ⟯ := by
  let toPoly : K⟮θ⟯ →ₗ[K] K[X] := adjoinSimpleToPoly hθ
  let evalD : K[X] →ₗ[k] L :=
    { toFun := fun P ↦
        Polynomial.aeval θ (D_K.polyMapCoeffs P) +
          Polynomial.aeval θ (Polynomial.derivative P) * extendOfIsAlgebraicAux D_K θ
      map_add' := fun P Q ↦ by simp [map_add, add_mul]; ring
      map_smul' := fun c P ↦ by
        simp only [RingHom.id_apply]
        have h1 : c • P = Polynomial.C (algebraMap k K c) * P := by
          rw [← Polynomial.smul_eq_C_mul, IsScalarTower.algebraMap_smul]
        rw [h1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add, polyMapCoeffs_C]
        simp only [map_mul, Polynomial.aeval_C, D_K.map_algebraMap, map_zero,
          mul_zero, add_zero, ← IsScalarTower.algebraMap_apply k K L, Algebra.smul_def]
        ring }
  have hevalD_ker : ∀ R : K[X],
      Polynomial.aeval (IntermediateField.AdjoinSimple.gen K θ) R = 0 → evalD R = 0 := by
    intro R hR
    have hR' : Polynomial.aeval θ R = 0 :=
      (coe_aeval_eq (IntermediateField.AdjoinSimple.gen K θ) R).symm.trans
        (congrArg Subtype.val hR)
    exact poly_deriv_rel_of_aeval_eq_zero D_K hθ hR'
  have hevalD_mem : ∀ P : K[X], evalD P ∈ K⟮θ⟯ := by
    intro P
    have haev : ∀ Q : K[X], Polynomial.aeval θ Q ∈ K⟮θ⟯ := fun Q ↦
      (IntermediateField.mem_adjoin_simple_iff K _).mpr ⟨Q, 1, by simp⟩
    have hDθ_mem : extendOfIsAlgebraicAux D_K θ ∈ K⟮θ⟯ :=
      K⟮θ⟯.div_mem (K⟮θ⟯.neg_mem (haev _)) (haev _)
    exact K⟮θ⟯.add_mem (haev _) (K⟮θ⟯.mul_mem (haev _) hDθ_mem)
  let D_sub : K⟮θ⟯ →ₗ[k] K⟮θ⟯ :=
    { toFun := fun u ↦ ⟨evalD (toPoly u), hevalD_mem (toPoly u)⟩
      map_add' := fun u v ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun c u ↦ Subtype.ext (by
        have h1 : toPoly (c • u) = c • toPoly u := by
          rw [← IsScalarTower.algebraMap_smul K c u, toPoly.map_smul,
            IsScalarTower.algebraMap_smul]
        simp [h1]) }
  refine
    { toLinearMap := D_sub
      map_one_eq_zero' := by
        apply Subtype.ext
        have hker : evalD (toPoly 1 - 1) = 0 :=
          hevalD_ker _ (by simp [toPoly, aeval_adjoinSimpleToPoly])
        have h1 : evalD 1 = 0 := by
          simp [evalD, D_K.polyMapCoeffs.map_one_eq_zero]
        simpa [D_sub, sub_eq_zero, h1] using hker
      leibniz' := fun u v ↦ by
        apply Subtype.ext
        let P := toPoly u
        let Q := toPoly v
        have hker : evalD (toPoly (u * v) - P * Q) = 0 :=
          hevalD_ker _ (by simp [P, Q, toPoly, aeval_adjoinSimpleToPoly])
        have heq : evalD (toPoly (u * v)) = evalD (P * Q) :=
          sub_eq_zero.mp (by simpa using hker)
        change evalD (toPoly (u * v)) = (u : L) * evalD Q + (v : L) * evalD P
        rw [heq]
        have hu : Polynomial.aeval θ P = (u : L) :=
          (coe_aeval_eq (IntermediateField.AdjoinSimple.gen K θ) P).symm.trans
            (congrArg Subtype.val (aeval_adjoinSimpleToPoly hθ u))
        have hv : Polynomial.aeval θ Q = (v : L) :=
          (coe_aeval_eq (IntermediateField.AdjoinSimple.gen K θ) Q).symm.trans
            (congrArg Subtype.val (aeval_adjoinSimpleToPoly hθ v))
        simp only [evalD, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul,
          Polynomial.derivative_mul, map_add, map_mul, hu, hv]
        ring }

private lemma adjoinSimpleDerivation_algebraMap (D_K : Derivation k K K) {θ : L}
    (hθ : IsAlgebraic K θ) (a : K) :
    (adjoinSimpleDerivation D_K hθ (algebraMap K K⟮θ⟯ a) : L) = algebraMap K L (D_K a) := by
  let P₀ := adjoinSimpleToPoly hθ (algebraMap K K⟮θ⟯ a)
  have hdiff : Polynomial.aeval θ (P₀ - Polynomial.C a) = 0 := by
    have h0 := congrArg Subtype.val (aeval_adjoinSimpleToPoly hθ (algebraMap K K⟮θ⟯ a))
    have h1 : Polynomial.aeval θ P₀ = algebraMap K L a :=
      (coe_aeval_eq (IntermediateField.AdjoinSimple.gen K θ) P₀).symm.trans h0
    rw [map_sub, h1, Polynomial.aeval_C]
    exact sub_self _
  have hrel := poly_deriv_rel_of_aeval_eq_zero D_K hθ hdiff
  simp only [map_sub, polyMapCoeffs_C, Polynomial.derivative_C, Polynomial.aeval_C,
    sub_zero] at hrel
  change Polynomial.aeval θ (D_K.polyMapCoeffs P₀) +
      Polynomial.aeval θ (Polynomial.derivative P₀) * extendOfIsAlgebraicAux D_K θ =
    algebraMap K L (D_K a)
  linear_combination hrel

private lemma adjoinSimpleDerivation_val_eq_aux (D_K : Derivation k K K) {θ : L}
    (hθ : IsAlgebraic K θ) (u : K⟮θ⟯) (hu : IsAlgebraic K (u : L)) :
    (adjoinSimpleDerivation D_K hθ u : L) = extendOfIsAlgebraicAux D_K (u : L) := by
  let D_θ := adjoinSimpleDerivation D_K hθ
  have hext : ∀ a : K, D_θ (algebraMap K K⟮θ⟯ a) = algebraMap K K⟮θ⟯ (D_K a) := fun a ↦
    Subtype.ext (adjoinSimpleDerivation_algebraMap D_K hθ a)
  let M := minpoly K (u : L)
  have hM_sep : M.Separable := (minpoly.irreducible hu.isIntegral).separable
  have hM'u : Polynomial.aeval (u : L) (Polynomial.derivative M) ≠ 0 :=
    hM_sep.aeval_derivative_ne_zero (minpoly.aeval K (u : L))
  have hMu : Polynomial.aeval u M = 0 := by
    apply Subtype.ext
    exact (coe_aeval_eq u M).trans (minpoly.aeval K (u : L))
  have h1 := congrArg (fun z : K⟮θ⟯ ↦ (D_θ z : L)) hMu
  rw [map_zero, apply_aeval_eq_polyMapCoeffs D_K D_θ hext u M] at h1
  push_cast at h1
  rw [coe_aeval_eq u (D_K.polyMapCoeffs M), coe_aeval_eq u (Polynomial.derivative M)] at h1
  change _ = -(Polynomial.aeval (u : L) (D_K.polyMapCoeffs M)) /
    Polynomial.aeval (u : L) (Polynomial.derivative M)
  exact eq_div_of_mul_eq hM'u (by linear_combination h1)

omit [CharZero K] in
private lemma mem_adjoin_simple_of_eq_top {E : IntermediateField K L} {θ₀ : E}
    (hθ₀ : K⟮θ₀⟯ = ⊤) {z : L} (hz : z ∈ E) : z ∈ K⟮(θ₀ : L)⟯ := by
  have hall : ∀ w : E, (w : L) ∈ K⟮(θ₀ : L)⟯ := fun w ↦ by
    have hw0 : w ∈ K⟮θ₀⟯ := by rw [hθ₀]; exact IntermediateField.mem_top
    induction hw0 using IntermediateField.adjoin_induction with
    | mem u hu => exact IntermediateField.subset_adjoin K {(θ₀ : L)} (by simpa using hu)
    | algebraMap a =>
      change algebraMap K L a ∈ K⟮(θ₀ : L)⟯
      exact K⟮(θ₀ : L)⟯.algebraMap_mem a
    | add u v _ _ hu hv => exact K⟮(θ₀ : L)⟯.add_mem hu hv
    | inv u _ hu => exact K⟮(θ₀ : L)⟯.inv_mem hu
    | mul u v _ _ hu hv => exact K⟮(θ₀ : L)⟯.mul_mem hu hv
  exact hall ⟨z, hz⟩

end Aux

/-- **Unique extension of a derivation to an algebraic field extension in characteristic zero**:
given `D_K : Derivation k K K` over a characteristic-zero field `K` and an algebraic extension
`L / K`, `D_K.extendOfIsAlgebraic L` is the unique `k`-derivation on `L` extending `D_K`. -/
noncomputable def extendOfIsAlgebraic (D_K : Derivation k K K) (L : Type*) [Field L]
    [Algebra k L] [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] :
    Derivation k L L where
  toFun x := extendOfIsAlgebraicAux D_K x
  map_add' x y := by
    let E : IntermediateField K L := IntermediateField.adjoin K ({x, y} : Set L)
    have _ : FiniteDimensional K E :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦
        (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element K E
    let θ : L := (θ₀ : L)
    have hθ : IsAlgebraic K θ := Algebra.IsAlgebraic.isAlgebraic θ
    have hxE : x ∈ E := IntermediateField.subset_adjoin K _ (by simp)
    have hyE : y ∈ E := IntermediateField.subset_adjoin K _ (by simp)
    let ux : K⟮θ⟯ := ⟨x, mem_adjoin_simple_of_eq_top hθ₀ hxE⟩
    let uy : K⟮θ⟯ := ⟨y, mem_adjoin_simple_of_eq_top hθ₀ hyE⟩
    change extendOfIsAlgebraicAux D_K ((ux + uy : K⟮θ⟯) : L) =
      extendOfIsAlgebraicAux D_K (ux : L) + extendOfIsAlgebraicAux D_K (uy : L)
    rw [← adjoinSimpleDerivation_val_eq_aux D_K hθ ux (Algebra.IsAlgebraic.isAlgebraic x),
      ← adjoinSimpleDerivation_val_eq_aux D_K hθ uy (Algebra.IsAlgebraic.isAlgebraic y),
      ← adjoinSimpleDerivation_val_eq_aux D_K hθ (ux + uy)
        (Algebra.IsAlgebraic.isAlgebraic (x + y)), map_add]
    rfl
  map_smul' c x := by
    have hx : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
    let ux : K⟮x⟯ := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
    change extendOfIsAlgebraicAux D_K ((c • ux : K⟮x⟯) : L) =
      (RingHom.id k) c • extendOfIsAlgebraicAux D_K (ux : L)
    rw [← adjoinSimpleDerivation_val_eq_aux D_K hx ux hx,
      ← adjoinSimpleDerivation_val_eq_aux D_K hx (c • ux)
        (Algebra.IsAlgebraic.isAlgebraic (c • x)), map_smul]
    rfl
  map_one_eq_zero' := by
    have h1 : IsAlgebraic K (1 : L) := Algebra.IsAlgebraic.isAlgebraic 1
    let u1 : K⟮(1 : L)⟯ := 1
    change extendOfIsAlgebraicAux D_K (u1 : L) = 0
    rw [← adjoinSimpleDerivation_val_eq_aux D_K h1 u1 h1, map_one_eq_zero]
    rfl
  leibniz' x y := by
    let E : IntermediateField K L := IntermediateField.adjoin K ({x, y} : Set L)
    have _ : FiniteDimensional K E :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦
        (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element K E
    let θ : L := (θ₀ : L)
    have hθ : IsAlgebraic K θ := Algebra.IsAlgebraic.isAlgebraic θ
    have hxE : x ∈ E := IntermediateField.subset_adjoin K _ (by simp)
    have hyE : y ∈ E := IntermediateField.subset_adjoin K _ (by simp)
    let ux : K⟮θ⟯ := ⟨x, mem_adjoin_simple_of_eq_top hθ₀ hxE⟩
    let uy : K⟮θ⟯ := ⟨y, mem_adjoin_simple_of_eq_top hθ₀ hyE⟩
    change extendOfIsAlgebraicAux D_K ((ux * uy : K⟮θ⟯) : L) =
      x • extendOfIsAlgebraicAux D_K (uy : L) + y • extendOfIsAlgebraicAux D_K (ux : L)
    rw [← adjoinSimpleDerivation_val_eq_aux D_K hθ ux (Algebra.IsAlgebraic.isAlgebraic x),
      ← adjoinSimpleDerivation_val_eq_aux D_K hθ uy (Algebra.IsAlgebraic.isAlgebraic y),
      ← adjoinSimpleDerivation_val_eq_aux D_K hθ (ux * uy)
        (Algebra.IsAlgebraic.isAlgebraic (x * y)), Derivation.leibniz]
    simp [ux, uy, smul_eq_mul]

section API

variable {L : Type*} [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [Algebra.IsAlgebraic K L]

/-- Minimal-polynomial evaluation formula for `D_K.extendOfIsAlgebraic L`. -/
theorem extendOfIsAlgebraic_apply (D_K : Derivation k K K) (x : L) :
    D_K.extendOfIsAlgebraic L x =
      -(Polynomial.aeval x (D_K.polyMapCoeffs (minpoly K x))) /
        Polynomial.aeval x (Polynomial.derivative (minpoly K x)) := by
  rfl

/-- `D_K.extendOfIsAlgebraic L` extends `D_K` along `algebraMap K L`. -/
@[simp]
theorem extendOfIsAlgebraic_algebraMap (D_K : Derivation k K K) (a : K) :
    D_K.extendOfIsAlgebraic L (algebraMap K L a) = algebraMap K L (D_K a) := by
  let x : L := algebraMap K L a
  have hx : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
  let ux : K⟮x⟯ := algebraMap K K⟮x⟯ a
  change extendOfIsAlgebraicAux D_K (ux : L) = _
  rw [← adjoinSimpleDerivation_val_eq_aux D_K hx ux hx]
  exact adjoinSimpleDerivation_algebraMap D_K hx a

/-- Uniqueness of the algebraic extension of a derivation in characteristic zero. -/
theorem extendOfIsAlgebraic_unique (D_K : Derivation k K K) (D_L : Derivation k L L)
    (h_ext : ∀ a : K, D_L (algebraMap K L a) = algebraMap K L (D_K a)) :
    D_L = D_K.extendOfIsAlgebraic L := by
  ext x
  have hx : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
  have hP_sep : (minpoly K x).Separable := (minpoly.irreducible hx.isIntegral).separable
  have hP'x : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) ≠ 0 :=
    hP_sep.aeval_derivative_ne_zero (minpoly.aeval K x)
  have h1 := congrArg D_L (minpoly.aeval K x)
  rw [map_zero, apply_aeval_eq_polyMapCoeffs D_K D_L h_ext x (minpoly K x)] at h1
  rw [extendOfIsAlgebraic_apply]
  exact eq_div_of_mul_eq hP'x (by linear_combination h1)

/-- The unique algebraic extension of the zero derivation in characteristic zero is zero. -/
@[simp]
theorem extendOfIsAlgebraic_eq_zero :
    (0 : Derivation k K K).extendOfIsAlgebraic L = 0 :=
  (extendOfIsAlgebraic_unique (0 : Derivation k K K) 0 (fun _ ↦ by simp)).symm

/-- `extendOfIsAlgebraic` preserves addition of derivations. -/
@[simp]
theorem extendOfIsAlgebraic_add (D₁ D₂ : Derivation k K K) :
    (D₁ + D₂).extendOfIsAlgebraic L = D₁.extendOfIsAlgebraic L + D₂.extendOfIsAlgebraic L :=
  (extendOfIsAlgebraic_unique (D₁ + D₂) _ (fun a ↦ by simp)).symm

/-- `extendOfIsAlgebraic` preserves scalar multiplication by `k`. -/
@[simp]
theorem extendOfIsAlgebraic_smul (c : k) (D_K : Derivation k K K) :
    (c • D_K).extendOfIsAlgebraic L = c • D_K.extendOfIsAlgebraic L :=
  (extendOfIsAlgebraic_unique (c • D_K) _ (fun a ↦ by
    simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply k K L])).symm

/-- `extendOfIsAlgebraic` preserves the commutator Lie bracket of derivations; in particular,
commuting derivations on `K` extend to commuting derivations on `L`. -/
@[simp]
theorem extendOfIsAlgebraic_lie (D₁ D₂ : Derivation k K K) :
    (⁅D₁, D₂⁆ : Derivation k K K).extendOfIsAlgebraic L =
      ⁅D₁.extendOfIsAlgebraic L, D₂.extendOfIsAlgebraic L⁆ :=
  (extendOfIsAlgebraic_unique ⁅D₁, D₂⁆ _ (fun a ↦ by simp [Derivation.commutator_apply])).symm

end API

/-- Unique algebraic extension of derivations in characteristic zero packaged as a `k`-Lie algebra
homomorphism `Derivation k K K →ₗ⁅k⁆ Derivation k L L`. -/
noncomputable def extendOfIsAlgebraicLieHom (L : Type*) [Field L] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [Algebra.IsAlgebraic K L] :
    Derivation k K K →ₗ⁅k⁆ Derivation k L L where
  toFun D_K := D_K.extendOfIsAlgebraic L
  map_add' := extendOfIsAlgebraic_add
  map_smul' := extendOfIsAlgebraic_smul
  map_lie' {D₁ D₂} := extendOfIsAlgebraic_lie D₁ D₂

/-- Applying `extendOfIsAlgebraicLieHom L` to `D_K` yields `D_K.extendOfIsAlgebraic L`. -/
@[simp]
theorem extendOfIsAlgebraicLieHom_apply {L : Type*} [Field L] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [Algebra.IsAlgebraic K L] (D_K : Derivation k K K) :
    extendOfIsAlgebraicLieHom L D_K = D_K.extendOfIsAlgebraic L := by
  rfl

end ExtendAlgebraicCharZero

end Derivation
