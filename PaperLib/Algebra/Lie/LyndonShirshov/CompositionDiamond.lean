module

public import PaperLib.Algebra.Lie.LyndonShirshov.SingletonReduction

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.TFAE

/-!
# Composition-Diamond Lemma for Lie Algebras

This module proves Shirshov's Composition-Diamond Lemma for free Lie algebras `FreeLieAlgebra K X`
over arbitrary commutative rings `K` and well-ordered alphabets `(X, ≤)`, together with its field
normalization specialization:

1. **Associative lifting (`FreeLieAlgebra.isGrobnerShirshovBasis_image_toMonoidAlgebra_of_isLie`)**:
   any Lie Gröbner–Shirshov basis `S` maps to an associative Gröbner–Shirshov basis
   `toMonoidAlgebra K '' S` in `MonoidAlgebra K (FreeMonoid X)`.
2. **Unconditional quotient spanning (`FreeLieAlgebra.span_lieIrr_eq_top`)**:
   the cosets of `lieIrrSet R S` always span `FreeLieAlgebra R X ⧸ LieSubmodule.lieSpan R _ S`.
3. **Composition-Diamond Lemma (`FreeLieAlgebra.composition_diamond_tfae`)**:
   three-way equivalence between `IsLieGrobnerShirshovBasis K S`, leading-word divisibility on
   `LieSubmodule.lieSpan K _ S`, and `K`-linear independence of `lieIrrElem K S` in the quotient,
   yielding `IsLieGrobnerShirshovBasis.basisQuotient` and
   `IsLieGrobnerShirshovBasis.isCompl_span_lieIrr`.
4. **Field normalization (`FreeLieAlgebra.normalizeLieSet`,
   `FreeLieAlgebra.composition_diamond_field_tfae`)**:
   monic scaling over any field `k` for sets of nonzero Lie polynomials.

## Main declarations

- `FreeLieAlgebra.isGrobnerShirshovBasis_image_toMonoidAlgebra_of_isLie`,
  `FreeLieAlgebra.span_lieIrr_eq_top`, `FreeLieAlgebra.composition_diamond_tfae`,
  `FreeLieAlgebra.isLieGrobnerShirshovBasis_iff_forall_leadingWord_mem_lieSpan`,
  `FreeLieAlgebra.isLieGrobnerShirshovBasis_iff_linearIndependent_and_span_lieIrr`,
  `FreeLieAlgebra.isLieGrobnerShirshovBasis_iff_linearIndependent_lieIrr`,
  `FreeLieAlgebra.isLieGrobnerShirshovBasis_of_linearIndependent_lieIrr`.
- `FreeLieAlgebra.IsLieGrobnerShirshovBasis.basisQuotient`,
  `FreeLieAlgebra.IsLieGrobnerShirshovBasis.isCompl_span_lieIrr`.
- `FreeLieAlgebra.normalizeLieSet`, `FreeLieAlgebra.composition_diamond_field_tfae`.

## References

* Yuqun Chen, Yu Li, Qingyan Tang, *Gröbner-Shirshov bases for some Lie algebras*,
  arXiv:1305.4546 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

namespace FreeLieAlgebra

/-! ### Composition-Diamond Lemma for Lie algebras -/

section CompositionDiamond

open scoped FreeMonoid.DegLex

/-- Lifting a Lie Gröbner–Shirshov basis `S` to an associative Gröbner–Shirshov basis
`toMonoidAlgebra K '' S` in `MonoidAlgebra K (FreeMonoid X)`. -/
theorem isGrobnerShirshovBasis_image_toMonoidAlgebra_of_isLie {K X : Type*} [CommRing K]
    [LinearOrder X] [WellFoundedLT X] {S : Set (FreeLieAlgebra K X)}
    (hGS : IsLieGrobnerShirshovBasis K S) :
    MonoidAlgebra.IsGrobnerShirshovBasis (toMonoidAlgebra K '' S) := by
  rw [MonoidAlgebra.isGrobnerShirshovBasis_iff]
  refine ⟨hGS.isLieMonicSet.image_toMonoidAlgebra, ?_, ?_⟩
  · rintro _ ⟨f, hfS, rfl⟩ hf _ ⟨g, hgS, rfl⟩ hg w a b hw₁ hw₂ hlen
    have hlie := hGS.intersection_trivial_of_freeMonoid hfS hf hgS hg hw₁ hw₂ hlen
    have hma := toMonoidAlgebra_mem_shirshovModLT_of_mem_lieTrivialMod hGS.isLieMonicSet hlie
    have hw_al := isALSW_of_overlap_leadingWords hf hg hw₁ hw₂ hlen
    have hexp_f := MonoidAlgebra.shirshovModLT_mono (R := K) (S₁ := {toMonoidAlgebra K f})
      (S₂ := toMonoidAlgebra K '' S)
      (Set.singleton_subset_iff.mpr ⟨f, hfS, rfl⟩) (by rw [one_mul, ← hw₁])
      (toMonoidAlgebra_specialNormalWord_sub_mem_shirshovModLT hf
        (by rw [one_mul, ← hw₁]; exact hw_al))
    have hexp_g := MonoidAlgebra.shirshovModLT_mono (R := K) (S₁ := {toMonoidAlgebra K g})
      (S₂ := toMonoidAlgebra K '' S)
      (Set.singleton_subset_iff.mpr ⟨g, hgS, rfl⟩) (by rw [mul_one, ← hw₂])
      (toMonoidAlgebra_specialNormalWord_sub_mem_shirshovModLT hg
        (by rw [mul_one, ← hw₂]; exact hw_al))
    rw [isLieTrivialMod_iff, lieIntersectionComp_def] at hlie
    rw [MonoidAlgebra.isTrivialMod_iff, MonoidAlgebra.intersectionComp_def,
      show toMonoidAlgebra K f * MonoidAlgebra.single b 1 -
          MonoidAlgebra.single a 1 * toMonoidAlgebra K g =
          -(toMonoidAlgebra K (specialNormalWord K f hf 1 b) -
            MonoidAlgebra.single 1 1 * toMonoidAlgebra K f * MonoidAlgebra.single b 1) +
          toMonoidAlgebra K (specialNormalWord K f hf 1 b - specialNormalWord K g hg a 1) +
          (toMonoidAlgebra K (specialNormalWord K g hg a 1) -
            MonoidAlgebra.single a 1 * toMonoidAlgebra K g * MonoidAlgebra.single 1 1) by
        rw [map_sub]; simp only [← MonoidAlgebra.one_def, one_mul, mul_one]; abel]
    exact add_mem (add_mem (neg_mem hexp_f) hma) hexp_g
  · rintro _ ⟨f, hfS, rfl⟩ hf _ ⟨g, hgS, rfl⟩ hg w a b hw₁ hw₂
    have hlie := hGS.inclusion_trivial hfS hf hgS hg hw₁ hw₂
    have hma := toMonoidAlgebra_mem_shirshovModLT_of_mem_lieTrivialMod hGS.isLieMonicSet hlie
    have hw_al : FreeMonoid.IsALSW (a * (toMonoidAlgebra K g).leadingWord hg * b) := by
      rw [← hw₂, hw₁]
      exact isALSW_leadingWord_toMonoidAlgebra (fun h0 ↦ hf (by rw [h0, map_zero])) hf
    have hexp_g := MonoidAlgebra.shirshovModLT_mono (R := K) (S₁ := {toMonoidAlgebra K g})
      (S₂ := toMonoidAlgebra K '' S)
      (Set.singleton_subset_iff.mpr ⟨g, hgS, rfl⟩) hw₂.symm.le
      (toMonoidAlgebra_specialNormalWord_sub_mem_shirshovModLT hg hw_al)
    rw [MonoidAlgebra.isTrivialMod_iff, MonoidAlgebra.inclusionComp_def,
      show toMonoidAlgebra K f -
          MonoidAlgebra.single a 1 * toMonoidAlgebra K g * MonoidAlgebra.single b 1 =
          toMonoidAlgebra K (f - specialNormalWord K g hg a b) +
          (toMonoidAlgebra K (specialNormalWord K g hg a b) -
            MonoidAlgebra.single a 1 * toMonoidAlgebra K g * MonoidAlgebra.single b 1) by
        rw [map_sub]; abel]
    exact add_mem hma hexp_g

private lemma mem_span_lieIrr_sup_specialNormalWord {R X : Type*} [CommRing R] [LinearOrder X]
    [WellFoundedLT X] {S : Set (FreeLieAlgebra R X)} (hS : IsLieMonicSet R S)
    {v : FreeMonoid X} {p : FreeLieAlgebra R X}
    (hp : p = 0 ∨ ∃ hne : toMonoidAlgebra R p ≠ 0, (toMonoidAlgebra R p).leadingWord hne ≤ v) :
    p ∈ Submodule.span R (lieIrrSet R S) ⊔ Submodule.span R { q | ∃ s ∈ S,
      ∃ hs : toMonoidAlgebra R s ≠ 0, ∃ a b : FreeMonoid X,
        FreeMonoid.IsALSW (a * (toMonoidAlgebra R s).leadingWord hs * b) ∧
        a * (toMonoidAlgebra R s).leadingWord hs * b ≤ v ∧
        q = specialNormalWord R s hs a b } := by
  induction v using (FreeMonoid.DegLex.wellFoundedLT_freeMonoid X).induction
    generalizing p with
  | ind v ih =>
    let IrrSub : Submodule R (FreeLieAlgebra R X) := Submodule.span R (lieIrrSet R S)
    let SpSub : FreeMonoid X → Submodule R (FreeLieAlgebra R X) := fun u ↦
      Submodule.span R { q | ∃ s ∈ S, ∃ hs : toMonoidAlgebra R s ≠ 0, ∃ a b : FreeMonoid X,
        FreeMonoid.IsALSW (a * (toMonoidAlgebra R s).leadingWord hs * b) ∧
        a * (toMonoidAlgebra R s).leadingWord hs * b ≤ u ∧
        q = specialNormalWord R s hs a b }
    change p ∈ IrrSub ⊔ SpSub v
    by_cases hp0 : p = 0
    · subst hp0; exact zero_mem _
    · have hne := toMonoidAlgebra_ne_zero hp0
      have hlp_le : (toMonoidAlgebra R p).leadingWord hne ≤ v :=
        hp.elim (fun h0 ↦ False.elim (hp0 h0)) fun ⟨_, hle'⟩ ↦ hle'
      set lp := (toMonoidAlgebra R p).leadingWord hne
      have hlp_al := isALSW_leadingWord_toMonoidAlgebra hp0 hne
      set c := (toMonoidAlgebra R p).leadingCoeff hne
      have hstep : ∀ g : FreeLieAlgebra R X, g ∈ IrrSub ⊔ SpSub v →
          (toMonoidAlgebra R g).coeff lp = 1 →
          (∀ z ∈ (toMonoidAlgebra R g).coeff.support, z ≤ lp) → p ∈ IrrSub ⊔ SpSub v := by
        intro g hg hg1 hg2
        set p' := p - c • g
        have hp' : p' ∈ IrrSub ⊔ SpSub v := by
          by_cases hp'0 : p' = 0
          · rw [hp'0]; exact zero_mem _
          · have hne' := toMonoidAlgebra_ne_zero hp'0
            have hma : toMonoidAlgebra R p' = toMonoidAlgebra R p - c • toMonoidAlgebra R g := by
              simp [p', map_sub, map_smul]
            have hp'_lt : (toMonoidAlgebra R p').leadingWord hne' < lp := by
              have hraw := leadingWord_sub_smul_lt_of_coeff_one hne hg1 hg2 (hma ▸ hne')
              simpa only [c, ← hma] using hraw
            refine sup_le_sup_left (Submodule.span_mono ?_) IrrSub
              (ih _ (hp'_lt.trans_le hlp_le) (Or.inr ⟨hne', le_rfl⟩))
            rintro _ ⟨s, hsS, hs, a, b, hal, hle, hq⟩
            exact ⟨s, hsS, hs, a, b, hal, hle.trans (hp'_lt.trans_le hlp_le).le, hq⟩
        rw [show p = c • g + p' by simp [p']]
        exact add_mem (Submodule.smul_mem _ c hg) hp'
      by_cases hirr : lp ∈ MonoidAlgebra.shirshovIrreducibles (toMonoidAlgebra R '' S)
      · exact hstep (lyndonShirshovWord R lp hlp_al.ne_one)
          (Submodule.mem_sup_left (Submodule.subset_span
            (mem_lieIrrSet_iff.mpr ⟨lp, hlp_al, hirr, rfl⟩)))
          (coeff_toMonoidAlgebra_lyndonShirshovWord R hlp_al)
          (fun z hz ↦ by
            rw [lyndonShirshovWord_def] at hz
            have hle : FreeMonoid.toDegLex z ≤ FreeMonoid.toDegLex lp := by
              simpa only [FreeMonoid.yield_stdBracket] using
                toDegLex_le_of_mem_support_toMonoidAlgebra_word R
                  (FreeMonoid.isNLSW_stdBracket hlp_al).isLexDescending hz
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact (degLex_lt_iff_toDegLex_lt.mpr hlt).le
            · exact (by simpa only [FreeMonoid.ofDegLex_toDegLex] using
                congrArg FreeMonoid.ofDegLex heq : z = lp).le)
      · rw [mem_shirshovIrreducibles_image_toMonoidAlgebra_iff] at hirr; push Not at hirr
        rcases hirr with ⟨s, hsS, hs, a, b, hEq⟩
        have haub_al : FreeMonoid.IsALSW (a * (toMonoidAlgebra R s).leadingWord hs * b) :=
          hEq ▸ hlp_al
        have hs_al := isALSW_leadingWord_toMonoidAlgebra (hS.ne_zero hsS) hs
        have hsp_c := coeff_toMonoidAlgebra_evalCtx_of_isShirshovCtx (hS s hsS)
          (FreeMonoid.isShirshovCtx_shirshovSpecialCtx haub_al hs_al)
        rw [FreeMonoid.ctxYield_shirshovSpecialCtx haub_al hs_al] at hsp_c
        exact hstep (specialNormalWord R s hs a b)
          (Submodule.mem_sup_right (Submodule.subset_span
            ⟨s, hsS, hs, a, b, haub_al, hEq ▸ hlp_le, rfl⟩))
          (hEq ▸ hsp_c.1) (fun z hz ↦ by rw [hEq]; exact hsp_c.2 z hz)

private lemma span_lieIrr_sup_lieSpan_eq_top {R X : Type*} [CommRing R] [LinearOrder X]
    [WellFoundedLT X] {S : Set (FreeLieAlgebra R X)} (hS : IsLieMonicSet R S) :
    Submodule.span R (lieIrrSet R S) ⊔
      (LieSubmodule.lieSpan R (FreeLieAlgebra R X) S : Submodule R _) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro p _
  have hp_mem : p ∈ Submodule.span R (lieIrrSet R S) ⊔ Submodule.span R { q | ∃ s ∈ S,
      ∃ hs : toMonoidAlgebra R s ≠ 0, ∃ a b : FreeMonoid X,
        FreeMonoid.IsALSW (a * (toMonoidAlgebra R s).leadingWord hs * b) ∧
        a * (toMonoidAlgebra R s).leadingWord hs * b ≤
          (if h : p = 0 then 1 else (toMonoidAlgebra R p).leadingWord (toMonoidAlgebra_ne_zero h)) ∧
        q = specialNormalWord R s hs a b } := by
    by_cases hp0 : p = 0
    · exact mem_span_lieIrr_sup_specialNormalWord hS (Or.inl hp0)
    · refine mem_span_lieIrr_sup_specialNormalWord hS (Or.inr ⟨toMonoidAlgebra_ne_zero hp0, ?_⟩)
      simp [hp0]
  refine (sup_le_sup_left (Submodule.span_le.mpr ?_) (Submodule.span R (lieIrrSet R S))) hp_mem
  rintro _ ⟨s, hsS, hs, a, b, _, _, rfl⟩
  exact specialNormalWord_mem_lieSpan hs hsS a b

/-- Unconditional spanning by `Irr(S)` cosets: for any monic subset `S ⊆ FreeLieAlgebra R X`
over a well-ordered alphabet `X`, the cosets of `lieIrrSet R S` span
`FreeLieAlgebra R X ⧸ LieSubmodule.lieSpan R (FreeLieAlgebra R X) S` as an `R`-module. -/
theorem span_lieIrr_eq_top {R X : Type*} [CommRing R] [LinearOrder X] [WellFoundedLT X]
    {S : Set (FreeLieAlgebra R X)} (hS : IsLieMonicSet R S) :
    Submodule.span R (Set.range fun u : lieIrrIdx R S ↦
      (LieSubmodule.lieSpan R (FreeLieAlgebra R X) S).mkQ (lieIrrElem R S u)) = ⊤ := by
  set I := LieSubmodule.lieSpan R (FreeLieAlgebra R X) S
  rw [eq_top_iff]; intro y _
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective I.toSubmodule y
  obtain ⟨q, hq, t, ht, rfl⟩ := Submodule.mem_sup.mp
    (span_lieIrr_sup_lieSpan_eq_top hS ▸ Submodule.mem_top :
      x ∈ Submodule.span R (lieIrrSet R S) ⊔ (I : Submodule R _))
  have ht0 : I.toSubmodule.mkQ t = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ht
  rw [map_add, ht0, add_zero]
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hq
  rintro _ ⟨u, rfl⟩; exact Submodule.subset_span ⟨u, rfl⟩

/-- **Composition-Diamond Lemma for Lie algebras (`List.TFAE` form)**: over any commutative ring
`K` and well-ordered alphabet `(X, ≤)`, for any monic subset `S ⊆ FreeLieAlgebra K X`, the
following three statements are equivalent:
1. `S` is a Lie Gröbner–Shirshov basis in `FreeLieAlgebra K X`;
2. every nonzero `f ∈ LieSubmodule.lieSpan K _ S` has associative leading word
   `(toMonoidAlgebra K f).leadingWord _ = a * (toMonoidAlgebra K s).leadingWord _ * b`;
3. the coset family `(I.mkQ (lieIrrElem K S u))_{u : lieIrrIdx K S}` is `K`-linearly independent
   and spans `FreeLieAlgebra K X ⧸ I` (where `I = LieSubmodule.lieSpan K _ S`). -/
theorem composition_diamond_tfae (K : Type*) [CommRing K] {X : Type*} [LinearOrder X]
    [WellFoundedLT X] {S : Set (FreeLieAlgebra K X)} (hS : IsLieMonicSet K S) :
    [IsLieGrobnerShirshovBasis K S,
      ∀ f ∈ LieSubmodule.lieSpan K (FreeLieAlgebra K X) S,
        ∀ hf : toMonoidAlgebra K f ≠ 0,
          ∃ s ∈ S, ∃ hs : toMonoidAlgebra K s ≠ 0, ∃ a b : FreeMonoid X,
            (toMonoidAlgebra K f).leadingWord hf = a * (toMonoidAlgebra K s).leadingWord hs * b,
      LinearIndependent K (fun u : lieIrrIdx K S ↦
          (LieSubmodule.lieSpan K (FreeLieAlgebra K X) S).mkQ (lieIrrElem K S u)) ∧
        Submodule.span K (Set.range fun u : lieIrrIdx K S ↦
          (LieSubmodule.lieSpan K (FreeLieAlgebra K X) S).mkQ (lieIrrElem K S u)) = ⊤].TFAE := by
  tfae_have 1 → 2 := by
    intro hGS f hfI hf
    have hGS_ma := isGrobnerShirshovBasis_image_toMonoidAlgebra_of_isLie hGS
    obtain ⟨s', hs', hs'0, a, b, hEq⟩ :=
      (MonoidAlgebra.isGrobnerShirshovBasis_iff_forall_leadingWord_mem_span
        (FreeMonoid.DegLex.isMonomialOrder X) hGS_ma.isMonicSet).mp hGS_ma
        (toMonoidAlgebra K f) (toMonoidAlgebra_mem_twoSidedIdeal_span_of_mem_lieSpan hfI) hf
    rcases hs' with ⟨s, hsS, rfl⟩; exact ⟨s, hsS, hs'0, a, b, hEq⟩
  tfae_have 2 → 3 := by
    intro hlead
    refine ⟨?_, span_lieIrr_eq_top hS⟩
    rw [linearIndependent_iff]; intro c hc
    set I := LieSubmodule.lieSpan K (FreeLieAlgebra K X) S
    let g : FreeLieAlgebra K X := Finsupp.linearCombination K (lieIrrElem K S) c
    have hgI : g ∈ I := by
      have hg_mk : I.toSubmodule.mkQ g = 0 := by
        simpa only [g, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul] using hc
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hg_mk
      exact hg_mk
    have hg0 : g = 0 := by
      by_contra hg_ne
      have hg_ma := toMonoidAlgebra_ne_zero hg_ne
      set w₀ := (toMonoidAlgebra K g).leadingWord hg_ma
      have hw₀_al := isALSW_leadingWord_toMonoidAlgebra hg_ne hg_ma
      have hlc : (lyndonShirshovBasis K X).repr g ⟨w₀, hw₀_al⟩ ≠ 0 := by
        rw [← leadingCoeff_toMonoidAlgebra hg_ne hg_ma]
        exact (toMonoidAlgebra K g).leadingCoeff_ne_zero hg_ma
      obtain ⟨s, hsS, hs, a, b, hEq⟩ := hlead g hgI hg_ma
      refine hlc ?_
      simp only [g, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne_sub : (⟨u.val, u.property.1⟩ : {w : FreeMonoid X // FreeMonoid.IsALSW w}) ≠ ⟨w₀,
          hw₀_al⟩ :=
        fun hsub ↦ mem_shirshovIrreducibles_image_toMonoidAlgebra_iff.mp u.property.2 s hsS hs a b
          ((congrArg Subtype.val hsub).trans hEq)
      rw [show lieIrrElem K S u =
          lyndonShirshovBasis K X ⟨u.val, u.property.1⟩ by simp [lieIrrElem_def],
        Module.Basis.repr_self, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_sub h.symm)), mul_zero]
    have hli_elem : LinearIndependent K (lieIrrElem K S) := by
      rw [show lieIrrElem K S =
          fun u : lieIrrIdx K S ↦ lyndonShirshovWord K u.val u.property.1.ne_one by
        ext u; simp [lieIrrElem_def]]
      exact (linearIndependent_lyndonShirshovWord K X).comp
          (fun u : lieIrrIdx K S ↦ ⟨u.val, u.property.1⟩)
        (fun x₁ x₂ huv ↦ Subtype.ext (congrArg
          (Subtype.val : {w : FreeMonoid X // FreeMonoid.IsALSW w} → FreeMonoid X) huv))
    exact hli_elem.finsuppLinearCombination_injective (hg0.trans (map_zero _).symm)
  tfae_have 3 → 1 := by
    rintro ⟨hli, _⟩
    set I := LieSubmodule.lieSpan K (FreeLieAlgebra K X) S
    have hreduce : ∀ (w : FreeMonoid X) (h : FreeLieAlgebra K X), h ∈ I →
        (h = 0 ∨ ∃ hne : toMonoidAlgebra K h ≠ 0, (toMonoidAlgebra K h).leadingWord hne < w) →
        IsLieTrivialMod K S w h := by
      intro w h hhI hlt
      rcases hlt with rfl | ⟨hne, hlt_w⟩
      · exact zero_mem _
      · obtain ⟨q, hq, t, ht, hqt⟩ := Submodule.mem_sup.mp
          (mem_span_lieIrr_sup_specialNormalWord hS (p := h) (Or.inr ⟨hne, le_rfl⟩))
        have ht_triv : t ∈ lieTrivialMod K S w := Submodule.span_le.mpr (by
          rintro _ ⟨s, hsS, hs, a, b, hal, hle, rfl⟩
          exact specialNormalWord_mem_lieTrivialMod_of_lt hsS (hS s hsS) hal
            (hle.trans_lt hlt_w)) ht
        have hqI : q ∈ I := by
          rw [show q = h - t from eq_sub_of_add_eq hqt]
          exact sub_mem hhI (lieTrivialMod_le_lieSpan S w ht_triv)
        obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq
        have hmk : Finsupp.linearCombination K (fun u ↦ I.mkQ (lieIrrElem K S u)) c = I.mkQ q := by
          rw [← hc]; simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
        have hq_mk : I.toSubmodule.mkQ q = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hqI
        have hc0 : c = 0 := hli.finsuppLinearCombination_injective
          (hmk.trans (hq_mk.trans (map_zero _).symm))
        have hq0 : q = 0 := by rw [← hc, hc0, Finsupp.sum_zero_index]
        rw [← hqt, hq0, zero_add]
        exact ht_triv
    have hsub_lt : ∀ (A B : FreeLieAlgebra K X) (w : FreeMonoid X)
        (hA : (toMonoidAlgebra K A).IsMonicPoly)
        (lwA : (toMonoidAlgebra K A).leadingWord hA.ne_zero = w)
        (hB : (toMonoidAlgebra K B).IsMonicPoly)
        (lwB : (toMonoidAlgebra K B).leadingWord hB.ne_zero = w),
        A - B = 0 ∨ ∃ hne : toMonoidAlgebra K (A - B) ≠ 0,
          (toMonoidAlgebra K (A - B)).leadingWord hne < w := by
      intro A B w hA lwA hB lwB
      by_cases h0 : A - B = 0
      · exact Or.inl h0
      · refine Or.inr ⟨toMonoidAlgebra_ne_zero h0, (MonoidAlgebra.leadingWord_lt_iff _).mpr ?_⟩
        intro z hz
        rw [map_sub] at hz
        have hne_w : z ≠ w := by
          rintro rfl
          exact Finsupp.mem_support_iff.mp hz (by
            rw [MonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply,
              ← lwA, ← MonoidAlgebra.leadingCoeff_def, hA.leadingCoeff_eq_one hA.ne_zero, lwA,
              ← lwB, ← MonoidAlgebra.leadingCoeff_def, hB.leadingCoeff_eq_one hB.ne_zero, sub_self])
        have hle : z ≤ w := (Finset.mem_union.mp (Finsupp.support_sub hz)).elim
          (fun hzA ↦ lwA ▸ (toMonoidAlgebra K A).le_leadingWord_of_mem_support hA.ne_zero hzA)
          (fun hzB ↦ lwB ▸ (toMonoidAlgebra K B).le_leadingWord_of_mem_support hB.ne_zero hzB)
        exact lt_of_le_of_ne hle hne_w
    refine ⟨hS, fun f hfS hf g hgS hg w a b _ _ hw₁ hw₂ hlen ↦ ?_,
      fun f hfS hf g hgS hg w a b hw₁ hw₂ ↦ ?_⟩
    · have hw_al := isALSW_of_overlap_leadingWords hf hg hw₁ hw₂ hlen
      have hf_al : FreeMonoid.IsALSW (1 * (toMonoidAlgebra K f).leadingWord hf * b) := by
        simpa only [one_mul, ← hw₁] using hw_al
      have hg_al : FreeMonoid.IsALSW (a * (toMonoidAlgebra K g).leadingWord hg * 1) := by
        simpa only [mul_one, ← hw₂] using hw_al
      exact hreduce w _ (lieIntersectionComp_mem_lieSpan hf hfS hg hgS a b) <|
        hsub_lt _ _ w (isMonicPoly_toMonoidAlgebra_specialNormalWord (hS f hfS) hf_al)
          (by rw [leadingWord_toMonoidAlgebra_specialNormalWord (hS f hfS) hf_al, one_mul, ← hw₁])
          (isMonicPoly_toMonoidAlgebra_specialNormalWord (hS g hgS) hg_al)
          (by rw [leadingWord_toMonoidAlgebra_specialNormalWord (hS g hgS) hg_al, mul_one, ← hw₂])
    · have hw_al : FreeMonoid.IsALSW (a * (toMonoidAlgebra K g).leadingWord hg * b) :=
        hw₂ ▸ hw₁ ▸ isALSW_leadingWord_toMonoidAlgebra (hS.ne_zero hfS) hf
      exact hreduce w _ (lieInclusionComp_mem_lieSpan hfS hg hgS a b) <|
        hsub_lt _ _ w (hS f hfS) hw₁.symm
          (isMonicPoly_toMonoidAlgebra_specialNormalWord (hS g hgS) hw_al)
          (by rw [leadingWord_toMonoidAlgebra_specialNormalWord (hS g hgS) hw_al, ← hw₂])
  tfae_finish

/-- Pairwise equivalence `(1) ↔ (2)` in the Lie Composition-Diamond Lemma. -/
theorem isLieGrobnerShirshovBasis_iff_forall_leadingWord_mem_lieSpan {K X : Type*} [CommRing K]
    [LinearOrder X] [WellFoundedLT X] {S : Set (FreeLieAlgebra K X)} (hS : IsLieMonicSet K S) :
    IsLieGrobnerShirshovBasis K S ↔
      ∀ f ∈ LieSubmodule.lieSpan K (FreeLieAlgebra K X) S, ∀ hf : toMonoidAlgebra K f ≠ 0,
        ∃ s ∈ S, ∃ hs : toMonoidAlgebra K s ≠ 0, ∃ a b : FreeMonoid X,
          (toMonoidAlgebra K f).leadingWord hf = a * (toMonoidAlgebra K s).leadingWord hs * b :=
  (composition_diamond_tfae K hS).out 1 2

/-- Pairwise equivalence `(1) ↔ (3)` in the Lie Composition-Diamond Lemma. -/
theorem isLieGrobnerShirshovBasis_iff_linearIndependent_and_span_lieIrr {K X : Type*}
    [CommRing K] [LinearOrder X] [WellFoundedLT X] {S : Set (FreeLieAlgebra K X)}
    (hS : IsLieMonicSet K S) :
    IsLieGrobnerShirshovBasis K S ↔
      LinearIndependent K (fun u : lieIrrIdx K S ↦
          (LieSubmodule.lieSpan K (FreeLieAlgebra K X) S).mkQ (lieIrrElem K S u)) ∧
        Submodule.span K (Set.range fun u : lieIrrIdx K S ↦
          (LieSubmodule.lieSpan K (FreeLieAlgebra K X) S).mkQ (lieIrrElem K S u)) = ⊤ :=
  (composition_diamond_tfae K hS).out 1 3

/-- A monic subset `S` is a Lie Gröbner–Shirshov basis iff the `Irr(S)` cosets are `K`-linearly
independent in the quotient Lie algebra. -/
theorem isLieGrobnerShirshovBasis_iff_linearIndependent_lieIrr {K X : Type*} [CommRing K]
    [LinearOrder X] [WellFoundedLT X] {S : Set (FreeLieAlgebra K X)} (hS : IsLieMonicSet K S) :
    IsLieGrobnerShirshovBasis K S ↔
      LinearIndependent K (fun u : lieIrrIdx K S ↦
        (LieSubmodule.lieSpan K (FreeLieAlgebra K X) S).mkQ (lieIrrElem K S u)) := by
  rw [isLieGrobnerShirshovBasis_iff_linearIndependent_and_span_lieIrr hS]
  exact ⟨And.left, fun hli ↦ ⟨hli, span_lieIrr_eq_top hS⟩⟩

/-- Standalone linear-independence criterion for a monic set `S` to be a Lie Gröbner–Shirshov
basis. -/
theorem isLieGrobnerShirshovBasis_of_linearIndependent_lieIrr {K X : Type*} [CommRing K]
    [LinearOrder X] [WellFoundedLT X] {S : Set (FreeLieAlgebra K X)} (hS : IsLieMonicSet K S)
    (hli : LinearIndependent K (fun u : lieIrrIdx K S ↦
      (LieSubmodule.lieSpan K (FreeLieAlgebra K X) S).mkQ (lieIrrElem K S u))) :
    IsLieGrobnerShirshovBasis K S :=
  (isLieGrobnerShirshovBasis_iff_linearIndependent_lieIrr hS).mpr hli

/-- Canonical free `K`-module basis of `FreeLieAlgebra K X ⧸ LieSubmodule.lieSpan K _ S` indexed
by `lieIrrIdx K S` for any Lie Gröbner–Shirshov basis `S`. -/
noncomputable def IsLieGrobnerShirshovBasis.basisQuotient {K X : Type*} [CommRing K]
    [LinearOrder X] [WellFoundedLT X] {S : Set (FreeLieAlgebra K X)}
    (hGS : IsLieGrobnerShirshovBasis K S) :
    Module.Basis (lieIrrIdx K S) K
      (FreeLieAlgebra K X ⧸ LieSubmodule.lieSpan K (FreeLieAlgebra K X) S) :=
  Module.Basis.mk
    ((isLieGrobnerShirshovBasis_iff_linearIndependent_lieIrr hGS.isLieMonicSet).mp hGS)
    (span_lieIrr_eq_top hGS.isLieMonicSet).ge

@[simp, grind =] lemma IsLieGrobnerShirshovBasis.basisQuotient_apply {K X : Type*} [CommRing K]
    [LinearOrder X] [WellFoundedLT X] {S : Set (FreeLieAlgebra K X)}
    (hGS : IsLieGrobnerShirshovBasis K S) (u : lieIrrIdx K S) :
    hGS.basisQuotient u =
      (LieSubmodule.lieSpan K (FreeLieAlgebra K X) S).mkQ (lieIrrElem K S u) :=
  Module.Basis.mk_apply _ _ u

/-- Direct-sum decomposition `FreeLieAlgebra K X = Span_K(Irr(S)) ⊕ Id_Lie(S)` for any Lie
Gröbner–Shirshov basis `S`. -/
theorem IsLieGrobnerShirshovBasis.isCompl_span_lieIrr {K X : Type*} [CommRing K] [LinearOrder X]
    [WellFoundedLT X] {S : Set (FreeLieAlgebra K X)} (hGS : IsLieGrobnerShirshovBasis K S) :
    IsCompl (Submodule.span K (lieIrrSet K S))
      (LieSubmodule.toSubmodule (LieSubmodule.lieSpan K (FreeLieAlgebra K X) S)) := by
  refine ⟨Submodule.disjoint_def.mpr fun g hg_span hg_ideal ↦ ?_,
    codisjoint_iff.mpr (span_lieIrr_sup_lieSpan_eq_top hGS.isLieMonicSet)⟩
  set I := LieSubmodule.lieSpan K (FreeLieAlgebra K X) S
  have hli := (isLieGrobnerShirshovBasis_iff_linearIndependent_lieIrr hGS.isLieMonicSet).mp hGS
  rw [lieIrrSet_def] at hg_span
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg_span
  have hmk : Finsupp.linearCombination K (fun u ↦ I.mkQ (lieIrrElem K S u)) c = I.mkQ g := by
    rw [← hc]; simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  have hg_mk : I.toSubmodule.mkQ g = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hg_ideal
  have hc0 : c = 0 :=
    hli.finsuppLinearCombination_injective (hmk.trans (hg_mk.trans (map_zero _).symm))
  rw [← hc, hc0, Finsupp.sum_zero_index]

/-! #### Field normalization and field specialization -/

/-- Monic normalization `s ↦ (lc(s))⁻¹ • s` of nonzero Lie polynomials over a field `k`. -/
noncomputable def normalizeLieSet (k : Type*) [Field k] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra k X)) : Set (FreeLieAlgebra k X) :=
  { t | ∃ s ∈ S, ∃ hs : toMonoidAlgebra k s ≠ 0,
    t = ((toMonoidAlgebra k s).leadingCoeff hs)⁻¹ • s }

lemma normalizeLieSet_def (k : Type*) [Field k] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra k X)) :
    normalizeLieSet k S =
      { t | ∃ s ∈ S, ∃ hs : toMonoidAlgebra k s ≠ 0,
        t = ((toMonoidAlgebra k s).leadingCoeff hs)⁻¹ • s } := rfl

private lemma leadingWord_inv_smul {k X : Type*} [Field k] [LinearOrder X]
    {s : FreeLieAlgebra k X} (hs : toMonoidAlgebra k s ≠ 0) :
    let c := (toMonoidAlgebra k s).leadingCoeff hs
    have ht : toMonoidAlgebra k (c⁻¹ • s) ≠ 0 := by
      rw [map_smul, smul_ne_zero_iff]
      exact ⟨inv_ne_zero ((toMonoidAlgebra k s).leadingCoeff_ne_zero hs), hs⟩
    (toMonoidAlgebra k (c⁻¹ • s)).IsMonicPoly ∧
      (toMonoidAlgebra k (c⁻¹ • s)).leadingWord ht = (toMonoidAlgebra k s).leadingWord hs := by
  intro c ht
  have hc0 : c ≠ 0 := (toMonoidAlgebra k s).leadingCoeff_ne_zero hs
  have hlw : (toMonoidAlgebra k (c⁻¹ • s)).leadingWord ht =
      (toMonoidAlgebra k s).leadingWord hs := by
    rw [MonoidAlgebra.leadingWord_eq_iff]
    refine ⟨Finsupp.mem_support_iff.mpr ?_, fun z hz ↦ ?_⟩
    · rw [map_smul, MonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← MonoidAlgebra.leadingCoeff_def, inv_mul_cancel₀ hc0]
      exact one_ne_zero
    · rw [map_smul] at hz
      exact (toMonoidAlgebra k s).le_leadingWord_of_mem_support hs (Finsupp.support_smul hz)
  refine ⟨MonoidAlgebra.isMonicPoly_iff.mpr ⟨ht, ?_⟩, hlw⟩
  rw [MonoidAlgebra.leadingCoeff_def, hlw, map_smul, MonoidAlgebra.coeff_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← MonoidAlgebra.leadingCoeff_def,
    inv_mul_cancel₀ hc0]

/-- Every element of `normalizeLieSet k S` is `DegLex`-monic. -/
theorem isLieMonicSet_normalizeLieSet (k : Type*) [Field k] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra k X)) : IsLieMonicSet k (normalizeLieSet k S) := by
  rintro _ ⟨s, _, hs, rfl⟩; exact (leadingWord_inv_smul hs).1

/-- When every `s ∈ S` is nonzero, `normalizeLieSet k S` generates the same Lie ideal as `S`. -/
theorem lieSpan_normalizeLieSet {k X : Type*} [Field k] [LinearOrder X]
    {S : Set (FreeLieAlgebra k X)} (hS : ∀ s ∈ S, s ≠ 0) :
    LieSubmodule.lieSpan k (FreeLieAlgebra k X) (normalizeLieSet k S) =
      LieSubmodule.lieSpan k (FreeLieAlgebra k X) S := by
  apply le_antisymm
  · rw [LieSubmodule.lieSpan_le]; rintro _ ⟨s, hsS, _, rfl⟩
    exact (LieSubmodule.lieSpan k (FreeLieAlgebra k X) S).smul_mem _
      (LieSubmodule.subset_lieSpan hsS)
  · rw [LieSubmodule.lieSpan_le]; intro s hsS
    have hs := toMonoidAlgebra_ne_zero (hS s hsS)
    have hmem : ((toMonoidAlgebra k s).leadingCoeff hs)⁻¹ • s ∈
        LieSubmodule.lieSpan k (FreeLieAlgebra k X) (normalizeLieSet k S) :=
      LieSubmodule.subset_lieSpan ⟨s, hsS, hs, rfl⟩
    have hc0 := (toMonoidAlgebra k s).leadingCoeff_ne_zero hs
    simpa [smul_smul, mul_inv_cancel₀ hc0] using
      (LieSubmodule.lieSpan k (FreeLieAlgebra k X) (normalizeLieSet k S)).smul_mem
        ((toMonoidAlgebra k s).leadingCoeff hs) hmem

/-- `normalizeLieSet k S` has the exact same `shirshovIrreducibles` as `S`. -/
theorem shirshovIrreducibles_normalizeLieSet {k X : Type*} [Field k] [LinearOrder X]
    (S : Set (FreeLieAlgebra k X)) :
    MonoidAlgebra.shirshovIrreducibles (toMonoidAlgebra k '' normalizeLieSet k S) =
      MonoidAlgebra.shirshovIrreducibles (toMonoidAlgebra k '' S) := by
  ext u; simp only [mem_shirshovIrreducibles_image_toMonoidAlgebra_iff]
  constructor
  · intro h s hsS hs a b hEq
    have hnorm := leadingWord_inv_smul hs
    exact h _ ⟨s, hsS, hs, rfl⟩ hnorm.1.ne_zero a b (hEq.trans (by rw [hnorm.2]))
  · rintro h _ ⟨s, hsS, hs, rfl⟩ _ a b
    rw [(leadingWord_inv_smul hs).2]; exact h s hsS hs a b

/-- `lieIrrSet k (normalizeLieSet k S) = lieIrrSet k S`. -/
theorem lieIrrSet_normalizeLieSet {k X : Type*} [Field k] [LinearOrder X]
    (S : Set (FreeLieAlgebra k X)) :
    lieIrrSet k (normalizeLieSet k S) = lieIrrSet k S := by
  ext f; simp only [mem_lieIrrSet_iff, shirshovIrreducibles_normalizeLieSet S]

/-- **Field specialization of the Lie Composition-Diamond Lemma**: over any field `k` and
well-ordered alphabet `(X, ≤)`, for any set `S` of nonzero Lie polynomials, monic normalization
`normalizeLieSet k S` gives a three-way equivalence characterizing when `Irr(S)` projects to a
`k`-vector-space basis of `FreeLieAlgebra k X ⧸ LieSubmodule.lieSpan k _ S`. -/
theorem composition_diamond_field_tfae (k : Type*) [Field k] {X : Type*} [LinearOrder X]
    [WellFoundedLT X] {S : Set (FreeLieAlgebra k X)} (hS : ∀ s ∈ S, s ≠ 0) :
    [IsLieGrobnerShirshovBasis k (normalizeLieSet k S),
      ∀ f ∈ LieSubmodule.lieSpan k (FreeLieAlgebra k X) S,
        ∀ hf : toMonoidAlgebra k f ≠ 0,
          ∃ s ∈ S, ∃ hs : toMonoidAlgebra k s ≠ 0, ∃ a b : FreeMonoid X,
            (toMonoidAlgebra k f).leadingWord hf = a * (toMonoidAlgebra k s).leadingWord hs * b,
      LinearIndependent k (fun u : lieIrrIdx k S ↦
          (LieSubmodule.lieSpan k (FreeLieAlgebra k X) S).mkQ (lieIrrElem k S u)) ∧
        Submodule.span k (Set.range fun u : lieIrrIdx k S ↦
          (LieSubmodule.lieSpan k (FreeLieAlgebra k X) S).mkQ (lieIrrElem k S u)) = ⊤].TFAE := by
  have htfae := composition_diamond_tfae k (isLieMonicSet_normalizeLieSet k S)
  have hspan_eq := lieSpan_normalizeLieSet hS
  have hirr_eq := shirshovIrreducibles_normalizeLieSet S
  have h2 : (∀ f ∈ LieSubmodule.lieSpan k (FreeLieAlgebra k X) (normalizeLieSet k S),
      ∀ hf : toMonoidAlgebra k f ≠ 0,
        ∃ t ∈ normalizeLieSet k S, ∃ ht : toMonoidAlgebra k t ≠ 0, ∃ a b : FreeMonoid X,
          (toMonoidAlgebra k f).leadingWord hf = a * (toMonoidAlgebra k t).leadingWord ht * b) ↔
      (∀ f ∈ LieSubmodule.lieSpan k (FreeLieAlgebra k X) S,
        ∀ hf : toMonoidAlgebra k f ≠ 0,
          ∃ s ∈ S, ∃ hs : toMonoidAlgebra k s ≠ 0, ∃ a b : FreeMonoid X,
            (toMonoidAlgebra k f).leadingWord hf =
              a * (toMonoidAlgebra k s).leadingWord hs * b) := by
    rw [hspan_eq]
    constructor
    · intro h f hfI hf
      obtain ⟨_, ⟨s, hsS, hs, rfl⟩, _, a, b, hEq⟩ := h f hfI hf
      exact ⟨s, hsS, hs, a, b, hEq.trans (by rw [(leadingWord_inv_smul hs).2])⟩
    · intro h f hfI hf
      obtain ⟨s, hsS, hs, a, b, hEq⟩ := h f hfI hf
      have hnorm := leadingWord_inv_smul hs
      exact ⟨_, ⟨s, hsS, hs, rfl⟩, hnorm.1.ne_zero, a, b, hEq.trans (by rw [hnorm.2])⟩
  have h3 : (LinearIndependent k (fun u : lieIrrIdx k (normalizeLieSet k S) ↦
        (LieSubmodule.lieSpan k (FreeLieAlgebra k X) (normalizeLieSet k S)).mkQ
          (lieIrrElem k (normalizeLieSet k S) u)) ∧
      Submodule.span k (Set.range fun u : lieIrrIdx k (normalizeLieSet k S) ↦
        (LieSubmodule.lieSpan k (FreeLieAlgebra k X) (normalizeLieSet k S)).mkQ
          (lieIrrElem k (normalizeLieSet k S) u)) = ⊤) ↔
      (LinearIndependent k (fun u : lieIrrIdx k S ↦
          (LieSubmodule.lieSpan k (FreeLieAlgebra k X) S).mkQ (lieIrrElem k S u)) ∧
        Submodule.span k (Set.range fun u : lieIrrIdx k S ↦
          (LieSubmodule.lieSpan k (FreeLieAlgebra k X) S).mkQ (lieIrrElem k S u)) = ⊤) := by
    let I₁ := LieSubmodule.lieSpan k (FreeLieAlgebra k X) (normalizeLieSet k S)
    let I₂ := LieSubmodule.lieSpan k (FreeLieAlgebra k X) S
    let eQ := Submodule.quotEquivOfEq I₁.toSubmodule I₂.toSubmodule
      (congrArg LieSubmodule.toSubmodule hspan_eq)
    let eIdx : lieIrrIdx k (normalizeLieSet k S) ≃ lieIrrIdx k S :=
      Equiv.subtypeEquivRight fun _ ↦ by rw [hirr_eq]
    have heq_fn : (fun u : lieIrrIdx k (normalizeLieSet k S) ↦
        eQ (I₁.mkQ (lieIrrElem k (normalizeLieSet k S) u))) =
        (fun v : lieIrrIdx k S ↦ I₂.mkQ (lieIrrElem k S v)) ∘ eIdx := by
      ext u; rfl
    have hli_iff : LinearIndependent k (fun u ↦ I₁.mkQ (lieIrrElem k (normalizeLieSet k S) u)) ↔
        LinearIndependent k (fun v ↦ I₂.mkQ (lieIrrElem k S v)) := by
      have hli1 : LinearIndependent k
            (fun u ↦ eQ (I₁.mkQ (lieIrrElem k (normalizeLieSet k S) u))) ↔
          LinearIndependent k (fun u ↦ I₁.mkQ (lieIrrElem k (normalizeLieSet k S) u)) :=
        LinearMap.linearIndependent_iff eQ.toLinearMap eQ.ker
      rw [← hli1, heq_fn, linearIndependent_equiv eIdx]
    have hsp_iff : Submodule.span k (Set.range fun u ↦
          I₁.mkQ (lieIrrElem k (normalizeLieSet k S) u)) = ⊤ ↔
        Submodule.span k (Set.range fun v ↦ I₂.mkQ (lieIrrElem k S v)) = ⊤ := by
      have him : Submodule.map eQ.toLinearMap
          (Submodule.span k (Set.range fun u ↦ I₁.mkQ (lieIrrElem k (normalizeLieSet k S) u))) =
          Submodule.span k (Set.range fun v ↦ I₂.mkQ (lieIrrElem k S v)) := by
        rw [Submodule.map_span, ← Set.range_comp]
        change Submodule.span k (Set.range fun u ↦
            eQ (I₁.mkQ (lieIrrElem k (normalizeLieSet k S) u))) =
          Submodule.span k (Set.range fun v ↦ I₂.mkQ (lieIrrElem k S v))
        rw [heq_fn, Set.range_comp, eIdx.surjective.range_eq, Set.image_univ]
      rw [← him]
      exact ⟨fun h ↦ by rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr eQ.surjective],
        fun h ↦ Submodule.map_injective_of_injective eQ.injective
          (by rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr eQ.surjective])⟩
    exact and_congr hli_iff hsp_iff
  tfae_have 1 ↔ 2 := (htfae.out 1 2).trans h2
  tfae_have 1 ↔ 3 := (htfae.out 1 3).trans h3
  tfae_finish

end CompositionDiamond

end FreeLieAlgebra

end
