module

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import PaperLib.RingTheory.StanleyReisner.Takayama
public import PaperLib.RingTheory.Depth.LocalCohomology

import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Takayama's Formula for $a_i$-Invariants and Depth-Zero Monomial Quotients

Builds on `PaperLib.RingTheory.StanleyReisner.Takayama` and
`PaperLib.RingTheory.Depth.LocalCohomology` to define the homological $a_i$-invariants
`localCohomology.aInvariant` of `S / I` for a monomial ideal `I ⊆ K[x_v : v ∈ V]` and establish:

1. **Boundedness, nonvanishing, and integer-attainment API** for `localCohomology.aInvariant`
   in `WithBot ℤ`.
2. **Takayama's $a_i$-invariant formula** (`localCohomology.aInvariant_eq_sSup_takayama_formula`):
   expressing `a_i(S / I)` as the supremum of `|a| - |F|` over `a : V →₀ ℕ` and faces
   `F ∈ degreeComplex I 0` disjoint from `a.support` with `|F| ≤ i` and nonvanishing
   augmented homology `AugChainHomology K (i - |F|)` of `(degreeComplex I a).link F`.
3. **Degree-zero specialization (`i = 0`)**: identifying `a_0(S / I)` with the supremum of
   total degrees of `0`-th critical exponents, and equating `a_0(S / I) = ⊥` with
   `0 < depth_{\mathfrak{m}}(S / I)`.
4. **Universe-polymorphic depth-zero characterization**: for any finite `V : Type w` (without
   linear order) and Noetherian reduced nontrivial commutative ring `K : Type u`, characterizing
   `Nontrivial ((idealOfVars V K).powerTorsion (S ⧸ I))`, `H^0_{\mathfrak{m}}(S / I) ≠ 0`, and
   `depth_{\mathfrak{m}}(S / I) = 0` via the existence of a `0`-th critical exponent of `I`,
   together with concrete witnesses on `Fin 1` and `Fin 2`.

All proofs use standard Lean axioms.

## Main declarations

- `localCohomology.aInvariant`, `localCohomology.aInvariant_def`,
  `localCohomology.bddAbove_takayamaGradedPiece_deg`, `localCohomology.le_aInvariant_of_nontrivial`,
  `localCohomology.aInvariant_le_of_forall`, `localCohomology.aInvariant_eq_bot_iff_forall`,
  `localCohomology.aInvariant_ne_bot_iff_exists`, `localCohomology.aInvariant_eq_bot_iff`,
  `localCohomology.aInvariant_ne_bot_iff`, `localCohomology.aInvariant_eq_coe_iff`.
- `localCohomology.aInvariant_eq_sSup_takayama_formula`.
- `localCohomology.aInvariant_zero_eq_sSup_critical`,
  `localCohomology.aInvariant_zero_eq_bot_iff`, `localCohomology.aInvariant_zero_ne_bot_iff`,
  `localCohomology.aInvariant_zero_eq_bot_iff_zero_lt_depth`,
  `localCohomology.aInvariant_zero_ne_bot_iff_depth_eq_zero`.
- `MvPolynomial.nontrivial_powerTorsion_idealOfVars_quotient_iff`,
  `MvPolynomial.nontrivial_localCohomology_zero_idealOfVars_quotient_iff`,
  `MvPolynomial.idealOfVars_depth_quotient_eq_zero_iff`,
  `MvPolynomial.zero_lt_idealOfVars_depth_quotient_iff`.
- Witnesses: `MvPolynomial.aInvariant_zero_span_fin_one_sq`,
  `MvPolynomial.idealOfVars_depth_quotient_span_fin_one_sq`,
  `MvPolynomial.aInvariant_one_bot_fin_one`,
  `MvPolynomial.aInvariant_zero_span_fin_two_mul`,
  `MvPolynomial.zero_lt_idealOfVars_depth_quotient_span_fin_two_mul`.

## References

* Lizhong Chu, Dancheng Lu, *The $a_0$-invariants of powers of a two-dimensional squarefree
  monomial ideal*, arXiv:2112.04844 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u w

/-! ### 1. Definition and `WithBot ℤ` API for `a_i`-invariants -/

namespace localCohomology

section AInvariant

open MvPolynomial

variable {V : Type} [Fintype V] [LinearOrder V] {K : Type u} [Field K]

/-- The `a_i`-invariant `a_i(S / I) ∈ ℤ ∪ {-∞}` (`WithBot ℤ`) of `S / I` for a monomial ideal
`I ⊆ K[x_v : v ∈ V]`, defined as the supremum of total degrees `∑ v, b v` over all `b : V → ℤ`
whose `b`-graded local cohomology piece `takayamaGradedPiece hI i b` is nontrivial. -/
@[expose] noncomputable def aInvariant {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (i : ℕ) : WithBot ℤ :=
  sSup {d : WithBot ℤ | ∃ b : V → ℤ,
    ((∑ v : V, b v : ℤ) : WithBot ℤ) = d ∧ Nontrivial (takayamaGradedPiece hI i b)}

/-- Definitional unfolding of `localCohomology.aInvariant`. -/
theorem aInvariant_def {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (i : ℕ) :
    aInvariant hI i = sSup {d : WithBot ℤ | ∃ b : V → ℤ,
      ((∑ v : V, b v : ℤ) : WithBot ℤ) = d ∧ Nontrivial (takayamaGradedPiece hI i b)} :=
  rfl

/-- The degree set defining `localCohomology.aInvariant` is bounded above by the sum of
`MvPolynomial.maxGeneratorDeg I v`. -/
theorem bddAbove_takayamaGradedPiece_deg {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (i : ℕ) :
    BddAbove {d : WithBot ℤ | ∃ b : V → ℤ,
      ((∑ v : V, b v : ℤ) : WithBot ℤ) = d ∧ Nontrivial (takayamaGradedPiece hI i b)} := by
  refine ⟨((∑ v : V, (maxGeneratorDeg I v : ℤ) : ℤ) : WithBot ℤ), ?_⟩
  rintro _ ⟨b, rfl, hnt⟩
  exact WithBot.coe_le_coe.mpr (Finset.sum_le_sum fun v _ ↦
    le_of_lt (lt_maxGeneratorDeg_of_nontrivial_takayamaGradedPiece hI hnt v))

/-- Every nontrivial graded piece `takayamaGradedPiece hI i b` yields a lower bound
`∑ v, b v ≤ aInvariant hI i`. -/
theorem le_aInvariant_of_nontrivial {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    {i : ℕ} {b : V → ℤ} (hnt : Nontrivial (takayamaGradedPiece hI i b)) :
    ((∑ v : V, b v : ℤ) : WithBot ℤ) ≤ aInvariant hI i :=
  le_csSup (bddAbove_takayamaGradedPiece_deg hI i) ⟨b, rfl, hnt⟩

/-- Uniform upper bound `aInvariant hI i ≤ d` from degree bounds on all nontrivial graded pieces. -/
theorem aInvariant_le_of_forall {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (i : ℕ) (d : ℤ)
    (h : ∀ b : V → ℤ, Nontrivial (takayamaGradedPiece hI i b) → ∑ v : V, b v ≤ d) :
    aInvariant hI i ≤ (d : WithBot ℤ) := by
  rw [aInvariant_def]
  refine csSup_le' ?_
  rintro _ ⟨b, rfl, hnt⟩
  exact WithBot.coe_le_coe.mpr (h b hnt)

/-- `aInvariant hI i = ⊥` if and only if every `b`-graded piece vanishes. -/
theorem aInvariant_eq_bot_iff_forall {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (i : ℕ) :
    aInvariant hI i = ⊥ ↔ ∀ b : V → ℤ, ¬ Nontrivial (takayamaGradedPiece hI i b) := by
  constructor
  · intro h b hnt
    exact WithBot.coe_ne_bot (le_bot_iff.mp (h ▸ le_aInvariant_of_nontrivial hI hnt))
  · intro h
    rw [aInvariant_def]
    exact le_bot_iff.mp (csSup_le' fun _ ⟨b, _, hnt⟩ ↦ absurd hnt (h b))

/-- `aInvariant hI i ≠ ⊥` if and only if some `b`-graded piece is nontrivial. -/
theorem aInvariant_ne_bot_iff_exists {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (i : ℕ) :
    aInvariant hI i ≠ ⊥ ↔ ∃ b : V → ℤ, Nontrivial (takayamaGradedPiece hI i b) := by
  rw [ne_eq, aInvariant_eq_bot_iff_forall]
  push Not
  exact Iff.rfl

/-- `aInvariant hI i = ⊥` if and only if `H^i_{\mathfrak{m}}(S/I)` is subsingleton. -/
theorem aInvariant_eq_bot_iff {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (i : ℕ) :
    aInvariant hI i = ⊥ ↔
      Subsingleton ((localCohomology (idealOfVars V K) i).obj
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I))) := by
  rw [aInvariant_eq_bot_iff_forall, ← not_exists,
    ← nontrivial_mvPolynomial_quotient_iff hI i, not_nontrivial_iff_subsingleton]

/-- `aInvariant hI i ≠ ⊥` if and only if `H^i_{\mathfrak{m}}(S/I)` is nontrivial. -/
theorem aInvariant_ne_bot_iff {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (i : ℕ) :
    aInvariant hI i ≠ ⊥ ↔
      Nontrivial ((localCohomology (idealOfVars V K) i).obj
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I))) := by
  rw [ne_eq, aInvariant_eq_bot_iff hI i, not_subsingleton_iff_nontrivial]

/-- Exact integer characterization `aInvariant hI i = d` for `d : ℤ`. -/
theorem aInvariant_eq_coe_iff {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (i : ℕ) (d : ℤ) :
    aInvariant hI i = (d : WithBot ℤ) ↔
      (∃ b : V → ℤ, Nontrivial (takayamaGradedPiece hI i b) ∧ ∑ v : V, b v = d) ∧
        (∀ b : V → ℤ, Nontrivial (takayamaGradedPiece hI i b) → ∑ v : V, b v ≤ d) := by
  constructor
  · intro heq
    have hupper : ∀ b : V → ℤ, Nontrivial (takayamaGradedPiece hI i b) → ∑ v : V, b v ≤ d :=
      fun b hnt ↦ WithBot.coe_le_coe.mp (heq ▸ le_aInvariant_of_nontrivial hI hnt)
    refine ⟨?_, hupper⟩
    by_contra! hnone
    have hlt : ∀ b : V → ℤ, Nontrivial (takayamaGradedPiece hI i b) → ∑ v : V, b v ≤ d - 1 :=
      fun b hnt ↦ Int.le_sub_one_of_lt (lt_of_le_of_ne (hupper b hnt) (hnone b hnt))
    have hle := WithBot.coe_le_coe.mp (heq ▸ aInvariant_le_of_forall hI i (d - 1) hlt)
    omega
  · rintro ⟨⟨b, hnt, hsum⟩, hupper⟩
    exact le_antisymm (aInvariant_le_of_forall hI i d hupper)
      (hsum ▸ le_aInvariant_of_nontrivial hI hnt)

end AInvariant

/-! ### 2. Takayama's `a_i`-invariant formula -/

section TakayamaFormulaAInvariant

open MvPolynomial

private def negOneIndicator {V : Type*} [DecidableEq V] (F : Finset V) (a : V →₀ ℕ) : V → ℤ :=
  fun v ↦ if v ∈ F then -1 else (a v : ℤ)

private lemma negSuppFinset_negOneIndicator {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (a : V →₀ ℕ) :
    negSuppFinset (negOneIndicator F a) = F := by
  ext v
  rw [mem_negSuppFinset_iff, negOneIndicator]
  split_ifs with hv
  · exact iff_of_true (by norm_num) hv
  · exact iff_of_false (not_lt.mpr (Int.natCast_nonneg (a v))) hv

private lemma intPosPart_negOneIndicator {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V} {a : V →₀ ℕ} (hdisj : Disjoint (F : Set V) (a.support : Set V)) :
    intPosPart (negOneIndicator F a) = a := by
  ext v
  rw [intPosPart_apply, negOneIndicator]
  split_ifs with hv
  · have hav : a v = 0 :=
      Finsupp.notMem_support_iff.mp (Set.disjoint_left.mp hdisj hv)
    simp [hav]
  · simp

private lemma sum_negOneIndicator {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V} {a : V →₀ ℕ} (hdisj : Disjoint (F : Set V) (a.support : Set V)) :
    ∑ v : V, negOneIndicator F a v = (a.sum (fun _ k ↦ k) : ℤ) - (F.card : ℤ) := by
  have hpt : ∀ v : V, negOneIndicator F a v = (a v : ℤ) - (if v ∈ F then 1 else 0) := by
    intro v
    rw [negOneIndicator]
    split_ifs with hv
    · have hav : a v = 0 :=
        Finsupp.notMem_support_iff.mp (Set.disjoint_left.mp hdisj hv)
      simp [hav]
    · simp
  have hsum : (∑ v : V, (a v : ℤ)) = (a.sum (fun _ k ↦ k) : ℤ) :=
    (Finsupp.sum_fintype a _ (fun _ ↦ rfl)).symm
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma subsingleton_augChainHomology_of_eq_bot {V : Type*} [LinearOrder V]
    {Δ : LowerSet (Set V)} (hΔ : Δ = ⊥) (R : Type u) [CommRing R] (k : ℕ) :
    Subsingleton (Δ.AugChainHomology R k) := by
  have hempty : IsEmpty (Δ.OrderedFace k) := ⟨fun σ ↦ by
    have hmem : (σ.val : Set V) ∈ (⊥ : LowerSet (Set V)) := hΔ ▸ σ.property.2
    exact hmem⟩
  have hsub : Subsingleton (Δ.AugChain R k) :=
    ⟨fun x y ↦ Finsupp.ext fun σ ↦ hempty.elim σ⟩
  rcases k with _ | m
  · rw [LowerSet.augChainHomology_zero]
    exact ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦
      congrArg Submodule.Quotient.mk (Subsingleton.elim a b)⟩
  · rw [LowerSet.augChainHomology_succ]
    exact ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (Subsingleton.elim a.val b.val))⟩

private lemma mem_degreeComplex_of_nontrivial_link_augChainHomology {V : Type} [LinearOrder V]
    {K : Type u} [Field K] {I : Ideal (MvPolynomial V K)} {a : V →₀ ℕ} {F : Finset V} {k : ℕ}
    (hnt : Nontrivial (((degreeComplex I a).link (F : Set V)).AugChainHomology K k)) :
    (F : Set V) ∈ degreeComplex I a := by
  by_contra hnot
  have hbot : (degreeComplex I a).link (F : Set V) = ⊥ := by
    ext G
    rw [SetLike.mem_coe, LowerSet.mem_link_iff]
    refine iff_of_false (fun ⟨_, hGF⟩ ↦ hnot ((degreeComplex I a).lower Set.subset_union_right hGF))
      fun h ↦ h
  exact not_nontrivial_iff_subsingleton.mpr
    (subsingleton_augChainHomology_of_eq_bot hbot K k) hnt

/-- **Takayama's `a_i`-invariant formula**: for a monomial ideal `I ⊆ K[x_v : v ∈ V]` on a
finite linearly ordered vertex set `V`,
`a_i(S / I) = sup { |a| - |F| : a : V →₀ ℕ, F : Finset V, |F| ≤ i, Disjoint F a.support,
  F ∈ degreeComplex I 0, Nontrivial (((degreeComplex I a).link F).AugChainHomology K (i - |F|)) }`.
-/
theorem aInvariant_eq_sSup_takayama_formula
    {V : Type} [Fintype V] [LinearOrder V] {K : Type u} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (i : ℕ) :
    aInvariant hI i =
      sSup {d : WithBot ℤ | ∃ (a : V →₀ ℕ) (F : Finset V),
        F.card ≤ i ∧ Disjoint (F : Set V) (a.support : Set V) ∧
        (F : Set V) ∈ degreeComplex I 0 ∧
        Nontrivial (((degreeComplex I a).link (F : Set V)).AugChainHomology K (i - F.card)) ∧
        ((a.sum (fun _ k ↦ k) : ℤ) - (F.card : ℤ) : WithBot ℤ) = d} := by
  have hpiece : ∀ (a : V →₀ ℕ) (F : Finset V),
      F.card ≤ i → Disjoint (F : Set V) (a.support : Set V) →
      Nontrivial (((degreeComplex I a).link (F : Set V)).AugChainHomology K (i - F.card)) →
      Nontrivial (takayamaGradedPiece hI i (negOneIndicator F a)) := by
    intro a F hcard hdisj hchain
    rw [nontrivial_takayamaGradedPiece_iff]
    refine ⟨?_, ?_⟩
    · rwa [negSuppFinset_negOneIndicator]
    · rw [intPosPart_negOneIndicator hdisj, ← coe_negSuppFinset,
        negSuppFinset_negOneIndicator,
        LowerSet.nontrivial_augCochainHomology_iff_nontrivial_augChainHomology]
      exact hchain
  let S : Set (WithBot ℤ) := {d : WithBot ℤ | ∃ (a : V →₀ ℕ) (F : Finset V),
    F.card ≤ i ∧ Disjoint (F : Set V) (a.support : Set V) ∧
    (F : Set V) ∈ degreeComplex I 0 ∧
    Nontrivial (((degreeComplex I a).link (F : Set V)).AugChainHomology K (i - F.card)) ∧
    ((a.sum (fun _ k ↦ k) : ℤ) - (F.card : ℤ) : WithBot ℤ) = d}
  have hbdd : BddAbove S := by
    refine ⟨((∑ v : V, (maxGeneratorDeg I v : ℤ) : ℤ) : WithBot ℤ), ?_⟩
    rintro _ ⟨a, F, hcard, hdisj, _, hchain, rfl⟩
    have hnt := hpiece a F hcard hdisj hchain
    have hsum := sum_negOneIndicator hdisj
    rw [WithBot.coe_le_coe, ← hsum]
    exact Finset.sum_le_sum fun v _ ↦
      le_of_lt (lt_maxGeneratorDeg_of_nontrivial_takayamaGradedPiece hI hnt v)
  refine le_antisymm ?_ ?_
  · rw [aInvariant_def]
    refine csSup_le' ?_
    rintro _ ⟨b, rfl, hnt⟩
    obtain ⟨hcard, hco⟩ := (nontrivial_takayamaGradedPiece_iff hI i b).mp hnt
    set a := intPosPart b
    set F := negSuppFinset b
    have hdisj : Disjoint (F : Set V) (a.support : Set V) :=
      (coe_negSuppFinset b).symm ▸ disjoint_negSupp_support_intPosPart b
    have hchain :
        Nontrivial (((degreeComplex I a).link (F : Set V)).AugChainHomology K (i - F.card)) := by
      rw [coe_negSuppFinset]
      exact (LowerSet.nontrivial_augCochainHomology_iff_nontrivial_augChainHomology _ K _).mp hco
    have hmem0 : (F : Set V) ∈ degreeComplex I 0 :=
      degreeComplex_anti I (fun _ ↦ Nat.zero_le _)
        (mem_degreeComplex_of_nontrivial_link_augChainHomology hchain)
    have hpt : ∀ v : V, b v ≤ (a v : ℤ) - (if v ∈ F then 1 else 0) := by
      intro v
      by_cases hv : v ∈ F
      · have hlt : b v < 0 := mem_negSuppFinset_iff.mp hv
        have ha0 : a v = 0 := intPosPart_of_neg hlt
        simp only [ha0, Nat.cast_zero, hv, ↓reduceIte]
        omega
      · have hge : 0 ≤ b v := not_lt.mp (mem_negSuppFinset_iff.not.mp hv)
        have hav : (a v : ℤ) = b v := intPosPart_of_nonneg hge
        simp only [hav, hv, ↓reduceIte, sub_zero, le_refl]
    have hle_sum : ∑ v : V, b v ≤ (a.sum (fun _ k ↦ k) : ℤ) - (F.card : ℤ) := by
      calc ∑ v : V, b v
          ≤ ∑ v : V, ((a v : ℤ) - (if v ∈ F then 1 else 0)) := Finset.sum_le_sum fun v _ ↦ hpt v
        _ = (∑ v : V, (a v : ℤ)) - ∑ v : V, (if v ∈ F then (1 : ℤ) else 0) := by
            rw [Finset.sum_sub_distrib]
        _ = (a.sum (fun _ k ↦ k) : ℤ) - (F.card : ℤ) := by
            rw [Finsupp.sum_fintype a _ (fun _ ↦ rfl), Finset.sum_boole,
              Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (WithBot.coe_le_coe.mpr hle_sum).trans
      (le_csSup hbdd ⟨a, F, hcard, hdisj, hmem0, hchain, rfl⟩)
  · refine csSup_le' ?_
    rintro _ ⟨a, F, hcard, hdisj, _, hchain, rfl⟩
    rw [← sum_negOneIndicator hdisj]
    exact le_aInvariant_of_nontrivial hI (hpiece a F hcard hdisj hchain)

end TakayamaFormulaAInvariant

/-! ### 3. Degree-zero specialization (`i = 0`) -/

section DegreeZero

open MvPolynomial

variable {V : Type} [Fintype V] [LinearOrder V] {K : Type u} [Field K]

/-- Characterization of `aInvariant hI 0` as the supremum of total degrees of `0`-th critical
exponents of `I`. -/
theorem aInvariant_zero_eq_sSup_critical {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    aInvariant hI 0 = sSup {d : WithBot ℤ | ∃ a : V →₀ ℕ,
      ((a.sum (fun _ k ↦ k) : ℤ) : WithBot ℤ) = d ∧ IsZeroCriticalExponent I a} := by
  rw [aInvariant_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, nontrivial_takayamaGradedPiece_zero_iff hI]
  constructor
  · rintro ⟨b, rfl, hb, hcrit⟩
    refine ⟨intPosPart b, ?_, hcrit⟩
    congr 1
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun v _ ↦ intPosPart_of_nonneg (hb v)
  · rintro ⟨a, rfl, hcrit⟩
    have hint : intPosPart (fun v ↦ (a v : ℤ)) = a := by
      ext v; rw [intPosPart_apply]; simp
    refine ⟨fun v ↦ (a v : ℤ), ?_, fun v ↦ Int.natCast_nonneg _, ?_⟩
    · congr 1
      rw [Finsupp.sum_fintype a _ (fun _ ↦ rfl)]
    · rwa [hint]

/-- `aInvariant hI 0 = ⊥` if and only if `I` admits no `0`-th critical exponents. -/
theorem aInvariant_zero_eq_bot_iff {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    aInvariant hI 0 = ⊥ ↔ ∀ a : V →₀ ℕ, ¬ IsZeroCriticalExponent I a := by
  rw [aInvariant_eq_bot_iff_forall hI 0]
  simp_rw [nontrivial_takayamaGradedPiece_zero_iff hI]
  constructor
  · intro h a ha
    have hint : intPosPart (fun v ↦ (a v : ℤ)) = a := by
      ext v; rw [intPosPart_apply]; simp
    exact h (fun v ↦ (a v : ℤ)) ⟨fun v ↦ Int.natCast_nonneg _, by rwa [hint]⟩
  · rintro h b ⟨_, hcrit⟩
    exact h (intPosPart b) hcrit

/-- `aInvariant hI 0 ≠ ⊥` if and only if `I` admits at least one `0`-th critical exponent. -/
theorem aInvariant_zero_ne_bot_iff {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    aInvariant hI 0 ≠ ⊥ ↔ ∃ a : V →₀ ℕ, IsZeroCriticalExponent I a := by
  rw [ne_eq, aInvariant_zero_eq_bot_iff hI]
  push Not
  exact Iff.rfl

/-- `aInvariant hI 0 = ⊥` if and only if `0 < (idealOfVars V K).depth (S ⧸ I)`. -/
theorem aInvariant_zero_eq_bot_iff_zero_lt_depth {I : Ideal (MvPolynomial V K)}
    (hI : IsMonomialIdeal I) :
    aInvariant hI 0 = ⊥ ↔
      (0 : ℕ∞) < (idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) := by
  have : IsNoetherianRing (MvPolynomial V K) :=
    MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  have hne : (0 : ℕ∞) < (idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) ↔
      (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) ≠ 0 :=
    pos_iff_ne_zero
  rw [hne, ne_eq, ← Nat.cast_zero (R := ℕ∞), Ideal.depth_eq_natCast_iff_localCohomology,
    not_and_or, ← aInvariant_ne_bot_iff hI 0]
  simp

/-- `aInvariant hI 0 ≠ ⊥` if and only if `(idealOfVars V K).depth (S ⧸ I) = 0`. -/
theorem aInvariant_zero_ne_bot_iff_depth_eq_zero {I : Ideal (MvPolynomial V K)}
    (hI : IsMonomialIdeal I) :
    aInvariant hI 0 ≠ ⊥ ↔
      (idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) = 0 := by
  rw [ne_eq, aInvariant_zero_eq_bot_iff_zero_lt_depth hI, pos_iff_ne_zero, not_not]

end DegreeZero

end localCohomology

/-! ### 4. Universe-polymorphic `powerTorsion` and `depth = 0` bridge -/

namespace MvPolynomial

section PolyDepthZero

private lemma idealOfVars_pow_le_span {V : Type w} {K : Type u} [CommRing K] (N : ℕ) :
    (idealOfVars V K) ^ N ≤
      Ideal.span ((fun m : V →₀ ℕ ↦ monomial m (1 : K)) ''
        {m : V →₀ ℕ | N ≤ m.sum (fun _ k ↦ k)}) := by
  induction N with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, by simp⟩
  | succ N ih =>
    rw [pow_succ, ← span_range_X_eq_idealOfVars, Ideal.mul_le]
    intro r hr s hs
    refine Submodule.span_induction (fun _ hm ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact Ideal.add_mem _ ha hb)
      (fun c _ _ ha ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c ha) (ih hr)
    rcases hm with ⟨m, hmN, rfl⟩
    refine Submodule.span_induction (fun _ hv ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact Ideal.add_mem _ ha hb)
      (fun c _ _ ha ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ c ha) hs
    rcases hv with ⟨v, rfl⟩
    refine Ideal.subset_span ⟨m + Finsupp.single v 1, ?_, ?_⟩
    · change N + 1 ≤ (m + Finsupp.single v 1).sum (fun _ k ↦ k)
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      have : N ≤ m.sum (fun _ k ↦ k) := hmN
      omega
    · dsimp only
      rw [show (X v : MvPolynomial V K) = monomial (Finsupp.single v 1) (1 : K) from rfl,
        monomial_mul_monomial, mul_one]

/-- For any finite vertex type `V : Type w` and reduced nontrivial commutative ring `K : Type u`,
`(idealOfVars V K).powerTorsion (S ⧸ I)` is nontrivial if and only if `I` admits a `0`-th critical
exponent. -/
theorem nontrivial_powerTorsion_idealOfVars_quotient_iff {V : Type w} [Finite V]
    {K : Type u} [CommRing K] [IsReduced K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    Nontrivial ((idealOfVars V K).powerTorsion (MvPolynomial V K ⧸ I)) ↔
      ∃ a : V →₀ ℕ, IsZeroCriticalExponent I a := by
  rw [nontrivial_iff_exists_ne 0]
  constructor
  · rintro ⟨⟨x, hx⟩, hne0⟩
    have hx0 : x ≠ 0 := fun h ↦ hne0 (Subtype.ext h)
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hpI : p ∉ I := fun hp ↦ hx0 (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
    have hex : ∃ a ∈ p.support, monomial a (1 : K) ∉ I := by
      by_contra hnone
      push Not at hnone
      exact hpI (hI.mem_iff.mpr hnone)
    obtain ⟨a, ha_supp, hna⟩ := hex
    rw [Ideal.mem_powerTorsion_iff] at hx
    obtain ⟨k, hk⟩ := hx
    refine ⟨a, (isZeroCriticalExponent_iff hI).mpr ⟨hna, fun v ↦ ⟨k, ?_⟩⟩⟩
    have hXv : (X v : MvPolynomial V K) ^ k ∈ (idealOfVars V K) ^ k :=
      Ideal.pow_mem_pow (span_range_X_eq_idealOfVars V K ▸ Ideal.subset_span ⟨v, rfl⟩) k
    have hmem : (X v : MvPolynomial V K) ^ k * p ∈ I := by
      have h0 := hk ((X v : MvPolynomial V K) ^ k) hXv
      rw [Algebra.smul_def] at h0
      change Ideal.Quotient.mk I ((X v : MvPolynomial V K) ^ k) * Ideal.Quotient.mk I p = 0 at h0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h0
      exact h0
    have hcoeff : ((X v : MvPolynomial V K) ^ k * p).coeff (Finsupp.single v k + a) ≠ 0 := by
      rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
      exact Finsupp.mem_support_iff.mp ha_supp
    rw [add_comm]
    exact isMonomialIdeal_iff.mp hI hmem _ (Finsupp.mem_support_iff.mpr hcoeff)
  · rintro ⟨a, hcrit⟩
    obtain ⟨hna, hall⟩ := (isZeroCriticalExponent_iff hI).mp hcrit
    refine ⟨⟨Ideal.Quotient.mk I (monomial a (1 : K)), ?_⟩, fun h ↦ ?_⟩
    · rw [Ideal.mem_powerTorsion_iff]
      by_cases hne : Nonempty V
      · choose f hf using hall
        have : Fintype V := Fintype.ofFinite V
        let N : ℕ := ∑ v : V, f v
        refine ⟨N, fun r hr ↦ ?_⟩
        rw [Algebra.smul_def]
        change Ideal.Quotient.mk I r * Ideal.Quotient.mk I (monomial a (1 : K)) = 0
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        refine Submodule.span_induction (fun _ hm ↦ ?_) (by simp)
          (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact Ideal.add_mem _ h1 h2)
          (fun d _ _ h1 ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ d h1)
          (idealOfVars_pow_le_span N hr)
        rcases hm with ⟨m, hmN, rfl⟩
        rw [monomial_mul_monomial, mul_one, add_comm]
        have hex : ∃ v : V, f v ≤ m v := by
          by_contra hlt
          push Not at hlt
          have hsum_lt : m.sum (fun _ s ↦ s) < N := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ hlt v
          change N ≤ m.sum (fun _ s ↦ s) at hmN
          omega
        obtain ⟨v, hv⟩ := hex
        refine monomial_one_mem_of_le (fun w ↦ ?_) (hf v)
        by_cases hwv : w = v
        · subst hwv; simp only [add_apply, Finsupp.single_eq_same]; omega
        · simp only [add_apply, Finsupp.single_eq_of_ne hwv, add_zero]
          exact Nat.le_add_right _ _
      · have hempty : IsEmpty V := not_nonempty_iff.mp hne
        have hid : idealOfVars V K = ⊥ := by
          rw [← span_range_X_eq_idealOfVars, Set.range_eq_empty, Ideal.span_empty]
        refine ⟨1, fun r hr ↦ ?_⟩
        rw [hid, pow_one, Ideal.mem_bot] at hr
        subst hr
        exact zero_smul _ _
    · exact hna (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h))

/-- Universe-polymorphic characterization of nonvanishing zeroth local cohomology
`H^0_{\mathfrak{m}}(S / I) ≠ 0` via `0`-th critical exponents. -/
theorem nontrivial_localCohomology_zero_idealOfVars_quotient_iff {V : Type w} [Finite V]
    {K : Type u} [CommRing K] [IsReduced K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    Nontrivial ((localCohomology (idealOfVars V K) 0).obj
      (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I))) ↔
      ∃ a : V →₀ ℕ, IsZeroCriticalExponent I a :=
  (localCohomology.zeroObjLinearEquiv (idealOfVars V K)
    (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I))).toEquiv.nontrivial_congr.trans
    (nontrivial_powerTorsion_idealOfVars_quotient_iff hI)

/-- Universe-polymorphic characterization of `depth_{\mathfrak{m}}(S / I) = 0` via `0`-th critical
exponents for any finite `V : Type w` and Noetherian reduced nontrivial `K : Type u`. -/
theorem idealOfVars_depth_quotient_eq_zero_iff {V : Type w} [Finite V]
    {K : Type u} [CommRing K] [IsNoetherianRing K] [IsReduced K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) = 0 ↔
      ∃ a : V →₀ ℕ, IsZeroCriticalExponent I a := by
  have : IsNoetherianRing (MvPolynomial V K) :=
    MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  rw [← Nat.cast_zero, Ideal.depth_eq_natCast_iff_localCohomology,
    nontrivial_localCohomology_zero_idealOfVars_quotient_iff hI]
  simp

/-- Universe-polymorphic characterization of `0 < depth_{\mathfrak{m}}(S / I)` via the absence of
`0`-th critical exponents. -/
theorem zero_lt_idealOfVars_depth_quotient_iff {V : Type w} [Finite V]
    {K : Type u} [CommRing K] [IsNoetherianRing K] [IsReduced K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    (0 : ℕ∞) < (idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) ↔
      ∀ a : V →₀ ℕ, ¬ IsZeroCriticalExponent I a := by
  rw [pos_iff_ne_zero, ne_eq, idealOfVars_depth_quotient_eq_zero_iff hI, not_exists]

end PolyDepthZero

/-! ### 5. Concrete witnesses on `Fin 1` and `Fin 2` -/

section Witnesses

private lemma mem_span_monomial_singleton_iff {V K : Type*} [CommRing K] [Nontrivial K]
    {m a : V →₀ ℕ} :
    monomial a (1 : K) ∈ Ideal.span {monomial m (1 : K)} ↔ m ≤ a := by
  have hsp : Ideal.span {monomial m (1 : K)} =
      Ideal.span ((fun s : V →₀ ℕ ↦ monomial s (1 : K)) '' {m}) := by
    rw [Set.image_singleton]
  rw [hsp, mem_ideal_span_monomial_image]
  have ha_mem : a ∈ (monomial a (1 : K)).support := by
    classical rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self a
  refine ⟨fun h ↦ ?_, fun hma s hs ↦ ?_⟩
  · obtain ⟨s, hs, hle⟩ := h a ha_mem
    rwa [Set.mem_singleton_iff.mp hs] at hle
  · have hsa : s = a := by
      classical
      rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hs
      exact hs
    exact ⟨m, rfl, hsa ▸ hma⟩

private lemma isZeroCriticalExponent_span_X_zero_sq_iff (a : Fin 1 →₀ ℕ) :
    IsZeroCriticalExponent
      (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2}) a ↔ a 0 ≤ 1 := by
  have hsp : Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2} =
      Ideal.span ((fun s : Fin 1 →₀ ℕ ↦ monomial s (1 : ℚ)) '' {Finsupp.single 0 2}) := by
    rw [Set.image_singleton, X_pow_eq_monomial]
  have hI : IsMonomialIdeal (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2}) :=
    hsp ▸ isMonomialIdeal_span_monomial_image _
  rw [isZeroCriticalExponent_iff hI]
  have hmem_iff : ∀ b : Fin 1 →₀ ℕ,
      monomial b (1 : ℚ) ∈ Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2} ↔
        2 ≤ b 0 := fun b ↦ by
    rw [X_pow_eq_monomial, mem_span_monomial_singleton_iff]
    refine ⟨fun hle ↦ by simpa using hle 0, fun h2 v ↦ ?_⟩
    fin_cases v
    simpa using h2
  simp_rw [hmem_iff]
  constructor
  · rintro ⟨hna, _⟩; omega
  · intro ha
    refine ⟨by omega, fun v ↦ ⟨2, ?_⟩⟩
    fin_cases v
    simp only [add_apply, Finsupp.single_apply]
    norm_num

/-- Concrete `a_0`-invariant witness on `Fin 1`: for `I = (x_0^2) ⊆ ℚ[x_0]`,
`a_0(ℚ[x_0] / (x_0^2)) = 1`. -/
theorem aInvariant_zero_span_fin_one_sq :
    localCohomology.aInvariant
      (show IsMonomialIdeal (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2}) from by
        rw [show Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2} =
          Ideal.span ((fun s ↦ monomial s (1 : ℚ)) '' {Finsupp.single 0 2}) by
            rw [Set.image_singleton, X_pow_eq_monomial]]
        exact isMonomialIdeal_span_monomial_image _) 0 = (1 : WithBot ℤ) := by
  have hI : IsMonomialIdeal (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2}) := by
    rw [show Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2} =
      Ideal.span ((fun s ↦ monomial s (1 : ℚ)) '' {Finsupp.single 0 2}) by
        rw [Set.image_singleton, X_pow_eq_monomial]]
    exact isMonomialIdeal_span_monomial_image _
  rw [localCohomology.aInvariant_zero_eq_sSup_critical hI]
  refine le_antisymm (csSup_le' ?_) (le_csSup ?_ ⟨Finsupp.single 0 1, ?_, ?_⟩)
  · rintro _ ⟨a, rfl, ha⟩
    have ha1 := (isZeroCriticalExponent_span_X_zero_sq_iff a).mp ha
    simp only [← WithBot.coe_one, WithBot.coe_le_coe]
    rw [Finsupp.sum_fintype a _ (fun _ ↦ rfl), Fin.sum_univ_one]
    exact Nat.cast_le.mpr ha1
  · refine ⟨(1 : WithBot ℤ), ?_⟩
    rintro _ ⟨a, rfl, ha⟩
    have ha1 := (isZeroCriticalExponent_span_X_zero_sq_iff a).mp ha
    simp only [← WithBot.coe_one, WithBot.coe_le_coe]
    rw [Finsupp.sum_fintype a _ (fun _ ↦ rfl), Fin.sum_univ_one]
    exact Nat.cast_le.mpr ha1
  · simp [Finsupp.sum_single_index]
  · exact (isZeroCriticalExponent_span_X_zero_sq_iff _).mpr (by simp)

/-- Depth-zero witness on `Fin 1`: `(idealOfVars (Fin 1) ℚ).depth (ℚ[x_0] / (x_0^2)) = 0`. -/
theorem idealOfVars_depth_quotient_span_fin_one_sq :
    (idealOfVars (Fin 1) ℚ).depth
      (ModuleCat.of (MvPolynomial (Fin 1) ℚ)
        (MvPolynomial (Fin 1) ℚ ⧸
          Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2})) = 0 := by
  have hI : IsMonomialIdeal (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2}) := by
    rw [show Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2} =
      Ideal.span ((fun s ↦ monomial s (1 : ℚ)) '' {Finsupp.single 0 2}) by
        rw [Set.image_singleton, X_pow_eq_monomial]]
    exact isMonomialIdeal_span_monomial_image _
  exact (idealOfVars_depth_quotient_eq_zero_iff hI).mpr
    ⟨Finsupp.single 0 1, (isZeroCriticalExponent_span_X_zero_sq_iff _).mpr (by simp)⟩

/-- Higher-cohomology witness via Takayama's formula: for the zero ideal `⊥ ⊆ ℚ[x_0]`,
`a_1(ℚ[x_0]) = -1`. -/
theorem aInvariant_one_bot_fin_one :
    localCohomology.aInvariant (I := (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)))
      isMonomialIdeal_bot 1 = ((-1 : ℤ) : WithBot ℤ) := by
  rw [localCohomology.aInvariant_eq_sSup_takayama_formula isMonomialIdeal_bot 1]
  have hdeg_bot : ∀ a : Fin 1 →₀ ℕ,
      degreeComplex (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) a = ⊤ := fun a ↦ by
    ext F
    rw [SetLike.mem_coe, mem_degreeComplex_iff]
    refine iff_of_true (fun m hm ↦ ?_) trivial
    have hmem : monomial m (1 : ℚ) ∈ (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) := hm.prop
    rw [Ideal.mem_bot] at hmem
    simp [one_ne_zero] at hmem
  have honly : ∀ (a : Fin 1 →₀ ℕ) (F : Finset (Fin 1)),
      F.card ≤ 1 → Disjoint (F : Set (Fin 1)) (a.support : Set (Fin 1)) →
      Nontrivial (((degreeComplex (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) a).link
        (F : Set (Fin 1))).AugChainHomology ℚ (1 - F.card)) →
      F = Finset.univ ∧ a = 0 := by
    intro a F _ hdisj hnt
    have hFne : F ≠ ∅ := by
      rintro rfl
      simp only [Finset.coe_empty, LowerSet.link_empty, hdeg_bot, Finset.card_empty,
        Nat.sub_zero] at hnt
      have hsub := LowerSet.subsingleton_augChainHomology_of_coneApex (V := Fin 1)
        (Δ := (⊤ : LowerSet (Set (Fin 1)))) (v := 0) (fun _ _ ↦ trivial) ℚ 1
      exact not_nontrivial_iff_subsingleton.mpr hsub hnt
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hFne
    have hFuniv : F = Finset.univ := Finset.eq_univ_iff_forall.mpr fun y ↦ by
      fin_cases x; fin_cases y; exact hx
    refine ⟨hFuniv, Finsupp.ext fun v ↦ ?_⟩
    exact Finsupp.notMem_support_iff.mp
      (Set.disjoint_left.mp hdisj (hFuniv ▸ Finset.mem_univ v))
  have htop_link :
      (((⊤ : LowerSet (Set (Fin 1))).link (Finset.univ : Finset (Fin 1)) : Set (Set (Fin 1)))) =
        {∅} := by
    ext G
    rw [SetLike.mem_coe, LowerSet.mem_link_iff, Finset.coe_univ, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdisj, _⟩
      exact Set.eq_empty_of_forall_notMem fun x hx ↦
        Set.disjoint_left.mp hdisj hx (Set.mem_univ x)
    · rintro rfl
      exact ⟨by simp, trivial⟩
  refine le_antisymm (csSup_le' ?_) (le_csSup ?_ ⟨0, Finset.univ, by simp, by simp, ?_, ?_, ?_⟩)
  · rintro _ ⟨a, F, hcard, hdisj, _, hnt, rfl⟩
    obtain ⟨rfl, rfl⟩ := honly a F hcard hdisj hnt
    simp
  · refine ⟨((-1 : ℤ) : WithBot ℤ), ?_⟩
    rintro _ ⟨a, F, hcard, hdisj, _, hnt, rfl⟩
    obtain ⟨rfl, rfl⟩ := honly a F hcard hdisj hnt
    simp
  · rw [hdeg_bot]; trivial
  · rw [hdeg_bot, Finset.card_univ, Fintype.card_fin, Nat.sub_self,
      LowerSet.nontrivial_augChainHomology_zero_iff]
    exact htop_link
  · simp

/-- Sharpness witness on `Fin 2`: for the edge ideal `I = (x_0 x_1) ⊆ ℚ[x_0, x_1]`, `I` has no
`0`-th critical exponents, so `a_0(ℚ[x_0, x_1] / (x_0 x_1)) = ⊥` and `depth > 0`. -/
theorem aInvariant_zero_span_fin_two_mul :
    localCohomology.aInvariant
      (show IsMonomialIdeal (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1}) from by
        rw [show Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1} =
          Ideal.span ((fun s ↦ monomial s (1 : ℚ)) ''
            {Finsupp.single 0 1 + Finsupp.single 1 1}) by
            rw [Set.image_singleton,
              show (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
                monomial (Finsupp.single 0 1) (1 : ℚ) from rfl,
              show (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
                monomial (Finsupp.single 1 1) (1 : ℚ) from rfl,
              monomial_mul_monomial, mul_one]]
        exact isMonomialIdeal_span_monomial_image _) 0 = ⊥ := by
  have hspan_eq : Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1} =
      Ideal.span {monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ)} := by
    rw [show (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
        monomial (Finsupp.single 0 1) (1 : ℚ) from rfl,
      show (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
        monomial (Finsupp.single 1 1) (1 : ℚ) from rfl,
      monomial_mul_monomial, mul_one]
  have hI : IsMonomialIdeal (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1}) := by
    rw [hspan_eq, show ({monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ)} :
      Set (MvPolynomial (Fin 2) ℚ)) =
        (fun s ↦ monomial s (1 : ℚ)) '' {Finsupp.single 0 1 + Finsupp.single 1 1} by simp]
    exact isMonomialIdeal_span_monomial_image _
  rw [localCohomology.aInvariant_zero_eq_bot_iff hI]
  intro a ha
  have hmem_iff : ∀ b : Fin 2 →₀ ℕ,
      monomial b (1 : ℚ) ∈ Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1} ↔
        1 ≤ b 0 ∧ 1 ≤ b 1 := fun b ↦ by
    rw [hspan_eq, mem_span_monomial_singleton_iff]
    refine ⟨fun hle ↦ ⟨by simpa using hle 0, by simpa using hle 1⟩, fun ⟨h0, h1⟩ v ↦ ?_⟩
    fin_cases v <;> simpa using ‹_›
  obtain ⟨hna, hall⟩ := (isZeroCriticalExponent_iff hI).mp ha
  rw [hmem_iff] at hna
  by_cases ha0 : a 0 = 0
  · obtain ⟨k, hk⟩ := hall 1
    have h0 := ((hmem_iff (a + Finsupp.single 1 k)).mp hk).1
    have hsingle : (Finsupp.single (1 : Fin 2) k) 0 = 0 := by simp
    simp only [add_apply, hsingle] at h0
    omega
  · have ha1 : a 1 = 0 := by omega
    obtain ⟨k, hk⟩ := hall 0
    have h1 := ((hmem_iff (a + Finsupp.single 0 k)).mp hk).2
    have hsingle : (Finsupp.single (0 : Fin 2) k) 1 = 0 := by simp
    simp only [add_apply, hsingle] at h1
    omega

/-- Positive-depth witness on `Fin 2`:
`0 < (idealOfVars (Fin 2) ℚ).depth (ℚ[x_0, x_1] / (x_0 x_1))`. -/
theorem zero_lt_idealOfVars_depth_quotient_span_fin_two_mul :
    (0 : ℕ∞) < (idealOfVars (Fin 2) ℚ).depth
      (ModuleCat.of (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ ⧸
          Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1})) := by
  have hI : IsMonomialIdeal (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1}) := by
    rw [show Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1} =
      Ideal.span ((fun s ↦ monomial s (1 : ℚ)) ''
        {Finsupp.single 0 1 + Finsupp.single 1 1}) by
        rw [Set.image_singleton,
          show (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
            monomial (Finsupp.single 0 1) (1 : ℚ) from rfl,
          show (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
            monomial (Finsupp.single 1 1) (1 : ℚ) from rfl,
          monomial_mul_monomial, mul_one]]
    exact isMonomialIdeal_span_monomial_image _
  rw [← localCohomology.aInvariant_zero_eq_bot_iff_zero_lt_depth hI]
  exact aInvariant_zero_span_fin_two_mul

end Witnesses

end MvPolynomial
