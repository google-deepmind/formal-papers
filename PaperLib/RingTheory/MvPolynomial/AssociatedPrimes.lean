module

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finsupp.Lex

/-!
# Coordinate Exponent Bounds, Monomial Associated Primes, and Monomial Colon Criteria

For a multivariate polynomial semiring `MvPolynomial V R` over a finite variable set `V`, Dickson's
finite minimal monomial basis `MvPolynomial.minimalMonomialFinset I` equips every ideal `I` with its
coordinatewise minimal-generator degree `MvPolynomial.iDegree I v` (`\rho_v(I)`). Powers `J ^ t` of
any squarefree monomial ideal `J` have minimal-generator coordinate exponents bounded by `t`.

Over a field `k` and a finite variable set `V`, combining support-card minimization of colon
witnesses with lexicographic leading-monomial elimination proves Herzog–Hibi's theorem on
associated primes of monomial ideals (Corollary 1.3.10): every associated prime `P` of
`MvPolynomial V k ⧸ I` (equivalently, `P ∈ I.associatedPrimes`) is a monomial prime ideal equal to
`coordVarIdeal k {v : V | X v ∈ P}` and realized as a monomial colon `I.colon {monomial α 1} = P`.
Furthermore, any monomial colon `I.colon {monomial α 1} = coordVarIdeal k T` automatically satisfies
`∀ v ∈ T, α v < iDegree I v`, yielding the sharp degree-bounded monomial colon criterion for
`coordVarIdeal k T ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I)` together with its
specializations to `idealOfVars V k`, powers `J ^ t` of squarefree monomial ideals, and squarefree
monomial colons of `J ^ 2`.

## Main declarations

- `MvPolynomial.iDegree`, `MvPolynomial.iDegree_def`, `MvPolynomial.iDegree_bot`,
  `MvPolynomial.iDegree_top`, `MvPolynomial.le_iDegree_of_mem_minimalMonomialExponents`,
  `MvPolynomial.exists_mem_minimalMonomialExponents_iDegree_eq`: coordinatewise minimal-generator
  degree and boundary/attainment properties.
- `MvPolynomial.IsSquarefreeMonomialIdeal.le_one_of_mem_minimalMonomialExponents`,
  `MvPolynomial.IsMonomialIdeal.mem_monomialUpperSet_pow_iff`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.le_of_mem_minimalMonomialExponents_pow`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.iDegree_pow_le`: exponent upper sets of powers and
  squarefree monomial power degree bounds.
- `MvPolynomial.IsMonomialIdeal.isMonomialIdeal_of_isAssociatedPrime`,
  `MvPolynomial.IsMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime`,
  `MvPolynomial.IsMonomialIdeal.exists_monomial_colon_eq_of_isAssociatedPrime`,
  `MvPolynomial.IsMonomialIdeal.isAssociatedPrime_iff_exists_monomial_colon`: Herzog–Hibi theorem on
  monomiality, coordinate-variable generation, and monomial colon realization of associated primes.
- `MvPolynomial.IsMonomialIdeal.lt_iDegree_of_colon_monomial_eq_coordVarIdeal`,
  `MvPolynomial.IsMonomialIdeal.isAssociatedPrime_coordVarIdeal_iff`,
  `MvPolynomial.IsMonomialIdeal.mem_associatedPrimes_coordVarIdeal_iff`,
  `MvPolynomial.IsMonomialIdeal.isAssociatedPrime_idealOfVars_iff`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.isAssociatedPrime_coordVarIdeal_pow_iff`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.mem_associatedPrimes_coordVarIdeal_pow_iff`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.isAssociatedPrime_idealOfVars_sq_iff`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.mem_associatedPrimes_idealOfVars_sq_iff`: coordinate
  degree colon criterion and squarefree-power specializations.
- `MvPolynomial.assocPrimeWitnessIdeal_colon_X_zero`,
  `MvPolynomial.idealOfVars_mem_associatedPrimes_embIdeal_with_iDegree`,
  `MvPolynomial.span_two_mem_associatedPrimes_span_two_mul_X_int`: concrete positive witness in
  `ℚ[X_0, X_1]` and non-field sharpness witness in `ℤ[X]`.

## References

* Ha Thi Thu Hien, Thanh Vu, *Associated primes of the second power of closed neighborhood
  ideals of graphs*, arXiv:2507.08777 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Coordinatewise minimal-generator degree `iDegree` -/

section IDegree
variable {V R : Type*} [CommSemiring R]

section FiniteVars
variable [Finite V]

/-- Coordinatewise minimal-generator degree `\rho_v(I)` of an ideal `I : Ideal (MvPolynomial V R)`
at variable `v : V`, defined as the supremum of `α v` over `α ∈ minimalMonomialFinset I`
(with `0` when `minimalMonomialFinset I` is empty). -/
noncomputable def iDegree (I : Ideal (MvPolynomial V R)) (v : V) : ℕ := by
  classical
  exact (minimalMonomialFinset I).sup fun α ↦ α v

/-- Definitional unfolding of `MvPolynomial.iDegree`. -/
lemma iDegree_def (I : Ideal (MvPolynomial V R)) (v : V) :
    iDegree I v = (minimalMonomialFinset I).sup fun α ↦ α v := rfl

/-- Every minimal monomial exponent `α ∈ minimalMonomialExponents I` satisfies
`α v ≤ iDegree I v`. -/
theorem le_iDegree_of_mem_minimalMonomialExponents {I : Ideal (MvPolynomial V R)} {α : V →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents I) (v : V) : α v ≤ iDegree I v :=
  Finset.le_sup (f := fun β : V →₀ ℕ ↦ β v) (mem_minimalMonomialFinset_iff.mpr hα)

/-- For every nonzero monomial ideal `I ≠ ⊥` and variable `v : V`, some
`α ∈ minimalMonomialExponents I` attains `α v = iDegree I v`. -/
theorem exists_mem_minimalMonomialExponents_iDegree_eq {I : Ideal (MvPolynomial V R)}
    (hI : IsMonomialIdeal I) (hne : I ≠ ⊥) (v : V) :
    ∃ α ∈ minimalMonomialExponents I, α v = iDegree I v := by
  have hne_fin : (minimalMonomialFinset I).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hne
    rw [hI.eq_span_minimalMonomialFinset, hemp, Finset.coe_empty, Set.image_empty, Ideal.span_empty]
  obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup (minimalMonomialFinset I) hne_fin (fun β ↦ β v)
  exact ⟨α, mem_minimalMonomialFinset_iff.mp hα, hmax.symm⟩

/-- The `v`-degree of the unit ideal `⊤` is `0`. -/
@[simp, grind =] theorem iDegree_top (v : V) :
    iDegree (⊤ : Ideal (MvPolynomial V R)) v = 0 := by
  rw [iDegree_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun α hα ↦ ?_)
  have h0 : (0 : V →₀ ℕ) ∈ monomialUpperSet (⊤ : Ideal (MvPolynomial V R)) :=
    mem_monomialUpperSet_iff.mpr Submodule.mem_top
  have heq : α = 0 := ((mem_minimalMonomialFinset_iff.mp hα).eq_of_le h0 bot_le).symm
  simp [heq]

section Nontrivial
variable [Nontrivial R]

/-- Over `[Nontrivial R]`, the `v`-degree of the zero ideal `⊥` is `0`. -/
@[simp, grind =] theorem iDegree_bot (v : V) :
    iDegree (⊥ : Ideal (MvPolynomial V R)) v = 0 := by
  rw [iDegree_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun α hα ↦ False.elim ?_)
  have hmem : α ∈ monomialUpperSet (⊥ : Ideal (MvPolynomial V R)) :=
    (mem_minimalMonomialFinset_iff.mp hα).prop
  rw [monomialUpperSet_bot] at hmem
  exact UpperSet.notMem_top hmem

end Nontrivial
end FiniteVars

/-! ### 2. Squarefree monomial power degree bounds -/

section SquarefreePowerBounds
variable [Nontrivial R]

/-- Every minimal monomial exponent of a squarefree monomial ideal has all coordinates `≤ 1`. -/
theorem IsSquarefreeMonomialIdeal.le_one_of_mem_minimalMonomialExponents
    {J : Ideal (MvPolynomial V R)} (hJ : IsSquarefreeMonomialIdeal J) {α : V →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents J) (v : V) : α v ≤ 1 := by
  classical
  obtain ⟨s, rfl⟩ := isSquarefreeMonomialIdeal_iff.mp hJ
  have hspan : Ideal.span ((squarefreeMonomial R) '' s) =
      Ideal.span ((fun β : V →₀ ℕ ↦ monomial β (1 : R)) ''
        ((fun S : Finset V ↦ S.sum fun i ↦ Finsupp.single i 1) '' s)) := by
    congr 1; ext p; simp [Set.mem_image, squarefreeMonomial_eq_monomial]
  obtain ⟨S, _, rfl⟩ :=
    IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hspan hα
  have hsum : (∑ i ∈ S, Finsupp.single i (1 : ℕ)) v =
      ∑ i ∈ S, (Finsupp.single i 1 : V →₀ ℕ) v :=
    map_sum (FunLike.evalLinearMap ℕ (V →₀ ℕ) v) _ S
  rw [hsum]
  by_cases hv : v ∈ S
  · rw [Finset.sum_eq_single v (fun _ _ hjv ↦ Finsupp.single_eq_of_ne hjv.symm)
      (fun hnot ↦ False.elim (hnot hv)), Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero fun _ hj ↦ Finsupp.single_eq_of_ne (fun hvj : v = _ ↦ hv (hvj ▸ hj))]
    exact Nat.zero_le 1

/-- Over `[Nontrivial R]`, `δ ∈ monomialUpperSet (I ^ t)` for a monomial ideal `I` iff `δ`
dominates a `Fin t`-indexed sum of exponents in `monomialUpperSet I`. -/
theorem IsMonomialIdeal.mem_monomialUpperSet_pow_iff {I : Ideal (MvPolynomial V R)}
    (hI : IsMonomialIdeal I) {t : ℕ} {δ : V →₀ ℕ} :
    δ ∈ monomialUpperSet (I ^ t) ↔
      ∃ f : Fin t → (V →₀ ℕ), (∀ j, f j ∈ monomialUpperSet I) ∧ ∑ j, f j ≤ δ := by
  induction t generalizing δ with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, monomialUpperSet_top]
    exact ⟨fun _ ↦ ⟨Fin.elim0, fun j ↦ j.elim0, by simp⟩, fun _ ↦ UpperSet.mem_bot⟩
  | succ t ih =>
    rw [pow_succ, (hI.pow t).mem_monomialUpperSet_mul_iff hI]
    constructor
    · rintro ⟨α, hα, β, hβ, hle⟩
      obtain ⟨g, hg, hgle⟩ := ih.mp hα
      refine ⟨Fin.snoc g β, fun j ↦ ?_, ?_⟩
      · refine Fin.lastCases (by simpa using hβ) (fun i ↦ ?_) j
        simpa using hg i
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact (add_le_add_left hgle β).trans hle
    · rintro ⟨f, hf, hfle⟩
      refine ⟨∑ i : Fin t, f i.castSucc, ih.mpr ⟨fun i ↦ f i.castSucc, fun i ↦ hf i.castSucc,
        le_rfl⟩, f (Fin.last t), hf (Fin.last t), ?_⟩
      rwa [← Fin.sum_univ_castSucc]

/-- Every minimal monomial exponent of the `t`-th power `J ^ t` of a squarefree monomial ideal `J`
has all coordinates `≤ t`. -/
theorem IsSquarefreeMonomialIdeal.le_of_mem_minimalMonomialExponents_pow
    {J : Ideal (MvPolynomial V R)} (hJ : IsSquarefreeMonomialIdeal J) {t : ℕ} {α : V →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents (J ^ t)) (v : V) : α v ≤ t := by
  obtain ⟨f, hf, hfle⟩ := (hJ.isMonomialIdeal.mem_monomialUpperSet_pow_iff).mp hα.prop
  have hex (j : Fin t) : ∃ γ ∈ minimalMonomialExponents J, γ ≤ f j :=
    exists_minimalMonomialExponents_le (hf j)
  choose g hg_min hg_le using hex
  have hg_sum_mem : (∑ j, g j) ∈ monomialUpperSet (J ^ t) :=
    (hJ.isMonomialIdeal.mem_monomialUpperSet_pow_iff).mpr
      ⟨g, fun j ↦ (hg_min j).prop, le_rfl⟩
  have hg_sum_le : ∑ j, g j ≤ α :=
    (Finset.sum_le_sum fun j _ ↦ hg_le j).trans hfle
  have heq : α = ∑ j, g j := (hα.eq_of_le hg_sum_mem hg_sum_le).symm
  have happ : (∑ j, g j) v = ∑ j, g j v :=
    map_sum (FunLike.evalLinearMap ℕ (V →₀ ℕ) v) g Finset.univ
  rw [heq, happ]
  exact (Finset.sum_le_sum fun j _ ↦ hJ.le_one_of_mem_minimalMonomialExponents (hg_min j) v).trans
    (by simp)

/-- Over `[Finite V] [Nontrivial R]`, the `v`-degree of `J ^ t` for a squarefree monomial ideal `J`
is at most `t`. -/
theorem IsSquarefreeMonomialIdeal.iDegree_pow_le [Finite V] {J : Ideal (MvPolynomial V R)}
    (hJ : IsSquarefreeMonomialIdeal J) (t : ℕ) (v : V) : iDegree (J ^ t) v ≤ t := by
  rw [iDegree_def]
  exact Finset.sup_le fun α hα ↦
    hJ.le_of_mem_minimalMonomialExponents_pow (mem_minimalMonomialFinset_iff.mp hα) v

end SquarefreePowerBounds
end IDegree

/-! ### 3. Herzog–Hibi theorem on associated primes of monomial ideals -/

section HerzogHibi
open scoped Pointwise
variable {V k : Type*} [Field k]

private noncomputable def filterNotMem {σ : Type*} (I : Ideal (MvPolynomial σ k))
    (f : MvPolynomial σ k) : MvPolynomial σ k := by
  classical
  exact ∑ m ∈ f.support with monomial m (1 : k) ∉ I, monomial m (f.coeff m)

private lemma sub_filterNotMem_mem {σ : Type*} (I : Ideal (MvPolynomial σ k))
    (f : MvPolynomial σ k) : f - filterNotMem I f ∈ I := by
  classical
  have hsplit : f = filterNotMem I f +
      ∑ m ∈ f.support with monomial m (1 : k) ∈ I, monomial m (f.coeff m) := by
    conv_lhs => rw [f.as_sum]
    rw [filterNotMem, add_comm, Finset.sum_filter_add_sum_filter_not]
  have hmem : (∑ m ∈ f.support with monomial m (1 : k) ∈ I, monomial m (f.coeff m)) ∈ I := by
    refine Ideal.sum_mem I fun m hm ↦ ?_
    have hm_eq : monomial m (f.coeff m) = C (f.coeff m) * monomial m (1 : k) := by
      rw [C_mul_monomial, mul_one]
    exact hm_eq ▸ I.mul_mem_left (C (f.coeff m)) (Finset.mem_filter.mp hm).2
  have hsub : f - filterNotMem I f =
      ∑ m ∈ f.support with monomial m (1 : k) ∈ I, monomial m (f.coeff m) :=
    sub_eq_of_eq_add' hsplit
  exact hsub ▸ hmem

private lemma coeff_filterNotMem {σ : Type*} (I : Ideal (MvPolynomial σ k))
    (f : MvPolynomial σ k) (m : σ →₀ ℕ) [Decidable (monomial m (1 : k) ∉ I)] :
    (filterNotMem I f).coeff m = if monomial m (1 : k) ∉ I then f.coeff m else 0 := by
  classical
  rw [filterNotMem, coeff_sum]
  by_cases hmI : monomial m (1 : k) ∉ I
  · rw [ite_eq_left hmI]
    by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d _ hdm; rw [coeff_monomial, ite_eq_right hdm.symm]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hm, hmI⟩))
    · rw [notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [coeff_monomial]
      exact ite_eq_right fun heq : m = d ↦ hm (heq.symm ▸ (Finset.mem_filter.mp hd).1)
  · rw [ite_eq_right hmI]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [coeff_monomial]
    exact ite_eq_right fun heq : m = d ↦ hmI (heq.symm ▸ (Finset.mem_filter.mp hd).2)

private lemma mem_support_filterNotMem_iff {σ : Type*} (I : Ideal (MvPolynomial σ k))
    (f : MvPolynomial σ k) (m : σ →₀ ℕ) :
    m ∈ (filterNotMem I f).support ↔ m ∈ f.support ∧ monomial m (1 : k) ∉ I := by
  classical
  rw [mem_support_iff, coeff_filterNotMem, mem_support_iff]
  by_cases hmI : monomial m (1 : k) ∉ I
  · rw [ite_eq_left hmI]; simp [hmI]
  · rw [ite_eq_right hmI]; simp [hmI]

private lemma colon_eq_of_sub_mem {R : Type*} [CommRing R] {I : Ideal R} {g g' : R}
    (hsub : g - g' ∈ I) : I.colon {g'} = I.colon {g} := by
  ext r
  simp only [Submodule.mem_colon_singleton, smul_eq_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : r * g = r * g' + r * (g - g') := by ring
    exact hmul ▸ I.add_mem h (I.mul_mem_left r hsub)
  · have hmul : r * g' = r * g - r * (g - g') := by ring
    exact hmul ▸ I.sub_mem h (I.mul_mem_left r hsub)

private lemma colon_mul_eq_of_isPrime {R : Type*} [CommRing R] {I P : Ideal R} (hP : P.IsPrime)
    {g x : R} (hg : I.colon {g} = P) (hx : x ∉ P) :
    I.colon {x * g} = P := by
  refine le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, ← mul_assoc] at hr
    have hrx : r * x ∈ P := hg ▸ Submodule.mem_colon_singleton.mpr hr
    exact (hP.mem_or_mem hrx).resolve_right hx
  · rw [Submodule.mem_colon_singleton, smul_eq_mul]
    have hrg : r * g ∈ I := Submodule.mem_colon_singleton.mp (hg ▸ hr)
    have hmul : r * (x * g) = x * (r * g) := by ring
    exact hmul ▸ I.mul_mem_left x hrg

private lemma colon_singleton_eq_top_of_mem {R : Type*} [CommSemiring R] {I : Ideal R} {a : R}
    (ha : a ∈ I) : I.colon ({a} : Set R) = ⊤ :=
  eq_top_iff.mpr fun r _ ↦ Submodule.mem_colon_singleton.mpr (I.mul_mem_left r ha)

private lemma isMonomialIdeal_prime_of_colon_fin {n : ℕ} {I P : Ideal (MvPolynomial (Fin n) k)}
    (hI : IsMonomialIdeal I) (hP : P.IsPrime)
    (hex : ∃ g : MvPolynomial (Fin n) k, I.colon {g} = P) :
    IsMonomialIdeal P := by
  classical
  have hmin_ex : ∃ m : ℕ, ∃ g : MvPolynomial (Fin n) k, I.colon {g} = P ∧ g.support.card = m := by
    obtain ⟨g, hg⟩ := hex; exact ⟨g.support.card, g, hg, rfl⟩
  obtain ⟨g, hgP, hg_card⟩ := Nat.find_spec hmin_ex
  have hg_min : ∀ g' : MvPolynomial (Fin n) k, I.colon {g'} = P →
      Nat.find hmin_ex ≤ g'.support.card :=
    fun g' hg' ↦ Nat.find_min' hmin_ex ⟨g', hg', rfl⟩
  have hg_ne_zero : g ≠ 0 := by
    intro hg0
    apply hP.ne_top
    rw [← hgP, hg0]
    exact colon_singleton_eq_top_of_mem I.zero_mem
  have hg_supp_ne : g.support.Nonempty := support_nonempty.mpr hg_ne_zero
  obtain ⟨α₁, hα₁_mem, hα₁_max⟩ :=
    Finset.exists_max_image g.support (toLex : (Fin n →₀ ℕ) → Lex (Fin n →₀ ℕ)) hg_supp_ne
  rw [isMonomialIdeal_iff]
  intro h hhP
  by_contra! hnot_all
  let h' := filterNotMem P h
  have hh'_mem : h' ∈ P := by
    have hsub := sub_filterNotMem_mem P h
    have heq : h' = h - (h - h') := by ring
    exact heq ▸ P.sub_mem hhP hsub
  obtain ⟨m_bad, hm_bad_h, hm_bad_P⟩ := hnot_all
  have hh'_supp_ne : h'.support.Nonempty :=
    ⟨m_bad, (mem_support_filterNotMem_iff P h m_bad).mpr ⟨hm_bad_h, hm_bad_P⟩⟩
  obtain ⟨β₁, hβ₁_mem, hβ₁_max⟩ :=
    Finset.exists_max_image h'.support (toLex : (Fin n →₀ ℕ) → Lex (Fin n →₀ ℕ)) hh'_supp_ne
  have hβ₁_notP : monomial β₁ (1 : k) ∉ P :=
    ((mem_support_filterNotMem_iff P h β₁).mp hβ₁_mem).2
  have hh'g_mem : h' * g ∈ I := by
    have hmem : h' ∈ I.colon {g} := hgP ▸ hh'_mem
    rwa [Submodule.mem_colon_singleton, smul_eq_mul] at hmem
  have hcoeff_top : (h' * g).coeff (β₁ + α₁) = h'.coeff β₁ * g.coeff α₁ := by
    rw [coeff_mul, Finset.sum_eq_single (β₁, α₁)]
    · intro pq hpq hpq_ne
      rw [Finset.mem_antidiagonal] at hpq
      by_cases hp : pq.1 ∈ h'.support
      · by_cases hq : pq.2 ∈ g.support
        · exfalso
          have hle1 : toLex pq.1 ≤ toLex β₁ := hβ₁_max pq.1 hp
          have hle2 : toLex pq.2 ≤ toLex α₁ := hα₁_max pq.2 hq
          rcases lt_or_eq_of_le hle1 with hlt1 | heq1
          · have hlt_sum : toLex pq.1 + toLex pq.2 < toLex β₁ + toLex α₁ :=
              add_lt_add_of_lt_of_le hlt1 hle2
            rw [← toLex_add, ← toLex_add, hpq] at hlt_sum
            exact lt_irrefl _ hlt_sum
          · rcases lt_or_eq_of_le hle2 with hlt2 | heq2
            · have hlt_sum : toLex pq.1 + toLex pq.2 < toLex β₁ + toLex α₁ :=
                add_lt_add_of_le_of_lt hle1 hlt2
              rw [← toLex_add, ← toLex_add, hpq] at hlt_sum
              exact lt_irrefl _ hlt_sum
            · exact hpq_ne (Prod.ext (toLex.injective heq1) (toLex.injective heq2))
        · rw [notMem_support_iff.mp hq, mul_zero]
      · rw [notMem_support_iff.mp hp, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  have htop_supp : β₁ + α₁ ∈ (h' * g).support := by
    rw [mem_support_iff, hcoeff_top]
    exact mul_ne_zero (mem_support_iff.mp hβ₁_mem) (mem_support_iff.mp hα₁_mem)
  have htop_memI : monomial (β₁ + α₁) (1 : k) ∈ I := hI.mem_iff.mp hh'g_mem _ htop_supp
  let g₁ := monomial β₁ (1 : k) * g
  have hg₁_col : I.colon {g₁} = P := colon_mul_eq_of_isPrime hP hgP hβ₁_notP
  let g₂ := filterNotMem I g₁
  have hg₂_col : I.colon {g₂} = P :=
    (colon_eq_of_sub_mem (sub_filterNotMem_mem I g₁)).trans hg₁_col
  have hg₂_sub : g₂.support ⊆ (g.support.erase α₁).image (β₁ + ·) := by
    intro d hd
    obtain ⟨hd_supp, hd_notI⟩ := (mem_support_filterNotMem_iff I g₁ d).mp hd
    have hmul_supp : d ∈ (monomial β₁ (1 : k)).support + g.support :=
      support_mul _ _ hd_supp
    obtain ⟨u, hu, m, hm, rfl⟩ := Finset.mem_add.mp hmul_supp
    have hu_eq : u = β₁ := by
      rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hu
      exact hu
    subst hu_eq
    refine Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨?_, hm⟩, rfl⟩
    intro hm_eq
    subst hm_eq
    exact hd_notI htop_memI
  have hcard_lt : g₂.support.card < Nat.find hmin_ex := by
    rw [← hg_card]
    exact (Finset.card_le_card hg₂_sub).trans_lt
      (Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hα₁_mem))
  exact absurd (hg_min g₂ hg₂_col) (not_le_of_gt hcard_lt)

private lemma isMonomialIdeal_map_renameEquiv {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ)
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) :
    IsMonomialIdeal (I.map (renameEquiv R e).toRingEquiv.toRingHom) := by
  obtain ⟨S, rfl⟩ := isMonomialIdeal_iff_exists_span.mp hI
  rw [Ideal.map_span]
  refine isMonomialIdeal_iff_exists_span.mpr ⟨Finsupp.mapDomain e '' S, ?_⟩
  congr 1; ext p
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨m.mapDomain e, ⟨m, hm, rfl⟩, (rename_monomial e m 1).symm⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨monomial m 1, ⟨m, hm, rfl⟩, rename_monomial e m 1⟩

private lemma monomial_prime_eq_coordVarIdeal {σ R : Type*} [CommSemiring R]
    {P : Ideal (MvPolynomial σ R)} (hP_mon : IsMonomialIdeal P) (hP_prime : P.IsPrime) :
    P = coordVarIdeal R {v : σ | X v ∈ P} := by
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hP_mon.eq_span_monomial]
    rw [Ideal.span_le]
    rintro _ ⟨m, hmP, rfl⟩
    change monomial m (1 : R) ∈ P at hmP
    have hprod : monomial m (1 : R) = ∏ v ∈ m.support, X v ^ m v := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod]
    rw [hprod] at hmP
    obtain ⟨v, hv_supp, hv_pow⟩ := hP_prime.prod_mem_iff.mp hmP
    have hvP : X v ∈ P := hP_prime.mem_of_pow_mem (m v) hv_pow
    have hle : Finsupp.single v 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv_supp))
    exact monomial_one_mem_of_le hle
      (by rw [← X, coordVarIdeal_def]; exact Ideal.subset_span ⟨v, hvP, rfl⟩)
  · rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hvP, rfl⟩; exact hvP

section FiniteField
variable [Finite V]

/-- **Herzog–Hibi Corollary 1.3.10 (monomiality of associated primes).** Over `[Field k]` and
`[Finite V]`, every associated prime `P` of `MvPolynomial V k ⧸ I` for a monomial ideal `I` is a
monomial ideal. -/
theorem IsMonomialIdeal.isMonomialIdeal_of_isAssociatedPrime {I P : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I)
    (hP : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I)) :
    IsMonomialIdeal P := by
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
    Submodule.isAssociatedPrime_iff] at hP
  obtain ⟨hP_prime, g, hg_eq⟩ := hP
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let φ := (renameEquiv k e).toRingEquiv
  let I' := I.map φ.toRingHom
  let P' := P.map φ.toRingHom
  have hI'_mon : IsMonomialIdeal I' := isMonomialIdeal_map_renameEquiv e hI
  have hP'_prime : P'.IsPrime := by
    have hcomap : P' = P.comap φ.symm.toRingHom := (Ideal.comap_symm φ).symm
    exact hcomap ▸ hP_prime.comap φ.symm.toRingHom
  have hcol' : I'.colon {φ g} = P' := by
    ext q
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    have hcomap_P : P' = P.comap φ.symm.toRingHom := (Ideal.comap_symm φ).symm
    have hcomap_I : I' = I.comap φ.symm.toRingHom := (Ideal.comap_symm φ).symm
    rw [hcomap_I, hcomap_P, Ideal.mem_comap, Ideal.mem_comap, map_mul, RingEquiv.coe_toRingHom,
      φ.symm_apply_apply, hg_eq, Submodule.mem_colon_singleton, smul_eq_mul]
  have hP'_mon : IsMonomialIdeal P' :=
    isMonomialIdeal_prime_of_colon_fin hI'_mon hP'_prime ⟨φ g, hcol'⟩
  have hback : IsMonomialIdeal (P'.map (renameEquiv k e.symm).toRingEquiv.toRingHom) :=
    isMonomialIdeal_map_renameEquiv e.symm hP'_mon
  have heq : P'.map (renameEquiv k e.symm).toRingEquiv.toRingHom = P := by
    change (P.map (renameEquiv k e).toRingEquiv.toRingHom).map
      (renameEquiv k e.symm).toRingEquiv.toRingHom = P
    rw [Ideal.map_map]
    have hcomp : (renameEquiv k e.symm).toRingEquiv.toRingHom.comp
        (renameEquiv k e).toRingEquiv.toRingHom = RingHom.id _ := by
      apply RingHom.ext; intro p; simp
    rw [hcomp, Ideal.map_id]
  exact heq ▸ hback

/-- Ideal-level bridge: over `[Field k] [Finite V]`, every `P ∈ I.associatedPrimes` for a monomial
ideal `I` is a monomial ideal. -/
theorem IsMonomialIdeal.isMonomialIdeal_of_mem_associatedPrimes {I P : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (hP : P ∈ I.associatedPrimes) : IsMonomialIdeal P :=
  hI.isMonomialIdeal_of_isAssociatedPrime (Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP)

/-- Over `[Field k] [Finite V]`, every associated prime `P` of `MvPolynomial V k ⧸ I` for a
monomial ideal `I` equals `coordVarIdeal k {v : V | X v ∈ P}`. -/
theorem IsMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime {I P : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I)
    (hP : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I)) :
    P = coordVarIdeal k {v : V | X v ∈ P} :=
  monomial_prime_eq_coordVarIdeal (hI.isMonomialIdeal_of_isAssociatedPrime hP) hP.isPrime

/-- **Herzog–Hibi Corollary 1.3.10 (monomial colon realization).** Over `[Field k] [Finite V]`, if
`P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I)` for a monomial ideal `I`, then
`P = coordVarIdeal k T` for some `T : Set V` and `I.colon {monomial α 1} = P` for some
`α : V →₀ ℕ`. -/
theorem IsMonomialIdeal.exists_monomial_colon_eq_of_isAssociatedPrime
    {I P : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (hP : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I)) :
    (∃ T : Set V, P = coordVarIdeal k T) ∧
      ∃ α : V →₀ ℕ, I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P := by
  classical
  set T : Set V := {v : V | X v ∈ P}
  have hP_eq : P = coordVarIdeal k T := hI.eq_coordVarIdeal_of_isAssociatedPrime hP
  have hP_mon : IsMonomialIdeal P := hI.isMonomialIdeal_of_isAssociatedPrime hP
  refine ⟨⟨T, hP_eq⟩, ?_⟩
  have hP_prime : P.IsPrime := hP.isPrime
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
    Submodule.isAssociatedPrime_iff] at hP
  obtain ⟨_, g₀, hg₀⟩ := hP
  have hmin_ex : ∃ m : ℕ, ∃ g : MvPolynomial V k, I.colon {g} = P ∧ g.support.card = m :=
    ⟨g₀.support.card, g₀, hg₀.symm, rfl⟩
  obtain ⟨g, hgP, hg_card⟩ := Nat.find_spec hmin_ex
  have hg_min : ∀ g' : MvPolynomial V k, I.colon {g'} = P →
      Nat.find hmin_ex ≤ g'.support.card :=
    fun g' hg' ↦ Nat.find_min' hmin_ex ⟨g', hg', rfl⟩
  have hg_ne_zero : g ≠ 0 := by
    intro hg0
    apply hP_prime.ne_top
    rw [← hgP, hg0]
    exact colon_singleton_eq_top_of_mem I.zero_mem
  obtain ⟨α, hα_mem⟩ := support_nonempty.mpr hg_ne_zero
  refine ⟨α, ?_⟩
  have hle_col : P ≤ I.colon {monomial α (1 : k)} := by
    rw [hP_eq, coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hvT, rfl⟩
    have hvP : X v ∈ I.colon {g} := hgP ▸ hvT
    rw [Submodule.mem_colon_singleton, smul_eq_mul, X] at hvP
    have hsupp : Finsupp.single v 1 + α ∈ (monomial (Finsupp.single v 1) 1 * g).support := by
      rw [mem_support_iff, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp hα_mem
    have hmonI : monomial (Finsupp.single v 1 + α) (1 : k) ∈ I := hI.mem_iff.mp hvP _ hsupp
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
      one_mul]
    exact hmonI
  refine le_antisymm (fun f hf ↦ ?_) hle_col
  by_contra hfP
  have hcol_mon : IsMonomialIdeal (I.colon {monomial α (1 : k)}) :=
    hI.isMonomialIdeal_colon_singleton_monomial α
  have hnot_all : ¬ ∀ β ∈ f.support, monomial β (1 : k) ∈ P :=
    fun hall ↦ hfP (hP_mon.mem_iff.mpr hall)
  push Not at hnot_all
  obtain ⟨β, hβ_supp, hβ_notP⟩ := hnot_all
  have hβ_col : monomial β (1 : k) ∈ I.colon {monomial α (1 : k)} :=
    hcol_mon.mem_iff.mp hf β hβ_supp
  rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul] at hβ_col
  let g₁ := monomial β (1 : k) * g
  have hg₁_col : I.colon {g₁} = P := colon_mul_eq_of_isPrime hP_prime hgP hβ_notP
  let g₂ := filterNotMem I g₁
  have hg₂_col : I.colon {g₂} = P :=
    (colon_eq_of_sub_mem (sub_filterNotMem_mem I g₁)).trans hg₁_col
  have hg₂_sub : g₂.support ⊆ (g.support.erase α).image (β + ·) := by
    intro d hd
    obtain ⟨hd_supp, hd_notI⟩ := (mem_support_filterNotMem_iff I g₁ d).mp hd
    have hmul_supp : d ∈ (monomial β (1 : k)).support + g.support :=
      support_mul _ _ hd_supp
    obtain ⟨u, hu, m, hm, rfl⟩ := Finset.mem_add.mp hmul_supp
    have hu_eq : u = β := by
      rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hu
      exact hu
    subst hu_eq
    refine Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨?_, hm⟩, rfl⟩
    intro hm_eq
    subst hm_eq
    exact hd_notI hβ_col
  have hcard_lt : g₂.support.card < Nat.find hmin_ex := by
    rw [← hg_card]
    exact (Finset.card_le_card hg₂_sub).trans_lt
      (Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hα_mem))
  exact absurd (hg_min g₂ hg₂_col) (not_le_of_gt hcard_lt)

/-- Ideal-level bridge: over `[Field k] [Finite V]`, if `P ∈ I.associatedPrimes` for a monomial
ideal `I`, then `P = coordVarIdeal k T` and `I.colon {monomial α 1} = P` for some `T`, `α`. -/
theorem IsMonomialIdeal.exists_monomial_colon_eq_of_mem_associatedPrimes
    {I P : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) (hP : P ∈ I.associatedPrimes) :
    (∃ T : Set V, P = coordVarIdeal k T) ∧
      ∃ α : V →₀ ℕ, I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P :=
  hI.exists_monomial_colon_eq_of_isAssociatedPrime
    (Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP)

/-- **Herzog–Hibi monomial colon characterization.** Over `[Field k] [Finite V]` and a monomial
ideal `I`, `coordVarIdeal k T` is an associated prime of `MvPolynomial V k ⧸ I` iff
`I.colon {monomial α 1} = coordVarIdeal k T` for some `α : V →₀ ℕ`. -/
theorem IsMonomialIdeal.isAssociatedPrime_iff_exists_monomial_colon
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) (T : Set V) :
    coordVarIdeal k T ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) ↔
      ∃ α : V →₀ ℕ, I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) =
        coordVarIdeal k T := by
  refine ⟨fun h ↦ (hI.exists_monomial_colon_eq_of_isAssociatedPrime h).2, fun ⟨α, hα⟩ ↦ ?_⟩
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
    Submodule.isAssociatedPrime_iff]
  exact ⟨isPrime_coordVarIdeal k T, monomial α 1, hα.symm⟩

/-- Ideal-level bridge for `isAssociatedPrime_iff_exists_monomial_colon`. -/
theorem IsMonomialIdeal.mem_associatedPrimes_iff_exists_monomial_colon
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) (T : Set V) :
    coordVarIdeal k T ∈ I.associatedPrimes ↔
      ∃ α : V →₀ ℕ, I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) =
        coordVarIdeal k T := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact hI.isAssociatedPrime_iff_exists_monomial_colon T

/-! ### 4. Coordinate-degree colon criterion and squarefree powers -/

/-- Whenever `I.colon {monomial α 1} = coordVarIdeal k T`, every `v ∈ T` satisfies
`α v < iDegree I v`. -/
theorem IsMonomialIdeal.lt_iDegree_of_colon_monomial_eq_coordVarIdeal
    {I : Ideal (MvPolynomial V k)} {α : V →₀ ℕ} {T : Set V}
    (hcol : I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = coordVarIdeal k T)
    {v : V} (hv : v ∈ T) : α v < iDegree I v := by
  classical
  have hα_notI : monomial α (1 : k) ∉ I := by
    intro hαI
    apply (isPrime_coordVarIdeal k T).ne_top
    rw [← hcol]
    exact colon_singleton_eq_top_of_mem hαI
  have hv_mem : X v ∈ I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) := by
    rw [hcol, coordVarIdeal_def]
    exact Ideal.subset_span ⟨v, hv, rfl⟩
  rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul] at hv_mem
  obtain ⟨γ, hγ_min, hγ_le⟩ :=
    exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hv_mem)
  have hlt : α v < γ v := by
    by_contra! hge
    have hγ_le_α : γ ≤ α := fun u ↦ by
      by_cases huv : u = v
      · subst huv; exact hge
      · have hu := hγ_le u
        rw [add_apply, Finsupp.single_eq_of_ne huv, zero_add] at hu
        exact hu
    exact hα_notI (monomial_one_mem_of_le hγ_le_α hγ_min.prop)
  exact hlt.trans_le (le_iDegree_of_mem_minimalMonomialExponents hγ_min v)

/-- **Coordinate-degree colon criterion for associated primes of monomial ideals.** Over
`[Field k] [Finite V]`,
`coordVarIdeal k T ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I)`
for a monomial ideal `I` iff there exists `α : V →₀ ℕ` with `∀ v ∈ T, α v < iDegree I v` and
`I.colon {monomial α 1} = coordVarIdeal k T`. -/
theorem IsMonomialIdeal.isAssociatedPrime_coordVarIdeal_iff {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (T : Set V) :
    coordVarIdeal k T ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) ↔
      ∃ α : V →₀ ℕ, (∀ v ∈ T, α v < iDegree I v) ∧
        I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = coordVarIdeal k T := by
  rw [hI.isAssociatedPrime_iff_exists_monomial_colon]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, fun _ hv ↦ IsMonomialIdeal.lt_iDegree_of_colon_monomial_eq_coordVarIdeal
    hα hv, hα⟩, fun ⟨α, _, hα⟩ ↦ ⟨α, hα⟩⟩

/-- Ideal-level bridge for `isAssociatedPrime_coordVarIdeal_iff`. -/
theorem IsMonomialIdeal.mem_associatedPrimes_coordVarIdeal_iff {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (T : Set V) :
    coordVarIdeal k T ∈ I.associatedPrimes ↔
      ∃ α : V →₀ ℕ, (∀ v ∈ T, α v < iDegree I v) ∧
        I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = coordVarIdeal k T := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact hI.isAssociatedPrime_coordVarIdeal_iff T

/-- Homogeneous maximal ideal (`idealOfVars V k`) specialization of
`IsMonomialIdeal.isAssociatedPrime_coordVarIdeal_iff`. -/
theorem IsMonomialIdeal.isAssociatedPrime_idealOfVars_iff {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) :
    idealOfVars V k ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) ↔
      ∃ α : V →₀ ℕ, (∀ v : V, α v < iDegree I v) ∧
        I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k := by
  simpa [coordVarIdeal_univ] using hI.isAssociatedPrime_coordVarIdeal_iff (Set.univ : Set V)

/-- Ideal-level bridge for `isAssociatedPrime_idealOfVars_iff`. -/
theorem IsMonomialIdeal.mem_associatedPrimes_idealOfVars_iff {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) :
    idealOfVars V k ∈ I.associatedPrimes ↔
      ∃ α : V →₀ ℕ, (∀ v : V, α v < iDegree I v) ∧
        I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact hI.isAssociatedPrime_idealOfVars_iff

/-- **Squarefree-power associated-prime colon criterion.** Over `[Field k] [Finite V]`, for a
squarefree monomial ideal `J` and `t : ℕ`, `coordVarIdeal k T` is an associated prime of
`MvPolynomial V k ⧸ J ^ t` iff `(J ^ t).colon {monomial α 1} = coordVarIdeal k T` for some `α`
with `∀ v ∈ T, α v < t`. -/
theorem IsSquarefreeMonomialIdeal.isAssociatedPrime_coordVarIdeal_pow_iff
    {J : Ideal (MvPolynomial V k)} (hJ : IsSquarefreeMonomialIdeal J) (t : ℕ) (T : Set V) :
    coordVarIdeal k T ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ t) ↔
      ∃ α : V →₀ ℕ, (∀ v ∈ T, α v < t) ∧
        (J ^ t).colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = coordVarIdeal k T := by
  rw [(hJ.isMonomialIdeal.pow t).isAssociatedPrime_coordVarIdeal_iff]
  refine ⟨fun ⟨α, hlt, hcol⟩ ↦ ⟨α, fun v hv ↦ (hlt v hv).trans_le (hJ.iDegree_pow_le t v), hcol⟩,
    fun ⟨α, _, hcol⟩ ↦ ⟨α, fun v hv ↦
      IsMonomialIdeal.lt_iDegree_of_colon_monomial_eq_coordVarIdeal hcol hv, hcol⟩⟩

/-- Ideal-level bridge for `isAssociatedPrime_coordVarIdeal_pow_iff`. -/
theorem IsSquarefreeMonomialIdeal.mem_associatedPrimes_coordVarIdeal_pow_iff
    {J : Ideal (MvPolynomial V k)} (hJ : IsSquarefreeMonomialIdeal J) (t : ℕ) (T : Set V) :
    coordVarIdeal k T ∈ (J ^ t).associatedPrimes ↔
      ∃ α : V →₀ ℕ, (∀ v ∈ T, α v < t) ∧
        (J ^ t).colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = coordVarIdeal k T := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact hJ.isAssociatedPrime_coordVarIdeal_pow_iff t T

/-- **Square of a squarefree monomial ideal at `idealOfVars V k`.** Over `[Field k] [Finite V]`
and a squarefree monomial ideal `J`, `idealOfVars V k ∈ associatedPrimes _ (_ ⧸ J ^ 2)` iff
`(J ^ 2).colon {squarefreeMonomial k U} = idealOfVars V k` for some `U : Finset V`. -/
theorem IsSquarefreeMonomialIdeal.isAssociatedPrime_idealOfVars_sq_iff
    {J : Ideal (MvPolynomial V k)} (hJ : IsSquarefreeMonomialIdeal J) :
    idealOfVars V k ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ 2) ↔
      ∃ U : Finset V,
        (J ^ 2).colon ({squarefreeMonomial k U} : Set (MvPolynomial V k)) = idealOfVars V k := by
  classical
  rw [← coordVarIdeal_univ k (ι := V), hJ.isAssociatedPrime_coordVarIdeal_pow_iff 2 Set.univ,
    coordVarIdeal_univ]
  constructor
  · rintro ⟨α, hlt, hcol⟩
    refine ⟨α.support, ?_⟩
    have hrad : exponentRadical α = α := by
      ext v
      have hv : α v < 2 := hlt v (Set.mem_univ v)
      rw [exponentRadical_apply]
      omega
    rwa [← monomial_exponentRadical_eq_squarefreeMonomial, hrad]
  · rintro ⟨U, hcol⟩
    refine ⟨∑ v ∈ U, Finsupp.single v 1, fun v _ ↦ ?_, ?_⟩
    · have hsum : (∑ i ∈ U, Finsupp.single i (1 : ℕ)) v =
          ∑ i ∈ U, (Finsupp.single i 1 : V →₀ ℕ) v :=
        map_sum (FunLike.evalLinearMap ℕ (V →₀ ℕ) v) _ U
      rw [hsum]
      by_cases hv : v ∈ U
      · rw [Finset.sum_eq_single v (fun _ _ hjv ↦ Finsupp.single_eq_of_ne hjv.symm)
          (fun hnot ↦ False.elim (hnot hv)), Finsupp.single_eq_same]
        omega
      · rw [Finset.sum_eq_zero fun _ hj ↦
          Finsupp.single_eq_of_ne (fun hvj : v = _ ↦ hv (hvj ▸ hj))]
        omega
    · rwa [← squarefreeMonomial_eq_monomial]

/-- Ideal-level bridge for `isAssociatedPrime_idealOfVars_sq_iff`. -/
theorem IsSquarefreeMonomialIdeal.mem_associatedPrimes_idealOfVars_sq_iff
    {J : Ideal (MvPolynomial V k)} (hJ : IsSquarefreeMonomialIdeal J) :
    idealOfVars V k ∈ (J ^ 2).associatedPrimes ↔
      ∃ U : Finset V,
        (J ^ 2).colon ({squarefreeMonomial k U} : Set (MvPolynomial V k)) = idealOfVars V k := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact hJ.isAssociatedPrime_idealOfVars_sq_iff

end FiniteField
end HerzogHibi

/-! ### 5. Concrete witnesses in `MvPolynomial (Fin 2) ℚ` and `MvPolynomial Unit ℤ` -/

section Witnesses

private lemma embIdeal_eq_span_monomial :
    Ideal.embIdeal =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1}) := by
  rw [Ideal.embIdeal_def]; congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  have hmul : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  rw [X_pow_eq_monomial, hmul]
  exact ⟨fun h ↦ h.elim (fun hp ↦ hp ▸ ⟨_, Or.inl rfl, rfl⟩)
      (fun hp ↦ hp ▸ ⟨_, Or.inr rfl, rfl⟩),
    by rintro ⟨_, (rfl | rfl), rfl⟩ <;> simp⟩

private lemma isMonomialIdeal_embIdeal : IsMonomialIdeal Ideal.embIdeal :=
  embIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _

private lemma minimalMonomialExponents_embIdeal :
    minimalMonomialExponents Ideal.embIdeal =
      {Finsupp.single (0 : Fin 2) 2, Finsupp.single 0 1 + Finsupp.single 1 1} := by
  refine (isMonomialIdeal_embIdeal.eq_minimalMonomialExponents_iff.mpr ?_).symm
  refine ⟨?_, embIdeal_eq_span_monomial⟩
  intro α hα β hβ hne hle
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
  · exact hne rfl
  · have h0 := hle 0; simp at h0
  · have h1 := hle 1; simp at h1
  · exact hne rfl

/-- In `MvPolynomial (Fin 2) ℚ`, dividing `Ideal.embIdeal = (X 0 ^ 2, X 0 * X 1)` by `X 0` yields
`idealOfVars (Fin 2) ℚ = (X 0, X 1)`. -/
theorem assocPrimeWitnessIdeal_colon_X_zero :
    Ideal.embIdeal.colon ({monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ)} :
        Set (MvPolynomial (Fin 2) ℚ)) =
      idealOfVars (Fin 2) ℚ := by
  have hmon_col : IsMonomialIdeal
      (Ideal.embIdeal.colon ({monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ)} :
        Set (MvPolynomial (Fin 2) ℚ))) :=
    isMonomialIdeal_embIdeal.isMonomialIdeal_colon_singleton_monomial _
  have hmon_vars : IsMonomialIdeal (idealOfVars (Fin 2) ℚ) :=
    coordVarIdeal_univ ℚ (ι := Fin 2) ▸ isMonomialIdeal_coordVarIdeal ℚ Set.univ
  refine (hmon_col.ext_iff hmon_vars).mpr fun m ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, mul_one,
    embIdeal_eq_span_monomial, mem_ideal_span_monomial_image, support_monomial,
    ite_eq_right one_ne_zero, ← coordVarIdeal_univ ℚ (ι := Fin 2), mem_coordVarIdeal_iff,
    support_monomial, ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, Set.mem_univ, true_and, Finsupp.single_le_iff]
  constructor
  · rintro (h0 | h01)
    · refine ⟨0, ?_⟩; simp at h0; omega
    · have hm1 : 1 ≤ m 1 := by simpa using h01 1
      exact ⟨1, by omega⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · left
      have hm0 : m 0 ≠ 0 := hi
      simp only [add_apply, Finsupp.single_eq_same]; omega
    · right
      have hm1 : m 1 ≠ 0 := hi
      intro j; fin_cases j
      · simp
      · simp; omega

/-- Positive witness in `MvPolynomial (Fin 2) ℚ`: for `I = (X 0 ^ 2, X 0 * X 1)`, we have
`iDegree I 0 = 2`, `iDegree I 1 = 1`, and `(X 0, X 1) ∈ Ass(ℚ[X_0, X_1] / I)` witnessed by
`α = single 0 1` (`α 0 = 1 < 2`, `α 1 = 0 < 1`). -/
theorem idealOfVars_mem_associatedPrimes_embIdeal_with_iDegree :
    iDegree Ideal.embIdeal 0 = 2 ∧
      iDegree Ideal.embIdeal 1 = 1 ∧
      idealOfVars (Fin 2) ℚ ∈
        associatedPrimes (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ ⧸ Ideal.embIdeal) := by
  have hfin : minimalMonomialFinset Ideal.embIdeal =
      {Finsupp.single (0 : Fin 2) 2, Finsupp.single 0 1 + Finsupp.single 1 1} := by
    ext α
    rw [mem_minimalMonomialFinset_iff, minimalMonomialExponents_embIdeal]
    simp
  have hdeg0 : iDegree Ideal.embIdeal 0 = 2 := by
    rw [iDegree_def, hfin, Finset.sup_insert, Finset.sup_singleton]
    simp
  have hdeg1 : iDegree Ideal.embIdeal 1 = 1 := by
    rw [iDegree_def, hfin, Finset.sup_insert, Finset.sup_singleton]
    simp
  refine ⟨hdeg0, hdeg1, ?_⟩
  rw [isMonomialIdeal_embIdeal.isAssociatedPrime_idealOfVars_iff]
  refine ⟨Finsupp.single 0 1, fun v ↦ ?_, assocPrimeWitnessIdeal_colon_X_zero⟩
  fin_cases v
  · simp [hdeg0]
  · simp [hdeg1]

/-- Non-field sharpness witness in `MvPolynomial Unit ℤ`: the ideal `span {2}` is an associated
prime of `ℤ[X] ⧸ span {2 * X ()}` that is not equal to `coordVarIdeal ℤ T` for any `T : Set Unit`,
showing that the `[Field k]` hypothesis of Herzog–Hibi Corollary 1.3.10 is sharp. -/
theorem span_two_mem_associatedPrimes_span_two_mul_X_int :
    let I : Ideal (MvPolynomial Unit ℤ) := Ideal.span {2 * X ()}
    let P : Ideal (MvPolynomial Unit ℤ) := Ideal.span {(2 : MvPolynomial Unit ℤ)}
    P ∈ associatedPrimes (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ ⧸ I) ∧
      ¬ ∃ T : Set Unit, P = coordVarIdeal ℤ T := by
  intro I P
  have h2_eq : (2 : MvPolynomial Unit ℤ) = C 2 := by simp
  have hP_mem_iff (f : MvPolynomial Unit ℤ) : f ∈ P ↔ ∀ m, (2 : ℤ) ∣ f.coeff m := by
    rw [show P = Ideal.span {C (2 : ℤ)} by rw [← h2_eq], Ideal.mem_span_singleton]
    refine ⟨?_, fun hdvd ↦ ?_⟩
    · rintro ⟨q, rfl⟩ m
      rw [coeff_C_mul]
      exact dvd_mul_right 2 (q.coeff m)
    · choose g hg using hdvd
      refine ⟨∑ m ∈ f.support, monomial m (g m), ?_⟩
      ext m
      rw [coeff_C_mul, coeff_sum]
      by_cases hm : m ∈ f.support
      · rw [Finset.sum_eq_single m (fun d _ hdm ↦ by rw [coeff_monomial, ite_eq_right hdm.symm])
          (fun hnot ↦ False.elim (hnot hm)), coeff_monomial, ite_eq_left rfl, hg m]
      · rw [Finset.sum_eq_zero fun d hd ↦ by
            rw [coeff_monomial]; exact ite_eq_right fun heq : m = d ↦ hm (heq.symm ▸ hd),
          mul_zero, notMem_support_iff.mp hm]
  have hP_prime : P.IsPrime := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let φ : MvPolynomial Unit ℤ →+* MvPolynomial Unit (ZMod 2) :=
      MvPolynomial.map (Int.castRingHom (ZMod 2))
    have hker : RingHom.ker φ = P := by
      ext f
      rw [RingHom.mem_ker, hP_mem_iff, MvPolynomial.ext_iff]
      refine forall_congr' fun m ↦ ?_
      change (Int.castRingHom (ZMod 2)) (f.coeff m) = 0 ↔ (2 : ℤ) ∣ f.coeff m
      rw [Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
    exact hker ▸ RingHom.ker_isPrime φ
  have hcol : I.colon ({X ()} : Set (MvPolynomial Unit ℤ)) = P := by
    ext f
    rw [Submodule.mem_colon_singleton, smul_eq_mul, hP_mem_iff,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩ m
      have hc := congrArg (fun p : MvPolynomial Unit ℤ ↦
        p.coeff (Finsupp.single () 1 + m)) hq
      have hlhs : (f * X ()).coeff (Finsupp.single () 1 + m) = f.coeff m := by
        rw [mul_comm, X, coeff_monomial_mul, one_mul]
      have hrhs : (2 * X () * q).coeff (Finsupp.single () 1 + m) = 2 * q.coeff m := by
        have hrew : (2 : MvPolynomial Unit ℤ) * X () * q = C 2 * (X () * q) := by
          rw [← h2_eq]; ring
        rw [hrew, coeff_C_mul, X, coeff_monomial_mul, one_mul]
      rw [hlhs, hrhs] at hc
      exact ⟨q.coeff m, hc⟩
    · intro hdvd
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ((hP_mem_iff f).mpr hdvd)
      exact ⟨r, by ring⟩
  have hass : P ∈ associatedPrimes (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ ⧸ I) := by
    rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
      Submodule.isAssociatedPrime_def]
    exact ⟨hP_prime, X (), by rw [hcol, hP_prime.radical]⟩
  refine ⟨hass, ?_⟩
  rintro ⟨T, hPT⟩
  have h2P : C (2 : ℤ) ∈ P := h2_eq ▸ Ideal.subset_span (Set.mem_singleton _)
  rw [hPT, mem_coordVarIdeal_iff] at h2P
  have h0_supp : (0 : Unit →₀ ℕ) ∈ (C (2 : ℤ) : MvPolynomial Unit ℤ).support := by
    rw [mem_support_iff, coeff_C, ite_eq_left rfl]
    decide
  obtain ⟨i, _, hi0⟩ := h2P 0 h0_supp
  exact hi0 rfl

end Witnesses

end MvPolynomial
end
