module

public import PaperLib.RingTheory.StanleyDepth.MonomialCone

/-!
# Herzog--Vlădoiu--Zheng Interval Partitions for Squarefree Monomial Subquotients

Combinatorial characterization of Stanley decompositions and Stanley depth for squarefree monomial
subquotients $J / I$ (including squarefree monomial quotients $S / I$ and squarefree monomial ideals
$J \subseteq S$) in terms of Boolean interval partitions $[u_i, v_i]$ of the corresponding set of
squarefree supports, following Herzog--Vlădoiu--Zheng (2009).

## Main declarations

- `MvPolynomial.IsIntervalPartition`, `MvPolynomial.finsetExp`,
  `MvPolynomial.squarefreeMonomial_eq_monomial_finsetExp`: interval partitions of
  `P : Set (Finset σ)` and indicator exponent vectors `finsetExp w`.
- `MvPolynomial.IsSquarefreeMonomialIdeal.monomial_one_mem_iff_squarefreeMonomial_mem`: reduction
  of monic monomial membership in a squarefree monomial ideal to squarefree support membership.
- `MvPolynomial.memExponentCone_finsetExp_iff`,
  `MvPolynomial.IsIntervalPartition.isExponentConePartition_support`: equivalence between
  `MemExponentCone (finsetExp u) v γ` and `u ⊆ γ.support ⊆ v` when `u ⊆ v`, and lifting of
  interval partitions to exponent cone partitions.
- `MvPolynomial.stanleyDepth_monomialSubquotient_eq_sSup_intervalPartition`,
  `MvPolynomial.stanleyDepth_quotient_eq_sSup_intervalPartition`,
  `MvPolynomial.stanleyDepth_ideal_eq_sSup_intervalPartition`: Herzog--Vlădoiu--Zheng interval
  partition characterization of `stanleyDepth` on $J / I$, $S / I$, and $J$ over arbitrary index
  types `σ`.
- `MvPolynomial.IsIntervalPartition.le_stanleyDepth_monomialSubquotient`,
  `MvPolynomial.IsIntervalPartition.le_stanleyDepth_quotient`,
  `MvPolynomial.IsIntervalPartition.le_stanleyDepth_ideal`,
  `MvPolynomial.stanleyDepth_monomialSubquotient_le_of_intervalPartition`,
  `MvPolynomial.stanleyDepth_quotient_le_of_intervalPartition`,
  `MvPolynomial.stanleyDepth_ideal_le_of_intervalPartition`: lower- and upper-bound transfer
  lemmas between interval partitions and `stanleyDepth`.
- `MvPolynomial.exists_isIntervalPartition_singleton`,
  `MvPolynomial.le_stanleyDepth_ideal_of_forall_card_le`: singleton interval partitions for finite
  set families and the minimum-generator-degree lower bound on `stanleyDepth` of a squarefree
  monomial ideal.
- `MvPolynomial.exists_isIntervalPartition_and_not`,
  `MvPolynomial.stanleyDepth_quotient_pathThree_eq_one`,
  `MvPolynomial.two_le_stanleyDepth_pathThree`: positive, negative, and `stanleyDepth` witnesses for
  `I = Ideal.span {squarefreeMonomial ℚ {0, 1}, squarefreeMonomial ℚ {1, 2}}` on `Fin 3`.

## References

* Dorin Popescu, *Depth and minimal number of generators of square free monomial ideals*,
  arXiv:1107.2621 (2011) (source licensed under CC-PDDC).
-/

public section

namespace MvPolynomial

/-! ### 1. Interval partitions, indicator exponent vectors, and squarefree membership -/

section IntervalDefs

variable {σ : Type*}

/-- `(u, v)` is an interval partition of `P : Set (Finset σ)` if every interval `[u i, v i]` is
nonempty (`u i ⊆ v i`) and contained in `P`, and every `w ∈ P` belongs to `[u i, v i]` for a
unique index `i : Fin r`. -/
@[expose] def IsIntervalPartition (P : Set (Finset σ)) {r : ℕ} (u v : Fin r → Finset σ) : Prop :=
  (∀ i : Fin r, u i ⊆ v i ∧ ∀ w : Finset σ, u i ⊆ w → w ⊆ v i → w ∈ P) ∧
    (∀ w ∈ P, ∃! i : Fin r, u i ⊆ w ∧ w ⊆ v i)

/-- Definitional unfolding of `MvPolynomial.IsIntervalPartition`. -/
lemma isIntervalPartition_def (P : Set (Finset σ)) {r : ℕ} (u v : Fin r → Finset σ) :
    IsIntervalPartition P u v =
      ((∀ i : Fin r, u i ⊆ v i ∧ ∀ w : Finset σ, u i ⊆ w → w ⊆ v i → w ∈ P) ∧
        (∀ w ∈ P, ∃! i : Fin r, u i ⊆ w ∧ w ⊆ v i)) := rfl

/-- Characterization of `MvPolynomial.IsIntervalPartition`. -/
@[simp, grind =]
theorem isIntervalPartition_iff {P : Set (Finset σ)} {r : ℕ} {u v : Fin r → Finset σ} :
    IsIntervalPartition P u v ↔
      (∀ i : Fin r, u i ⊆ v i ∧ ∀ w : Finset σ, u i ⊆ w → w ⊆ v i → w ∈ P) ∧
        (∀ w ∈ P, ∃! i : Fin r, u i ⊆ w ∧ w ⊆ v i) := Iff.rfl

/-- Every lower endpoint `u i` of an interval partition of `P` belongs to `P`. -/
theorem IsIntervalPartition.left_mem {P : Set (Finset σ)} {r : ℕ} {u v : Fin r → Finset σ}
    (hP : IsIntervalPartition P u v) (i : Fin r) : u i ∈ P :=
  (hP.1 i).2 (u i) Finset.Subset.rfl (hP.1 i).1

/-- Every upper endpoint `v i` of an interval partition of `P` belongs to `P`. -/
theorem IsIntervalPartition.right_mem {P : Set (Finset σ)} {r : ℕ} {u v : Fin r → Finset σ}
    (hP : IsIntervalPartition P u v) (i : Fin r) : v i ∈ P :=
  (hP.1 i).2 (v i) (hP.1 i).1 Finset.Subset.rfl

/-- Indicator exponent vector `∑ j ∈ w, Finsupp.single j 1 : σ →₀ ℕ` of a finite subset `w`. -/
@[expose] noncomputable def finsetExp (w : Finset σ) : σ →₀ ℕ :=
  w.sum fun j ↦ Finsupp.single j 1

/-- Definitional unfolding of `MvPolynomial.finsetExp`. -/
lemma finsetExp_def (w : Finset σ) :
    finsetExp w = w.sum fun j ↦ Finsupp.single j 1 := rfl

/-- Coordinatewise evaluation of `MvPolynomial.finsetExp w`. -/
@[simp, grind =]
theorem finsetExp_apply [DecidableEq σ] (w : Finset σ) (k : σ) :
    finsetExp w k = if k ∈ w then 1 else 0 := by
  rw [finsetExp_def]
  simp [sum_apply, Finsupp.single_apply]

/-- The support of `MvPolynomial.finsetExp w` is `w`. -/
@[simp, grind =]
theorem support_finsetExp (w : Finset σ) :
    (finsetExp w).support = w := by
  rw [finsetExp_def]
  exact support_finset_sum_single_one w

/-- `finsetExp w ≤ γ` holds iff `(w : Set σ) ⊆ γ.support`. -/
theorem finsetExp_le_iff {w : Finset σ} {γ : σ →₀ ℕ} :
    finsetExp w ≤ γ ↔ (w : Set σ) ⊆ γ.support := by
  rw [finsetExp_def]
  exact finset_sum_single_one_le_iff

/-- `squarefreeMonomial R w` equals `monomial (finsetExp w) 1`. -/
theorem squarefreeMonomial_eq_monomial_finsetExp (R : Type*) [CommSemiring R] (w : Finset σ) :
    squarefreeMonomial R w = monomial (finsetExp w) 1 := by
  rw [finsetExp_def, squarefreeMonomial_eq_monomial]

/-- When `u ⊆ v`, `γ` lies in the exponent cone `finsetExp u + ℕ^v` iff `u ⊆ γ.support ⊆ v`. -/
theorem memExponentCone_finsetExp_iff {u v : Finset σ} (huv : u ⊆ v) {γ : σ →₀ ℕ} :
    MemExponentCone (finsetExp u) v γ ↔ u ⊆ γ.support ∧ γ.support ⊆ v := by
  classical
  rw [memExponentCone_iff, finsetExp_le_iff, Finset.coe_subset]
  refine ⟨fun ⟨hu, hlt⟩ ↦ ⟨hu, fun k hk ↦ ?_⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, fun k hlt ↦ hv ?_⟩⟩
  · by_cases hku : k ∈ u
    · exact huv hku
    · refine hlt k ?_
      rw [finsetExp_apply, ite_eq_right hku]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  · exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hlt))

/-- Over `[CommSemiring R] [Nontrivial R]`, `monomial γ 1 ∈ I` holds iff
`squarefreeMonomial R γ.support ∈ I` for every squarefree monomial ideal `I`. -/
theorem IsSquarefreeMonomialIdeal.monomial_one_mem_iff_squarefreeMonomial_mem
    {R : Type*} [CommSemiring R] [Nontrivial R] {I : Ideal (MvPolynomial σ R)}
    (hI : IsSquarefreeMonomialIdeal I) {γ : σ →₀ ℕ} :
    monomial γ (1 : R) ∈ I ↔ squarefreeMonomial R γ.support ∈ I := by
  classical
  have hsr : stanleyReisnerIdeal R (stanleyReisnerComplex I) = I :=
    isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hI
  conv_lhs => rw [← hsr]
  rw [mem_stanleyReisnerIdeal_iff R]
  have hsupp : (monomial γ (1 : R)).support = {γ} := by
    rw [support_monomial, ite_eq_right one_ne_zero]
  rw [hsupp]
  simp [coe_mem_stanleyReisnerComplex_iff]

end IntervalDefs

/-! ### 2. Herzog--Vlădoiu--Zheng interval-partition equivalence -/

section HVZEquivalence

variable {K σ : Type*}

private lemma isExponentConePartition_of_isIntervalPartition
    {E : Set (σ →₀ ℕ)} {P : Set (Finset σ)} (hEP : ∀ γ : σ →₀ ℕ, γ ∈ E ↔ γ.support ∈ P)
    {r : ℕ} {u v : Fin r → Finset σ} (hP : IsIntervalPartition P u v) :
    IsExponentConePartition E (fun i ↦ finsetExp (u i)) v := by
  rw [isExponentConePartition_iff]
  refine ⟨fun i γ hcone ↦ ?_, fun γ hγ ↦ ?_⟩
  · rw [memExponentCone_finsetExp_iff (hP.1 i).1] at hcone
    exact (hEP γ).mpr ((hP.1 i).2 γ.support hcone.1 hcone.2)
  · obtain ⟨i, hi, huniq⟩ := hP.2 γ.support ((hEP γ).mp hγ)
    exact ⟨i, (memExponentCone_finsetExp_iff (hP.1 i).1).mpr hi,
      fun j hj ↦ huniq j ((memExponentCone_finsetExp_iff (hP.1 j).1).mp hj)⟩

/-- Every interval partition of `P : Set (Finset σ)` lifts to an exponent cone partition of
`{γ : σ →₀ ℕ | γ.support ∈ P}` with apices `finsetExp (u i)` and upper sets `v i`. -/
theorem IsIntervalPartition.isExponentConePartition_support
    {P : Set (Finset σ)} {r : ℕ} {u v : Fin r → Finset σ} (hP : IsIntervalPartition P u v) :
    IsExponentConePartition {γ : σ →₀ ℕ | γ.support ∈ P} (fun i ↦ finsetExp (u i)) v :=
  isExponentConePartition_of_isIntervalPartition (fun _ ↦ Iff.rfl) hP

private lemma exists_isIntervalPartition_of_isExponentConePartition
    {E : Set (σ →₀ ℕ)} {P : Set (Finset σ)} (hEP : ∀ γ : σ →₀ ℕ, γ ∈ E ↔ γ.support ∈ P)
    {r : ℕ} {α : Fin r → (σ →₀ ℕ)} {Z : Fin r → Finset σ}
    (hE : IsExponentConePartition E α Z) :
    ∃ (r' : ℕ) (u v : Fin r' → Finset σ),
      IsIntervalPartition P u v ∧ decompStanleyDepth Z ≤ decompStanleyDepth v := by
  classical
  let S : Finset σ := (Finset.univ : Finset (Fin r)).biUnion fun j ↦ (α j).support
  let M : ℕ := 1 + S.sup fun k ↦ (Finset.univ : Finset (Fin r)).sup fun j ↦ α j k
  have hM_pos : 0 < M := by omega
  have hM_ne : M ≠ 0 := Nat.ne_of_gt hM_pos
  have hα_lt : ∀ (j : Fin r) (k : σ), α j k < M := by
    intro j k
    by_cases hk : k ∈ S
    · have hj_le : α j k ≤ (Finset.univ : Finset (Fin r)).sup fun j' ↦ α j' k :=
        Finset.le_sup (f := fun j' ↦ α j' k) (Finset.mem_univ j)
      have hk_le : ((Finset.univ : Finset (Fin r)).sup fun j' ↦ α j' k) ≤
          S.sup fun k' ↦ (Finset.univ : Finset (Fin r)).sup fun j' ↦ α j' k' :=
        Finset.le_sup (f := fun k' ↦ (Finset.univ : Finset (Fin r)).sup fun j' ↦ α j' k') hk
      omega
    · have hk_not : k ∉ (α j).support := fun hmem ↦
        hk (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
      rw [Finsupp.notMem_support_iff.mp hk_not]
      exact hM_pos
  have hsupp_smul : ∀ w : Finset σ, (M • finsetExp w).support = w := by
    intro w
    ext k
    rw [Finsupp.mem_support_iff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_ne_zero_iff, ← Finsupp.mem_support_iff, support_finsetExp]
    exact and_iff_right hM_ne
  have hcone_iff : ∀ (j : Fin r) (w : Finset σ),
      MemExponentCone (α j) (Z j) (M • finsetExp w) ↔ (α j).support ⊆ w ∧ w ⊆ Z j := by
    intro j w
    rw [memExponentCone_iff]
    refine ⟨fun ⟨hle, hlt⟩ ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩,
      fun ⟨hu, hv⟩ ↦ ⟨fun k ↦ ?_, fun k hlt ↦ ?_⟩⟩
    · have hpos : 0 < (M • finsetExp w) k :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)) (hle k)
      rw [← hsupp_smul w, Finsupp.mem_support_iff]
      exact Nat.ne_of_gt hpos
    · apply hlt k
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, finsetExp_apply, ite_eq_left hk, mul_one]
      exact hα_lt j k
    · by_cases hkw : k ∈ w
      · rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, finsetExp_apply, ite_eq_left hkw, mul_one]
        exact Nat.le_of_lt (hα_lt j k)
      · have hk_not : k ∉ (α j).support := fun hmem ↦ hkw (hu hmem)
        rw [Finsupp.notMem_support_iff.mp hk_not]
        exact Nat.zero_le _
    · apply hv
      rw [← hsupp_smul w, Finsupp.mem_support_iff]
      exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hlt)
  let s : Finset (Fin r) := Finset.univ.filter fun j ↦ (α j).support ⊆ Z j
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let u : Fin s.card → Finset σ := fun i ↦ (α (e i).val).support
  let v : Fin s.card → Finset σ := fun i ↦ Z (e i).val
  refine ⟨s.card, u, v, ?_, ?_⟩
  · rw [isIntervalPartition_iff]
    refine ⟨fun i ↦ ⟨(Finset.mem_filter.mp (e i).property).2, fun w huw hwv ↦ ?_⟩, fun w hwP ↦ ?_⟩
    · have hcone : MemExponentCone (α (e i).val) (Z (e i).val) (M • finsetExp w) :=
        (hcone_iff (e i).val w).mpr ⟨huw, hwv⟩
      have hmemE : M • finsetExp w ∈ E := hE.1 (e i).val _ hcone
      have hmemP := (hEP (M • finsetExp w)).mp hmemE
      rwa [hsupp_smul w] at hmemP
    · have hmemE : M • finsetExp w ∈ E := (hEP (M • finsetExp w)).mpr (by rwa [hsupp_smul w])
      obtain ⟨j₀, hconej₀, huniq⟩ := hE.2 (M • finsetExp w) hmemE
      have hj₀_int := (hcone_iff j₀ w).mp hconej₀
      have hj₀_s : j₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_int.1.trans hj₀_int.2⟩
      refine ⟨e.symm ⟨j₀, hj₀_s⟩, ?_, fun i hi ↦ ?_⟩
      · simpa [u, v] using hj₀_int
      · have hconei : MemExponentCone (α (e i).val) (Z (e i).val) (M • finsetExp w) :=
          (hcone_iff (e i).val w).mpr hi
        have heq : (e i).val = j₀ := huniq (e i).val hconei
        exact e.eq_symm_apply.mpr (Subtype.ext heq)
  · rw [le_decompStanleyDepth_iff]
    intro i
    rw [decompStanleyDepth_def]
    exact iInf_le (fun j : Fin r ↦ ((Z j).card : ℕ∞)) (e i).val

private lemma sSup_conePartition_eq_sSup_intervalPartition
    {E : Set (σ →₀ ℕ)} {P : Set (Finset σ)}
    (hEP : ∀ γ : σ →₀ ℕ, γ ∈ E ↔ γ.support ∈ P) :
    sSup {d : ℕ∞ | ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
      IsExponentConePartition E α Z ∧ d = decompStanleyDepth Z} =
    sSup {d : ℕ∞ | ∃ (r : ℕ) (u v : Fin r → Finset σ),
      IsIntervalPartition P u v ∧ d = decompStanleyDepth v} := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨r, α, Z, hE, rfl⟩
    obtain ⟨r', u, v, hP, hle⟩ := exists_isIntervalPartition_of_isExponentConePartition hEP hE
    exact hle.trans (le_sSup ⟨r', u, v, hP, rfl⟩)
  · rintro _ ⟨r, u, v, hP, rfl⟩
    exact le_sSup ⟨r, fun i ↦ finsetExp (u i), v,
      isExponentConePartition_of_isIntervalPartition hEP hP, rfl⟩

variable [Field K]

/-- **Herzog--Vlădoiu--Zheng interval-partition formula for squarefree monomial subquotients
`J / I`.** Over any field `K` and arbitrary index type `σ`, `stanleyDepth (J / I)` equals the
supremum of `decompStanleyDepth v` over interval partitions `(u, v)` of the squarefree supports in
`J \ I`. -/
theorem stanleyDepth_monomialSubquotient_eq_sSup_intervalPartition
    {I J : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) :
    stanleyDepth
      (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))) =
      sSup {d : ℕ∞ | ∃ (r : ℕ) (u v : Fin r → Finset σ),
        IsIntervalPartition
          {w : Finset σ | squarefreeMonomial K w ∈ J ∧ squarefreeMonomial K w ∉ I} u v ∧
        d = decompStanleyDepth v} := by
  rw [stanleyDepth_monomialSubquotient_eq_sSup_conePartition hI.isMonomialIdeal hJ.isMonomialIdeal]
  refine sSup_conePartition_eq_sSup_intervalPartition fun γ ↦ ?_
  exact and_congr hJ.monomial_one_mem_iff_squarefreeMonomial_mem
    (not_congr hI.monomial_one_mem_iff_squarefreeMonomial_mem)

/-- **Herzog--Vlădoiu--Zheng interval-partition formula for squarefree monomial quotients
`S ⧸ I`.** -/
theorem stanleyDepth_quotient_eq_sSup_intervalPartition
    {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I) :
    stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
      (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) =
      sSup {d : ℕ∞ | ∃ (r : ℕ) (u v : Fin r → Finset σ),
        IsIntervalPartition {w : Finset σ | squarefreeMonomial K w ∉ I} u v ∧
        d = decompStanleyDepth v} := by
  rw [stanleyDepth_quotient_eq_sSup_conePartition hI.isMonomialIdeal]
  refine sSup_conePartition_eq_sSup_intervalPartition fun γ ↦ ?_
  exact not_congr hI.monomial_one_mem_iff_squarefreeMonomial_mem

/-- **Herzog--Vlădoiu--Zheng interval-partition formula for squarefree monomial ideals
`J ⊆ S`.** -/
theorem stanleyDepth_ideal_eq_sSup_intervalPartition
    {J : Ideal (MvPolynomial σ K)} (hJ : IsSquarefreeMonomialIdeal J) :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
      (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) =
      sSup {d : ℕ∞ | ∃ (r : ℕ) (u v : Fin r → Finset σ),
        IsIntervalPartition {w : Finset σ | squarefreeMonomial K w ∈ J} u v ∧
        d = decompStanleyDepth v} := by
  rw [stanleyDepth_ideal_eq_sSup_conePartition hJ.isMonomialIdeal]
  refine sSup_conePartition_eq_sSup_intervalPartition fun γ ↦ ?_
  exact hJ.monomial_one_mem_iff_squarefreeMonomial_mem

/-- Lower bound on `stanleyDepth` of `J / I` from an interval partition. -/
theorem IsIntervalPartition.le_stanleyDepth_monomialSubquotient
    {I J : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) {r : ℕ} {u v : Fin r → Finset σ}
    (hP : IsIntervalPartition
      {w : Finset σ | squarefreeMonomial K w ∈ J ∧ squarefreeMonomial K w ∉ I} u v) :
    decompStanleyDepth v ≤
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))) := by
  rw [stanleyDepth_monomialSubquotient_eq_sSup_intervalPartition hI hJ]
  exact le_sSup ⟨r, u, v, hP, rfl⟩

/-- Lower bound on `stanleyDepth` of `S ⧸ I` from an interval partition. -/
theorem IsIntervalPartition.le_stanleyDepth_quotient
    {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    {r : ℕ} {u v : Fin r → Finset σ}
    (hP : IsIntervalPartition {w : Finset σ | squarefreeMonomial K w ∉ I} u v) :
    decompStanleyDepth v ≤
      stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  rw [stanleyDepth_quotient_eq_sSup_intervalPartition hI]
  exact le_sSup ⟨r, u, v, hP, rfl⟩

/-- Lower bound on `stanleyDepth` of `J` from an interval partition. -/
theorem IsIntervalPartition.le_stanleyDepth_ideal
    {J : Ideal (MvPolynomial σ K)} (hJ : IsSquarefreeMonomialIdeal J)
    {r : ℕ} {u v : Fin r → Finset σ}
    (hP : IsIntervalPartition {w : Finset σ | squarefreeMonomial K w ∈ J} u v) :
    decompStanleyDepth v ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  rw [stanleyDepth_ideal_eq_sSup_intervalPartition hJ]
  exact le_sSup ⟨r, u, v, hP, rfl⟩

/-- Upper bound on `stanleyDepth` of `J / I` by bounding every interval partition. -/
theorem stanleyDepth_monomialSubquotient_le_of_intervalPartition
    {I J : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) {d : ℕ∞}
    (h : ∀ (r : ℕ) (u v : Fin r → Finset σ),
      IsIntervalPartition
        {w : Finset σ | squarefreeMonomial K w ∈ J ∧ squarefreeMonomial K w ∉ I} u v →
      decompStanleyDepth v ≤ d) :
    stanleyDepth (quotientMultigradedPiece
      (submoduleMultigradedPiece (multigradedPiece K σ)
        (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
      (Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))) ≤ d := by
  rw [stanleyDepth_monomialSubquotient_eq_sSup_intervalPartition hI hJ]
  refine sSup_le ?_
  rintro _ ⟨r, u, v, hP, rfl⟩
  exact h r u v hP

/-- Upper bound on `stanleyDepth` of `S ⧸ I` by bounding every interval partition. -/
theorem stanleyDepth_quotient_le_of_intervalPartition
    {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I) {d : ℕ∞}
    (h : ∀ (r : ℕ) (u v : Fin r → Finset σ),
      IsIntervalPartition {w : Finset σ | squarefreeMonomial K w ∉ I} u v →
      decompStanleyDepth v ≤ d) :
    stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
      (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) ≤ d := by
  rw [stanleyDepth_quotient_eq_sSup_intervalPartition hI]
  refine sSup_le ?_
  rintro _ ⟨r, u, v, hP, rfl⟩
  exact h r u v hP

/-- Upper bound on `stanleyDepth` of `J` by bounding every interval partition. -/
theorem stanleyDepth_ideal_le_of_intervalPartition
    {J : Ideal (MvPolynomial σ K)} (hJ : IsSquarefreeMonomialIdeal J) {d : ℕ∞}
    (h : ∀ (r : ℕ) (u v : Fin r → Finset σ),
      IsIntervalPartition {w : Finset σ | squarefreeMonomial K w ∈ J} u v →
      decompStanleyDepth v ≤ d) :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
      (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) ≤ d := by
  rw [stanleyDepth_ideal_eq_sSup_intervalPartition hJ]
  refine sSup_le ?_
  rintro _ ⟨r, u, v, hP, rfl⟩
  exact h r u v hP

end HVZEquivalence

/-! ### 3. Singleton interval partitions and minimum-degree Stanley depth bound -/

section SingletonAndDegreeBound

/-- Every finite family `P : Set (Finset σ)` admits a singleton interval partition `[u i, u i]`. -/
theorem exists_isIntervalPartition_singleton {σ : Type*} {P : Set (Finset σ)} (hP : P.Finite) :
    ∃ (r : ℕ) (u : Fin r → Finset σ), IsIntervalPartition P u u := by
  classical
  let s : Finset (Finset σ) := hP.toFinset
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let u : Fin s.card → Finset σ := fun i ↦ (e i).val
  refine ⟨s.card, u, ?_⟩
  rw [isIntervalPartition_iff]
  refine ⟨fun i ↦ ⟨Finset.Subset.rfl, fun w huw hwu ↦ ?_⟩, fun w hwP ↦ ?_⟩
  · have hweq : w = u i := Finset.Subset.antisymm hwu huw
    rw [hweq]
    exact hP.mem_toFinset.mp (e i).property
  · have hws : w ∈ s := hP.mem_toFinset.mpr hwP
    refine ⟨e.symm ⟨w, hws⟩, ?_, fun i ⟨hi₁, hi₂⟩ ↦ ?_⟩
    · simp [u]
    · have hueq : u i = w := Finset.Subset.antisymm hi₁ hi₂
      exact e.eq_symm_apply.mpr (Subtype.ext hueq)

/-- If every squarefree monomial in a squarefree monomial ideal `J` (over `[Finite σ]`) has
degree at least `d`, then `(d : ℕ∞) ≤ stanleyDepth J`. -/
theorem le_stanleyDepth_ideal_of_forall_card_le {K σ : Type*} [Field K] [Finite σ]
    {J : Ideal (MvPolynomial σ K)} (hJ : IsSquarefreeMonomialIdeal J) {d : ℕ}
    (hd : ∀ w : Finset σ, squarefreeMonomial K w ∈ J → d ≤ w.card) :
    (d : ℕ∞) ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  cases nonempty_fintype σ
  obtain ⟨r, u, hP⟩ :=
    exists_isIntervalPartition_singleton (Set.toFinite {w : Finset σ | squarefreeMonomial K w ∈ J})
  refine le_trans ?_ (hP.le_stanleyDepth_ideal hJ)
  rw [le_decompStanleyDepth_iff]
  intro i
  exact Nat.cast_le.mpr (hd (u i) (hP.left_mem i))

end SingletonAndDegreeBound

/-! ### 4. Concrete `Fin 3` squarefree monomial ideal and interval partition witnesses -/

section Witnesses

private lemma squarefreeMonomial_mem_pathThree_iff (w : Finset (Fin 3)) :
    squarefreeMonomial ℚ w ∈
        Ideal.span {squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)),
          squarefreeMonomial ℚ ({1, 2} : Finset (Fin 3))} ↔
      ({0, 1} : Finset (Fin 3)) ⊆ w ∨ ({1, 2} : Finset (Fin 3)) ⊆ w := by
  let I : Ideal (MvPolynomial (Fin 3) ℚ) :=
    Ideal.span {squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)), squarefreeMonomial ℚ {1, 2}}
  refine ⟨fun hw ↦ ?_, fun hsub ↦ ?_⟩
  · have hIeq : I = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {finsetExp ({0, 1} : Finset (Fin 3)), finsetExp {1, 2}}) := by
      simp [I, squarefreeMonomial_eq_monomial_finsetExp]
    change squarefreeMonomial ℚ w ∈ I at hw
    rw [hIeq, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image] at hw
    have hsupp : finsetExp w ∈ (monomial (finsetExp w) (1 : ℚ)).support := by
      rw [support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self _
    obtain ⟨α, hα, hle⟩ := hw (finsetExp w) hsupp
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hα
    rcases hα with rfl | rfl
    · left
      rw [← Finset.coe_subset, ← support_finsetExp w]
      exact finsetExp_le_iff.mp hle
    · right
      rw [← Finset.coe_subset, ← support_finsetExp w]
      exact finsetExp_le_iff.mp hle
  · rcases hsub with h01 | h12
    · obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset ℚ h01
      rw [hq]
      exact Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_insert _ _))
    · obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset ℚ h12
      rw [hq]
      exact Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

private lemma isIntervalPartition_pathThree_quotient :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) :=
      Ideal.span {squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)), squarefreeMonomial ℚ {1, 2}}
    IsIntervalPartition {w : Finset (Fin 3) | squarefreeMonomial ℚ w ∉ I}
      ![∅, {1}] ![{0, 2}, {1}] := by
  intro I
  rw [isIntervalPartition_iff]
  refine ⟨fun i ↦ ?_, fun w hw ↦ ?_⟩
  · fin_cases i
    · refine ⟨by simp, fun w _ hw02 hmem ↦ ?_⟩
      rcases (squarefreeMonomial_mem_pathThree_iff w).mp hmem with h01 | h12
      · have h1 : (1 : Fin 3) ∈ w := h01 (by decide)
        exact absurd (hw02 h1) (by decide)
      · have h1 : (1 : Fin 3) ∈ w := h12 (by decide)
        exact absurd (hw02 h1) (by decide)
    · refine ⟨Finset.Subset.rfl, fun w h1w hw1 hmem ↦ ?_⟩
      have hweq : w = {1} := Finset.Subset.antisymm hw1 h1w
      subst hweq
      rcases (squarefreeMonomial_mem_pathThree_iff {1}).mp hmem with h01 | h12
      · have h0 : (0 : Fin 3) ∈ ({1} : Finset (Fin 3)) := h01 (by decide)
        exact absurd h0 (by decide)
      · have h2 : (2 : Fin 3) ∈ ({1} : Finset (Fin 3)) := h12 (by decide)
        exact absurd h2 (by decide)
  · have hnot : ¬ (({0, 1} : Finset (Fin 3)) ⊆ w ∨ ({1, 2} : Finset (Fin 3)) ⊆ w) := by
      intro hmem
      exact hw ((squarefreeMonomial_mem_pathThree_iff w).mpr hmem)
    by_cases h1 : (1 : Fin 3) ∈ w
    · have h0 : (0 : Fin 3) ∉ w := fun h0 ↦ hnot (Or.inl fun x hx ↦ by
        fin_cases x
        · exact h0
        · exact h1
        · exact absurd hx (by decide))
      have h2 : (2 : Fin 3) ∉ w := fun h2 ↦ hnot (Or.inr fun x hx ↦ by
        fin_cases x
        · exact absurd hx (by decide)
        · exact h1
        · exact h2)
      refine ⟨1, ⟨fun x hx ↦ (Finset.mem_singleton.mp hx).symm ▸ h1, fun x hx ↦ ?_⟩,
        fun i hi ↦ ?_⟩
      · fin_cases x
        · exact absurd hx h0
        · exact Finset.mem_singleton_self 1
        · exact absurd hx h2
      · fin_cases i
        · exact absurd (hi.2 h1) (by decide)
        · rfl
    · refine ⟨0, ⟨Finset.empty_subset w, fun x hx ↦ ?_⟩, fun i hi ↦ ?_⟩
      · fin_cases x
        · exact by decide
        · exact absurd hx h1
        · exact by decide
      · fin_cases i
        · rfl
        · exact absurd (hi.1 (Finset.mem_singleton_self 1)) h1

/-- Positive and negative `IsIntervalPartition` witnesses on `Fin 3` for the squarefree monomial
ideal `I = (X 0 * X 1, X 1 * X 2)` in `MvPolynomial (Fin 3) ℚ`. -/
theorem exists_isIntervalPartition_and_not :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) :=
      Ideal.span {squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)), squarefreeMonomial ℚ {1, 2}}
    (∃ (r : ℕ) (u v : Fin r → Finset (Fin 3)),
      IsIntervalPartition {w : Finset (Fin 3) | squarefreeMonomial ℚ w ∉ I} u v) ∧
    (∃ (r : ℕ) (u v : Fin r → Finset (Fin 3)),
      ¬ IsIntervalPartition {w : Finset (Fin 3) | squarefreeMonomial ℚ w ∉ I} u v) := by
  intro I
  refine ⟨⟨2, ![∅, {1}], ![{0, 2}, {1}], isIntervalPartition_pathThree_quotient⟩,
    ⟨1, ![∅], ![{0, 1, 2}], fun hP ↦ ?_⟩⟩
  have hmem01 : ({0, 1} : Finset (Fin 3)) ∈
      {w : Finset (Fin 3) | squarefreeMonomial ℚ w ∉ I} :=
    (hP.1 0).2 {0, 1} (Finset.empty_subset _) (by simp)
  exact hmem01 (Ideal.subset_span (Set.mem_insert _ _))

/-- On `MvPolynomial (Fin 3) ℚ` modulo `I = (X 0 * X 1, X 1 * X 2)`, the quotient has Stanley
depth `1`. -/
theorem stanleyDepth_quotient_pathThree_eq_one :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) :=
      Ideal.span {squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)), squarefreeMonomial ℚ {1, 2}}
    stanleyDepth (quotientMultigradedPiece (multigradedPiece ℚ (Fin 3))
      (I : Submodule (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))) = 1 := by
  intro I
  have hI : IsSquarefreeMonomialIdeal I := by
    simpa [I] using
      isSquarefreeMonomialIdeal_span_image (R := ℚ) {({0, 1} : Finset (Fin 3)), {1, 2}}
  refine le_antisymm ?_ ?_
  · refine stanleyDepth_quotient_le_of_intervalPartition hI fun r u v hP ↦ ?_
    have h1 : ({1} : Finset (Fin 3)) ∈ {w : Finset (Fin 3) | squarefreeMonomial ℚ w ∉ I} := by
      rw [Set.mem_ofPred_eq, squarefreeMonomial_mem_pathThree_iff]
      rintro (h01 | h12)
      · have h0 : (0 : Fin 3) ∈ ({1} : Finset (Fin 3)) := h01 (by decide)
        exact absurd h0 (by decide)
      · have h2 : (2 : Fin 3) ∈ ({1} : Finset (Fin 3)) := h12 (by decide)
        exact absurd h2 (by decide)
    obtain ⟨i, hi, _⟩ := hP.2 {1} h1
    have hvi : squarefreeMonomial ℚ (v i) ∉ I := hP.right_mem i
    have hv_sub : v i ⊆ {1} := by
      intro x hx
      fin_cases x
      · exfalso
        exact hvi ((squarefreeMonomial_mem_pathThree_iff (v i)).mpr (Or.inl fun y hy ↦ by
          fin_cases y
          · exact hx
          · exact hi.2 (Finset.mem_singleton_self 1)
          · exact absurd hy (by decide)))
      · exact Finset.mem_singleton_self 1
      · exfalso
        exact hvi ((squarefreeMonomial_mem_pathThree_iff (v i)).mpr (Or.inr fun y hy ↦ by
          fin_cases y
          · exact absurd hy (by decide)
          · exact hi.2 (Finset.mem_singleton_self 1)
          · exact hx))
    have hcard : (v i).card ≤ 1 := (Finset.card_le_card hv_sub).trans (by decide)
    exact (iInf_le (fun j : Fin r ↦ ((v j).card : ℕ∞)) i).trans (Nat.cast_le.mpr hcard)
  · have hle := isIntervalPartition_pathThree_quotient.le_stanleyDepth_quotient hI
    let v₀ : Fin 2 → Finset (Fin 3) := ![{0, 2}, {1}]
    have hdepth : decompStanleyDepth v₀ = 1 := by
      refine le_antisymm ?_ (le_decompStanleyDepth_iff.mpr fun i ↦ ?_)
      · rw [decompStanleyDepth_def]
        exact (iInf_le (fun j : Fin 2 ↦ ((v₀ j).card : ℕ∞)) 1).trans (by decide)
      · fin_cases i <;> decide
    exact hdepth ▸ hle

/-- Every squarefree monomial in `I = (X 0 * X 1, X 1 * X 2)` has degree at least `2`, so
`2 ≤ stanleyDepth I`. -/
theorem two_le_stanleyDepth_pathThree :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) :=
      Ideal.span {squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)), squarefreeMonomial ℚ {1, 2}}
    (2 : ℕ∞) ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece ℚ (Fin 3))
      (I : Submodule (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))) := by
  intro I
  have hI : IsSquarefreeMonomialIdeal I := by
    simpa [I] using
      isSquarefreeMonomialIdeal_span_image (R := ℚ) {({0, 1} : Finset (Fin 3)), {1, 2}}
  refine le_stanleyDepth_ideal_of_forall_card_le hI fun w hw ↦ ?_
  rcases (squarefreeMonomial_mem_pathThree_iff w).mp hw with h01 | h12
  · exact le_trans (by decide) (Finset.card_le_card h01)
  · exact le_trans (by decide) (Finset.card_le_card h12)

end Witnesses

end MvPolynomial
