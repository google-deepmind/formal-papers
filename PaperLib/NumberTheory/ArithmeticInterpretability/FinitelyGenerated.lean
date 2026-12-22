module

public import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.NumberTheory.NumberField.Basic

import PaperLib.ModelTheory.Interpretation.ParameterLiftTransitivity

/-!
# Finitely Generated Rings and Fields, Countability, and Polynomial Quotient Interpretations

This module develops finitely generated rings (`IsFinitelyGeneratedRing`), finitely generated
fields and division rings (`Field.FG`), countability and isomorphism transfer for finitely
generated rings, division rings, groups, and algebraic number fields, rational function field
witnesses (`RatFunc`), and the canonical $1$-dimensional quotient interpretation of any commutative
ring $R$ inside `Polynomial R` over the single parameter $\{X\}$ ($R[X] / (X) \cong R$).

## Main declarations

- `IsFinitelyGeneratedRing`, `isFinitelyGeneratedRing_iff`,
  `isFinitelyGeneratedRing_iff_exists_finite`, `IsFinitelyGeneratedRing.of_surjective`,
  `RingEquiv.isFinitelyGeneratedRing_iff`, `subalgebra_adjoin_int_toSubring`,
  `isFinitelyGeneratedRing_iff_finiteType_int`: finitely generated rings and their equivalence
  with `Algebra.FiniteType ℤ R` for arbitrary associative unital rings.
- `IsFinitelyGeneratedRing.of_addGroup_fg`, `IsFinitelyGeneratedRing.of_module_finite_int`,
  `isFinitelyGeneratedRing_int`, `IsFinitelyGeneratedRing.polynomial`,
  `isFinitelyGeneratedRing_polynomial_int`, `isFinitelyGeneratedRing_ringOfIntegers`,
  `IsFinitelyGeneratedRing.countable`, `not_isFinitelyGeneratedRing_rat`: permanence properties,
  countability, and separation of `Field.FG` from `IsFinitelyGeneratedRing` on `ℚ`.
- `Field.FG.of_surjective`, `RingEquiv.field_fg_iff`, `Field.FG.of_finite`,
  `IsFinitelyGeneratedRing.field_fg_of_isFractionRing`, `Field.instFieldFGRat`,
  `Field.FG.of_numberField`, `field_fg_ratFunc`, `Field.instFieldFGRatFuncRat`, `infinite_ratFunc`,
  `ringChar_ratFunc`, `Field.FG.countable`, `not_field_fg_fractionRing_mvPolynomial_set_nat`,
  `Group.FG.countable`, `MulEquiv.group_fg_iff`, `MulEquiv.isSolvable_iff`,
  `NumberField.countable`, `RingEquiv.numberField_iff`: finite generation, countability,
  characteristic, and isomorphism invariance for fields, groups, and number fields.
- `Polynomial.eval_zero_eq_iff_exists_add_X_mul`, `FirstOrder.Ring.liftPolyFormulaWithX`,
  `FirstOrder.Ring.polyModXFormula`, `FirstOrder.Ring.polyModXFunFormula`,
  `FirstOrder.Ring.ringInPolynomialInterpretation`,
  `FirstOrder.Ring.isInterpretableIn_ring_polynomial`,
  `FirstOrder.Ring.interpretable_ring_polynomial`,
  `FirstOrder.Ring.isInterpretableIn_int_polynomial_int`,
  `FirstOrder.Ring.interpretable_int_polynomial_int`: constant-term quotient interpretation of $R$
  in $R[X]$ over $\{X\}$.
-/

@[expose] public section

section CountableIteratedClosure

private def iterClosure {α : Type*} (step : Set α → Set α) (S : Set α) : Set α :=
  ⋃ n : ℕ, (step^[n]) S

private lemma subset_iterClosure {α : Type*} (step : Set α → Set α) (S : Set α) :
    S ⊆ iterClosure step S :=
  fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩

private lemma mem_iterClosure_of_const {α : Type*} (step : Set α → Set α) {S : Set α}
    {c : α} (hc : ∀ U : Set α, c ∈ step U) : c ∈ iterClosure step S :=
  Set.mem_iUnion.mpr ⟨1, by simpa [Function.iterate_succ_apply'] using hc S⟩

private lemma mem_iterClosure_of_unary {α : Type*} (step : Set α → Set α) {S : Set α}
    (f : α → α) (hf : ∀ (U : Set α) {x : α}, x ∈ U → f x ∈ step U)
    {x : α} (hx : x ∈ iterClosure step S) : f x ∈ iterClosure step S := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact hf _ hm

private lemma mem_iterClosure_of_binary {α : Type*} {step : Set α → Set α} {S : Set α}
    (hsub : ∀ U : Set α, U ⊆ step U)
    {op : α → α → α} (hop : ∀ (U : Set α) {x y : α}, x ∈ U → y ∈ U → op x y ∈ step U)
    {x y : α} (hx : x ∈ iterClosure step S) (hy : y ∈ iterClosure step S) :
    op x y ∈ iterClosure step S := by
  have hmono : Monotone fun n : ℕ ↦ (step^[n]) S :=
    monotone_nat_of_le_succ fun n ↦ by
      rw [Function.iterate_succ_apply']
      exact hsub _
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact hop _ (hmono (le_max_left m n) hm) (hmono (le_max_right m n) hn)

private lemma countable_of_univ_subset_iterClosure {α : Type*} {step : Set α → Set α}
    {S : Set α} (hS : S.Countable)
    (hstep : ∀ {U : Set α}, U.Countable → (step U).Countable)
    (huniv : ∀ x : α, x ∈ iterClosure step S) : Countable α := by
  have hcnt : ∀ n : ℕ, ((step^[n]) S).Countable := fun n ↦ by
    induction n with
    | zero => exact hS
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep ih
  have heq : (Set.univ : Set α) = iterClosure step S :=
    (Set.eq_univ_iff_forall.mpr huniv).symm
  have hcnt_univ : (Set.univ : Set α).Countable := by
    rw [heq]
    exact Set.countable_iUnion hcnt
  exact Set.countable_univ_iff.mp hcnt_univ

end CountableIteratedClosure

section FinitelyGeneratedRings

open scoped BigOperators

/-- A ring $R$ is *finitely generated as a ring* if there exists a finite subset `S : Finset R`
whose subring closure `Subring.closure (S : Set R)` is the whole ring `⊤`. -/
def IsFinitelyGeneratedRing (R : Type*) [Ring R] : Prop :=
  ∃ S : Finset R, Subring.closure (S : Set R) = ⊤

/-- Definitional characterization of `IsFinitelyGeneratedRing`. -/
@[simp, grind =]
lemma isFinitelyGeneratedRing_iff (R : Type*) [Ring R] :
    IsFinitelyGeneratedRing R ↔ ∃ S : Finset R, Subring.closure (S : Set R) = ⊤ := Iff.rfl

/-- Characterization of `IsFinitelyGeneratedRing` via a `Set.Finite` generating set. -/
theorem isFinitelyGeneratedRing_iff_exists_finite (R : Type*) [Ring R] :
    IsFinitelyGeneratedRing R ↔ ∃ S : Set R, S.Finite ∧ Subring.closure S = ⊤ := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S, S.finite_toSet, hS⟩, fun ⟨S, hfin, hS⟩ ↦ ?_⟩
  exact ⟨hfin.toFinset, by rwa [Set.Finite.coe_toFinset]⟩

/-- Surjective ring homomorphisms preserve `IsFinitelyGeneratedRing`. -/
theorem IsFinitelyGeneratedRing.of_surjective {R S : Type*} [Ring R] [Ring S]
    (hR : IsFinitelyGeneratedRing R) (f : R →+* S) (hf : Function.Surjective f) :
    IsFinitelyGeneratedRing S := by
  classical
  obtain ⟨T, hT⟩ := hR
  refine ⟨T.image f, ?_⟩
  rw [Finset.coe_image, ← f.map_closure, hT]
  ext y
  simp only [Subring.mem_map, Subring.mem_top, true_and, iff_true]
  exact hf y

/-- Ring isomorphisms preserve and reflect `IsFinitelyGeneratedRing`. -/
theorem RingEquiv.isFinitelyGeneratedRing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    IsFinitelyGeneratedRing R ↔ IsFinitelyGeneratedRing S :=
  ⟨fun h ↦ h.of_surjective e.toRingHom e.surjective,
   fun h ↦ h.of_surjective e.symm.toRingHom e.symm.surjective⟩

/-- For any subset `s` of a ring `R`, the underlying subring of `Algebra.adjoin ℤ s` coincides
with `Subring.closure s`. -/
theorem subalgebra_adjoin_int_toSubring {R : Type*} [Ring R] (s : Set R) :
    (Algebra.adjoin ℤ s).toSubring = Subring.closure s := by
  rw [Algebra.adjoin_int]
  rfl

/-- A ring `R` is finitely generated as a ring if and only if `R` is a finitely generated
$\mathbb{Z}$-algebra (`Algebra.FiniteType ℤ R`). -/
theorem isFinitelyGeneratedRing_iff_finiteType_int (R : Type*) [Ring R] :
    IsFinitelyGeneratedRing R ↔ Algebra.FiniteType ℤ R := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨⟨S, top_unique fun x _ ↦ ?_⟩⟩, fun ⟨⟨S, hS⟩⟩ ↦ ⟨S, ?_⟩⟩
  · have hx : x ∈ (Algebra.adjoin ℤ (S : Set R)).toSubring := by
      rw [subalgebra_adjoin_int_toSubring, hS]
      exact Subring.mem_top x
    exact hx
  · rw [← subalgebra_adjoin_int_toSubring, hS]
    rfl

/-- Every ring whose underlying additive group is finitely generated (`AddGroup.FG`) is finitely
generated as a ring. -/
theorem IsFinitelyGeneratedRing.of_addGroup_fg (R : Type*) [Ring R] [AddGroup.FG R] :
    IsFinitelyGeneratedRing R := by
  obtain ⟨_, S, _, hS⟩ := AddGroup.fg_iff'.mp ‹AddGroup.FG R›
  refine ⟨S, top_unique fun r _ ↦ ?_⟩
  have hle : AddSubgroup.closure (S : Set R) ≤ (Subring.closure (S : Set R)).toAddSubgroup :=
    (AddSubgroup.closure_le _).mpr Subring.subset_closure
  exact hle (hS.symm ▸ AddSubgroup.mem_top r)

/-- Every ring that is finitely generated as a $\mathbb{Z}$-module (`Module.Finite ℤ R`) is
finitely generated as a ring. -/
theorem IsFinitelyGeneratedRing.of_module_finite_int (R : Type*) [Ring R] [Module.Finite ℤ R] :
    IsFinitelyGeneratedRing R := by
  have : AddGroup.FG R := Module.Finite.iff_addGroup_fg.mp ‹Module.Finite ℤ R›
  exact IsFinitelyGeneratedRing.of_addGroup_fg R

/-- The ring of integers $\mathbb{Z}$ is finitely generated as a ring. -/
theorem isFinitelyGeneratedRing_int : IsFinitelyGeneratedRing ℤ :=
  ⟨∅, top_unique fun z _ ↦ by simpa using intCast_mem (⊥ : Subring ℤ) z⟩

/-- For any finitely generated ring `R`, the univariate polynomial ring `Polynomial R` is finitely
generated as a ring. -/
theorem IsFinitelyGeneratedRing.polynomial {R : Type*} [Ring R]
    (hR : IsFinitelyGeneratedRing R) : IsFinitelyGeneratedRing (Polynomial R) := by
  classical
  obtain ⟨S, hS⟩ := hR
  let T : Finset (Polynomial R) := insert Polynomial.X (S.image Polynomial.C)
  let W : Subring (Polynomial R) := Subring.closure (T : Set (Polynomial R))
  have hX : Polynomial.X ∈ W :=
    Subring.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hC : ∀ r : R, Polynomial.C r ∈ W := fun r ↦ by
    have hr : r ∈ Subring.closure (S : Set R) := hS.symm ▸ Subring.mem_top r
    have hmap : Polynomial.C r ∈ Subring.closure (Polynomial.C '' (S : Set R)) := by
      rw [← (Polynomial.C : R →+* Polynomial R).map_closure]
      exact Subring.mem_map.mpr ⟨r, hr, rfl⟩
    have hsub : Polynomial.C '' (S : Set R) ⊆ (T : Set (Polynomial R)) := by
      rw [← Finset.coe_image]
      exact Finset.coe_subset.mpr (Finset.subset_insert _ _)
    exact Subring.closure_mono hsub hmap
  refine ⟨T, top_unique fun p _ ↦ ?_⟩
  refine Polynomial.induction_on' p (fun p₁ p₂ h₁ h₂ ↦ W.add_mem h₁ h₂) fun n a ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  exact W.mul_mem (hC a) (W.pow_mem hX n)

/-- `Polynomial ℤ` is finitely generated as a ring. -/
theorem isFinitelyGeneratedRing_polynomial_int : IsFinitelyGeneratedRing (Polynomial ℤ) :=
  isFinitelyGeneratedRing_int.polynomial

/-- For every algebraic number field `K`, its ring of algebraic integers
`NumberField.RingOfIntegers K` is finitely generated as a ring. -/
theorem isFinitelyGeneratedRing_ringOfIntegers (K : Type*) [Field K] [NumberField K] :
    IsFinitelyGeneratedRing (NumberField.RingOfIntegers K) :=
  IsFinitelyGeneratedRing.of_addGroup_fg (NumberField.RingOfIntegers K)

private def ringClosureStep {R : Type*} [Ring R] (U : Set R) : Set R :=
  insert 0 (insert 1 U) ∪ Neg.neg '' U ∪ Set.image2 (· + ·) U U ∪ Set.image2 (· * ·) U U

private lemma subset_ringClosureStep {R : Type*} [Ring R] (U : Set R) :
    U ⊆ ringClosureStep U := fun _ hx ↦
  Or.inl (Or.inl (Or.inl (Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem 1 hx))))

/-- Every finitely generated ring is countable. -/
theorem IsFinitelyGeneratedRing.countable {R : Type*} [Ring R] (hR : IsFinitelyGeneratedRing R) :
    Countable R := by
  obtain ⟨S, hS⟩ := hR
  let W : Subring R :=
    { carrier := iterClosure ringClosureStep (S : Set R)
      mul_mem' := fun hx hy ↦ mem_iterClosure_of_binary subset_ringClosureStep
        (fun _ _ _ hx' hy' ↦ Or.inr ⟨_, hx', _, hy', rfl⟩) hx hy
      one_mem' := mem_iterClosure_of_const ringClosureStep fun U ↦
        Or.inl (Or.inl (Or.inl (Set.mem_insert_of_mem 0 (Set.mem_insert 1 U))))
      add_mem' := fun hx hy ↦ mem_iterClosure_of_binary subset_ringClosureStep
        (fun _ _ _ hx' hy' ↦ Or.inl (Or.inr ⟨_, hx', _, hy', rfl⟩)) hx hy
      zero_mem' := mem_iterClosure_of_const ringClosureStep fun U ↦
        Or.inl (Or.inl (Or.inl (Set.mem_insert 0 (insert 1 U))))
      neg_mem' := fun hx ↦ mem_iterClosure_of_unary ringClosureStep Neg.neg
        (fun _ _ hx' ↦ Or.inl (Or.inl (Or.inr ⟨_, hx', rfl⟩))) hx }
  have hle : Subring.closure (S : Set R) ≤ W :=
    Subring.closure_le.mpr (subset_iterClosure ringClosureStep (S : Set R))
  rw [hS] at hle
  exact countable_of_univ_subset_iterClosure S.countable_toSet
    (fun hU ↦ ((((hU.insert 1).insert 0).union (hU.image _)).union
      (Set.Countable.image2 hU hU _)).union (Set.Countable.image2 hU hU _))
    fun x ↦ hle (Subring.mem_top x)

/-- The field of rational numbers $\mathbb{Q}$ is not finitely generated as a ring. -/
theorem not_isFinitelyGeneratedRing_rat : ¬ IsFinitelyGeneratedRing ℚ := by
  rintro ⟨S, hS⟩
  let D : ℕ := ∏ q ∈ S, q.den
  have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ q.den_pos
  let B : Subring ℚ :=
    { carrier := {x : ℚ | ∃ (m : ℤ) (k : ℕ), x * (D : ℚ) ^ k = (m : ℚ)}
      mul_mem' := by
        rintro x y ⟨m₁, k₁, hx⟩ ⟨m₂, k₂, hy⟩
        refine ⟨m₁ * m₂, k₁ + k₂, ?_⟩
        calc
          x * y * (D : ℚ) ^ (k₁ + k₂) = (x * (D : ℚ) ^ k₁) * (y * (D : ℚ) ^ k₂) := by
            rw [pow_add]; ring
          _ = ((m₁ * m₂ : ℤ) : ℚ) := by rw [hx, hy]; push_cast; rfl
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro x y ⟨m₁, k₁, hx⟩ ⟨m₂, k₂, hy⟩
        refine ⟨m₁ * (D : ℤ) ^ k₂ + m₂ * (D : ℤ) ^ k₁, k₁ + k₂, ?_⟩
        calc
          (x + y) * (D : ℚ) ^ (k₁ + k₂) =
              (x * (D : ℚ) ^ k₁) * (D : ℚ) ^ k₂ + (y * (D : ℚ) ^ k₂) * (D : ℚ) ^ k₁ := by
            rw [pow_add]; ring
          _ = ((m₁ * (D : ℤ) ^ k₂ + m₂ * (D : ℤ) ^ k₁ : ℤ) : ℚ) := by
            rw [hx, hy]; push_cast; ring
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro x ⟨m, k, hx⟩
        exact ⟨-m, k, by push_cast; linarith⟩ }
  have hle : Subring.closure (S : Set ℚ) ≤ B := by
    rw [Subring.closure_le]
    intro q hq
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r : ℚ ↦ r.den) (Finset.mem_coe.mp hq)
    have hD_eq : D = q.den * c := hc
    refine ⟨q.num * (c : ℤ), 1, ?_⟩
    rw [pow_one, hD_eq]
    push_cast
    calc
      q * ((q.den : ℚ) * (c : ℚ)) = (q * (q.den : ℚ)) * (c : ℚ) := by ring
      _ = (q.num : ℚ) * (c : ℚ) := by rw [Rat.mul_den_eq_num]
  rw [hS] at hle
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (D + 1)
  obtain ⟨m, k, hmk⟩ := hle (Subring.mem_top (p : ℚ)⁻¹)
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hclear : (D : ℚ) ^ k = (m : ℚ) * (p : ℚ) := by
    calc
      (D : ℚ) ^ k = (p : ℚ) * ((p : ℚ)⁻¹ * (D : ℚ) ^ k) := by
        rw [← mul_assoc, mul_inv_cancel₀ hp_q, one_mul]
      _ = (m : ℚ) * (p : ℚ) := by rw [hmk, mul_comm]
  have hint : ((D ^ k : ℕ) : ℤ) = (p : ℤ) * m := by
    have hq : (((D ^ k : ℕ) : ℤ) : ℚ) = (((p : ℤ) * m : ℤ) : ℚ) := by
      push_cast
      linarith
    exact Int.cast_injective hq
  have hdvd_int : (p : ℤ) ∣ ((D ^ k : ℕ) : ℤ) := ⟨m, hint⟩
  have hdvd_pow : p ∣ D ^ k := Int.ofNat_dvd.mp hdvd_int
  have hdvd_D : p ∣ D := hp_prime.dvd_of_dvd_pow hdvd_pow
  have hle_D : p ≤ D := Nat.le_of_dvd hD_pos hdvd_D
  omega

/-- Positive witness for `IsFinitelyGeneratedRing` on a nontrivial ring. -/
theorem exists_nontrivial_isFinitelyGeneratedRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), IsFinitelyGeneratedRing R :=
  ⟨Polynomial ℤ, inferInstance, inferInstance, isFinitelyGeneratedRing_polynomial_int⟩

/-- Negative witness for `IsFinitelyGeneratedRing` on a nontrivial ring. -/
theorem exists_nontrivial_not_isFinitelyGeneratedRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ IsFinitelyGeneratedRing R :=
  ⟨ℚ, inferInstance, inferInstance, not_isFinitelyGeneratedRing_rat⟩

end FinitelyGeneratedRings

section FinitelyGeneratedFieldsAndGroups

/-- Surjective division-ring homomorphisms preserve `Field.FG`. -/
theorem Field.FG.of_surjective {F E : Type*} [DivisionRing F] [DivisionRing E] [Field.FG F]
    (f : F →+* E) (hf : Function.Surjective f) : Field.FG E := by
  classical
  obtain ⟨S, hS⟩ := (Field.fg_iff F).mp ‹Field.FG F›
  refine (Field.fg_iff E).mpr ⟨S.image f, ?_⟩
  rw [Finset.coe_image, ← f.map_field_closure, hS]
  ext y
  simp only [Subfield.mem_map, Subfield.mem_top, true_and, iff_true]
  exact hf y

/-- Ring isomorphisms between division rings preserve and reflect `Field.FG`. -/
theorem RingEquiv.field_fg_iff {F E : Type*} [DivisionRing F] [DivisionRing E] (e : F ≃+* E) :
    Field.FG F ↔ Field.FG E :=
  ⟨fun _ ↦ Field.FG.of_surjective e.toRingHom e.surjective,
   fun _ ↦ Field.FG.of_surjective e.symm.toRingHom e.symm.surjective⟩

/-- Every finite division ring is finitely generated (`Field.FG`). -/
theorem Field.FG.of_finite (F : Type*) [DivisionRing F] [Finite F] : Field.FG F := by
  cases nonempty_fintype F
  exact ⟨Finset.univ, by simp⟩

/-- Any field of fractions `K` (`[IsFractionRing R K]`) of a finitely generated commutative ring
`R` is a finitely generated field (`Field.FG K`). -/
theorem IsFinitelyGeneratedRing.field_fg_of_isFractionRing {R K : Type*}
    [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hR : IsFinitelyGeneratedRing R) : Field.FG K := by
  classical
  obtain ⟨S, hS⟩ := hR
  let L : Subfield K := Subfield.closure ↑(S.image (algebraMap R K))
  have halg : ∀ r : R, algebraMap R K r ∈ L := fun r ↦ by
    have hr : r ∈ Subring.closure (S : Set R) := hS.symm ▸ Subring.mem_top r
    have hmap : algebraMap R K r ∈
        Subring.closure ((algebraMap R K) '' (S : Set R)) := by
      rw [← (algebraMap R K).map_closure]
      exact Subring.mem_map.mpr ⟨r, hr, rfl⟩
    rw [← Finset.coe_image] at hmap
    exact Subfield.subring_closure_le _ hmap
  refine ⟨S.image (algebraMap R K), top_unique fun x _ ↦ ?_⟩
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  exact L.div_mem (halg a) (halg b)

namespace Field

/-- The field of rational numbers $\mathbb{Q}$ is finitely generated as a field (`Field.FG ℚ`). -/
instance instFieldFGRat : Field.FG ℚ :=
  isFinitelyGeneratedRing_int.field_fg_of_isFractionRing

end Field

/-- Every algebraic number field `K` is finitely generated as a field (`Field.FG K`). -/
theorem Field.FG.of_numberField (K : Type*) [Field K] [NumberField K] : Field.FG K :=
  (isFinitelyGeneratedRing_ringOfIntegers K).field_fg_of_isFractionRing

/-- For any finitely generated field `F`, the rational function field `RatFunc F` is finitely
generated (`Field.FG (RatFunc F)`). -/
theorem field_fg_ratFunc (F : Type*) [Field F] [Field.FG F] : Field.FG (RatFunc F) := by
  classical
  obtain ⟨S, hS⟩ := (Field.fg_iff F).mp ‹Field.FG F›
  let x₀ : RatFunc F := algebraMap (Polynomial F) (RatFunc F) Polynomial.X
  let T : Finset (RatFunc F) := insert x₀ (S.image (algebraMap F (RatFunc F)))
  let L : Subfield (RatFunc F) := Subfield.closure (T : Set (RatFunc F))
  have hX : x₀ ∈ L := Subfield.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hF : ∀ c : F, algebraMap F (RatFunc F) c ∈ L := fun c ↦ by
    have hc : c ∈ Subfield.closure (S : Set F) := hS.symm ▸ Subfield.mem_top c
    have hmap : algebraMap F (RatFunc F) c ∈
        Subfield.closure ((algebraMap F (RatFunc F)) '' (S : Set F)) := by
      rw [← (algebraMap F (RatFunc F)).map_field_closure]
      exact Subfield.mem_map.mpr ⟨c, hc, rfl⟩
    have hsub : (algebraMap F (RatFunc F)) '' (S : Set F) ⊆ (T : Set (RatFunc F)) := by
      rw [← Finset.coe_image]
      exact Finset.coe_subset.mpr (Finset.subset_insert _ _)
    exact Subfield.closure_mono hsub hmap
  have hPoly : ∀ p : Polynomial F, algebraMap (Polynomial F) (RatFunc F) p ∈ L := fun p ↦ by
    refine Polynomial.induction_on p (fun c ↦ ?_) (fun p₁ p₂ h₁ h₂ ↦ ?_) (fun n c ih ↦ ?_)
    · rw [← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F (Polynomial F) (RatFunc F)]
      exact hF c
    · rw [map_add]
      exact L.add_mem h₁ h₂
    · rw [pow_succ, ← mul_assoc, map_mul]
      exact L.mul_mem ih hX
  refine ⟨T, top_unique fun y _ ↦ ?_⟩
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial F) y
  exact L.div_mem (hPoly p) (hPoly q)

namespace Field

/-- `RatFunc ℚ` is a finitely generated field (`Field.FG`). -/
instance instFieldFGRatFuncRat : Field.FG (RatFunc ℚ) :=
  field_fg_ratFunc ℚ

end Field

/-- Over any field `F` (finite or infinite), the rational function field `RatFunc F` is
infinite. -/
theorem infinite_ratFunc (F : Type*) [Field F] : Infinite (RatFunc F) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ n)) fun m n hmn ↦ ?_
  have hp : (Polynomial.X : Polynomial F) ^ m = Polynomial.X ^ n :=
    IsFractionRing.injective (Polynomial F) (RatFunc F) hmn
  by_contra hne
  have hc := congrArg (fun p : Polynomial F ↦ p.coeff m) hp
  simp only [Polynomial.coeff_X_pow, ↓reduceIte, hne] at hc
  exact one_ne_zero hc

/-- Over any field `F`, `RatFunc F` has the same characteristic as `F`. -/
theorem ringChar_ratFunc (F : Type*) [Field F] : ringChar (RatFunc F) = ringChar F :=
  (Algebra.ringChar_eq F (RatFunc F)).symm

private def subfieldClosureStep {F : Type*} [DivisionRing F] (U : Set F) : Set F :=
  insert 0 (insert 1 U) ∪ Neg.neg '' U ∪ Inv.inv '' U ∪
    Set.image2 (· + ·) U U ∪ Set.image2 (· * ·) U U

private lemma subset_subfieldClosureStep {F : Type*} [DivisionRing F] (U : Set F) :
    U ⊆ subfieldClosureStep U := fun _ hx ↦
  Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem 1 hx)))))

/-- Every finitely generated division ring (`Field.FG`) is countable. -/
theorem Field.FG.countable (F : Type*) [DivisionRing F] [Field.FG F] : Countable F := by
  obtain ⟨S, hS⟩ := (Field.fg_iff F).mp ‹Field.FG F›
  let W : Subfield F :=
    { carrier := iterClosure subfieldClosureStep (S : Set F)
      mul_mem' := fun hx hy ↦ mem_iterClosure_of_binary subset_subfieldClosureStep
        (fun _ _ _ hx' hy' ↦ Or.inr ⟨_, hx', _, hy', rfl⟩) hx hy
      one_mem' := mem_iterClosure_of_const subfieldClosureStep fun U ↦
        Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_insert_of_mem 0 (Set.mem_insert 1 U)))))
      add_mem' := fun hx hy ↦ mem_iterClosure_of_binary subset_subfieldClosureStep
        (fun _ _ _ hx' hy' ↦ Or.inl (Or.inr ⟨_, hx', _, hy', rfl⟩)) hx hy
      zero_mem' := mem_iterClosure_of_const subfieldClosureStep fun U ↦
        Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_insert 0 (insert 1 U)))))
      neg_mem' := fun hx ↦ mem_iterClosure_of_unary subfieldClosureStep Neg.neg
        (fun _ _ hx' ↦ Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hx', rfl⟩)))) hx
      inv_mem' := fun _ hx ↦ mem_iterClosure_of_unary subfieldClosureStep Inv.inv
        (fun _ _ hx' ↦ Or.inl (Or.inl (Or.inr ⟨_, hx', rfl⟩))) hx }
  have hle : Subfield.closure (S : Set F) ≤ W :=
    Subfield.closure_le.mpr (subset_iterClosure subfieldClosureStep (S : Set F))
  rw [hS] at hle
  exact countable_of_univ_subset_iterClosure S.countable_toSet
    (fun hU ↦ (((((hU.insert 1).insert 0).union (hU.image _)).union (hU.image _)).union
      (Set.Countable.image2 hU hU _)).union (Set.Countable.image2 hU hU _))
    fun x ↦ hle (Subfield.mem_top x)

/-- The fraction field of multivariate polynomials over $\mathbb{Q}$ in indeterminates indexed by
`Set ℕ` is not finitely generated as a field (`Field.FG`). -/
theorem not_field_fg_fractionRing_mvPolynomial_set_nat :
    ¬ Field.FG (FractionRing (MvPolynomial (Set ℕ) ℚ)) := fun h ↦ by
  have : Countable (FractionRing (MvPolynomial (Set ℕ) ℚ)) :=
    @Field.FG.countable _ _ h
  have hinj : Function.Injective
      ((algebraMap (MvPolynomial (Set ℕ) ℚ)
        (FractionRing (MvPolynomial (Set ℕ) ℚ))) ∘ MvPolynomial.X) :=
    (IsFractionRing.injective (MvPolynomial (Set ℕ) ℚ)
      (FractionRing (MvPolynomial (Set ℕ) ℚ))).comp MvPolynomial.X_injective
  have : Countable (Set ℕ) := hinj.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective g hg

/-- Negative witness for `Field.FG`: there exists a field `F` that is not finitely generated as a
field. -/
theorem exists_not_field_fg : ∃ (F : Type) (_ : Field F), ¬ Field.FG F :=
  ⟨FractionRing (MvPolynomial (Set ℕ) ℚ), inferInstance,
    not_field_fg_fractionRing_mvPolynomial_set_nat⟩

private def subgroupClosureStep {G : Type*} [Group G] (U : Set G) : Set G :=
  insert 1 U ∪ Inv.inv '' U ∪ Set.image2 (· * ·) U U

private lemma subset_subgroupClosureStep {G : Type*} [Group G] (U : Set G) :
    U ⊆ subgroupClosureStep U := fun _ hx ↦
  Or.inl (Or.inl (Set.mem_insert_of_mem 1 hx))

/-- Every finitely generated group (`Group.FG`) is countable. -/
theorem Group.FG.countable (G : Type*) [Group G] [Group.FG G] : Countable G := by
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp ‹Group.FG G›
  let W : Subgroup G :=
    { carrier := iterClosure subgroupClosureStep (S : Set G)
      mul_mem' := fun hx hy ↦ mem_iterClosure_of_binary subset_subgroupClosureStep
        (fun _ _ _ hx' hy' ↦ Or.inr ⟨_, hx', _, hy', rfl⟩) hx hy
      one_mem' := mem_iterClosure_of_const subgroupClosureStep fun U ↦
        Or.inl (Or.inl (Set.mem_insert 1 U))
      inv_mem' := fun hx ↦ mem_iterClosure_of_unary subgroupClosureStep Inv.inv
        (fun _ _ hx' ↦ Or.inl (Or.inr ⟨_, hx', rfl⟩)) hx }
  have hle : Subgroup.closure (S : Set G) ≤ W :=
    (Subgroup.closure_le W).mpr (subset_iterClosure subgroupClosureStep (S : Set G))
  rw [hS] at hle
  exact countable_of_univ_subset_iterClosure S.countable_toSet
    (fun hU ↦ ((hU.insert 1).union (hU.image _)).union (Set.Countable.image2 hU hU _))
    fun x ↦ hle (Subgroup.mem_top x)

/-- Multiplicative group isomorphisms preserve and reflect `Group.FG`. -/
theorem MulEquiv.group_fg_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.FG G ↔ Group.FG H :=
  ⟨fun _ ↦ Group.fg_of_surjective (f := e.toMonoidHom) e.surjective,
   fun _ ↦ Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

/-- Multiplicative group isomorphisms preserve and reflect `Group.IsSolvable`. -/
theorem MulEquiv.isSolvable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsSolvable G ↔ Group.IsSolvable H :=
  ⟨fun _ ↦ Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective,
   fun _ ↦ Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

/-- Every algebraic number field is countable. -/
theorem NumberField.countable (K : Type*) [Field K] [NumberField K] : Countable K := by
  have : Field.FG K := Field.FG.of_numberField K
  exact Field.FG.countable K

/-- Ring isomorphisms between fields preserve and reflect `NumberField`. -/
theorem RingEquiv.numberField_iff {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    NumberField K ↔ NumberField L :=
  ⟨fun _ ↦ NumberField.of_ringEquiv K L e, fun _ ↦ NumberField.of_ringEquiv L K e.symm⟩

end FinitelyGeneratedFieldsAndGroups

section PolynomialQuotientInterpretation

/-- Two polynomials $p_1, p_2 \in R[X]$ over a commutative ring $R$ have the same constant term
$p_1(0) = p_2(0)$ if and only if $p_1 = p_2 + X \cdot q$ for some $q \in R[X]$. -/
theorem Polynomial.eval_zero_eq_iff_exists_add_X_mul {R : Type*} [CommRing R]
    (p₁ p₂ : Polynomial R) :
    p₁.eval 0 = p₂.eval 0 ↔ ∃ q : Polynomial R, p₁ = p₂ + Polynomial.X * q := by
  refine ⟨fun h ↦ ?_, fun ⟨q, hq⟩ ↦ by rw [hq]; simp⟩
  have hroot : Polynomial.IsRoot (p₁ - p₂) 0 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    exact h
  have hdvd : Polynomial.X ∣ p₁ - p₂ := by
    simpa using Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨q, hq⟩ := hdvd
  exact ⟨q, eq_add_of_sub_eq' hq⟩

open FirstOrder FirstOrder.Language

namespace FirstOrder.Ring

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Substitutes the indeterminate $X \in R[X]$ as a constant parameter for the extra `Unit`
variable of a parameter-free `Language.ring` formula `φ : Language.ring.Formula (α ⊕ Unit)`. -/
noncomputable def liftPolyFormulaWithX (R : Type*) [CommRing R] {α : Type*}
    (φ : Language.ring.Formula (α ⊕ Unit)) :
    (Language.ring[[({Polynomial.X} : Set (Polynomial R))]]).Formula α :=
  let xSym : (Language.ring[[({Polynomial.X} : Set (Polynomial R))]]).Constants :=
    Sum.inr ⟨Polynomial.X, Set.mem_singleton _⟩
  ((Language.ring.lhomWithConstants
    ({Polynomial.X} : Set (Polynomial R))).onBoundedFormula φ).subst
    (Sum.elim Term.var (fun _ ↦ Constants.term xSym))

/-- Definitional characterization of `FirstOrder.Ring.liftPolyFormulaWithX`. -/
lemma liftPolyFormulaWithX_def (R : Type*) [CommRing R] {α : Type*}
    (φ : Language.ring.Formula (α ⊕ Unit)) :
    liftPolyFormulaWithX R φ =
      ((Language.ring.lhomWithConstants
        ({Polynomial.X} : Set (Polynomial R))).onBoundedFormula φ).subst
        (Sum.elim Term.var (fun _ ↦ Constants.term
          (Sum.inr ⟨Polynomial.X, Set.mem_singleton _⟩))) := rfl

/-- Realizing `liftPolyFormulaWithX R φ` at `v` coincides with realizing `φ` at
`Sum.elim v (fun _ ↦ Polynomial.X)`. -/
@[simp, grind =]
theorem realize_liftPolyFormulaWithX {R : Type*} [CommRing R] {α : Type*}
    (φ : Language.ring.Formula (α ⊕ Unit)) (v : α → Polynomial R) :
    (liftPolyFormulaWithX R φ).Realize v ↔ φ.Realize (Sum.elim v (fun _ ↦ Polynomial.X)) := by
  let xSym : (Language.ring[[({Polynomial.X} : Set (Polynomial R))]]).Constants :=
    Sum.inr ⟨Polynomial.X, Set.mem_singleton _⟩
  simp only [liftPolyFormulaWithX, Formula.Realize, BoundedFormula.realize_subst,
    LHom.realize_onBoundedFormula]
  have hfun : (fun a : α ⊕ Unit ↦
      Term.realize v (Sum.elim Term.var (fun _ : Unit ↦ Constants.term xSym) a)) =
      Sum.elim v (fun _ ↦ Polynomial.X) := funext fun
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  rw [hfun]

/-- Parameter-$\{X\}$ formula in `Language.ring[[{Polynomial.X}]]` expressing congruence modulo
$X$ of two `Language.ring` terms `t₁, t₂`. -/
noncomputable def polyModXFormula (R : Type*) [CommRing R] {α : Type*}
    (t₁ t₂ : Language.ring.Term (α ⊕ Unit)) :
    (Language.ring[[({Polynomial.X} : Set (Polynomial R))]]).Formula α :=
  let shift : (α ⊕ Unit) → ((α ⊕ Unit) ⊕ Fin 1) := Sum.inl
  liftPolyFormulaWithX R
    (BoundedFormula.ex
      (Term.bdEqual (t₁.relabel shift)
        (t₂.relabel shift + Term.var (Sum.inl (Sum.inr ())) * Term.var (Sum.inr 0))))

/-- Definitional characterization of `FirstOrder.Ring.polyModXFormula`. -/
lemma polyModXFormula_def (R : Type*) [CommRing R] {α : Type*}
    (t₁ t₂ : Language.ring.Term (α ⊕ Unit)) :
    polyModXFormula R t₁ t₂ =
      liftPolyFormulaWithX R
        (BoundedFormula.ex
          (Term.bdEqual (t₁.relabel Sum.inl)
            (t₂.relabel Sum.inl + Term.var (Sum.inl (Sum.inr ())) * Term.var (Sum.inr 0)))) := rfl

/-- `polyModXFormula R t₁ t₂` holds at an assignment `v` in `Polynomial R` if and only if the
realizations of `t₁` and `t₂` with parameter `Polynomial.X` have equal constant terms in `R`. -/
@[simp, grind =]
theorem realize_polyModXFormula {R : Type*} [CommRing R] {α : Type*}
    (t₁ t₂ : Language.ring.Term (α ⊕ Unit)) (v : α → Polynomial R) :
    (polyModXFormula R t₁ t₂).Realize v ↔
      (t₁.realize (Sum.elim v (fun _ ↦ Polynomial.X))).eval 0 =
        (t₂.realize (Sum.elim v (fun _ ↦ Polynomial.X))).eval 0 := by
  rw [polyModXFormula, realize_liftPolyFormulaWithX, Formula.Realize, BoundedFormula.realize_ex,
    Polynomial.eval_zero_eq_iff_exists_add_X_mul]
  refine exists_congr fun q ↦ ?_
  have hlast : ∀ f : Fin 0 → Polynomial R,
      Fin.snoc (α := fun _ ↦ Polynomial R) f q (0 : Fin 1) = q := fun _ ↦ rfl
  simp [BoundedFormula.realize_bdEqual, Term.realize_relabel, hlast]

/-- Atomic function-graph formulas for interpreting `R` in `Polynomial R` over `{Polynomial.X}`
via constant-term evaluation `eval 0`. -/
noncomputable def polyModXFunFormula (R : Type*) [CommRing R] :
    ∀ {l : ℕ}, Language.ring.Functions l →
      (Language.ring[[({Polynomial.X} : Set (Polynomial R))]]).Formula ((Fin l × Fin 1) ⊕ Fin 1)
  | _, .add =>
    polyModXFormula R
      (Term.var (Sum.inl (Sum.inl (0, 0))) + Term.var (Sum.inl (Sum.inl (1, 0))))
      (Term.var (Sum.inl (Sum.inr 0)))
  | _, .mul =>
    polyModXFormula R
      (Term.var (Sum.inl (Sum.inl (0, 0))) * Term.var (Sum.inl (Sum.inl (1, 0))))
      (Term.var (Sum.inl (Sum.inr 0)))
  | _, .neg =>
    polyModXFormula R
      (-Term.var (Sum.inl (Sum.inl (0, 0))))
      (Term.var (Sum.inl (Sum.inr 0)))
  | _, .zero =>
    polyModXFormula R 0 (Term.var (Sum.inl (Sum.inr 0)))
  | _, .one =>
    polyModXFormula R 1 (Term.var (Sum.inl (Sum.inr 0)))

/-- Graph formula of `polyModXFunFormula R` for ring addition. -/
@[simp, grind =]
lemma polyModXFunFormula_add (R : Type*) [CommRing R] :
    polyModXFunFormula R ringFunc.add =
      polyModXFormula R
        (Term.var (Sum.inl (Sum.inl (0, 0))) + Term.var (Sum.inl (Sum.inl (1, 0))))
        (Term.var (Sum.inl (Sum.inr 0))) := rfl

/-- Graph formula of `polyModXFunFormula R` for ring multiplication. -/
@[simp, grind =]
lemma polyModXFunFormula_mul (R : Type*) [CommRing R] :
    polyModXFunFormula R ringFunc.mul =
      polyModXFormula R
        (Term.var (Sum.inl (Sum.inl (0, 0))) * Term.var (Sum.inl (Sum.inl (1, 0))))
        (Term.var (Sum.inl (Sum.inr 0))) := rfl

/-- Graph formula of `polyModXFunFormula R` for additive negation. -/
@[simp, grind =]
lemma polyModXFunFormula_neg (R : Type*) [CommRing R] :
    polyModXFunFormula R ringFunc.neg =
      polyModXFormula R
        (-Term.var (Sum.inl (Sum.inl (0, 0))))
        (Term.var (Sum.inl (Sum.inr 0))) := rfl

/-- Graph formula of `polyModXFunFormula R` for the zero constant. -/
@[simp, grind =]
lemma polyModXFunFormula_zero (R : Type*) [CommRing R] :
    polyModXFunFormula R ringFunc.zero =
      polyModXFormula R 0 (Term.var (Sum.inl (Sum.inr 0))) := rfl

/-- Graph formula of `polyModXFunFormula R` for the unit constant. -/
@[simp, grind =]
lemma polyModXFunFormula_one (R : Type*) [CommRing R] :
    polyModXFunFormula R ringFunc.one =
      polyModXFormula R 1 (Term.var (Sum.inl (Sum.inr 0))) := rfl

/-- Realization of `polyModXFunFormula R f` agrees with the ring operations on `R` along
`eval 0`. -/
theorem realize_polyModXFunFormula_iff {R : Type*} [CommRing R]
    {l : ℕ} (f : Language.ring.Functions l)
    (x : Fin l → {v : Fin 1 → Polynomial R //
      (⊤ : (Language.ring[[({Polynomial.X} : Set (Polynomial R))]]).Formula (Fin 1)).Realize v})
    (y : {v : Fin 1 → Polynomial R //
      (⊤ : (Language.ring[[({Polynomial.X} : Set (Polynomial R))]]).Formula (Fin 1)).Realize v}) :
    (polyModXFunFormula R f).Realize
      (Sum.elim (fun p : Fin l × Fin 1 ↦ (x p.1).val p.2) y.val) ↔
      Structure.funMap f (fun i ↦ ((x i).val 0).eval 0) = (y.val 0).eval 0 := by
  cases f <;> simp

/-- Canonical $1$-dimensional quotient interpretation of any commutative ring `R` in `Polynomial R`
over the single parameter `{Polynomial.X}` via evaluation at $0$ ($R[X] / (X) \cong R$). -/
noncomputable def ringInPolynomialInterpretation (R : Type*) [CommRing R] :
    Interpretation Language.ring R Language.ring (Polynomial R)
      ({Polynomial.X} : Set (Polynomial R)) :=
  Interpretation.ofAtomic 1
    (⊤ : (Language.ring[[({Polynomial.X} : Set (Polynomial R))]]).Formula (Fin 1))
    (polyModXFormula R (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inr 0))))
    (fun x ↦ (x.val 0).eval 0)
    (fun r ↦ ⟨⟨![Polynomial.C r], Formula.realize_top.mpr trivial⟩, Polynomial.eval_C⟩)
    (fun x y ↦ by simp)
    (polyModXFunFormula R)
    (fun f x y ↦ realize_polyModXFunFormula_iff f x y)
    (fun r ↦ Empty.elim r)
    (fun r ↦ Empty.elim r)

/-- Definitional characterization of `FirstOrder.Ring.ringInPolynomialInterpretation`. -/
lemma ringInPolynomialInterpretation_def (R : Type*) [CommRing R] :
    ringInPolynomialInterpretation R =
      Interpretation.ofAtomic 1
        (⊤ : (Language.ring[[({Polynomial.X} : Set (Polynomial R))]]).Formula (Fin 1))
        (polyModXFormula R (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inr 0))))
        (fun x ↦ (x.val 0).eval 0)
        (fun r ↦ ⟨⟨![Polynomial.C r], Formula.realize_top.mpr trivial⟩, Polynomial.eval_C⟩)
        (fun x y ↦ by simp)
        (polyModXFunFormula R) (fun f x y ↦ realize_polyModXFunFormula_iff f x y)
        (fun r ↦ Empty.elim r) (fun r ↦ Empty.elim r) := rfl

/-- The interpretation `ringInPolynomialInterpretation R` has dimension `1`. -/
@[simp, grind =]
lemma ringInPolynomialInterpretation_dim (R : Type*) [CommRing R] :
    (ringInPolynomialInterpretation R).dim = 1 := rfl

/-- The domain formula of `ringInPolynomialInterpretation R` is `⊤`. -/
@[simp, grind =]
lemma ringInPolynomialInterpretation_domainFormula (R : Type*) [CommRing R] :
    (ringInPolynomialInterpretation R).domainFormula = ⊤ := rfl

/-- The equivalence formula of `ringInPolynomialInterpretation R` is congruence modulo `X`. -/
@[simp, grind =]
lemma ringInPolynomialInterpretation_equivFormula (R : Type*) [CommRing R] :
    (ringInPolynomialInterpretation R).equivFormula =
      polyModXFormula R (Term.var (Sum.inl (Sum.inl (0 : Fin 1))))
        (Term.var (Sum.inl (Sum.inr (0 : Fin 1)))) := rfl

/-- The coordinate map of `ringInPolynomialInterpretation R` evaluates the polynomial at `0`. -/
@[simp, grind =]
lemma ringInPolynomialInterpretation_coord (R : Type*) [CommRing R]
    (x : {v : Fin 1 → Polynomial R //
      (ringInPolynomialInterpretation R).domainFormula.Realize v}) :
    (ringInPolynomialInterpretation R).coord x = (x.val 0).eval 0 := rfl

/-- Every commutative ring `R` is interpretable in `Polynomial R` over `{Polynomial.X}` in
`Language.ring`. -/
theorem isInterpretableIn_ring_polynomial (R : Type*) [CommRing R] :
    IsInterpretableIn Language.ring R Language.ring (Polynomial R)
      ({Polynomial.X} : Set (Polynomial R)) :=
  (isInterpretableIn_iff Language.ring R Language.ring (Polynomial R)
    ({Polynomial.X} : Set (Polynomial R))).mpr ⟨ringInPolynomialInterpretation R⟩

/-- Every commutative ring `R` is interpretable with parameters in `Polynomial R` in
`Language.ring`. -/
theorem interpretable_ring_polynomial (R : Type*) [CommRing R] :
    Interpretable Language.ring R Language.ring (Polynomial R) :=
  Interpretable.of_isInterpretableIn (isInterpretableIn_ring_polynomial R)

/-- The ring $\mathbb{Z}$ is interpretable in `Polynomial ℤ` over `{Polynomial.X}` in
`Language.ring`. -/
theorem isInterpretableIn_int_polynomial_int :
    IsInterpretableIn Language.ring ℤ Language.ring (Polynomial ℤ)
      ({Polynomial.X} : Set (Polynomial ℤ)) :=
  isInterpretableIn_ring_polynomial ℤ

/-- The ring $\mathbb{Z}$ is interpretable with parameters in `Polynomial ℤ` in
`Language.ring`. -/
theorem interpretable_int_polynomial_int :
    Interpretable Language.ring ℤ Language.ring (Polynomial ℤ) :=
  interpretable_ring_polynomial ℤ

end FirstOrder.Ring

end PolynomialQuotientInterpretation
