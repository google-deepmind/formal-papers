module

public import PaperLib.GroupTheory.FinitelyPresentedSemigroup.Basic
public import PaperLib.GroupTheory.FinitelyPresentedSemigroup.FreeInverse
public import PaperLib.GroupTheory.Semigroup.InverseHull
public import PaperLib.GroupTheory.Semigroup.MunnSemilattice

/-!
# Semilattices, Sign Classification, and Schein's Non-Finite Presentability Theorem

This module develops commutative-band semilattices (`Semigroup.IsSemilattice`), finitely generated
inverse subsemigroups (`InverseSemigroup.InverseSubsemigroup.FG`), the sign classification and
incomparable-idempotent algebra on `InverseSemigroup.MonogenicFreeInverse` ($FI_1$), Schein's
positive semigroup presentation of $FI_1$, Schein's partial transformations $\alpha_n, \beta_n$ on
$\{0, \dots, n\}$, and Schein's theorem (1975) that neither $FI_1$ nor any free inverse semigroup
`FreeInverseSemigroup X` on a nonempty alphabet `X` is finitely presented as a semigroup.

## Main declarations

- `Semigroup.IsSemilattice`, `Semigroup.isSemilattice_iff_forall_isIdempotentElem`,
  `Semigroup.IsSemilattice.toSemilatticeInf`,
  `InverseSemigroup.InverseSubsemigroup.toSubsemigroup`,
  `InverseSemigroup.InverseSubsemigroup.toSubsemigroupMulEquiv`,
  `InverseSemigroup.InverseSubsemigroup.FG`,
  `InverseSemigroup.InverseSubsemigroup.fg_iff_exists_finset_closure`,
  `InverseSemigroup.InverseSubsemigroup.fg_iff_toSubsemigroup_fg`,
  `InverseSemigroup.InverseSubsemigroup.fg_iff_isMulFG`: semilattices and finitely generated
  inverse subsemigroups.
- `InverseSemigroup.MonogenicFreeInverse.IsPositiveElem`,
  `InverseSemigroup.MonogenicFreeInverse.IsNegativeElem`,
  `InverseSemigroup.MonogenicFreeInverse.HasSignZero`,
  `InverseSemigroup.MonogenicFreeInverse.hasSignZero_iff_isIdempotentElem`,
  `InverseSemigroup.MonogenicFreeInverse.sign_trichotomy`,
  `InverseSemigroup.MonogenicFreeInverse.AreIncomparableIdempotents`,
  `InverseSemigroup.MonogenicFreeInverse.areIncomparableIdempotents_iff_mul_neg`,
  `InverseSemigroup.MonogenicFreeInverse.finite_idempotents_subtype_iff`,
  `InverseSemigroup.MonogenicFreeInverse.infinite_idempotents_subtype_iff`,
  `InverseSemigroup.MonogenicFreeInverse.isDefinedByPresentation_monogenicFreeInverse`: sign
  classification, natural-order incomparability, and Schein's defining presentation of $FI_1$.
- `InverseSemigroup.MonogenicFreeInverse.scheinAlpha`,
  `InverseSemigroup.MonogenicFreeInverse.scheinBeta`,
  `InverseSemigroup.MonogenicFreeInverse.scheinPsi`,
  `InverseSemigroup.MonogenicFreeInverse.scheinAlpha_mul_scheinBeta_mul_scheinAlpha`,
  `InverseSemigroup.MonogenicFreeInverse.scheinBeta_mul_scheinAlpha_mul_scheinBeta`,
  `InverseSemigroup.MonogenicFreeInverse.scheinBeta_pow_comm_of_gt_or_add_le`,
  `InverseSemigroup.MonogenicFreeInverse.scheinBeta_pow_ne_comm_of_add_gt`: Schein's partial
  transformations and commutation / non-commutation laws on `Semigroup.PartialTrans (Fin (n + 1))`.
- `InverseSemigroup.MonogenicFreeInverse.not_isFinitelyPresented_monogenicFreeInverse`,
  `InverseSemigroup.not_isFinitelyPresented_freeInverseSemigroup_unit`,
  `InverseSemigroup.not_isFinitelyPresented_freeInverseSemigroup`,
  `InverseSemigroup.isFinitelyPresented_freeInverseSemigroup_of_isEmpty`,
  `scheinBeta_zero_mul_scheinAlpha_zero_mul_scheinBeta_zero_ne` (in namespace
  `InverseSemigroup.MonogenicFreeInverse`):
  Schein's non-finite presentability theorem and boundary sharpness checks.

## References

* Jung Won Cho, Nik Ruskuc, *On Finite Presentability of Subsemigroups of the Monogenic Free
  Inverse Semigroup*, arXiv:2404.05244 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
universe u v

/-! ### 1. Semilattices and Finitely Generated Inverse Subsemigroups -/

namespace Semigroup

/-- A semigroup `S` is a *semilattice* (commutative band) if every element is idempotent and
multiplication is commutative. -/
def IsSemilattice (S : Type u) [Semigroup S] : Prop := IsBand S ∧ ∀ x y : S, x * y = y * x

lemma isSemilattice_def (S : Type u) [Semigroup S] :
    IsSemilattice S = (IsBand S ∧ ∀ x y : S, x * y = y * x) := rfl

@[simp, grind =] theorem isSemilattice_iff {S : Type u} [Semigroup S] :
    IsSemilattice S ↔ IsBand S ∧ ∀ x y : S, x * y = y * x := Iff.rfl

/-- Every semilattice is a band. -/
theorem IsSemilattice.isBand {S : Type u} [Semigroup S] (h : IsSemilattice S) : IsBand S := h.1

/-- Multiplication in a semilattice is commutative. -/
theorem IsSemilattice.mul_comm {S : Type u} [Semigroup S] (h : IsSemilattice S) (x y : S) :
    x * y = y * x := h.2 x y

/-- `Semigroup.IsSemilattice` is preserved along multiplicative equivalences. -/
theorem mulEquiv_isSemilattice_iff {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (e : S ≃* T) : IsSemilattice S ↔ IsSemilattice T := by
  refine ⟨fun ⟨hB, hC⟩ ↦ ⟨isBand_iff.mpr fun t ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨hB, hC⟩ ↦ ⟨isBand_iff.mpr fun s ↦ ?_, fun x y ↦ ?_⟩⟩
  · obtain ⟨s, rfl⟩ := e.surjective t; rw [← map_mul, isBand_iff.mp hB s]
  · obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, hC a b]
  · exact e.injective (by rw [map_mul, isBand_iff.mp hB (e s)])
  · exact e.injective (by rw [map_mul, map_mul, hC (e x) (e y)])

/-- An inverse semigroup is a semilattice if and only if every element is idempotent. -/
theorem isSemilattice_iff_forall_isIdempotentElem {S : Type u} [InverseSemigroup S] :
    IsSemilattice S ↔ ∀ s : S, IsIdempotentElem s :=
  ⟨fun h s ↦ isBand_iff.mp h.1 s, fun h ↦
    ⟨isBand_iff.mpr fun s ↦ (h s).eq,
      fun x y ↦ InverseSemigroup.comm_of_idempotent (h x).eq (h y).eq⟩⟩

/-- Canonical `SemilatticeInf` structure on an inverse semigroup satisfying
`Semigroup.IsSemilattice`, with partial order `InverseSemigroup.NaturalLE` and meet `(· * ·)`. -/
@[instance_reducible]
def IsSemilattice.toSemilatticeInf {S : Type u} [InverseSemigroup S] (h : IsSemilattice S) :
    SemilatticeInf S :=
  InverseSemigroup.semilatticeInfOfAllIdempotent fun s ↦
    InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mpr
      (isSemilattice_iff_forall_isIdempotentElem.mp h s)

/-- In `h.toSemilatticeInf`, the partial order agrees with `InverseSemigroup.NaturalLE`. -/
@[grind =] theorem IsSemilattice.toSemilatticeInf_le_iff {S : Type u} [InverseSemigroup S]
    (h : IsSemilattice S) {a b : S} :
    @LE.le S h.toSemilatticeInf.toLE a b ↔ InverseSemigroup.NaturalLE a b := Iff.rfl

/-- In `h.toSemilatticeInf`, the binary meet `⊓` agrees with semigroup multiplication. -/
@[simp, grind =] theorem IsSemilattice.toSemilatticeInf_inf_eq {S : Type u} [InverseSemigroup S]
    (h : IsSemilattice S) (a b : S) :
    @Min.min S h.toSemilatticeInf.toMin a b = a * b := rfl

end Semigroup

namespace InverseSemigroup.InverseSubsemigroup

variable {I : Type u} [InverseSemigroup I]

/-- Underlying `Subsemigroup I` of a bundled `InverseSubsemigroup I`. -/
def toSubsemigroup (S : InverseSubsemigroup I) : Subsemigroup I where
  carrier := S.carrier
  mul_mem' ha hb := S.mul_mem ha hb

lemma toSubsemigroup_def (S : InverseSubsemigroup I) :
    S.toSubsemigroup = ⟨S.carrier, fun ha hb ↦ S.mul_mem ha hb⟩ := rfl

@[simp, grind =] theorem coe_toSubsemigroup (S : InverseSubsemigroup I) :
    (S.toSubsemigroup : Set I) = (S : Set I) := rfl

@[simp, grind =] theorem mem_toSubsemigroup_iff {S : InverseSubsemigroup I} {x : I} :
    x ∈ S.toSubsemigroup ↔ x ∈ S := Iff.rfl

/-- `InverseSubsemigroup.toSubsemigroup` is injective. -/
theorem toSubsemigroup_injective :
    Function.Injective (toSubsemigroup : InverseSubsemigroup I → Subsemigroup I) :=
  fun _ _ h ↦ InverseSubsemigroup.ext (congrArg SetLike.coe h)

/-- Canonical multiplicative isomorphism between `S : InverseSubsemigroup I` and
`S.toSubsemigroup`. -/
def toSubsemigroupMulEquiv (S : InverseSubsemigroup I) : S ≃* S.toSubsemigroup where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem toSubsemigroupMulEquiv_apply (S : InverseSubsemigroup I) (x : S) :
    S.toSubsemigroupMulEquiv x = ⟨x.val, x.property⟩ := rfl

@[simp, grind =] theorem toSubsemigroupMulEquiv_symm_apply (S : InverseSubsemigroup I)
    (x : S.toSubsemigroup) : S.toSubsemigroupMulEquiv.symm x = ⟨x.val, x.property⟩ := rfl

/-- An inverse subsemigroup `S` of `I` is *finitely generated* if there exists a finite subset
`A : Finset I` contained in `S` such that `A ∪ star '' A` generates `S` as a semigroup. -/
def FG (S : InverseSubsemigroup I) : Prop :=
  ∃ A : Finset I, (A : Set I) ⊆ S ∧
    Subsemigroup.closure ((A : Set I) ∪ star '' (A : Set I)) = S.toSubsemigroup

lemma fg_def (S : InverseSubsemigroup I) :
    S.FG = (∃ A : Finset I, (A : Set I) ⊆ S ∧
      Subsemigroup.closure ((A : Set I) ∪ star '' (A : Set I)) = S.toSubsemigroup) := rfl

/-- For any subset `A` of an inverse semigroup `I`, the underlying subsemigroup of
`InverseSubsemigroup.closure A` equals `Subsemigroup.closure (A ∪ star '' A)`. -/
theorem closure_toSubsemigroup_eq (A : Set I) :
    (closure A).toSubsemigroup = Subsemigroup.closure (A ∪ star '' A) := by
  let U := Subsemigroup.closure (A ∪ star '' A)
  have hstar : ∀ ⦃x : I⦄, x ∈ U → star x ∈ U := fun {x} hx ↦ by
    induction hx using Subsemigroup.closure_induction with
    | mem z hz =>
      rcases hz with hzA | ⟨a, haA, rfl⟩
      · exact Subsemigroup.subset_closure (Or.inr ⟨z, hzA, rfl⟩)
      · rw [star_star]; exact Subsemigroup.subset_closure (Or.inl haA)
    | mul _ _ _ _ ihu ihv => rw [star_mul]; exact U.mul_mem ihv ihu
  let U_inv : InverseSubsemigroup I := ⟨U.carrier, fun {_ _} ha hb ↦ U.mul_mem ha hb, hstar⟩
  have hcl_eq : closure A = U_inv := by
    refine le_antisymm (closure_le.mpr fun _ ha ↦ Subsemigroup.subset_closure (Or.inl ha)) ?_
    have hU_le : U ≤ (closure A).toSubsemigroup := Subsemigroup.closure_le.mpr fun _ hx ↦
      hx.elim (fun hxA ↦ mem_toSubsemigroup_iff.mpr (subset_closure hxA))
        fun ⟨_, haA, hEq⟩ ↦ mem_toSubsemigroup_iff.mpr
          (hEq ▸ (closure A).star_mem (subset_closure haA))
    exact fun _ hx ↦ hU_le hx
  exact (congrArg toSubsemigroup hcl_eq).trans (SetLike.ext' rfl)

/-- `S.FG` holds iff `S = InverseSubsemigroup.closure (A : Set I)` for some `A : Finset I`. -/
theorem fg_iff_exists_finset_closure {S : InverseSubsemigroup I} :
    S.FG ↔ ∃ A : Finset I, closure (A : Set I) = S := by
  rw [fg_def]
  exact ⟨fun ⟨A, _, hcl⟩ ↦ ⟨A, toSubsemigroup_injective (by rw [closure_toSubsemigroup_eq, hcl])⟩,
    fun ⟨A, hcl⟩ ↦ ⟨A, closure_le.mp hcl.le, by rw [← closure_toSubsemigroup_eq, hcl]⟩⟩

/-- `S` is finitely generated as an inverse subsemigroup iff `S.toSubsemigroup` is finitely
generated as a subsemigroup. -/
theorem fg_iff_toSubsemigroup_fg {S : InverseSubsemigroup I} :
    S.FG ↔ S.toSubsemigroup.FG := by
  rw [fg_def]
  refine ⟨fun ⟨A, _, hcl⟩ ↦ hcl ▸ Subsemigroup.fg_closure
      (A.finite_toSet.union (A.finite_toSet.image star)), fun hFG ↦ ?_⟩
  obtain ⟨A, hcl⟩ := Subsemigroup.fg_iff_finset.mp hFG
  have hAS : (A : Set I) ⊆ S := fun _ ha ↦
    mem_toSubsemigroup_iff.mp (hcl ▸ Subsemigroup.subset_closure ha)
  refine ⟨A, hAS, le_antisymm (Subsemigroup.closure_le.mpr ?_)
    (hcl ▸ Subsemigroup.closure_mono Set.subset_union_left)⟩
  rintro x (hxA | ⟨a, haA, rfl⟩); exacts [hAS hxA, S.star_mem (hAS haA)]

/-- `S.FG` holds iff `S` is finitely generated as a multiplicative carrier (`IsMulFG S`). -/
theorem fg_iff_isMulFG {S : InverseSubsemigroup I} : S.FG ↔ IsMulFG S := by
  rw [fg_iff_toSubsemigroup_fg, Subsemigroup.fg_def, isMulFG_congr S.toSubsemigroupMulEquiv]

end InverseSemigroup.InverseSubsemigroup

/-! ### 2. Sign Classification, Incomparable Idempotents, and Presentation of $FI_1$ -/

namespace InverseSemigroup.MonogenicFreeInverse

/-- An element `(-a, p, b)` of `MonogenicFreeInverse` is *positive* if `0 < p`. -/
def IsPositiveElem (x : MonogenicFreeInverse) : Prop := 0 < x.p

lemma isPositiveElem_def (x : MonogenicFreeInverse) : IsPositiveElem x = (0 < x.p) := rfl

@[simp, grind =] theorem isPositiveElem_iff {x : MonogenicFreeInverse} :
    IsPositiveElem x ↔ 0 < x.p := Iff.rfl

/-- An element `(-a, p, b)` of `MonogenicFreeInverse` is *negative* if `p < 0`. -/
def IsNegativeElem (x : MonogenicFreeInverse) : Prop := x.p < 0

lemma isNegativeElem_def (x : MonogenicFreeInverse) : IsNegativeElem x = (x.p < 0) := rfl

@[simp, grind =] theorem isNegativeElem_iff {x : MonogenicFreeInverse} :
    IsNegativeElem x ↔ x.p < 0 := Iff.rfl

/-- An element `(-a, p, b)` of `MonogenicFreeInverse` has *sign zero* if `p = 0`. -/
def HasSignZero (x : MonogenicFreeInverse) : Prop := x.p = 0

lemma hasSignZero_def (x : MonogenicFreeInverse) : HasSignZero x = (x.p = 0) := rfl

@[simp, grind =] theorem hasSignZero_iff {x : MonogenicFreeInverse} :
    HasSignZero x ↔ x.p = 0 := Iff.rfl

/-- An element of `MonogenicFreeInverse` has sign zero if and only if it is idempotent. -/
theorem hasSignZero_iff_isIdempotentElem {x : MonogenicFreeInverse} :
    HasSignZero x ↔ IsIdempotentElem x :=
  hasSignZero_iff.trans isIdempotentElem_iff_p_eq_zero.symm

/-- Every element of `MonogenicFreeInverse` is negative, of sign zero, or positive. -/
theorem sign_trichotomy (x : MonogenicFreeInverse) :
    IsNegativeElem x ∨ HasSignZero x ∨ IsPositiveElem x :=
  lt_trichotomy x.p 0

/-- A positive element of `MonogenicFreeInverse` is not negative. -/
theorem IsPositiveElem.not_isNegativeElem {x : MonogenicFreeInverse} (hx : IsPositiveElem x) :
    ¬ IsNegativeElem x :=
  not_lt_of_gt hx

/-- A positive element of `MonogenicFreeInverse` does not have sign zero. -/
theorem IsPositiveElem.not_hasSignZero {x : MonogenicFreeInverse} (hx : IsPositiveElem x) :
    ¬ HasSignZero x :=
  ne_of_gt hx

/-- A positive element of `MonogenicFreeInverse` is not idempotent. -/
theorem IsPositiveElem.not_isIdempotentElem {x : MonogenicFreeInverse} (hx : IsPositiveElem x) :
    ¬ IsIdempotentElem x := by
  rw [isIdempotentElem_iff_p_eq_zero]; exact ne_of_gt hx

/-- A negative element of `MonogenicFreeInverse` is not positive. -/
theorem IsNegativeElem.not_isPositiveElem {x : MonogenicFreeInverse} (hx : IsNegativeElem x) :
    ¬ IsPositiveElem x :=
  not_lt_of_gt hx

/-- A negative element of `MonogenicFreeInverse` does not have sign zero. -/
theorem IsNegativeElem.not_hasSignZero {x : MonogenicFreeInverse} (hx : IsNegativeElem x) :
    ¬ HasSignZero x :=
  ne_of_lt hx

/-- A negative element of `MonogenicFreeInverse` is not idempotent. -/
theorem IsNegativeElem.not_isIdempotentElem {x : MonogenicFreeInverse} (hx : IsNegativeElem x) :
    ¬ IsIdempotentElem x := by
  rw [isIdempotentElem_iff_p_eq_zero]; exact ne_of_lt hx

/-- Positive elements of `MonogenicFreeInverse` are closed under multiplication. -/
theorem IsPositiveElem.mul {x y : MonogenicFreeInverse}
    (hx : IsPositiveElem x) (hy : IsPositiveElem y) :
    IsPositiveElem (x * y) := by
  rw [isPositiveElem_iff, mul_p]; exact _root_.add_pos hx hy

/-- Negative elements of `MonogenicFreeInverse` are closed under multiplication. -/
theorem IsNegativeElem.mul {x y : MonogenicFreeInverse}
    (hx : IsNegativeElem x) (hy : IsNegativeElem y) :
    IsNegativeElem (x * y) := by
  rw [isNegativeElem_iff, mul_p]; exact add_neg hx hy

/-- The reflection automorphism `swapMulEquiv` sends negative elements to positive elements and
conversely. -/
@[grind =] theorem isPositiveElem_swapMulEquiv_iff {x : MonogenicFreeInverse} :
    IsPositiveElem (swapMulEquiv x) ↔ IsNegativeElem x := by
  rw [isPositiveElem_iff, isNegativeElem_iff, swapMulEquiv_p, neg_pos]

/-- The reflection automorphism `swapMulEquiv` sends positive elements to negative elements and
conversely. -/
@[grind =] theorem isNegativeElem_swapMulEquiv_iff {x : MonogenicFreeInverse} :
    IsNegativeElem (swapMulEquiv x) ↔ IsPositiveElem x := by
  rw [isNegativeElem_iff, isPositiveElem_iff, swapMulEquiv_p, neg_lt_zero]

/-- The reflection automorphism `swapMulEquiv` preserves sign zero. -/
@[grind =] theorem hasSignZero_swapMulEquiv_iff {x : MonogenicFreeInverse} :
    HasSignZero (swapMulEquiv x) ↔ HasSignZero x := by
  rw [hasSignZero_iff, hasSignZero_iff, swapMulEquiv_p, neg_eq_zero]

/-- Semigroup inversion `star` interchanges positive and negative elements. -/
@[grind =] theorem isPositiveElem_star_iff {x : MonogenicFreeInverse} :
    IsPositiveElem (star x) ↔ IsNegativeElem x := by
  rw [isPositiveElem_iff, isNegativeElem_iff, star_p, neg_pos]

/-- Semigroup inversion `star` interchanges negative and positive elements. -/
@[grind =] theorem isNegativeElem_star_iff {x : MonogenicFreeInverse} :
    IsNegativeElem (star x) ↔ IsPositiveElem x := by
  rw [isNegativeElem_iff, isPositiveElem_iff, star_p, neg_lt_zero]

/-- The canonical generator `gen = (0, 1, 1)` is positive. -/
theorem isPositiveElem_gen : IsPositiveElem gen := by simp

/-- The inverse generator `genInv = (-1, -1, 0)` is negative. -/
theorem isNegativeElem_genInv : IsNegativeElem genInv := by simp

/-- On `Semigroup.IdempotentPoset MonogenicFreeInverse`, the Rees partial order agrees with
`NaturalLE` on underlying elements. -/
theorem idempotentPoset_le_iff_naturalLE
    {e f : Semigroup.IdempotentPoset MonogenicFreeInverse} :
    e ≤ f ↔ NaturalLE e.val f.val := by
  rw [idempotentOrderIso.map_rel_iff.symm,
    naturalLE_idempotent_iff e.isIdempotent f.isIdempotent]
  rfl

/-- Two elements `e, f : MonogenicFreeInverse` are *incomparable idempotents* if both are
idempotent and neither dominates the other in the natural partial order `NaturalLE`. -/
def AreIncomparableIdempotents (e f : MonogenicFreeInverse) : Prop :=
  IsIdempotentElem e ∧ IsIdempotentElem f ∧ ¬ NaturalLE e f ∧ ¬ NaturalLE f e

lemma areIncomparableIdempotents_def (e f : MonogenicFreeInverse) :
    AreIncomparableIdempotents e f =
      (IsIdempotentElem e ∧ IsIdempotentElem f ∧ ¬ NaturalLE e f ∧ ¬ NaturalLE f e) := rfl

@[simp, grind =] theorem areIncomparableIdempotents_iff {e f : MonogenicFreeInverse} :
    AreIncomparableIdempotents e f ↔
      IsIdempotentElem e ∧ IsIdempotentElem f ∧ ¬ NaturalLE e f ∧ ¬ NaturalLE f e := Iff.rfl

/-- First component of `AreIncomparableIdempotents`: `e` is idempotent. -/
theorem AreIncomparableIdempotents.isIdempotent_left {e f : MonogenicFreeInverse}
    (h : AreIncomparableIdempotents e f) : IsIdempotentElem e := h.1

/-- Second component of `AreIncomparableIdempotents`: `f` is idempotent. -/
theorem AreIncomparableIdempotents.isIdempotent_right {e f : MonogenicFreeInverse}
    (h : AreIncomparableIdempotents e f) : IsIdempotentElem f := h.2.1

/-- Incomparability of idempotents is symmetric. -/
@[symm] theorem AreIncomparableIdempotents.symm {e f : MonogenicFreeInverse}
    (h : AreIncomparableIdempotents e f) : AreIncomparableIdempotents f e :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Symmetry equivalence for `AreIncomparableIdempotents`. -/
theorem areIncomparableIdempotents_comm {e f : MonogenicFreeInverse} :
    AreIncomparableIdempotents e f ↔ AreIncomparableIdempotents f e :=
  ⟨AreIncomparableIdempotents.symm, AreIncomparableIdempotents.symm⟩

/-- Incomparable idempotents are distinct. -/
theorem AreIncomparableIdempotents.ne {e f : MonogenicFreeInverse}
    (h : AreIncomparableIdempotents e f) : e ≠ f :=
  fun hef ↦ h.2.2.1 (hef ▸ NaturalLE.refl e)

/-- Coordinate characterization of `AreIncomparableIdempotents`: two idempotents `(-a, 0, b)` and
`(-c, 0, d)` are incomparable iff `(a < c ∧ d < b) ∨ (c < a ∧ b < d)`. -/
theorem areIncomparableIdempotents_iff_lt_or_lt {e f : MonogenicFreeInverse}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    AreIncomparableIdempotents e f ↔
      (e.a < f.a ∧ f.b < e.b) ∨ (f.a < e.a ∧ e.b < f.b) := by
  rw [areIncomparableIdempotents_iff, naturalLE_idempotent_iff he hf,
    naturalLE_idempotent_iff hf he]
  exact ⟨fun ⟨_, _, h1, h2⟩ ↦ by omega, fun h ↦ ⟨he, hf, by omega, by omega⟩⟩

/-- Algebraic product criterion for incomparable idempotents: two idempotents `e = (-a, 0, b)` and
`f = (-c, 0, d)` in `MonogenicFreeInverse` are incomparable under `NaturalLE` if and only if
`(a - c) * (b - d) < 0` in `ℤ`. -/
theorem areIncomparableIdempotents_iff_mul_neg {e f : MonogenicFreeInverse}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    AreIncomparableIdempotents e f ↔
      ((e.a : ℤ) - (f.a : ℤ)) * ((e.b : ℤ) - (f.b : ℤ)) < 0 := by
  rw [areIncomparableIdempotents_iff_lt_or_lt he hf, mul_neg_iff]
  exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- The reflection automorphism `swapMulEquiv` preserves and reflects incomparability of
idempotents. -/
theorem areIncomparableIdempotents_swapMulEquiv_iff {e f : MonogenicFreeInverse} :
    AreIncomparableIdempotents (swapMulEquiv e) (swapMulEquiv f) ↔
      AreIncomparableIdempotents e f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have he : IsIdempotentElem e := isIdempotentElem_swapMulEquiv_iff.mp h.1
    have hf : IsIdempotentElem f := isIdempotentElem_swapMulEquiv_iff.mp h.2.1
    rw [areIncomparableIdempotents_iff_lt_or_lt h.1 h.2.1,
      swapMulEquiv_a, swapMulEquiv_b, swapMulEquiv_a, swapMulEquiv_b] at h
    exact (areIncomparableIdempotents_iff_lt_or_lt he hf).mpr (by omega)
  · rw [areIncomparableIdempotents_iff_lt_or_lt
      (isIdempotentElem_swapMulEquiv_iff.mpr h.1) (isIdempotentElem_swapMulEquiv_iff.mpr h.2.1),
      swapMulEquiv_a, swapMulEquiv_b, swapMulEquiv_a, swapMulEquiv_b]
    have hlt := (areIncomparableIdempotents_iff_lt_or_lt h.1 h.2.1).mp h
    omega

/-- An element of a subsemigroup `S` of `MonogenicFreeInverse` is idempotent in `S` if and only if
its ambient element is idempotent in `MonogenicFreeInverse`. -/
theorem isIdempotentElem_subsemigroup_iff {S : Subsemigroup MonogenicFreeInverse} {e : S} :
    IsIdempotentElem e ↔ IsIdempotentElem (e : MonogenicFreeInverse) :=
  ⟨fun h ↦ congrArg Subtype.val h.eq, fun h ↦ Subtype.ext h.eq⟩

private lemma image_val_idempotents_subsemigroup (S : Subsemigroup MonogenicFreeInverse) :
    Subtype.val '' {e : S | IsIdempotentElem e} =
      {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e} := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe]
  exact ⟨fun ⟨e, he, hEq⟩ ↦ hEq ▸ ⟨e.property, isIdempotentElem_subsemigroup_iff.mp he⟩,
    fun ⟨hxS, hxI⟩ ↦ ⟨⟨x, hxS⟩, isIdempotentElem_subsemigroup_iff.mpr hxI, rfl⟩⟩

/-- For any subsemigroup `S` of `MonogenicFreeInverse`, the set of idempotents of `S` as a
semigroup is finite if and only if `{e ∈ S | IsIdempotentElem e}` in `MonogenicFreeInverse` is
finite. -/
theorem finite_idempotents_subtype_iff (S : Subsemigroup MonogenicFreeInverse) :
    {e : S | IsIdempotentElem e}.Finite ↔
      {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e}.Finite := by
  rw [← image_val_idempotents_subsemigroup S,
    Set.finite_image_iff Subtype.val_injective.injOn]

/-- For any subsemigroup `S` of `MonogenicFreeInverse`, the set of idempotents of `S` as a
semigroup is infinite if and only if `{e ∈ S | IsIdempotentElem e}` in `MonogenicFreeInverse` is
infinite. -/
theorem infinite_idempotents_subtype_iff (S : Subsemigroup MonogenicFreeInverse) :
    {e : S | IsIdempotentElem e}.Infinite ↔
      {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e}.Infinite := by
  rw [← Set.not_finite, ← Set.not_finite, finite_idempotents_subtype_iff]

/-- `MonogenicFreeInverse` ($FI_1$) is defined by Schein's infinite positive semigroup presentation
`scheinRels` via `genEval : Bool → MonogenicFreeInverse`. -/
theorem isDefinedByPresentation_monogenicFreeInverse :
    Semigroup.IsDefinedByPresentation MonogenicFreeInverse
      MonogenicFreeInverse.scheinRels MonogenicFreeInverse.genEval :=
  ⟨surjective_lift_genEval, ker_lift_genEval_eq_con_scheinRels⟩

/-- Evaluating `idemPairWord a b h` ($x^{-a} x^a x^b x^{-b}$) under `FreeSemigroup.lift genEval`
yields the idempotent `idem a b h = (-a, 0, b)` in `MonogenicFreeInverse`. -/
@[simp, grind =] theorem lift_genEval_idemPairWord (a b : ℕ) (h : 0 < a + b) :
    FreeSemigroup.lift genEval (idemPairWord a b h) = idem a b h := by
  have hnorm : normalWord (idem a b h) = idemPairWord a b h := normalWord_of_p_eq_zero rfl
  simpa only [hnorm] using lift_genEval_normalWord (idem a b h)

/-! ### 3. Schein's Partial Transformations $\alpha_n$ and $\beta_n$ -/

/-- Schein's partial right-shift transformation $\alpha_n$ on `Fin (n + 1)`, sending `k < n` to
`some (k + 1)` and `n` to `none`. -/
def scheinAlpha (n : ℕ) : Semigroup.PartialTrans (Fin (n + 1)) where
  toFun x := if h : (x : ℕ) < n then some ⟨(x : ℕ) + 1, Nat.succ_lt_succ h⟩ else none

lemma scheinAlpha_def (n : ℕ) :
    scheinAlpha n =
      ⟨fun x ↦ if h : (x : ℕ) < n then some ⟨(x : ℕ) + 1, Nat.succ_lt_succ h⟩ else none⟩ := rfl

@[simp, grind =] theorem scheinAlpha_toFun (n : ℕ) (x : Fin (n + 1)) :
    (scheinAlpha n).toFun x =
      if h : (x : ℕ) < n then some ⟨(x : ℕ) + 1, Nat.succ_lt_succ h⟩ else none := rfl

/-- Schein's total truncated left-shift transformation $\beta_n$ on `Fin (n + 1)`, sending `0` to
`some 0` and `k + 1` to `some k`. -/
def scheinBeta (n : ℕ) : Semigroup.PartialTrans (Fin (n + 1)) where
  toFun x := if (x : ℕ) = 0 then some 0 else some ⟨(x : ℕ) - 1, by omega⟩

lemma scheinBeta_def (n : ℕ) :
    scheinBeta n = ⟨fun x ↦ if (x : ℕ) = 0 then some 0 else some ⟨(x : ℕ) - 1, by omega⟩⟩ := rfl

@[simp, grind =] theorem scheinBeta_toFun (n : ℕ) (x : Fin (n + 1)) :
    (scheinBeta n).toFun x = some ⟨(x : ℕ) - 1, by omega⟩ := by
  change (if (x : ℕ) = 0 then some (0 : Fin (n + 1)) else some ⟨(x : ℕ) - 1, _⟩) = _
  split_ifs with hx
  · exact congrArg some (Fin.ext (by simp [hx]))
  · rfl

/-- Closed-form evaluation of `(scheinAlpha n ^ k).toFun`. -/
theorem scheinAlpha_pow_toFun (n k : ℕ) (x : Fin (n + 1)) :
    (scheinAlpha n ^ k).toFun x =
      if h : (x : ℕ) + k ≤ n then some ⟨(x : ℕ) + k, Nat.lt_succ_of_le h⟩ else none := by
  induction k with
  | zero =>
    have hle : (x : ℕ) + 0 ≤ n := by omega
    rw [dite_eq_left hle, pow_zero, Semigroup.PartialTrans.one_toFun]
    exact congrArg some (Fin.ext (Nat.add_zero _).symm)
  | succ k ih =>
    rw [pow_succ, Semigroup.PartialTrans.mul_toFun, ih]
    by_cases h1 : (x : ℕ) + k ≤ n
    · rw [dite_eq_left h1, Option.bind_some, scheinAlpha_toFun]
      by_cases h2 : (x : ℕ) + k < n
      · have h3 : (x : ℕ) + (k + 1) ≤ n := by omega
        rw [dite_eq_left h2, dite_eq_left h3]
        exact congrArg some (Fin.ext (Nat.add_assoc (x : ℕ) k 1).symm)
      · have h3 : ¬ (x : ℕ) + (k + 1) ≤ n := by omega
        rw [dite_eq_right h2, dite_eq_right h3]
    · have h3 : ¬ (x : ℕ) + (k + 1) ≤ n := by omega
      rw [dite_eq_right h1, Option.bind_none, dite_eq_right h3]

/-- Closed-form evaluation of `(scheinBeta n ^ k).toFun`. -/
theorem scheinBeta_pow_toFun (n k : ℕ) (x : Fin (n + 1)) :
    (scheinBeta n ^ k).toFun x = some ⟨(x : ℕ) - k, by omega⟩ := by
  induction k with
  | zero => simp only [pow_zero, Semigroup.PartialTrans.one_toFun, Nat.sub_zero, Fin.eta]
  | succ k ih =>
    rw [pow_succ, Semigroup.PartialTrans.mul_toFun, ih, Option.bind_some, scheinBeta_toFun]
    exact congrArg some (Fin.ext (Nat.sub_sub (x : ℕ) k 1))

/-- Closed-form evaluation of `(scheinBeta n ^ i * scheinAlpha n ^ i).toFun`. -/
theorem scheinBeta_pow_mul_scheinAlpha_pow_toFun (n i : ℕ) (x : Fin (n + 1)) :
    (scheinBeta n ^ i * scheinAlpha n ^ i).toFun x =
      if hi : i ≤ n then some ⟨max (x : ℕ) i, by have := x.isLt; omega⟩ else none := by
  rw [Semigroup.PartialTrans.mul_toFun, scheinBeta_pow_toFun, Option.bind_some,
    scheinAlpha_pow_toFun]
  by_cases hi : i ≤ n
  · have hle : (x : ℕ) - i + i ≤ n := by have := x.isLt; omega
    rw [dite_eq_left hle, dite_eq_left hi]; exact congrArg some (Fin.ext (by dsimp; omega))
  · have hnle : ¬ (x : ℕ) - i + i ≤ n := by omega
    rw [dite_eq_right hnle, dite_eq_right hi]

/-- Closed-form evaluation of `(scheinAlpha n ^ j * scheinBeta n ^ j).toFun`. -/
theorem scheinAlpha_pow_mul_scheinBeta_pow_toFun (n j : ℕ) (x : Fin (n + 1)) :
    (scheinAlpha n ^ j * scheinBeta n ^ j).toFun x =
      if (x : ℕ) + j ≤ n then some x else none := by
  rw [Semigroup.PartialTrans.mul_toFun, scheinAlpha_pow_toFun]
  by_cases hle : (x : ℕ) + j ≤ n
  · rw [dite_eq_left hle, Option.bind_some, scheinBeta_pow_toFun, ite_eq_left hle]
    exact congrArg some (Fin.ext (Nat.add_sub_cancel (x : ℕ) j))
  · rw [dite_eq_right hle, Option.bind_none, ite_eq_right hle]

/-- Regularity law $\alpha_n \beta_n \alpha_n = \alpha_n$. -/
theorem scheinAlpha_mul_scheinBeta_mul_scheinAlpha (n : ℕ) :
    scheinAlpha n * scheinBeta n * scheinAlpha n = scheinAlpha n := by
  refine Semigroup.PartialTrans.ext (funext fun x ↦ ?_)
  have h1 : scheinAlpha n * scheinBeta n = scheinAlpha n ^ 1 * scheinBeta n ^ 1 := by simp
  rw [h1, Semigroup.PartialTrans.mul_toFun, scheinAlpha_pow_mul_scheinBeta_pow_toFun]
  by_cases hx : (x : ℕ) + 1 ≤ n
  · rw [ite_eq_left hx, Option.bind_some]
  · have hnlt : ¬ (x : ℕ) < n := by omega
    rw [ite_eq_right hx, Option.bind_none, scheinAlpha_toFun, dite_eq_right hnlt]

/-- Regularity law $\beta_n \alpha_n \beta_n = \beta_n$ for `0 < n`. -/
theorem scheinBeta_mul_scheinAlpha_mul_scheinBeta {n : ℕ} (hn : 0 < n) :
    scheinBeta n * scheinAlpha n * scheinBeta n = scheinBeta n := by
  refine Semigroup.PartialTrans.ext (funext fun x ↦ ?_)
  rw [Semigroup.PartialTrans.mul_toFun, Semigroup.PartialTrans.mul_toFun,
    scheinBeta_toFun, Option.bind_some, scheinAlpha_toFun]
  have hlt : (x : ℕ) - 1 < n := by have := x.isLt; omega
  rw [dite_eq_left hlt, Option.bind_some, scheinBeta_toFun]
  exact congrArg some (Fin.ext (Nat.add_sub_cancel _ 1))

private lemma scheinBetaAlpha_mul_scheinAlphaBeta_toFun (n i j : ℕ) (x : Fin (n + 1)) :
    ((scheinBeta n ^ i * scheinAlpha n ^ i) * (scheinAlpha n ^ j * scheinBeta n ^ j)).toFun x =
      if h : (x : ℕ) + j ≤ n ∧ i + j ≤ n then
        some ⟨max (x : ℕ) i, by have := x.isLt; omega⟩
      else none := by
  rw [Semigroup.PartialTrans.mul_toFun, scheinBeta_pow_mul_scheinAlpha_pow_toFun]
  by_cases hi : i ≤ n
  · rw [dite_eq_left hi, Option.bind_some, scheinAlpha_pow_mul_scheinBeta_pow_toFun]
    by_cases hmj : max (x : ℕ) i + j ≤ n
    · rw [ite_eq_left hmj, dite_eq_left (by omega : (x : ℕ) + j ≤ n ∧ i + j ≤ n)]
    · rw [ite_eq_right hmj, dite_eq_right (by omega : ¬ ((x : ℕ) + j ≤ n ∧ i + j ≤ n))]
  · rw [dite_eq_right hi, Option.bind_none,
      dite_eq_right (by omega : ¬ ((x : ℕ) + j ≤ n ∧ i + j ≤ n))]

private lemma scheinAlphaBeta_mul_scheinBetaAlpha_toFun (n i j : ℕ) (x : Fin (n + 1)) :
    ((scheinAlpha n ^ j * scheinBeta n ^ j) * (scheinBeta n ^ i * scheinAlpha n ^ i)).toFun x =
      if h : (x : ℕ) + j ≤ n ∧ i ≤ n then
        some ⟨max (x : ℕ) i, by have := x.isLt; omega⟩
      else none := by
  rw [Semigroup.PartialTrans.mul_toFun, scheinAlpha_pow_mul_scheinBeta_pow_toFun]
  by_cases hxj : (x : ℕ) + j ≤ n
  · rw [ite_eq_left hxj, Option.bind_some, scheinBeta_pow_mul_scheinAlpha_pow_toFun]
    by_cases hi : i ≤ n
    · rw [dite_eq_left hi, dite_eq_left ⟨hxj, hi⟩]
    · rw [dite_eq_right hi, dite_eq_right fun h ↦ hi h.2]
  · rw [ite_eq_right hxj, Option.bind_none, dite_eq_right fun h ↦ hxj h.1]

/-- Commutation law $\beta_n^i \alpha_n^i \alpha_n^j \beta_n^j =
\alpha_n^j \beta_n^j \beta_n^i \alpha_n^i$ when `n < i ∨ n < j ∨ i + j ≤ n`. -/
theorem scheinBeta_pow_comm_of_gt_or_add_le {n i j : ℕ} (h : n < i ∨ n < j ∨ i + j ≤ n) :
    scheinBeta n ^ i * scheinAlpha n ^ i * scheinAlpha n ^ j * scheinBeta n ^ j =
      scheinAlpha n ^ j * scheinBeta n ^ j * scheinBeta n ^ i * scheinAlpha n ^ i := by
  rw [mul_assoc (scheinBeta n ^ i * scheinAlpha n ^ i),
    mul_assoc (scheinAlpha n ^ j * scheinBeta n ^ j)]
  refine Semigroup.PartialTrans.ext (funext fun x ↦ ?_)
  rw [scheinBetaAlpha_mul_scheinAlphaBeta_toFun, scheinAlphaBeta_mul_scheinBetaAlpha_toFun]
  have heq : ((x : ℕ) + j ≤ n ∧ i + j ≤ n) ↔ ((x : ℕ) + j ≤ n ∧ i ≤ n) := by omega
  by_cases hc : (x : ℕ) + j ≤ n ∧ i ≤ n
  · rw [dite_eq_left (heq.mpr hc), dite_eq_left hc]
  · rw [dite_eq_right fun h' ↦ hc (heq.mp h'), dite_eq_right hc]

/-- Non-commutation law $\beta_n^i \alpha_n^i \alpha_n^j \beta_n^j \neq
\alpha_n^j \beta_n^j \beta_n^i \alpha_n^i$ when `n < i + j`, `i ≤ n`, and `j ≤ n`. -/
theorem scheinBeta_pow_ne_comm_of_add_gt {n i j : ℕ}
    (hij : n < i + j) (hi : i ≤ n) (hj : j ≤ n) :
    scheinBeta n ^ i * scheinAlpha n ^ i * scheinAlpha n ^ j * scheinBeta n ^ j ≠
      scheinAlpha n ^ j * scheinBeta n ^ j * scheinBeta n ^ i * scheinAlpha n ^ i := by
  intro hEq
  rw [mul_assoc (scheinBeta n ^ i * scheinAlpha n ^ i),
    mul_assoc (scheinAlpha n ^ j * scheinBeta n ^ j)] at hEq
  have h0 := congrArg (fun f : Semigroup.PartialTrans (Fin (n + 1)) ↦ f.toFun 0) hEq
  rw [scheinBetaAlpha_mul_scheinAlphaBeta_toFun, scheinAlphaBeta_mul_scheinBetaAlpha_toFun] at h0
  have h1 : ¬ ((0 : Fin (n + 1)).val + j ≤ n ∧ i + j ≤ n) := by omega
  have h2 : (0 : Fin (n + 1)).val + j ≤ n ∧ i ≤ n := ⟨by simpa using hj, hi⟩
  rw [dite_eq_right h1, dite_eq_left h2] at h0; cases h0

/-- Absorption identity $(\beta_n^i \alpha_n^i)(\beta_n^k \alpha_n^k) =
\beta_n^{\max(i, k)} \alpha_n^{\max(i, k)}$ when `i ≤ n` and `k ≤ n`. -/
theorem scheinBetaAlpha_mul_self_max {n i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    (scheinBeta n ^ i * scheinAlpha n ^ i) * (scheinBeta n ^ k * scheinAlpha n ^ k) =
      scheinBeta n ^ max i k * scheinAlpha n ^ max i k := by
  refine Semigroup.PartialTrans.ext (funext fun x ↦ ?_)
  rw [Semigroup.PartialTrans.mul_toFun, scheinBeta_pow_mul_scheinAlpha_pow_toFun,
    scheinBeta_pow_mul_scheinAlpha_pow_toFun, dite_eq_left hi, dite_eq_left (max_le hi hk),
    Option.bind_some, scheinBeta_pow_mul_scheinAlpha_pow_toFun, dite_eq_left hk]
  exact congrArg some (Fin.ext (Nat.max_assoc (x : ℕ) i k))

/-- Absorption identity $(\alpha_n^j \beta_n^j)(\alpha_n^l \beta_n^l) =
\alpha_n^{\max(j, l)} \beta_n^{\max(j, l)}$. -/
theorem scheinAlphaBeta_mul_self_max (n j l : ℕ) :
    (scheinAlpha n ^ j * scheinBeta n ^ j) * (scheinAlpha n ^ l * scheinBeta n ^ l) =
      scheinAlpha n ^ max j l * scheinBeta n ^ max j l := by
  refine Semigroup.PartialTrans.ext (funext fun x ↦ ?_)
  rw [Semigroup.PartialTrans.mul_toFun, scheinAlpha_pow_mul_scheinBeta_pow_toFun,
    scheinAlpha_pow_mul_scheinBeta_pow_toFun]
  by_cases hxj : (x : ℕ) + j ≤ n
  · rw [ite_eq_left hxj, Option.bind_some, scheinAlpha_pow_mul_scheinBeta_pow_toFun]
    by_cases hxl : (x : ℕ) + l ≤ n
    · rw [ite_eq_left hxl, ite_eq_left (by omega : (x : ℕ) + max j l ≤ n)]
    · rw [ite_eq_right hxl, ite_eq_right (by omega : ¬ (x : ℕ) + max j l ≤ n)]
  · rw [ite_eq_right hxj, Option.bind_none, ite_eq_right (by omega : ¬ (x : ℕ) + max j l ≤ n)]

/-! ### 4. Evaluation Map $\psi_n$ and Schein's Non-Finite Presentability Theorem -/

/-- Generator map `ψ_n : Bool → Semigroup.PartialTrans (Fin (n + 1))` (`true ↦ α_n`,
`false ↦ β_n`). -/
def scheinPsi (n : ℕ) : Bool → Semigroup.PartialTrans (Fin (n + 1))
  | true => scheinAlpha n
  | false => scheinBeta n

@[simp, grind =] lemma scheinPsi_true (n : ℕ) : scheinPsi n true = scheinAlpha n := rfl

@[simp, grind =] lemma scheinPsi_false (n : ℕ) : scheinPsi n false = scheinBeta n := rfl

/-- Evaluation of `idemLeftWord i` ($x^{-i} x^i$) under `FreeSemigroup.lift (scheinPsi n)`. -/
theorem lift_scheinPsi_idemLeftWord (n : ℕ) (i : ℕ+) :
    FreeSemigroup.lift (scheinPsi n) (idemLeftWord i) =
      scheinBeta n ^ (i : ℕ) * scheinAlpha n ^ (i : ℕ) := by
  change FreeSemigroup.lift (scheinPsi n) (Semigroup.ppow xInvWord i * Semigroup.ppow xWord i) = _
  rw [map_mul, Semigroup.map_ppow, Semigroup.map_ppow, Semigroup.ppow_eq_pow,
    Semigroup.ppow_eq_pow]; rfl

/-- Evaluation of `idemRightWord j` ($x^j x^{-j}$) under `FreeSemigroup.lift (scheinPsi n)`. -/
theorem lift_scheinPsi_idemRightWord (n : ℕ) (j : ℕ+) :
    FreeSemigroup.lift (scheinPsi n) (idemRightWord j) =
      scheinAlpha n ^ (j : ℕ) * scheinBeta n ^ (j : ℕ) := by
  change FreeSemigroup.lift (scheinPsi n) (Semigroup.ppow xWord j * Semigroup.ppow xInvWord j) = _
  rw [map_mul, Semigroup.map_ppow, Semigroup.map_ppow, Semigroup.ppow_eq_pow,
    Semigroup.ppow_eq_pow]; rfl

private lemma coe_toPNat_eq (k : ℕ) (hk : 0 < k) : (k.toPNat hk : ℕ) = k := rfl

/-- Evaluation of `idemPairWord i j h` ($x^{-i} x^i x^j x^{-j}$) under `scheinPsi n`. -/
theorem lift_scheinPsi_idemPairWord (n i j : ℕ) (h : 0 < i + j) :
    FreeSemigroup.lift (scheinPsi n) (idemPairWord i j h) =
      (scheinBeta n ^ i * scheinAlpha n ^ i) * (scheinAlpha n ^ j * scheinBeta n ^ j) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [idemPairWord_zero_left, lift_scheinPsi_idemRightWord]; simp [coe_toPNat_eq]
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [idemPairWord_zero_right, lift_scheinPsi_idemLeftWord]; simp [coe_toPNat_eq]
    · rw [idemPairWord_of_pos hi hj h, map_mul, lift_scheinPsi_idemLeftWord,
        lift_scheinPsi_idemRightWord, coe_toPNat_eq, coe_toPNat_eq]

/-- `FreeSemigroup.lift (scheinPsi n)` (`0 < n`) respects every relation in `scheinRels` whose
`genEval` value lies in `cSet n`. -/
theorem scheinPsi_respects_scheinRels_cSet {n : ℕ} (hn : 0 < n)
    {u₀ v₀ : FreeSemigroup Bool} (hrel : (u₀, v₀) ∈ scheinRels)
    (hu₀ : FreeSemigroup.lift genEval u₀ ∈ cSet n) :
    FreeSemigroup.lift (scheinPsi n) u₀ = FreeSemigroup.lift (scheinPsi n) v₀ := by
  rcases hrel with ((h1 | h2) | ⟨i, j, h, hpair⟩)
  · cases h1; exact scheinAlpha_mul_scheinBeta_mul_scheinAlpha n
  · cases h2; exact scheinBeta_mul_scheinAlpha_mul_scheinBeta hn
  · cases hpair; rw [lift_genEval_idemPairWord, mem_cSet_iff, idem_a, idem_b] at hu₀
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [idemPairWord_zero_left, idemPairSwapWord_zero_left]
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [idemPairWord_zero_right, idemPairSwapWord_zero_right]
      · rw [idemPairWord_of_pos hi hj h, idemPairSwapWord_of_pos hi hj h, map_mul, map_mul,
          lift_scheinPsi_idemLeftWord, lift_scheinPsi_idemRightWord,
          coe_toPNat_eq, coe_toPNat_eq, ← mul_assoc, ← mul_assoc]
        exact scheinBeta_pow_comm_of_gt_or_add_le (Or.inr (Or.inr hu₀))

/-- **Schein's Theorem (Monogenic Case)**: `MonogenicFreeInverse` ($FI_1$) is not finitely
presented as a semigroup. -/
theorem not_isFinitelyPresented_monogenicFreeInverse :
    ¬ Semigroup.IsFinitelyPresented MonogenicFreeInverse := by
  intro hFP; classical
  obtain ⟨R₀, hR₀_fin, hDef₀⟩ :=
    hFP.exists_finite_rels_of_surjective genEval surjective_lift_genEval
  have hcon_eq : SemigroupPresentation.con R₀ = SemigroupPresentation.con scheinRels :=
    hDef₀.ker_lift_eq.symm.trans ker_lift_genEval_eq_con_scheinRels
  have hex_F : ∀ q : R₀, ∃ F ⊆ scheinRels,
      F.Finite ∧ SemigroupPresentation.con F q.val.1 q.val.2 := fun q ↦
    SemigroupPresentation.con_iff_exists_finite_subset.mp
      (hcon_eq ▸ SemigroupPresentation.con_of_mem q.property)
  have : Finite R₀ := hR₀_fin.to_subtype
  choose F_q hFq_sub hFq_fin hFq_con using hex_F
  let F : Set (FreeSemigroup Bool × FreeSemigroup Bool) := ⋃ q : R₀, F_q q
  have hF_sub : F ⊆ scheinRels := Set.iUnion_subset hFq_sub
  have hF_fin : F.Finite := Set.finite_iUnion hFq_fin
  have hR₀_le_F : SemigroupPresentation.con R₀ ≤ SemigroupPresentation.con F :=
    Con.conGen_le.mpr fun u v huv ↦
      SemigroupPresentation.con_mono (Set.subset_iUnion F_q ⟨(u, v), huv⟩) (hFq_con ⟨(u, v), huv⟩)
  let lvl : FreeSemigroup Bool × FreeSemigroup Bool → ℕ :=
    fun p ↦ (FreeSemigroup.lift genEval p.1).a + (FreeSemigroup.lift genEval p.1).b
  let n : ℕ := max 2 (hF_fin.toFinset.sup lvl)
  have hn : 0 < n := by omega
  have hn2 : 2 ≤ n := le_max_left 2 _
  have hF_ker : SemigroupPresentation.con F ≤ Con.ker (FreeSemigroup.lift (scheinPsi n)) :=
    Con.conGen_le.mpr fun u v huv ↦ by
      have hu_cSet : FreeSemigroup.lift genEval u ∈ cSet n :=
        mem_cSet_iff.mpr (le_trans (Finset.le_sup (f := lvl) (hF_fin.mem_toFinset.mpr huv))
          (le_max_right 2 _))
      exact scheinPsi_respects_scheinRels_cSet hn (hF_sub huv) hu_cSet
  have hpair_mem : (idemPairWord n 1 (by omega), idemPairSwapWord n 1 (by omega)) ∈ scheinRels :=
    Or.inr ⟨n, 1, by omega, rfl⟩
  have heval : FreeSemigroup.lift (scheinPsi n) (idemPairWord n 1 (by omega)) =
      FreeSemigroup.lift (scheinPsi n) (idemPairSwapWord n 1 (by omega)) :=
    hF_ker (hR₀_le_F (hcon_eq.symm ▸ SemigroupPresentation.con_of_mem hpair_mem))
  rw [idemPairWord_of_pos hn Nat.one_pos, idemPairSwapWord_of_pos hn Nat.one_pos,
    map_mul, map_mul, lift_scheinPsi_idemLeftWord, lift_scheinPsi_idemRightWord,
    coe_toPNat_eq, coe_toPNat_eq, ← mul_assoc, ← mul_assoc] at heval
  exact scheinBeta_pow_ne_comm_of_add_gt (by omega) (le_refl n) (by omega) heval

/-- Sharpness of `0 < n` in `scheinBeta_mul_scheinAlpha_mul_scheinBeta`: at `n = 0`,
`scheinBeta 0 * scheinAlpha 0 * scheinBeta 0` is `empty`, whereas `scheinBeta 0` maps `0 ↦ some 0`.
-/
theorem scheinBeta_zero_mul_scheinAlpha_zero_mul_scheinBeta_zero_ne :
    scheinBeta 0 * scheinAlpha 0 * scheinBeta 0 ≠ scheinBeta 0 := by
  intro hEq
  have h0 := congrArg (fun f : Semigroup.PartialTrans (Fin 1) ↦ f.toFun 0) hEq
  simp only [Semigroup.PartialTrans.mul_toFun, scheinBeta_toFun, Option.bind_some,
    scheinAlpha_toFun] at h0
  cases h0

end InverseSemigroup.MonogenicFreeInverse

namespace InverseSemigroup

/-- `FreeInverseSemigroup Unit` is not finitely presented as a semigroup. -/
theorem not_isFinitelyPresented_freeInverseSemigroup_unit :
    ¬ Semigroup.IsFinitelyPresented (FreeInverseSemigroup Unit) :=
  fun hFP ↦ MonogenicFreeInverse.not_isFinitelyPresented_monogenicFreeInverse
    (hFP.of_mulEquiv MonogenicFreeInverse.freeInverseUnitMulEquiv)

/-- **Schein's Theorem**: for every nonempty alphabet `X`, `FreeInverseSemigroup X` is not
finitely presented as a semigroup. -/
theorem not_isFinitelyPresented_freeInverseSemigroup {X : Type u} [Nonempty X] :
    ¬ Semigroup.IsFinitelyPresented (FreeInverseSemigroup X) := by
  intro hFP; obtain ⟨x₀⟩ := ‹Nonempty X›
  let r : FreeInverseSemigroup X →ₙ* MonogenicFreeInverse :=
    FreeInverseSemigroup.lift fun _ ↦ MonogenicFreeInverse.gen
  let i : MonogenicFreeInverse →ₙ* FreeInverseSemigroup X :=
    MonogenicFreeInverse.lift (FreeInverseSemigroup.of x₀)
  have hri : ∀ t : MonogenicFreeInverse, r (i t) = t := by
    have hcomp : r.comp i = MulHom.id MonogenicFreeInverse :=
      MonogenicFreeInverse.hom_ext (by simp [r, i])
    exact fun t ↦ DFunLike.congr_fun hcomp t
  exact MonogenicFreeInverse.not_isFinitelyPresented_monogenicFreeInverse
    (hFP.of_retract r i hri)

/-- Sharpness of `[Nonempty X]` in `not_isFinitelyPresented_freeInverseSemigroup`: when `X` is
empty, `FreeInverseSemigroup X` is empty and hence finitely presented as a semigroup. -/
theorem isFinitelyPresented_freeInverseSemigroup_of_isEmpty {X : Type u} [IsEmpty X] :
    Semigroup.IsFinitelyPresented (FreeInverseSemigroup X) := by
  have : IsEmpty (FreeSemigroup (X × Bool)) := ⟨fun w ↦ isEmptyElim w.head.1⟩
  have : IsEmpty (FreeInverseSemigroup X) :=
    ⟨fun q ↦ FreeInverseSemigroup.inductionOn q fun w ↦ isEmptyElim w⟩
  exact Semigroup.isFinitelyPresented_of_isEmpty

end InverseSemigroup
end
