module

public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import TauCeti.Algebra.Module.GradedModule.Prod

import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.MinimalResolution

/-!
# Francisco–Hà–Van Tuyl Betti Splittings and Private-Variable Squarefree Monomial Ideals

Over a field `k` and finite variable type `V`, this module develops the homological theory of
Francisco–Hà–Van Tuyl Betti splittings for homogeneous ideals of `MvPolynomial V k` with the
standard `ℤ`-grading `TauCeti.mvPolynomialGrade V k`, and proves an exact regularity and projective
dimension theorem for squarefree monomial ideals whose generators each admit a private variable.

## Main declarations

* `TauCeti.IsBettiSplitting`, `TauCeti.isBettiSplitting_def`, `TauCeti.isBettiSplitting_iff`,
  `TauCeti.IsBettiSplitting.polyReg_eq`, `TauCeti.IsBettiSplitting.polyPd_eq`: Betti splitting
  predicate for homogeneous ideals `I = J ⊔ K` and exact formulas for Castelnuovo–Mumford
  regularity and projective dimension.
* `TauCeti.prodObj`, `TauCeti.idealMayerVietorisShortComplex`,
  `TauCeti.idealMayerVietorisShortComplex_shortExact`: graded product and Mayer–Vietoris short exact
  sequence `0 → J ⊓ K → J × K → J ⊔ K → 0`.
* `TauCeti.precomp_smul_eq_zero_on_ext`, `TauCeti.polyBetti_eq_of_shortExact_precomp_eq_zero`:
  vanishing of positive-degree scalar precomposition on graded `Ext` into the residue field and the
  resulting exact Betti-number formula for short exact sequences with zero connecting restriction.
* `TauCeti.isBettiSplitting_of_linear_of_le_mul_var`,
  `TauCeti.isBettiSplitting_of_monomial_var_linear`,
  `TauCeti.isBettiSplitting_of_principal_monomial_var`: linear-strand `x_v`-partition Betti
  splitting criterion, its general monomial-ideal form, and its principal-monomial specialization.
* `TauCeti.polyPd_ofIdealObj_privateVarSquarefree`,
  `TauCeti.polyReg_ofIdealObj_privateVarSquarefree`: exact `polyPd` and `polyReg` for any finite
  family of squarefree monomials each possessing a private variable.
* `TauCeti.witness_bettiSplitting_fin3_rat`: concrete witness on `MvPolynomial (Fin 3) ℚ`.
-/

@[expose] public section

open scoped BigOperators DirectSum
namespace TauCeti
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

section BettiSplittingDef

universe u
variable {V : Type u} {k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra

/-- A decomposition `I = J ⊔ K` of homogeneous ideals in `MvPolynomial V k` is a
**Betti splitting** (Francisco–Hà–Van Tuyl) if for all `i : ℕ` and `j : ℤ`,
`β_{i, j}(I) = β_{i, j}(J) + β_{i, j}(K) + β_{i - 1, j}(J ⊓ K)` (with the last term `0` for
`i = 0`). -/
def IsBettiSplitting (I J K : Ideal (MvPolynomial V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k)) : Prop :=
  I = J ⊔ K ∧ ∀ (i : ℕ) (j : ℤ),
    polyBetti (ofIdealObj V k I hI) i j =
      polyBetti (ofIdealObj V k J hJ) i j + polyBetti (ofIdealObj V k K hK) i j +
        if i = 0 then 0 else polyBetti (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) (i - 1) j

/-- Definitional expansion of `TauCeti.IsBettiSplitting`. -/
theorem isBettiSplitting_def (I J K : Ideal (MvPolynomial V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k)) :
    IsBettiSplitting I J K hI hJ hK =
      (I = J ⊔ K ∧ ∀ (i : ℕ) (j : ℤ),
        polyBetti (ofIdealObj V k I hI) i j =
          polyBetti (ofIdealObj V k J hJ) i j + polyBetti (ofIdealObj V k K hK) i j +
            if i = 0 then 0 else polyBetti (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) (i - 1) j) := rfl

/-- Characterization of `TauCeti.IsBettiSplitting`. -/
@[simp, grind =]
theorem isBettiSplitting_iff (I J K : Ideal (MvPolynomial V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k)) :
    IsBettiSplitting I J K hI hJ hK ↔
      I = J ⊔ K ∧ ∀ (i : ℕ) (j : ℤ),
        polyBetti (ofIdealObj V k I hI) i j =
          polyBetti (ofIdealObj V k J hJ) i j + polyBetti (ofIdealObj V k K hK) i j +
            if i = 0 then 0 else polyBetti (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) (i - 1) j :=
  Iff.rfl

variable [Finite V]

/-- **Betti splitting regularity formula**: if `I = J ⊔ K` is a Betti splitting, then
`polyReg I = max (max (polyReg J) (polyReg K)) (polyReg (J ⊓ K) + (-1 : ℤ))`. -/
theorem IsBettiSplitting.polyReg_eq {I J K : Ideal (MvPolynomial V k)}
    {hI : I.IsHomogeneous (mvPolynomialGrade V k)}
    {hJ : J.IsHomogeneous (mvPolynomialGrade V k)}
    {hK : K.IsHomogeneous (mvPolynomialGrade V k)}
    (h : IsBettiSplitting I J K hI hJ hK) :
    polyReg (ofIdealObj V k I hI) =
      max (max (polyReg (ofIdealObj V k J hJ)) (polyReg (ofIdealObj V k K hK)))
        (polyReg (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) + (-1 : ℤ)) := by
  have hle_iff (r : WithBot ℤ) :
      polyReg (ofIdealObj V k I hI) ≤ r ↔
        max (max (polyReg (ofIdealObj V k J hJ)) (polyReg (ofIdealObj V k K hK)))
          (polyReg (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) + (-1 : ℤ)) ≤ r := by
    simp only [max_le_iff, polyReg_le_withBot_iff]
    refine ⟨fun hI_le ↦ ⟨⟨fun i j hij ↦ by have := hI_le i j hij; rw [h.2 i j] at this; omega,
        fun i j hij ↦ by have := hI_le i j hij; rw [h.2 i j] at this; omega⟩, ?_⟩,
      fun ⟨⟨hJ_le, hK_le⟩, hJK_le⟩ i j hij ↦ ?_⟩
    · cases r with
      | bot =>
          have hbot : polyReg (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) = ⊥ :=
            le_bot_iff.mp ((polyReg_le_withBot_iff _ ⊥).mpr fun i j _ ↦ by
              have := hI_le (i + 1) j (WithBot.bot_lt_coe _)
              rw [h.2 (i + 1) j] at this; simp at this; omega)
          rw [hbot]; exact le_rfl
      | coe a =>
          have hle : polyReg (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) ≤ ((a + 1 : ℤ) : WithBot ℤ) :=
            (polyReg_le_iff _ _).mpr fun i j hij ↦ by
              have := hI_le (i + 1) j (WithBot.coe_lt_coe.mpr (by push_cast; omega))
              rw [h.2 (i + 1) j] at this; simp at this; omega
          cases hr : polyReg (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) with
          | bot => exact bot_le
          | coe b =>
              rw [hr, WithBot.coe_le_coe] at hle
              rw [← WithBot.coe_add, WithBot.coe_le_coe]; omega
    · rw [h.2 i j, hJ_le i j hij, hK_le i j hij]
      split_ifs with hi
      · rfl
      · have hJK0 : polyBetti (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) (i - 1) j = 0 := by
          refine (polyReg_le_withBot_iff _ _).mp le_rfl (i - 1) j ?_
          cases hr : polyReg (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) with
          | bot => exact WithBot.bot_lt_coe _
          | coe b =>
              cases r with
              | bot => rw [hr, le_bot_iff] at hJK_le; exact (WithBot.coe_ne_bot hJK_le).elim
              | coe a =>
                  rw [hr, ← WithBot.coe_add, WithBot.coe_le_coe] at hJK_le
                  have : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
                  exact WithBot.coe_lt_coe.mpr
                    (by have := WithBot.coe_lt_coe.mp hij; omega)
        omega
  exact le_antisymm ((hle_iff _).mpr le_rfl) ((hle_iff _).mp le_rfl)

/-- **Betti splitting projective dimension formula**: if `I = J ⊔ K` is a Betti splitting, then
`polyPd I = max (max (polyPd J) (polyPd K)) (polyPd (J ⊓ K) + 1)`. -/
theorem IsBettiSplitting.polyPd_eq {I J K : Ideal (MvPolynomial V k)}
    {hI : I.IsHomogeneous (mvPolynomialGrade V k)}
    {hJ : J.IsHomogeneous (mvPolynomialGrade V k)}
    {hK : K.IsHomogeneous (mvPolynomialGrade V k)}
    (h : IsBettiSplitting I J K hI hJ hK) :
    polyPd (ofIdealObj V k I hI) =
      max (max (polyPd (ofIdealObj V k J hJ)) (polyPd (ofIdealObj V k K hK)))
        (polyPd (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) + 1) := by
  have hle_bot (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
      [Module.Finite (MvPolynomial V k) M] :
      polyPd M = ⊥ ↔ ∀ (i : ℕ) (j : ℤ), polyBetti M i j = 0 := by
    rw [polyPd_eq_bot_iff, ← polyReg_eq_bot_iff, ← le_bot_iff, polyReg_le_withBot_iff]
    exact ⟨fun h i j ↦ h i j (WithBot.bot_lt_coe _), fun h i j _ ↦ h i j⟩
  have hsucc (i : ℕ) (j : ℤ) : polyBetti (ofIdealObj V k I hI) (i + 1) j =
      polyBetti (ofIdealObj V k J hJ) (i + 1) j + polyBetti (ofIdealObj V k K hK) (i + 1) j +
        polyBetti (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) i j := by
    simpa using h.2 (i + 1) j
  have hle_iff (r : WithBot ℕ) :
      polyPd (ofIdealObj V k I hI) ≤ r ↔
        max (max (polyPd (ofIdealObj V k J hJ)) (polyPd (ofIdealObj V k K hK)))
          (polyPd (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) + 1) ≤ r := by
    simp only [max_le_iff]
    cases r with
    | bot =>
        simp only [le_bot_iff, hle_bot]
        refine ⟨fun hI0 ↦ ⟨⟨fun i j ↦ by have := hI0 i j; rw [h.2 i j] at this; omega,
            fun i j ↦ by have := hI0 i j; rw [h.2 i j] at this; omega⟩, ?_⟩,
          fun ⟨⟨hJ0, hK0⟩, hJK0⟩ i j ↦ ?_⟩
        · have hJK0 : polyPd (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) = ⊥ :=
            (hle_bot _).mpr fun i j ↦ by have := hI0 (i + 1) j; rw [hsucc] at this; omega
          rw [hJK0]; rfl
        · rw [h.2 i j, hJ0 i j, hK0 i j]
          split_ifs with hi
          · rfl
          · cases hq : polyPd (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) with
            | bot => have h0 := (hle_bot _).mp hq (i - 1) j; omega
            | coe a => rw [hq] at hJK0; exact (WithBot.coe_ne_bot hJK0).elim
    | coe d =>
        change polyPd (ofIdealObj V k I hI) ≤ (d : WithBot ℕ) ↔
          (polyPd (ofIdealObj V k J hJ) ≤ (d : WithBot ℕ) ∧
            polyPd (ofIdealObj V k K hK) ≤ (d : WithBot ℕ)) ∧
          polyPd (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) + 1 ≤ (d : WithBot ℕ)
        rw [polyPd_le_iff, polyPd_le_iff, polyPd_le_iff]
        refine ⟨fun hI_le ↦ ⟨⟨fun i hi j ↦ by have := hI_le i hi j; rw [h.2 i j] at this; omega,
            fun i hi j ↦ by have := hI_le i hi j; rw [h.2 i j] at this; omega⟩, ?_⟩,
          fun ⟨⟨hJ_le, hK_le⟩, hJK_le⟩ i hi j ↦ ?_⟩
        · cases d with
          | zero =>
              have hbot : polyPd (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) = ⊥ :=
                (hle_bot _).mpr fun i j ↦ by
                  have := hI_le (i + 1) (Nat.succ_pos i) j; rw [hsucc] at this; omega
              rw [hbot]; exact bot_le
          | succ m =>
              have hle : polyPd (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) ≤ (m : WithBot ℕ) :=
                (polyPd_le_iff _ m).mpr fun i hi j ↦ by
                  have := hI_le (i + 1) (Nat.succ_lt_succ hi) j; rw [hsucc] at this; omega
              cases hq : polyPd (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) with
              | bot => exact bot_le
              | coe a =>
                  rw [hq] at hle
                  exact WithBot.coe_le_coe.mpr (Nat.succ_le_succ (WithBot.coe_le_coe.mp hle))
        · rw [h.2 i j, hJ_le i hi j, hK_le i hi j]
          split_ifs with hi0
          · rfl
          · cases hq : polyPd (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) with
            | bot => have h0 := (hle_bot _).mp hq (i - 1) j; omega
            | coe a =>
                rw [hq] at hJK_le
                have ha : a + 1 ≤ d := WithBot.coe_le_coe.mp hJK_le
                have h0 := (polyPd_le_iff _ a).mp hq.le (i - 1) (by omega) j; omega
  exact le_antisymm ((hle_iff _).mpr le_rfl) ((hle_iff _).mp le_rfl)

end BettiSplittingDef

/-! ### 2. Mayer–Vietoris short exact sequence and the linear-strand splitting criterion -/

section MayerVietorisAndCriterion

universe u
variable {V : Type u} {k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra

/-- Internal `ℤ`-graded product `M × N` in `GradedModuleCat (mvPolynomialGrade V k)`. -/
noncomputable abbrev prodObj (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    GradedModuleCat.{u} (mvPolynomialGrade V k) where
  carrier := M × N
  grading := M.grading.prod N.grading
  gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ by
    rw [InternalGrading.prod_piece] at hx ⊢
    exact ⟨SetLike.GradedSMul.smul_mem ha hx.1, SetLike.GradedSMul.smul_mem ha hx.2⟩⟩

/-- The graded Mayer–Vietoris short complex `0 → J ⊓ K → J × K → J ⊔ K → 0` for homogeneous ideals
`J, K` of `MvPolynomial V k`. -/
noncomputable abbrev idealMayerVietorisShortComplex (J K : Ideal (MvPolynomial V k))
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k)) :
    ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k)) :=
  ShortComplex.mk
    (GradedModuleCat.ofHom
      (M := ofIdealObj V k (J ⊓ K) (hJ.inf hK))
      (N := prodObj (ofIdealObj V k J hJ) (ofIdealObj V k K hK))
      { toFun := fun x ↦ (⟨x.val, x.property.1⟩, ⟨-x.val, K.neg_mem x.property.2⟩)
        map_add' := fun x y ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext (neg_add x.val y.val))
        map_smul' := fun r x ↦ Prod.ext (Subtype.ext rfl)
          (Subtype.ext (mul_neg r x.val).symm) }
      (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero, InternalGrading.prod_piece]
        rw [GradedModuleCat.mem_ofIdeal_piece_iff] at hx
        exact ⟨(GradedModuleCat.mem_ofIdeal_piece_iff hJ).mpr hx,
          (GradedModuleCat.mem_ofIdeal_piece_iff hK).mpr (neg_mem hx)⟩))
    (GradedModuleCat.ofHom
      (M := prodObj (ofIdealObj V k J hJ) (ofIdealObj V k K hK))
      (N := ofIdealObj V k (J ⊔ K) (hJ.sup hK))
      { toFun := fun x ↦ ⟨x.1.val + x.2.val, Submodule.add_mem_sup x.1.property x.2.property⟩
        map_add' := fun x y ↦ Subtype.ext (by simp; ring)
        map_smul' := fun r x ↦ Subtype.ext (by simp [mul_add]) }
      (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero, GradedModuleCat.mem_ofIdeal_piece_iff]
        rw [InternalGrading.prod_piece] at hx
        exact add_mem ((GradedModuleCat.mem_ofIdeal_piece_iff hJ).mp hx.1)
          ((GradedModuleCat.mem_ofIdeal_piece_iff hK).mp hx.2)))
    (GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext (add_neg_cancel x.val))

/-- The graded Mayer–Vietoris short complex `0 → J ⊓ K → J × K → J ⊔ K → 0` is short exact. -/
theorem idealMayerVietorisShortComplex_shortExact (J K : Ideal (MvPolynomial V k))
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k)) :
    (idealMayerVietorisShortComplex J K hJ hK).ShortExact where
  exact := GradedModuleCat.exact_iff.mpr fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
    change (⟨a + b, Submodule.add_mem_sup ha hb⟩ : ↥(J ⊔ K)) = 0 ↔
      ∃ x : ↥(J ⊓ K), (⟨x.val, x.property.1⟩, ⟨-x.val, K.neg_mem x.property.2⟩) =
        ((⟨a, ha⟩, ⟨b, hb⟩) : ↥J × ↥K)
    constructor
    · intro h0
      have hab : a + b = 0 := congrArg Subtype.val h0
      have haK : a ∈ K := eq_neg_of_add_eq_zero_left hab ▸ K.neg_mem hb
      exact ⟨⟨a, ha, haK⟩, Prod.ext (Subtype.ext rfl)
        (Subtype.ext (eq_neg_of_add_eq_zero_right hab).symm)⟩
    · rintro ⟨x, hx⟩
      have h1 : x.val = a := congrArg (fun p : ↥J × ↥K ↦ p.1.val) hx
      have h2 : -x.val = b := congrArg (fun p : ↥J × ↥K ↦ p.2.val) hx
      exact Subtype.ext (show a + b = 0 by rw [← h1, ← h2, add_neg_cancel])
  mono_f := (GradedModuleCat.mono_iff_injective _).mpr fun x y hxy ↦
    Subtype.ext (congrArg (fun p : ↥J × ↥K ↦ p.1.val) hxy)
  epi_g := (GradedModuleCat.epi_iff_surjective _).mpr fun ⟨z, hz⟩ ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext rfl⟩

private noncomputable def prodObjInl (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    M ⟶ prodObj M N :=
  GradedModuleCat.ofHom (LinearMap.inl (MvPolynomial V k) M N)
    (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
      rw [add_zero, InternalGrading.prod_piece]
      exact ⟨hx, (N.grading.piece p).zero_mem⟩)

private noncomputable def prodObjInr (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    N ⟶ prodObj M N :=
  GradedModuleCat.ofHom (LinearMap.inr (MvPolynomial V k) M N)
    (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
      rw [add_zero, InternalGrading.prod_piece]
      exact ⟨(M.grading.piece p).zero_mem, hy⟩)

private noncomputable def prodObjIsoBiprod (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    M ⊞ N ≅ prodObj M N := by
  let inl := prodObjInl M N
  let inr := prodObjInr M N
  have hbij : Function.Bijective (inl.hom.coprod inr.hom) :=
    ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ by simpa [inl, inr, prodObjInl, prodObjInr] using h,
      fun ⟨x, y⟩ ↦ ⟨(x, y), by simp [inl, inr, prodObjInl, prodObjInr]⟩⟩
  have : IsIso (biprod.desc inl inr) :=
    GradedModuleCat.isIso_biprod_desc_of_bijective inl inr hbij
  exact asIso (biprod.desc inl inr)

private noncomputable def extProdLinearEquiv (M N Y : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (i : ℕ) : Ext.{u} (prodObj M N) Y i ≃ₗ[k] Ext.{u} M Y i × Ext.{u} N Y i :=
  let e1 : Ext.{u} (prodObj M N) Y i ≃ₗ[k] Ext.{u} (M ⊞ N) Y i :=
    extLinearEquivOfIso k (prodObjIsoBiprod M N).symm (Iso.refl Y) i
  let e2 : Ext.{u} (M ⊞ N) Y i ≃ₗ[k] Ext.{u} M Y i × Ext.{u} N Y i :=
    { toAddEquiv := Ext.biprodAddEquiv
      map_smul' := fun _ _ ↦
        Prod.ext (by simp [Ext.biprodAddEquiv]) (by simp [Ext.biprodAddEquiv]) }
  e1.trans e2

private theorem minimal_resolution_piece_eq_bot_of_lt
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading)
    (hr : r.IsMinimal) {d₀ : ℤ}
    (hbelow : ∀ n p, p < d₀ + 1 → (r.grading n).piece p = ⊥) :
    ∀ (n : ℕ) (p : ℤ), p < d₀ + 1 + n → (r.grading n).piece p = ⊥ := by
  intro n
  induction n with
  | zero => intro p hp; exact hbelow 0 p (by simpa using hp)
  | succ n ih =>
      intro p hp
      refine InternalGrading.piece_eq_bot_of_piece_le_positive_smul_top (mvPolynomialGrade V k)
        (d₀ + 1) (hbelow (n + 1)) (e := d₀ + 1 + (n + 1 : ℕ)) (fun q hq x hx ↦ ?_) hp
      have hdx_mem : r.d n x ∈ (r.grading n).piece q := by
        simpa using (r.isHomogeneous_d n).map_mem hx
      have hdx_pos : r.d n x ∈
          (⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V k i) • (⊤ : Submodule k (r.X n)) :=
        GradedProjectiveResolution.isMinimal_iff.mp hr n x
      have hdx0 : r.d n x = 0 := by
        have hmem := InternalGrading.decompose_mem_of_mem_positive_smul_top
          (mvPolynomialGrade V k) (⊥ : Submodule (MvPolynomial V k) (r.X n)) (p := q)
          (fun r' hr' y hy ↦ by
            have hbot := ih r' (by push_cast at hq; omega)
            rw [hbot] at hy; simpa using hy) hdx_pos
        rwa [DirectSum.decompose_of_mem_same (r.grading n).piece hdx_mem,
          Submodule.mem_bot] at hmem
      obtain ⟨y, hy⟩ := (r.exact_d_d n x).mp hdx0
      rw [← hy]
      exact GradedProjectiveResolution.isMinimal_iff.mp hr (n + 1) y

private theorem residueShift_piece_eq_bot (p q : ℤ) (hq : q ≠ p) :
    ((mvPolynomialResidueObj V k).shiftObj p).grading.piece q = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun z hz ↦ (Submodule.eq_bot_iff _).mp
    (mvPolynomialResidueObj_piece_eq_bot V k (sub_ne_zero.mpr hq)) z
    ((GradedModuleCat.mem_shiftObj_piece_iff (mvPolynomialResidueObj V k) p q z).mp hz)

private theorem subsingleton_gradedExt_of_piece_eq_bot_le
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    {d₀ : ℤ} (hM : ∀ p ≤ d₀, M.grading.piece p = ⊥) (i : ℕ) :
    Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M
      (mvPolynomialResidueObj V k) i (d₀ + i)) := by
  obtain ⟨r, hr, hbelow⟩ := GradedProjectiveResolution.exists_isMinimal (𝒜 := mvPolynomialGrade V k)
    (fun _ hq ↦ mvPolynomialGrade_of_neg V k hq) M (d₀ + 1) (fun p hp ↦ hM p (by omega))
  have hvan : (r.grading i).piece (d₀ + i) = ⊥ :=
    minimal_resolution_piece_eq_bot_of_lt r hr hbelow i (d₀ + i) (by omega)
  let Kp := (mvPolynomialResidueObj V k).shiftObj (d₀ + i)
  have hsubHom : Subsingleton (r.termObj i ⟶ Kp) :=
    subsingleton_of_forall_eq 0 fun f ↦ GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      classical
      rw [GradedModuleCat.hom_zero, LinearMap.zero_apply,
        ← DirectSum.sum_support_decompose (r.grading i).piece x, map_sum]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hp : p = d₀ + i
      · subst hp
        rw [(Submodule.eq_bot_iff _).mp hvan _
          (DirectSum.decompose (r.grading i).piece x (d₀ + i)).property, map_zero]
      · exact (Submodule.eq_bot_iff _).mp (residueShift_piece_eq_bot (d₀ + i) p hp) _
          (GradedModuleCat.map_mem f (DirectSum.decompose (r.grading i).piece x p).property)
  have : Subsingleton (Ext.{u} M ((GradedModuleCat.shiftFunctor (d₀ + i)).obj
      (mvPolynomialResidueObj V k)) i) :=
    (hr.subsingleton_ext_iff (Kp.positive_smul_top_eq_bot_of_concentrated (d₀ + i)
      (residueShift_piece_eq_bot (d₀ + i))) i).mpr hsubHom
  exact (extLinearEquivOfIso k (Iso.refl M)
    ((GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) (d₀ + i)).app
      (mvPolynomialResidueObj V k)) i).toEquiv.subsingleton

/-- Precomposition on graded `Ext` into the residue field with multiplication by any
positive-degree homogeneous polynomial `a ∈ mvPolynomialGrade V k e` (`0 < e`) vanishes. -/
theorem precomp_smul_eq_zero_on_ext {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) M]
    {e : ℤ} (he : 0 < e) {a : MvPolynomial V k} (ha : a ∈ mvPolynomialGrade V k e)
    (i : ℕ) (j : ℤ)
    (α : Ext.{u} M ((GradedModuleCat.shift (mvPolynomialGrade V k) ^ j).functor.obj
      (mvPolynomialResidueObj V k)) i) :
    (Ext.mk₀ (GradedModuleCat.ofHom (M := M.shiftObj e) (N := M)
      (LinearMap.lsmul (MvPolynomial V k) M a)
      (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero]; rw [GradedModuleCat.mem_shiftObj_piece_iff] at hx
        simpa [add_sub_cancel] using SetLike.GradedSMul.smul_mem ha hx))).comp α (zero_add i) =
      0 := by
  let g : M.shiftObj e ⟶ M := GradedModuleCat.ofHom (M := M.shiftObj e) (N := M)
    (LinearMap.lsmul (MvPolynomial V k) M a)
    (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
      rw [add_zero]; rw [GradedModuleCat.mem_shiftObj_piece_iff] at hx
      simpa [add_sub_cancel] using SetLike.GradedSMul.smul_mem ha hx)
  let Y := ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ j).functor.obj
    (mvPolynomialResidueObj V k)
  let eShift : Y ≅ (mvPolynomialResidueObj V k).shiftObj j :=
    (GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) j).app (mvPolynomialResidueObj V k)
  have hann := ((mvPolynomialResidueObj V k).shiftObj j).positive_smul_top_eq_bot_of_concentrated
    j (residueShift_piece_eq_bot j)
  have ha_pos : a ∈ ⨆ (d : ℤ) (_ : 0 < d), mvPolynomialGrade V k d :=
    Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem he ha)
  have haY : ∀ y : Y, a • y = 0 := fun y ↦ by
    have h0 : a • eShift.hom.hom y = 0 := by
      have hmem := Submodule.smul_mem_smul ha_pos
        (Submodule.mem_top : eShift.hom.hom y ∈ (⊤ : Submodule k _))
      rwa [hann, Submodule.mem_bot] at hmem
    apply (GradedModuleCat.isIso_iff_bijective eShift.hom |>.mp inferInstance).1
    rw [map_smul, map_zero, h0]
  have hannY : (⨆ (d : ℤ) (_ : 0 < d), mvPolynomialGrade V k d) • (⊤ : Submodule k Y) = ⊥ := by
    apply le_antisymm _ bot_le
    refine Submodule.smul_le.mpr fun c hc y _ ↦ ?_
    have h0 : c • eShift.hom.hom y = 0 := by
      have hmem := Submodule.smul_mem_smul hc
        (Submodule.mem_top : eShift.hom.hom y ∈ (⊤ : Submodule k _))
      rwa [hann, Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot]
    apply (GradedModuleCat.isIso_iff_bijective eShift.hom |>.mp inferInstance).1
    rw [map_smul, map_zero, h0]
  obtain ⟨I, _, d, π, hπ⟩ := GradedModuleCat.exists_finite_free_surjection M
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ p < b, M.grading.piece p = ⊥ := by
    by_cases hne : Nonempty I
    · obtain ⟨b, hb⟩ := (Set.finite_range d).bddBelow
      refine ⟨b, fun p hp ↦ GradedModuleCat.piece_eq_bot_of_surjective π hπ p
        ((Submodule.eq_bot_iff _).mpr fun x hx ↦ by
          ext idx : 1
          have hxi := (GradedModuleCat.mem_free_piece_iff (mvPolynomialGrade V k) d p x).mp hx idx
          have := hb ⟨idx, rfl⟩
          rwa [mvPolynomialGrade_of_neg V k (by omega), Submodule.mem_bot] at hxi)⟩
    · exact ⟨0, fun p _ ↦ GradedModuleCat.piece_eq_bot_of_surjective π hπ p
        ((Submodule.eq_bot_iff _).mpr fun _ _ ↦ by ext idx : 1; exact (hne ⟨idx⟩).elim)⟩
  obtain ⟨r, hr, _⟩ := GradedProjectiveResolution.exists_isMinimal (𝒜 := mvPolynomialGrade V k)
    (fun _ hq ↦ mvPolynomialGrade_of_neg V k hq) M b hb
  obtain ⟨f, rfl⟩ := (hr.extLinearEquiv hannY i).surjective α
  cases i with
  | zero =>
      obtain ⟨f₀, rfl⟩ := (hr.augmentationLinearEquiv hannY).surjective f
      rw [GradedProjectiveResolution.IsMinimal.augmentationLinearEquiv_apply,
        GradedProjectiveResolution.IsMinimal.extLinearEquiv_zero_augmentation_comp]
      change (Ext.mk₀ g).comp (Ext.mk₀ f₀) (zero_add 0) = 0
      rw [Ext.mk₀_comp_mk₀]
      have hgf : g ≫ f₀ = 0 := by
        apply GradedModuleCat.hom_ext; ext x
        change f₀.hom (a • x) = 0
        rw [map_smul, haY]
      rw [hgf, Ext.mk₀_zero]
  | succ n =>
      let r' : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k)
          (M.shiftObj e).grading := r.shiftObj e
      let φ_term (m : ℕ) : r'.termObj (M := M.shiftObj e) m ⟶ r.termObj (M := M) m :=
        GradedModuleCat.ofHom
          (M := r'.termObj (M := M.shiftObj e) m) (N := r.termObj (M := M) m)
          (LinearMap.lsmul (MvPolynomial V k) (r.X m) a)
          (LinearMap.isHomogeneous_def.mpr fun p (x : r.X m) hx ↦ by
            change a • x ∈ (r.grading m).piece (p + 0)
            rw [add_zero]
            have hx' : x ∈ ((r.grading m).shift (-e)).piece p := hx
            rw [InternalGrading.shift_piece, ← sub_eq_add_neg] at hx'
            have hmem := SetLike.GradedSMul.smul_mem ha hx'
            rwa [vadd_eq_add, add_sub_cancel] at hmem)
      let φ : ProjectiveResolution.Hom
          (r'.toProjectiveResolution (M := M.shiftObj e))
          (r.toProjectiveResolution (M := M)) g :=
        { hom :=
            { f := fun m ↦ (r'.toProjectiveResolutionXIso (M := M.shiftObj e) m).hom ≫
                φ_term m ≫ (r.toProjectiveResolutionXIso (M := M) m).inv
              comm' := fun m₁ m₂ hrel ↦ by
                have hm : m₂ + 1 = m₁ := by simpa [ComplexShape.down_Rel] using hrel
                subst hm
                have hcomm : φ_term (m₂ + 1) ≫ r.differential (M := M) m₂ =
                    r'.differential (M := M.shiftObj e) m₂ ≫ φ_term m₂ := by
                  apply GradedModuleCat.hom_ext; ext x; exact map_smul (r.d m₂) a x
                simp only [r'.toProjectiveResolution_complex_d, r.toProjectiveResolution_complex_d,
                  Category.assoc, Iso.inv_hom_id_assoc]
                rw [← Category.assoc (φ_term (m₂ + 1)), hcomm, Category.assoc] }
          hom_f_zero_comp_π_f_zero := by
            have h0 :
                ((r'.toProjectiveResolutionXIso (M := M.shiftObj e) 0).hom ≫
                  φ_term 0 ≫ (r.toProjectiveResolutionXIso (M := M) 0).inv) ≫
                  ((r.toProjectiveResolutionXIso (M := M) 0).hom ≫
                    r.augmentation (M := M)) =
                ((r'.toProjectiveResolutionXIso (M := M.shiftObj e) 0).hom ≫
                  r'.augmentation (M := M.shiftObj e)) ≫ g := by
              simp only [Category.assoc, Iso.inv_hom_id_assoc]
              congr 1; apply GradedModuleCat.hom_ext; ext x; exact map_smul r.π a x
            rw [ChainComplex.single₀_map_f_zero,
              r.toProjectiveResolution_π_f_zero, r'.toProjectiveResolution_π_f_zero]
            exact h0 }
      rw [GradedProjectiveResolution.IsMinimal.extLinearEquiv_succ_apply,
        ProjectiveResolution.mk₀_comp_extMk _ (n + 2) rfl _ φ]
      have hcomp0 : φ.hom.f (n + 1) ≫ (r.toProjectiveResolutionXIso (n + 1)).hom ≫ f = 0 := by
        have htf : φ_term (n + 1) ≫ f = 0 := by
          apply GradedModuleCat.hom_ext; ext x
          change f.hom (a • x) = 0; rw [map_smul, haY]
        simp only [φ, Category.assoc, Iso.inv_hom_id_assoc, htf, comp_zero]
      simp only [hcomp0, ProjectiveResolution.extMk_zero]

/-- In a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of finitely generated graded modules over
`MvPolynomial V k`, if precomposition along `X₁ → X₂` vanishes on graded `Ext(-, K₀)` in all
degrees, then `polyBetti X₃ i j = polyBetti X₂ i j + polyBetti X₁ (i - 1) j` (with `0` at
`i = 0`). -/
theorem polyBetti_eq_of_shortExact_precomp_eq_zero [Finite V]
    {S : ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k))}
    [Module.Finite (MvPolynomial V k) S.X₁] [Module.Finite (MvPolynomial V k) S.X₂]
    [Module.Finite (MvPolynomial V k) S.X₃]
    (hS : S.ShortExact)
    (hf0 : ∀ (i : ℕ) (j : ℤ)
      (α : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) S.X₂
        (mvPolynomialResidueObj V k) i j),
      (Ext.mk₀ S.f).comp α (zero_add i) = 0) (i : ℕ) (j : ℤ) :
    polyBetti S.X₃ i j = polyBetti S.X₂ i j +
      if i = 0 then 0 else polyBetti S.X₁ (i - 1) j := by
  let Y := ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ j).functor.obj
    (mvPolynomialResidueObj V k)
  have hfin (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
      [Module.Finite (MvPolynomial V k) M] (n : ℕ) : Module.Finite k (Ext.{u} M Y n) :=
    ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u} M
      (mvPolynomialResidueObj V k)).finiteLaurentSupport n).finiteDimensional j
  have : Module.Finite k (Ext.{u} S.X₃ Y i) := hfin S.X₃ i
  have : Module.Finite k (Ext.{u} S.X₂ Y i) := hfin S.X₂ i
  let gMap : Ext.{u} S.X₃ Y i →ₗ[k] Ext.{u} S.X₂ Y i :=
    Ext.precompOfLinear (Ext.mk₀ S.g) k Y (zero_add i)
  have hg_surj : Function.Surjective gMap := fun x₂ ↦
    Ext.contravariant_sequence_exact₂ hS Y x₂ (hf0 i j x₂)
  have hrange : LinearMap.range gMap = ⊤ := LinearMap.range_eq_top.mpr hg_surj
  have hrank : Module.finrank k (LinearMap.range gMap) + Module.finrank k (LinearMap.ker gMap) =
      Module.finrank k (Ext.{u} S.X₃ Y i) := LinearMap.finrank_range_add_finrank_ker gMap
  rw [hrange, finrank_top] at hrank
  cases i with
  | zero =>
      simp only [↓reduceIte, add_zero]
      have : Epi S.g := hS.epi_g
      have hker : LinearMap.ker gMap = ⊥ :=
        LinearMap.ker_eq_bot.mpr (Ext.precomp_mk₀_injective_of_epi Y S.g)
      rw [hker, finrank_bot, add_zero] at hrank
      exact hrank.symm
  | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have : Module.Finite k (Ext.{u} S.X₁ Y m) := hfin S.X₁ m
      let δMap : Ext.{u} S.X₁ Y m →ₗ[k] Ext.{u} S.X₃ Y (m + 1) :=
        Ext.precompOfLinear hS.extClass k Y (Nat.one_add m)
      have hδ_inj : Function.Injective δMap := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x₁ hx₁
        obtain ⟨x₂, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y x₁ (Nat.one_add m) hx₁
        exact hf0 m j x₂
      have hδ_range : LinearMap.range δMap = LinearMap.ker gMap := by
        ext x₃
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        refine ⟨fun ⟨x₁, hx₁⟩ ↦ ?_, fun hx₃ ↦
          Ext.contravariant_sequence_exact₃ hS Y x₃ hx₃ (Nat.one_add m)⟩
        rw [← hx₁]
        change (Ext.mk₀ S.g).comp (hS.extClass.comp x₁ (Nat.one_add m)) (zero_add (m + 1)) = 0
        rw [ShortComplex.ShortExact.comp_extClass_assoc]
      have hker_dim :
          Module.finrank k (LinearMap.ker gMap) = Module.finrank k (Ext.{u} S.X₁ Y m) := by
        rw [← hδ_range, LinearMap.finrank_range_of_inj hδ_inj]
      rw [hker_dim] at hrank
      exact hrank.symm

/-- **Linear-strand `x_v`-partition Betti splitting criterion** (Francisco–Hà–Van Tuyl):
if `I = J ⊔ K` for homogeneous ideals `J, K` of `MvPolynomial V k` such that
1. `J` has a `d₀`-linear Betti table (`polyBetti J i j ≠ 0 → j = d₀ + i`),
2. `(J ⊓ K)_p = ⊥` for all `p ≤ d₀`, and
3. `J ⊓ K ≤ Ideal.span {a} * K` for some positive-degree homogeneous `a ∈ mvPolynomialGrade V k e`
   (`0 < e`, `a ≠ 0`),
then `IsBettiSplitting I J K hI hJ hK` holds. -/
theorem isBettiSplitting_of_linear_of_le_mul_var [Finite V]
    {I J K : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k))
    (hK : K.IsHomogeneous (mvPolynomialGrade V k))
    (hIeq : I = J ⊔ K) {d₀ : ℤ}
    (hJlin : ∀ (i : ℕ) (j : ℤ), polyBetti (ofIdealObj V k J hJ) i j ≠ 0 → j = d₀ + i)
    (hJKlow : ∀ p ≤ d₀, (ofIdealObj V k (J ⊓ K) (hJ.inf hK)).grading.piece p = ⊥)
    {e : ℤ} (he : 0 < e) {a : MvPolynomial V k} (ha : a ∈ mvPolynomialGrade V k e) (ha0 : a ≠ 0)
    (hJKle : J ⊓ K ≤ Ideal.span {a} * K) :
    IsBettiSplitting I J K hI hJ hK := by
  subst hIeq
  refine ⟨rfl, fun i j ↦ ?_⟩
  let S := idealMayerVietorisShortComplex J K hJ hK
  have hS : S.ShortExact := idealMayerVietorisShortComplex_shortExact J K hJ hK
  have : Module.Finite (MvPolynomial V k) S.X₁ :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) ↥(J ⊓ K))
  have : Module.Finite (MvPolynomial V k) S.X₂ :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (↥J × ↥K))
  have : Module.Finite (MvPolynomial V k) S.X₃ :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) ↥(J ⊔ K))
  have hf0 : ∀ (n : ℕ) (m : ℤ)
      (α : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) S.X₂
        (mvPolynomialResidueObj V k) n m),
      (Ext.mk₀ S.f).comp α (zero_add n) = 0 := fun n m α ↦ by
    let Y := ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ m).functor.obj
      (mvPolynomialResidueObj V k)
    let inl : ofIdealObj V k J hJ ⟶ S.X₂ := prodObjInl _ _
    let inr : ofIdealObj V k K hK ⟶ S.X₂ := prodObjInr _ _
    let fst : S.X₂ ⟶ ofIdealObj V k J hJ := GradedModuleCat.ofHom
      (LinearMap.fst (MvPolynomial V k) _ _)
      (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
        rw [add_zero]; rw [InternalGrading.prod_piece] at hx; exact hx.1)
    let snd : S.X₂ ⟶ ofIdealObj V k K hK := GradedModuleCat.ofHom
      (LinearMap.snd (MvPolynomial V k) _ _)
      (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
        rw [add_zero]; rw [InternalGrading.prod_piece] at hx; exact hx.2)
    have hsplit : S.f = (S.f ≫ fst) ≫ inl + (S.f ≫ snd) ≫ inr := by
      apply GradedModuleCat.hom_ext; ext x <;> simp [S, fst, snd, inl, inr, prodObjInl, prodObjInr]
    rw [hsplit, Ext.mk₀_add, Ext.add_comp,
      ← Ext.mk₀_comp_mk₀ (S.f ≫ fst) inl, ← Ext.mk₀_comp_mk₀ (S.f ≫ snd) inr,
      Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
      Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n)]
    have h1 : (Ext.mk₀ (S.f ≫ fst)).comp ((Ext.mk₀ inl).comp α (zero_add n)) (zero_add n) = 0 := by
      by_cases hm : m = d₀ + n
      · subst hm
        have := subsingleton_gradedExt_of_piece_eq_bot_le
          (ofIdealObj V k (J ⊓ K) (hJ.inf hK)) hJKlow n
        exact Subsingleton.elim _ 0
      · have : Subsingleton (Ext.{u} (ofIdealObj V k J hJ) Y n) :=
          (polyBetti_eq_zero_iff (ofIdealObj V k J hJ) n m).mp
            (by_contra fun hne ↦ hm (hJlin n m hne))
        rw [Subsingleton.elim ((Ext.mk₀ inl).comp α (zero_add n)) 0, Ext.comp_zero]
    have h2 : (Ext.mk₀ (S.f ≫ snd)).comp ((Ext.mk₀ inr).comp α (zero_add n)) (zero_add n) = 0 := by
      have hdiv : ∀ x : ↥(J ⊓ K), ∃ y : ↥K, a * y.val = -x.val := fun x ↦ by
        obtain ⟨y, hyK, hy⟩ := Ideal.mem_span_singleton_mul.mp (hJKle ((J ⊓ K).neg_mem x.property))
        exact ⟨⟨y, hyK⟩, hy⟩
      choose q hq using hdiv
      let qHom : ofIdealObj V k (J ⊓ K) (hJ.inf hK) ⟶ (ofIdealObj V k K hK).shiftObj e :=
        GradedModuleCat.ofHom
          { toFun := q
            map_add' := fun x y ↦ Subtype.ext (mul_left_cancel₀ ha0 <| by
              change a * (q (x + y)).val = a * ((q x).val + (q y).val)
              rw [mul_add, hq (x + y), hq x, hq y]
              change -(x.val + y.val) = -x.val + -y.val; ring)
            map_smul' := fun r x ↦ Subtype.ext (mul_left_cancel₀ ha0 <| by
              change a * (q (r • x)).val = a * (r * (q x).val)
              rw [hq, mul_left_comm, hq]; simp) }
          (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
            classical
            rw [add_zero, GradedModuleCat.mem_shiftObj_piece_iff,
              GradedModuleCat.mem_ofIdeal_piece_iff]
            rw [GradedModuleCat.mem_ofIdeal_piece_iff] at hx
            have hzero : ∀ t ≠ p - e,
                (DirectSum.decompose (mvPolynomialGrade V k) (q x).val t : MvPolynomial V k) = 0 :=
              fun t ht ↦ mul_left_cancel₀ ha0 <| by
                rw [mul_zero]
                have hsum := congrArg (fun z ↦ (DirectSum.decompose (mvPolynomialGrade V k) z
                    (t + e) : MvPolynomial V k)) (hq x)
                have hlhs : (DirectSum.decompose (mvPolynomialGrade V k) (a * (q x).val)
                    (t + e) : MvPolynomial V k) =
                    a * (DirectSum.decompose (mvPolynomialGrade V k) (q x).val t :
                      MvPolynomial V k) := by
                  have hmul_hom : LinearMap.IsHomogeneous
                      (LinearMap.mulLeft k a) (mvPolynomialGrade V k) (mvPolynomialGrade V k) e :=
                    LinearMap.isHomogeneous_def.mpr fun r z hz ↦ by
                      simpa [add_comm] using SetLike.mul_mem_graded ha hz
                  exact (hmul_hom.map_decompose t (q x).val).symm
                have hrhs : (DirectSum.decompose (mvPolynomialGrade V k) (-x.val)
                    (t + e) : MvPolynomial V k) = 0 := by
                  have hd := DirectSum.decompose_of_mem_ne (mvPolynomialGrade V k)
                    (neg_mem hx) (by omega : p ≠ t + e)
                  exact hd
                exact hlhs.symm.trans (hsum.trans hrhs)
            have hdecomp : (q x).val =
                (DirectSum.decompose (mvPolynomialGrade V k) (q x).val (p - e) :
                  MvPolynomial V k) := by
              conv_lhs => rw [← DirectSum.sum_support_decompose (mvPolynomialGrade V k) (q x).val]
              rw [Finset.sum_eq_single (p - e) (fun t _ ht ↦ hzero t ht)
                (fun hnot ↦ by simp [DFinsupp.notMem_support_iff.mp hnot])]
            change (q x).val ∈ mvPolynomialGrade V k (p - e)
            rw [hdecomp]
            exact (DirectSum.decompose (mvPolynomialGrade V k) (q x).val (p - e)).property)
      let mulA : (ofIdealObj V k K hK).shiftObj e ⟶ ofIdealObj V k K hK :=
        GradedModuleCat.ofHom
          (M := (ofIdealObj V k K hK).shiftObj e) (N := ofIdealObj V k K hK)
          (LinearMap.lsmul (MvPolynomial V k) (ofIdealObj V k K hK) a)
          (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
            rw [add_zero, GradedModuleCat.mem_ofIdeal_piece_iff]
            rw [GradedModuleCat.mem_shiftObj_piece_iff,
              GradedModuleCat.mem_ofIdeal_piece_iff] at hy
            have hmem := SetLike.mul_mem_graded ha hy
            rwa [add_sub_cancel] at hmem)
      have hfac : S.f ≫ snd = qHom ≫ mulA := by
        apply GradedModuleCat.hom_ext
        refine LinearMap.ext fun x ↦ Subtype.ext ?_
        exact (hq x).symm
      rw [hfac, ← Ext.mk₀_comp_mk₀ qHom mulA,
        Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
        precomp_smul_eq_zero_on_ext he ha n m, Ext.comp_zero]
    rw [h1, h2, add_zero]
  have hsplit := polyBetti_eq_of_shortExact_precomp_eq_zero hS hf0 i j
  have hprod : polyBetti S.X₂ i j =
      polyBetti (ofIdealObj V k J hJ) i j + polyBetti (ofIdealObj V k K hK) i j := by
    have := ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
      (ofIdealObj V k J hJ)
      (mvPolynomialResidueObj V k)).finiteLaurentSupport i).finiteDimensional j
    have := ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
      (ofIdealObj V k K hK)
      (mvPolynomialResidueObj V k)).finiteLaurentSupport i).finiteDimensional j
    change Module.finrank k (Ext.{u} (prodObj (ofIdealObj V k J hJ) (ofIdealObj V k K hK)) _ i) = _
    rw [(extProdLinearEquiv _ _ _ i).finrank_eq, Module.finrank_prod]; rfl
  simpa only [S, hprod] using hsplit

private lemma coeff_mul_eq_constantCoeff_mul_of_minimal_exp {I : Ideal (MvPolynomial V k)}
    (hI : MvPolynomial.IsMonomialIdeal I) {α : V →₀ ℕ}
    (hα : α ∈ MvPolynomial.minimalMonomialExponents I)
    (r : MvPolynomial V k) {f : MvPolynomial V k} (hf : f ∈ I) :
    (r * f).coeff α = MvPolynomial.constantCoeff r * f.coeff α := by
  classical
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, α)]
  · simp [MvPolynomial.constantCoeff_eq]
  · intro x hx hxne
    rw [Finset.mem_antidiagonal] at hx
    rcases eq_or_ne (f.coeff x.2) 0 with hf0 | hfne
    · simp [hf0]
    · have hx2_mem : MvPolynomial.monomial x.2 (1 : k) ∈ I :=
        hI.mem_iff.mp hf x.2 (MvPolynomial.mem_support_iff.mpr hfne)
      have hle : x.2 ≤ α := by rw [← hx]; exact le_add_left le_rfl
      have hx2_eq : x.2 = α := le_antisymm hle (hα.le_of_le hx2_mem hle)
      have hx1_eq : x.1 = 0 :=
        add_right_cancel (b := α) (by rw [← hx2_eq, hx, zero_add]; exact hx2_eq.symm)
      exact absurd (Prod.ext hx1_eq hx2_eq) hxne
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add α)) hnot

private lemma polyBetti_ofIdealObj_zero_ne_zero_of_mem_minimal [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hIhom : I.IsHomogeneous (mvPolynomialGrade V k))
    {α : V →₀ ℕ} (hα : α ∈ MvPolynomial.minimalMonomialExponents I) :
    polyBetti (ofIdealObj V k I hIhom) 0 (α.degree : ℤ) ≠ 0 := by
  classical
  let M := ofIdealObj V k I hIhom
  let K := mvPolynomialResidueObj V k
  let mk : MvPolynomial V k →+* MvPolynomial V k ⧸ idealOfVars V k :=
    Ideal.Quotient.mk (idealOfVars V k)
  let φlin : ↥M →ₗ[MvPolynomial V k] ↥(K.shiftObj (α.degree : ℤ)) :=
    { toFun := fun x ↦ mk (MvPolynomial.C (x.val.coeff α))
      map_add' := fun x y ↦ by
        change mk (MvPolynomial.C ((x.val + y.val).coeff α)) =
          mk (MvPolynomial.C (x.val.coeff α)) + mk (MvPolynomial.C (y.val.coeff α))
        have hadd : (x.val + y.val).coeff α = x.val.coeff α + y.val.coeff α :=
          congrArg (fun g : (V →₀ ℕ) →₀ k ↦ g α) (AddMonoidAlgebra.coeff_add x.val y.val)
        rw [hadd, map_add, map_add]
      map_smul' := fun r x ↦ by
        change mk (MvPolynomial.C ((r * x.val).coeff α)) =
            mk r * mk (MvPolynomial.C (x.val.coeff α))
        rw [coeff_mul_eq_constantCoeff_mul_of_minimal_exp hI hα r x.property, map_mul, map_mul]
        congr 1
        apply (mvPolynomialResidueAlgEquiv V k).injective
        simp [mk] }
  let φ : M ⟶ K.shiftObj (α.degree : ℤ) :=
    GradedModuleCat.ofHom φlin <| LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
      rw [add_zero, GradedModuleCat.mem_shiftObj_piece_iff]
      have hxm : x.val ∈ mvPolynomialGrade V k p :=
        (GradedModuleCat.mem_ofIdeal_piece_iff hIhom).mp hx
      by_cases hp : p = (α.degree : ℤ)
      · subst hp; rw [sub_self]
        refine (mem_quotientIdealGrading_piece_iff V k (isHomogeneous_idealOfVars V k)).mpr
          ⟨MvPolynomial.C (x.val.coeff α), ?_, rfl⟩
        rw [← Nat.cast_zero, mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_C V (x.val.coeff α)
      · have hcoeff0 : x.val.coeff α = 0 := by
          rcases lt_or_ge p 0 with hneg | hnn
          · rw [mvPolynomialGrade_of_neg V k hneg, Submodule.mem_bot] at hxm; simp [hxm]
          · lift p to ℕ using hnn
            rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hxm
            exact hxm.coeff_eq_zero fun heq ↦ hp (congrArg Nat.cast heq.symm)
        change mk (MvPolynomial.C (x.val.coeff α)) ∈ _
        rw [hcoeff0, map_zero, map_zero]; exact Submodule.zero_mem _
  have hφne : φ ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom h0)
      ⟨MvPolynomial.monomial α (1 : k), hα.prop⟩
    change mk (MvPolynomial.C ((MvPolynomial.monomial α (1 : k)).coeff α)) = 0 at hev
    rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, map_one, map_one] at hev
    have h1 := congrArg (mvPolynomialResidueAlgEquiv V k) hev
    rw [map_one, map_zero] at h1; exact one_ne_zero h1
  intro hbetti0
  have : Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M K 0
      (α.degree : ℤ)) := (polyBetti_eq_zero_iff M 0 (α.degree : ℤ)).mp hbetti0
  let e := (Ext.linearEquiv₀ (R := k) (X := M)
    (Y := ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ (α.degree : ℤ)).functor.obj K)).trans
    (GradedModuleCat.homShiftPowEquiv (mvPolynomialGrade V k) M K (α.degree : ℤ))
  have : Subsingleton (M ⟶ K.shiftObj (α.degree : ℤ)) := e.symm.toEquiv.subsingleton
  exact hφne (Subsingleton.elim φ 0)

/-- **Monomial `x_v`-partition Betti splitting criterion** (Francisco–Hà–Van Tuyl):
if `J, K` are monomial ideals of `MvPolynomial V k` and `v : V` satisfies
1. `1 ≤ α v` and `monomial α 1 ∉ K` for every minimal monomial exponent `α` of `J`,
2. `β v = 0` for every minimal monomial exponent `β` of `K`, and
3. `J` has a `d₀`-linear resolution (`polyBetti J i j ≠ 0 → j = d₀ + i`),
then `J ⊔ K` is a Betti splitting into `J` and `K`. -/
theorem isBettiSplitting_of_monomial_var_linear [Finite V]
    {J K : Ideal (MvPolynomial V k)}
    (hJmon : MvPolynomial.IsMonomialIdeal J) (hKmon : MvPolynomial.IsMonomialIdeal K)
    {v : V} {d₀ : ℤ}
    (hJvar : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, 1 ≤ α v)
    (hJnotK : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, MvPolynomial.monomial α (1 : k) ∉ K)
    (hKvar : ∀ β ∈ MvPolynomial.minimalMonomialExponents K, β v = 0)
    (hJlin : ∀ (i : ℕ) (j : ℤ),
      polyBetti (ofIdealObj V k J (isHomogeneous_ideal_of_isMonomialIdeal V k hJmon)) i j ≠ 0 →
        j = d₀ + i) :
    IsBettiSplitting (J ⊔ K) J K
      (isHomogeneous_ideal_of_isMonomialIdeal V k (hJmon.sup hKmon))
      (isHomogeneous_ideal_of_isMonomialIdeal V k hJmon)
      (isHomogeneous_ideal_of_isMonomialIdeal V k hKmon) := by
  have hJ : J.IsHomogeneous (mvPolynomialGrade V k) :=
    isHomogeneous_ideal_of_isMonomialIdeal V k hJmon
  have hK : K.IsHomogeneous (mvPolynomialGrade V k) :=
    isHomogeneous_ideal_of_isMonomialIdeal V k hKmon
  have hJdeg : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, (α.degree : ℤ) = d₀ := fun α hα ↦ by
    simpa using hJlin 0 (α.degree : ℤ)
      (polyBetti_ofIdealObj_zero_ne_zero_of_mem_minimal hJmon hJ hα)
  have hJKlow : ∀ p ≤ d₀, (ofIdealObj V k (J ⊓ K) (hJ.inf hK)).grading.piece p = ⊥ := fun p hp ↦
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext <| by
      have hxdeg := (GradedModuleCat.mem_ofIdeal_piece_iff (hJ.inf hK)).mp hx
      by_cases hp0 : p < 0
      · exact (Submodule.mem_bot k).mp (mvPolynomialGrade_of_neg V k hp0 ▸ hxdeg)
      · lift p to ℕ using (not_lt.mp hp0)
        rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hxdeg
        ext γ; change x.val.coeff γ = 0; by_contra hγ
        have hγJ : MvPolynomial.monomial γ (1 : k) ∈ J :=
          hJmon.mem_iff.mp x.property.1 γ (MvPolynomial.mem_support_iff.mpr hγ)
        have hγK : MvPolynomial.monomial γ (1 : k) ∈ K :=
          hKmon.mem_iff.mp x.property.2 γ (MvPolynomial.mem_support_iff.mpr hγ)
        obtain ⟨α, hαmin, hαγ⟩ := MvPolynomial.exists_minimalMonomialExponents_le hγJ
        have hne_αγ : α ≠ γ := fun heq ↦ hJnotK α hαmin (heq ▸ hγK)
        have hlt_deg : α.degree < γ.degree := by
          obtain ⟨w, hw⟩ : ∃ w, α w < γ w := by
            by_contra hall; push Not at hall
            exact hne_αγ (Finsupp.ext fun w ↦ le_antisymm (hαγ w) (hall w))
          classical
          have hsub : α.support ⊆ γ.support := fun u hu ↦ Finsupp.mem_support_iff.mpr
            (by have := hαγ u; have := Finsupp.mem_support_iff.mp hu; omega)
          have hw_mem : w ∈ γ.support := Finsupp.mem_support_iff.mpr (by omega)
          rw [Finsupp.degree_apply, Finsupp.degree_apply,
            Finset.sum_subset hsub (fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu)]
          exact Finset.sum_lt_sum (fun u _ ↦ hαγ u) ⟨w, hw_mem, hw⟩
        have hγp : γ.degree = p := by
          simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hxdeg hγ
        have hαd : (α.degree : ℤ) = d₀ := hJdeg α hαmin
        omega
  have hJKle : J ⊓ K ≤ Ideal.span {MvPolynomial.X v} * K := by
    have hinf_mon : MvPolynomial.IsMonomialIdeal (J ⊓ K) := hJmon.inf hKmon
    rw [hinf_mon.eq_span_monomial, Ideal.span_le]
    rintro _ ⟨γ, ⟨hγJ, hγK⟩, rfl⟩
    obtain ⟨α, hαmin, hαγ⟩ := MvPolynomial.exists_minimalMonomialExponents_le hγJ
    obtain ⟨β, hβmin, hβγ⟩ := MvPolynomial.exists_minimalMonomialExponents_le hγK
    have hβv : β v = 0 := hKvar β hβmin
    have hγv : 1 ≤ γ v := (hJvar α hαmin).trans (hαγ v)
    have hle : Finsupp.single v 1 + β ≤ γ := fun w ↦ by
      classical
      rw [add_apply, Finsupp.single_apply]
      split_ifs with hw
      · subst hw; rw [hβv, add_zero]; exact hγv
      · rw [zero_add]; exact hβγ w
    have hXv : MvPolynomial.monomial (Finsupp.single v 1) (1 : k) ∈
        Ideal.span {(MvPolynomial.X v : MvPolynomial V k)} := Ideal.subset_span rfl
    have hmul : MvPolynomial.monomial (Finsupp.single v 1 + β) (1 : k) =
        MvPolynomial.monomial (Finsupp.single v 1) 1 * MvPolynomial.monomial β 1 := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
    exact MvPolynomial.monomial_one_mem_of_le hle (hmul.symm ▸ Ideal.mul_mem_mul hXv hβmin.prop)
  exact isBettiSplitting_of_linear_of_le_mul_var (hJ.sup hK) hJ hK rfl hJlin hJKlow
    zero_lt_one (X_mem_mvPolynomialGrade_one V k v) (MvPolynomial.X_ne_zero v) hJKle

/-- A principal ideal generated by a single monomial is a monomial ideal. -/
theorem isMonomialIdeal_span_singleton_monomial (α : V →₀ ℕ) :
    MvPolynomial.IsMonomialIdeal (Ideal.span {MvPolynomial.monomial α (1 : k)}) := by
  simpa [Set.image_singleton] using MvPolynomial.isMonomialIdeal_span_monomial_image (R := k) {α}

/-- **Principal-monomial `x_v`-partition Betti splitting** (Francisco–Hà–Van Tuyl):
if `K` is a monomial ideal, `α : V →₀ ℕ` satisfies `monomial α 1 ∉ K`, `1 ≤ α v`, and `β v = 0`
for every minimal monomial exponent `β ∈ minimalMonomialExponents K`, then `(monomial α 1) ⊔ K`
is a Betti splitting. -/
theorem isBettiSplitting_of_principal_monomial_var [Finite V]
    {K : Ideal (MvPolynomial V k)} (hKmon : MvPolynomial.IsMonomialIdeal K)
    {α : V →₀ ℕ} (hαK : MvPolynomial.monomial α (1 : k) ∉ K)
    {v : V} (hαv : 1 ≤ α v)
    (hKv : ∀ β ∈ MvPolynomial.minimalMonomialExponents K, β v = 0) :
    IsBettiSplitting
      (Ideal.span {MvPolynomial.monomial α (1 : k)} ⊔ K)
      (Ideal.span {MvPolynomial.monomial α (1 : k)}) K
      (isHomogeneous_ideal_of_isMonomialIdeal V k
        ((isMonomialIdeal_span_singleton_monomial (k := k) α).sup hKmon))
      (isHomogeneous_ideal_of_isMonomialIdeal V k
        (isMonomialIdeal_span_singleton_monomial (k := k) α))
      (isHomogeneous_ideal_of_isMonomialIdeal V k hKmon) := by
  let J : Ideal (MvPolynomial V k) := Ideal.span {MvPolynomial.monomial α (1 : k)}
  have hJmon : MvPolynomial.IsMonomialIdeal J := isMonomialIdeal_span_singleton_monomial α
  have hJ : J.IsHomogeneous (mvPolynomialGrade V k) :=
    isHomogeneous_ideal_of_isMonomialIdeal V k hJmon
  have hK : K.IsHomogeneous (mvPolynomialGrade V k) :=
    isHomogeneous_ideal_of_isMonomialIdeal V k hKmon
  have hα0 : MvPolynomial.monomial α (1 : k) ≠ 0 :=
    MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hmemJ_le : ∀ {γ : V →₀ ℕ}, MvPolynomial.monomial γ (1 : k) ∈ J → α ≤ γ :=
      fun {γ} hγJ ↦ by
    have hJeq : J = Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) '' {α}) := by
      simp [J]
    rw [hJeq, MvPolynomial.mem_ideal_span_monomial_image] at hγJ
    obtain ⟨β, hβ, hβγ⟩ := hγJ γ (by classical simp)
    exact (Set.mem_singleton_iff.mp hβ) ▸ hβγ
  have hJlin : ∀ (i : ℕ) (j : ℤ), polyBetti (ofIdealObj V k J hJ) i j ≠ 0 →
      j = (α.degree : ℤ) + i := fun i j hne ↦ by
    have hpd : polyPd (ofIdealObj V k J hJ) = 0 :=
      polyPd_ofIdealObj_span_singleton (monomial_mem_mvPolynomialGrade V k α 1) hα0 hJ
    have hreg : polyReg (ofIdealObj V k J hJ) = (α.degree : ℤ) :=
      polyReg_ofIdealObj_span_singleton (monomial_mem_mvPolynomialGrade V k α 1) hα0 hJ
    have hi0 : i = 0 := by_contra fun hi ↦
      hne ((polyPd_le_iff _ 0).mp hpd.le i (Nat.pos_of_ne_zero hi) j)
    subst hi0
    have hj_le : j ≤ (α.degree : ℤ) :=
      WithBot.coe_le_coe.mp (hreg ▸ (by simpa using le_polyReg_of_polyBetti_ne_zero hne))
    have hj_ge : (α.degree : ℤ) ≤ j := by
      by_contra hlt
      have hpiece : ∀ p ≤ j, (ofIdealObj V k J hJ).grading.piece p = ⊥ := fun p hp ↦
        (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext <| by
          have hxdeg := (GradedModuleCat.mem_ofIdeal_piece_iff hJ).mp hx
          by_cases hp0 : p < 0
          · exact (Submodule.mem_bot k).mp (mvPolynomialGrade_of_neg V k hp0 ▸ hxdeg)
          · lift p to ℕ using (not_lt.mp hp0)
            rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hxdeg
            ext γ; change x.val.coeff γ = 0; by_contra hγ
            have hαγ := hmemJ_le (hJmon.mem_iff.mp x.property γ
                (MvPolynomial.mem_support_iff.mpr hγ))
            have hdeg_le : α.degree ≤ γ.degree := by
              classical
              have hsub : α.support ⊆ γ.support := fun u hu ↦
                Finsupp.mem_support_iff.mpr
                  (by have := hαγ u; have := Finsupp.mem_support_iff.mp hu; omega)
              rw [Finsupp.degree_apply, Finsupp.degree_apply,
                Finset.sum_subset hsub (fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu)]
              exact Finset.sum_le_sum fun u _ ↦ hαγ u
            have hγp : γ.degree = p := by
              simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hxdeg hγ
            omega
      have : Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k))
          (ofIdealObj V k J hJ) (mvPolynomialResidueObj V k) 0 j) := by
        simpa using subsingleton_gradedExt_of_piece_eq_bot_le (ofIdealObj V k J hJ) hpiece 0
      exact hne ((polyBetti_eq_zero_iff _ 0 j).mpr this)
    omega
  have hJKlow : ∀ p ≤ (α.degree : ℤ),
      (ofIdealObj V k (J ⊓ K) (hJ.inf hK)).grading.piece p = ⊥ := fun p hp ↦
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext <| by
      have hxdeg := (GradedModuleCat.mem_ofIdeal_piece_iff (hJ.inf hK)).mp hx
      by_cases hp0 : p < 0
      · exact (Submodule.mem_bot k).mp (mvPolynomialGrade_of_neg V k hp0 ▸ hxdeg)
      · lift p to ℕ using (not_lt.mp hp0)
        rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hxdeg
        ext γ; change x.val.coeff γ = 0; by_contra hγ
        have hαγ := hmemJ_le (hJmon.mem_iff.mp x.property.1 γ (MvPolynomial.mem_support_iff.mpr hγ))
        have hγK : MvPolynomial.monomial γ (1 : k) ∈ K :=
          hKmon.mem_iff.mp x.property.2 γ (MvPolynomial.mem_support_iff.mpr hγ)
        have hne_αγ : α ≠ γ := fun heq ↦ hαK (heq ▸ hγK)
        have hlt_deg : α.degree < γ.degree := by
          obtain ⟨w, hw⟩ : ∃ w, α w < γ w := by
            by_contra hall; push Not at hall
            exact hne_αγ (Finsupp.ext fun w ↦ le_antisymm (hαγ w) (hall w))
          classical
          have hsub : α.support ⊆ γ.support := fun u hu ↦
            Finsupp.mem_support_iff.mpr
              (by have := hαγ u; have := Finsupp.mem_support_iff.mp hu; omega)
          have hw_mem : w ∈ γ.support := Finsupp.mem_support_iff.mpr (by omega)
          rw [Finsupp.degree_apply, Finsupp.degree_apply,
            Finset.sum_subset hsub (fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu)]
          exact Finset.sum_lt_sum (fun u _ ↦ hαγ u) ⟨w, hw_mem, hw⟩
        have hγp : γ.degree = p := by
          simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hxdeg hγ
        omega
  have hJKle : J ⊓ K ≤ Ideal.span {MvPolynomial.X v} * K := by
    have hinf_mon : MvPolynomial.IsMonomialIdeal (J ⊓ K) := hJmon.inf hKmon
    rw [hinf_mon.eq_span_monomial, Ideal.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨hγJ, hγK⟩ := hγ
    have hαγ : α ≤ γ := hmemJ_le hγJ
    obtain ⟨β, hβmin, hβγ⟩ := MvPolynomial.exists_minimalMonomialExponents_le hγK
    have hβv : β v = 0 := hKv β hβmin
    have hγv : 1 ≤ γ v := hαv.trans (hαγ v)
    have hle : Finsupp.single v 1 + β ≤ γ := fun w ↦ by
      classical
      rw [add_apply, Finsupp.single_apply]
      split_ifs with hw
      · subst hw; rw [hβv, add_zero]; exact hγv
      · rw [zero_add]; exact hβγ w
    have hXv : MvPolynomial.monomial (Finsupp.single v 1) (1 : k) ∈
        Ideal.span {(MvPolynomial.X v : MvPolynomial V k)} :=
      Ideal.subset_span rfl
    have hmul : MvPolynomial.monomial (Finsupp.single v 1 + β) (1 : k) =
        MvPolynomial.monomial (Finsupp.single v 1) 1 * MvPolynomial.monomial β 1 := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
    exact MvPolynomial.monomial_one_mem_of_le hle
      (hmul.symm ▸ Ideal.mul_mem_mul hXv hβmin.prop)
  exact isBettiSplitting_of_linear_of_le_mul_var (hJ.sup hK) hJ hK rfl hJlin hJKlow
    zero_lt_one (X_mem_mvPolynomialGrade_one V k v) (MvPolynomial.X_ne_zero v) hJKle

end MayerVietorisAndCriterion

/-! ### 3. Private-variable squarefree monomial ideal theorem and witness -/

section PrivateVariableSquarefree

universe u
variable {V : Type u} {k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra

private noncomputable def finsetExp (S : Finset V) : V →₀ ℕ :=
  S.sum fun v ↦ Finsupp.single v 1

private theorem finsetExp_apply [DecidableEq V] (S : Finset V) (v : V) :
    finsetExp S v = if v ∈ S then 1 else 0 := by
  have hsum : finsetExp S v = ∑ u ∈ S, Finsupp.single u 1 v :=
    map_sum (FunLike.evalLinearMap ℕ (V →₀ ℕ) v) (fun u ↦ Finsupp.single u 1) S
  rw [hsum]
  split_ifs with hv
  · rw [Finset.sum_eq_single v
      (fun u _ huv ↦ Finsupp.single_eq_of_ne huv.symm)
      (fun h ↦ (h hv).elim)]
    exact Finsupp.single_eq_same
  · exact Finset.sum_eq_zero fun u hu ↦ Finsupp.single_eq_of_ne (fun huv ↦ hv (huv ▸ hu))

private theorem finsetExp_degree (S : Finset V) : (finsetExp S).degree = S.card := by
  classical
  have hsupp : (finsetExp S).support = S := by
    ext v; simp [Finsupp.mem_support_iff, finsetExp_apply]
  rw [Finsupp.degree_apply, hsupp]
  calc ∑ v ∈ S, finsetExp S v = ∑ v ∈ S, 1 :=
        Finset.sum_congr rfl fun v hv ↦ by simp [finsetExp_apply, hv]
    _ = S.card := by simp

/-- The squarefree monomial ideal generated by `m : Fin r → Finset V`. -/
noncomputable abbrev squarefreeFamilyIdeal {r : ℕ} (m : Fin r → Finset V) :
    Ideal (MvPolynomial V k) :=
  Ideal.span (Set.range fun t : Fin r ↦ MvPolynomial.squarefreeMonomial k (m t))

private theorem squarefreeFamilyIdeal_eq_span_monomial {r : ℕ} (m : Fin r → Finset V) :
    squarefreeFamilyIdeal (k := k) m =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) ''
        Set.range fun t : Fin r ↦ finsetExp (m t)) := by
  rw [squarefreeFamilyIdeal]; congr 1; ext f
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  exact exists_congr fun t ↦ by rw [MvPolynomial.squarefreeMonomial_eq_monomial]; rfl

/-- `squarefreeFamilyIdeal m` is a monomial ideal. -/
theorem isMonomialIdeal_squarefreeFamilyIdeal {r : ℕ} (m : Fin r → Finset V) :
    MvPolynomial.IsMonomialIdeal (squarefreeFamilyIdeal (k := k) m) := by
  rw [squarefreeFamilyIdeal_eq_span_monomial]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- **Private-variable squarefree monomial theorem**: if `m : Fin r → Finset V` (`r ≥ 1`) is a
family of squarefree monomials such that each `m t` contains a private variable `p t ∈ m t` not
belonging to `m s` for any `s ≠ t`, then for `I = squarefreeFamilyIdeal m`:
1. `polyPd I = r - 1`, and
2. `polyReg I = |(⋃ t, m t)| - r + 1`. -/
theorem polyPd_and_polyReg_ofIdealObj_privateVarSquarefree [Finite V] [DecidableEq V]
    {r : ℕ} (hr : 1 ≤ r) (m : Fin r → Finset V) (p : Fin r → V)
    (hpm : ∀ t, p t ∈ m t) (hpriv : ∀ s t, s ≠ t → p t ∉ m s) :
    polyPd (ofIdealObj V k (squarefreeFamilyIdeal m)
      (isHomogeneous_ideal_of_isMonomialIdeal V k (isMonomialIdeal_squarefreeFamilyIdeal m))) =
      ((r - 1 : ℕ) : WithBot ℕ) ∧
    polyReg (ofIdealObj V k (squarefreeFamilyIdeal m)
      (isHomogeneous_ideal_of_isMonomialIdeal V k (isMonomialIdeal_squarefreeFamilyIdeal m))) =
      ((((Finset.univ.biUnion m).card : ℤ) - (r : ℤ) + 1 : ℤ) : WithBot ℤ) := by
  induction r with
  | zero => omega
  | succ n ih =>
      by_cases hn : n = 0
      · subst hn
        let I := squarefreeFamilyIdeal (k := k) m
        have hIeq : I = Ideal.span {MvPolynomial.monomial (finsetExp (m 0)) (1 : k)} := by
          rw [show I = squarefreeFamilyIdeal (k := k) m from rfl, squarefreeFamilyIdeal]
          congr 1; ext f
          simp only [Set.mem_range, Set.mem_singleton_iff,
            MvPolynomial.squarefreeMonomial_eq_monomial]
          refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ ⟨0, h.symm⟩⟩
          have hy0 : y = 0 := Fin.ext (Nat.lt_one_iff.mp y.isLt)
          subst hy0; exact hy.symm
        have hIhom := isHomogeneous_ideal_of_isMonomialIdeal V k
          (isMonomialIdeal_squarefreeFamilyIdeal (k := k) m)
        have hα0 : MvPolynomial.monomial (finsetExp (m 0)) (1 : k) ≠ 0 :=
          MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
        have hpd : polyPd (ofIdealObj V k I hIhom) = 0 := by
          have := polyPd_ofIdealObj_span_singleton
            (monomial_mem_mvPolynomialGrade V k (finsetExp (m 0)) 1) hα0 (hIeq ▸ hIhom)
          simpa [hIeq] using this
        have hreg : polyReg (ofIdealObj V k I hIhom) = ((m 0).card : ℤ) := by
          have := polyReg_ofIdealObj_span_singleton
            (monomial_mem_mvPolynomialGrade V k (finsetExp (m 0)) 1) hα0 (hIeq ▸ hIhom)
          rw [finsetExp_degree] at this
          simpa [hIeq] using this
        have hbi : (Finset.univ.biUnion m).card = (m 0).card := by
          congr 1; ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hv ↦ ⟨0, hv⟩⟩
          have hy0 : y = 0 := Fin.ext (Nat.lt_one_iff.mp y.isLt)
          rwa [hy0] at hy
        refine ⟨hpd, ?_⟩
        rw [hreg, hbi]; congr 1; push_cast; omega
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        let last : Fin (n + 1) := Fin.last n
        let m' : Fin n → Finset V := fun t ↦ m t.castSucc
        let p' : Fin n → V := fun t ↦ p t.castSucc
        let α := finsetExp (m last)
        let J : Ideal (MvPolynomial V k) := Ideal.span {MvPolynomial.monomial α (1 : k)}
        let K : Ideal (MvPolynomial V k) := squarefreeFamilyIdeal (k := k) m'
        have hKmon : MvPolynomial.IsMonomialIdeal K := isMonomialIdeal_squarefreeFamilyIdeal m'
        have hIeq : squarefreeFamilyIdeal (k := k) m = J ⊔ K := by
          rw [squarefreeFamilyIdeal, show J = Ideal.span {MvPolynomial.monomial α (1 : k)} from rfl,
            show K = squarefreeFamilyIdeal (k := k) m' from rfl, squarefreeFamilyIdeal,
            ← Ideal.span_union]
          congr 1; ext f
          simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ ?_⟩
          · subst ht
            exact Fin.lastCases (Or.inl (MvPolynomial.squarefreeMonomial_eq_monomial k (m last)))
              (fun s ↦ Or.inr ⟨s, rfl⟩) t
          · rcases h with rfl | ⟨s, rfl⟩
            · exact ⟨last, MvPolynomial.squarefreeMonomial_eq_monomial k (m last)⟩
            · exact ⟨s.castSucc, rfl⟩
        have hKspan : K = Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) ''
            Set.range fun s : Fin n ↦ finsetExp (m' s)) :=
          squarefreeFamilyIdeal_eq_span_monomial m'
        have hαK : MvPolynomial.monomial α (1 : k) ∉ K := fun hmem ↦ by
          rw [hKspan, MvPolynomial.mem_ideal_span_monomial_image] at hmem
          obtain ⟨β, ⟨s, rfl⟩, hβα⟩ := hmem α (by simp)
          have hps : finsetExp (m' s) (p' s) = 1 := by
            simp [finsetExp_apply, hpm s.castSucc, m', p']
          have hle : finsetExp (m' s) (p' s) ≤ α (p' s) := hβα (p' s)
          have hnot : p' s ∉ m last := hpriv last s.castSucc (Fin.castSucc_lt_last s).ne'
          have h0 : α (p' s) = 0 := by simp [α, finsetExp_apply, hnot]
          omega
        have hαv : 1 ≤ α (p last) := by simp [α, finsetExp_apply, hpm last]
        have hKv : ∀ β ∈ MvPolynomial.minimalMonomialExponents K, β (p last) = 0 :=
            fun β hβ ↦ by
          obtain ⟨s, hs⟩ :=
            MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hKspan hβ
          rw [← hs, finsetExp_apply]
          exact ite_eq_right_iff.mpr fun h ↦
            (hpriv s.castSucc last (Fin.castSucc_lt_last s).ne h).elim
        have hsplit0 := isBettiSplitting_of_principal_monomial_var hKmon hαK hαv hKv
        have hIhom := isHomogeneous_ideal_of_isMonomialIdeal V k
          (isMonomialIdeal_squarefreeFamilyIdeal (k := k) m)
        have hJhom := isHomogeneous_ideal_of_isMonomialIdeal V k
          (isMonomialIdeal_span_singleton_monomial (k := k) α)
        have hKhom := isHomogeneous_ideal_of_isMonomialIdeal V k hKmon
        have hsplit : IsBettiSplitting (squarefreeFamilyIdeal m) J K hIhom hJhom hKhom :=
          ⟨hIeq, fun i j ↦ by simpa only [hIeq] using hsplit0.2 i j⟩
        let m'' : Fin n → Finset V := fun s ↦ m' s \ m last
        let L : Ideal (MvPolynomial V k) := squarefreeFamilyIdeal (k := k) m''
        have hLmon : MvPolynomial.IsMonomialIdeal L := isMonomialIdeal_squarefreeFamilyIdeal m''
        have hLhom := isHomogeneous_ideal_of_isMonomialIdeal V k hLmon
        have hJKeq : J ⊓ K = J * L := by
          have hJKmon : MvPolynomial.IsMonomialIdeal (J ⊓ K) :=
            (isMonomialIdeal_span_singleton_monomial (k := k) α).inf hKmon
          have hJLmon : MvPolynomial.IsMonomialIdeal (J * L) :=
            (isMonomialIdeal_span_singleton_monomial (k := k) α).mul hLmon
          apply hJKmon.ext_iff hJLmon |>.mpr
          intro γ
          have hLspan : L = Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) ''
              Set.range fun s : Fin n ↦ finsetExp (m'' s)) :=
            squarefreeFamilyIdeal_eq_span_monomial m''
          have hJspan : J = Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) ''
              {α}) := by simp [J]
          constructor
          · intro ⟨hγJ, hγK⟩
            change MvPolynomial.monomial γ (1 : k) ∈ J at hγJ
            change MvPolynomial.monomial γ (1 : k) ∈ K at hγK
            rw [hJspan, MvPolynomial.mem_ideal_span_monomial_image] at hγJ
            obtain ⟨β₁, hβ₁, hαγ⟩ := hγJ γ (by simp)
            rw [Set.mem_singleton_iff] at hβ₁; subst hβ₁
            rw [hKspan, MvPolynomial.mem_ideal_span_monomial_image] at hγK
            obtain ⟨_, ⟨s, rfl⟩, hsγ⟩ := hγK γ (by simp)
            have hle : α + finsetExp (m'' s) ≤ γ := fun w ↦ by
              simp only [add_apply, α, m'', finsetExp_apply, Finset.mem_sdiff]
              have h1 := hαγ w; have h2 := hsγ w
              simp only [α, finsetExp_apply] at h1 h2
              by_cases hw1 : w ∈ m last <;> by_cases hw2 : w ∈ m' s <;> simp_all
            have hmul : MvPolynomial.monomial (α + finsetExp (m'' s)) (1 : k) =
                MvPolynomial.monomial α 1 * MvPolynomial.monomial (finsetExp (m'' s)) 1 := by
              rw [MvPolynomial.monomial_mul_monomial, one_mul]
            exact MvPolynomial.monomial_one_mem_of_le hle (hmul.symm ▸ Ideal.mul_mem_mul
              (Ideal.subset_span rfl)
              (hLspan ▸ Ideal.subset_span ⟨finsetExp (m'' s), ⟨s, rfl⟩, rfl⟩))
          · intro hγJL
            obtain ⟨β₁, hβ₁, β₂, hβ₂, hle⟩ :=
              ((isMonomialIdeal_span_singleton_monomial (k := k) α).mem_monomialUpperSet_mul_iff
                hLmon).mp hγJL
            rw [MvPolynomial.mem_monomialUpperSet_iff] at hβ₁
            change MvPolynomial.monomial β₁ (1 : k) ∈ J at hβ₁
            rw [hJspan, MvPolynomial.mem_ideal_span_monomial_image] at hβ₁
            obtain ⟨_, hα', hαβ₁⟩ := hβ₁ β₁ (by simp)
            rw [Set.mem_singleton_iff] at hα'; subst hα'
            rw [MvPolynomial.mem_monomialUpperSet_iff] at hβ₂
            change MvPolynomial.monomial β₂ (1 : k) ∈ L at hβ₂
            rw [hLspan, MvPolynomial.mem_ideal_span_monomial_image] at hβ₂
            obtain ⟨_, ⟨s, rfl⟩, hsβ₂⟩ := hβ₂ β₂ (by simp)
            have hmemK : MvPolynomial.monomial (finsetExp (m' s)) (1 : k) ∈ K := by
              rw [hKspan]
              exact Ideal.subset_span ⟨finsetExp (m' s), ⟨s, rfl⟩, rfl⟩
            refine ⟨MvPolynomial.monomial_one_mem_of_le
                (hαβ₁.trans (le_self_add.trans hle)) (Ideal.subset_span rfl),
              MvPolynomial.monomial_one_mem_of_le (fun w ↦ ?_) hmemK⟩
            have h1 := hαβ₁ w; have h2 := hsβ₂ w; have h3 := hle w
            simp only [add_apply] at h3
            simp only [α, m'', finsetExp_apply, Finset.mem_sdiff] at h1 h2 ⊢
            by_cases hw1 : w ∈ m' s <;> by_cases hw2 : w ∈ m last <;> simp_all <;> omega
        -- Induction hypothesis on `K` and `L`.
        have ihK := ih hn1 m' p' (fun s ↦ hpm s.castSucc)
          (fun s t hst ↦ hpriv s.castSucc t.castSucc (fun h ↦ hst (Fin.castSucc_injective _ h)))
        have ihL := ih hn1 m'' p'
          (fun s ↦ Finset.mem_sdiff.mpr
            ⟨hpm s.castSucc, hpriv last s.castSucc (Fin.castSucc_lt_last s).ne'⟩)
          (fun s t hst hmem ↦ hpriv s.castSucc t.castSucc
            (fun h ↦ hst (Fin.castSucc_injective _ h)) (Finset.mem_sdiff.mp hmem).1)
        have hα0 : MvPolynomial.monomial α (1 : k) ≠ 0 :=
          MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
        have hpdJ : polyPd (ofIdealObj V k J hJhom) = 0 :=
          polyPd_ofIdealObj_span_singleton (monomial_mem_mvPolynomialGrade V k α 1) hα0 hJhom
        have hregJ : polyReg (ofIdealObj V k J hJhom) = ((m last).card : ℤ) := by
          rw [polyReg_ofIdealObj_span_singleton (monomial_mem_mvPolynomialGrade V k α 1) hα0 hJhom,
            finsetExp_degree]
        have hJKeq' : J ⊓ K = Ideal.span {MvPolynomial.monomial α (1 : k)} * L := hJKeq
        have hpdJK :
            polyPd (ofIdealObj V k (J ⊓ K) (hJhom.inf hKhom)) = ((n - 1 : ℕ) : WithBot ℕ) := by
          have := polyPd_ofIdealObj_mul_singleton (monomial_mem_mvPolynomialGrade V k α 1) hα0 hLhom
            (hJKeq' ▸ (hJhom.inf hKhom))
          simpa only [hJKeq', L, ihL.1] using this
        have hregJK : polyReg (ofIdealObj V k (J ⊓ K) (hJhom.inf hKhom)) =
            ((((Finset.univ.biUnion m'').card : ℤ) - (n : ℤ) + 1 + (m last).card : ℤ) :
              WithBot ℤ) := by
          have := polyReg_ofIdealObj_mul_singleton
            (monomial_mem_mvPolynomialGrade V k α 1) hα0 hLhom (hJKeq' ▸ (hJhom.inf hKhom))
          rw [finsetExp_degree, show polyReg (ofIdealObj V k L hLhom) = _ from ihL.2] at this
          simpa only [hJKeq', ← WithBot.coe_add] using this
        -- Combinatorial union cardinalities.
        let U := Finset.univ.biUnion m
        let U' := Finset.univ.biUnion m'
        let U'' := Finset.univ.biUnion m''
        have hU_eq : U = U' ∪ m last := by
          ext v; simp only [U, U', m', Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_union]
          exact ⟨fun ⟨t, ht⟩ ↦ Fin.lastCases (fun h ↦ Or.inr h) (fun s h ↦ Or.inl ⟨s, h⟩) t ht,
            fun h ↦ h.elim (fun ⟨s, hs⟩ ↦ ⟨s.castSucc, hs⟩) (fun hl ↦ ⟨last, hl⟩)⟩
        have hU''_eq : U'' = U \ m last := by
          ext v; simp only [U'', U, m'', m', Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_sdiff]
          exact ⟨fun ⟨s, hs, hnl⟩ ↦ ⟨⟨s.castSucc, hs⟩, hnl⟩, fun ⟨⟨t, ht⟩, hnl⟩ ↦
            Fin.lastCases (fun h ↦ (hnl h).elim) (fun s h ↦ ⟨s, h, hnl⟩) t ht⟩
        have hU''_card : U''.card + (m last).card = U.card :=
          hU''_eq ▸ Finset.card_sdiff_add_card_eq_card
            (Finset.subset_biUnion_of_mem m (Finset.mem_univ last))
        have hU'_lt : U'.card + 1 ≤ U.card := by
          have hsub : insert (p last) U' ⊆ U := Finset.insert_subset
            (Finset.mem_biUnion.mpr ⟨last, Finset.mem_univ _, hpm last⟩)
            (hU_eq ▸ Finset.subset_union_left)
          have hnot : p last ∉ U' := by
            simp only [U', m', Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
            exact fun s ↦ hpriv s.castSucc last (Fin.castSucc_lt_last s).ne
          have hcard := Finset.card_le_card hsub
          rwa [Finset.card_insert_of_notMem hnot] at hcard
        have hm_last_le : (m last).card + n ≤ U.card := by
          have hinj : Function.Injective p' := fun s t hst ↦ by_contra fun hne ↦
            hpriv t.castSucc s.castSucc (fun h ↦ hne (Fin.castSucc_injective _ h).symm)
              ((show p s.castSucc = p t.castSucc from hst) ▸ hpm t.castSucc)
          let P := Finset.univ.image p'
          have hdisj : Disjoint P (m last) := Finset.disjoint_left.mpr fun v hv hvl ↦ by
            obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv
            exact hpriv last s.castSucc (Fin.castSucc_lt_last s).ne' hvl
          have hsub : P ∪ m last ⊆ U := Finset.union_subset
            (fun v hv ↦ by
              obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv
              exact Finset.mem_biUnion.mpr ⟨s.castSucc, Finset.mem_univ _, hpm s.castSucc⟩)
            (Finset.subset_biUnion_of_mem m (Finset.mem_univ last))
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
            Finset.card_univ, Fintype.card_fin] at hcard
          omega
        constructor
        · rw [hsplit.polyPd_eq, hpdJ, ihK.1, hpdJK, Nat.add_sub_cancel]
          have h1 : (((n - 1 : ℕ) : WithBot ℕ) + 1) = ((n : ℕ) : WithBot ℕ) := by
            cases n with | zero => omega | succ k => rfl
          rw [h1]
          exact max_eq_right (max_le (WithBot.coe_le_coe.mpr (Nat.zero_le n))
            (WithBot.coe_le_coe.mpr (Nat.sub_le n 1)))
        · rw [hsplit.polyReg_eq, hregJ, ihK.2, hregJK]
          dsimp only [U, U', U''] at hU''_card hU'_lt hm_last_le
          have hshift :
              ((((Finset.univ.biUnion m'').card : ℤ) - (n : ℤ) + 1 + (m last).card : ℤ) :
                WithBot ℤ) + (-1 : ℤ) =
                ((((Finset.univ.biUnion m).card : ℤ) - ((n + 1 : ℕ) : ℤ) + 1 : ℤ) :
                  WithBot ℤ) := by
            rw [← WithBot.coe_add, WithBot.coe_eq_coe]; push_cast; omega
          rw [hshift]
          refine max_eq_right (max_le (WithBot.coe_le_coe.mpr ?_) (WithBot.coe_le_coe.mpr ?_))
          · push_cast; omega
          · push_cast; omega

/-- **Private-variable squarefree monomial projective dimension**: `polyPd I = r - 1`. -/
theorem polyPd_ofIdealObj_privateVarSquarefree [Finite V] {r : ℕ} (hr : 1 ≤ r)
    (m : Fin r → Finset V) (p : Fin r → V)
    (hpm : ∀ t, p t ∈ m t) (hpriv : ∀ s t, s ≠ t → p t ∉ m s) :
    polyPd (ofIdealObj V k (squarefreeFamilyIdeal m)
      (isHomogeneous_ideal_of_isMonomialIdeal V k (isMonomialIdeal_squarefreeFamilyIdeal m))) =
      ((r - 1 : ℕ) : WithBot ℕ) := by
  classical
  exact (polyPd_and_polyReg_ofIdealObj_privateVarSquarefree hr m p hpm hpriv).1

/-- **Private-variable squarefree monomial regularity**: `polyReg I = |(⋃ t, m t)| - r + 1`. -/
theorem polyReg_ofIdealObj_privateVarSquarefree [Finite V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    (m : Fin r → Finset V) (p : Fin r → V)
    (hpm : ∀ t, p t ∈ m t) (hpriv : ∀ s t, s ≠ t → p t ∉ m s) :
    polyReg (ofIdealObj V k (squarefreeFamilyIdeal m)
      (isHomogeneous_ideal_of_isMonomialIdeal V k (isMonomialIdeal_squarefreeFamilyIdeal m))) =
      ((((Finset.univ.biUnion m).card : ℤ) - (r : ℤ) + 1 : ℤ) : WithBot ℤ) :=
  (polyPd_and_polyReg_ofIdealObj_privateVarSquarefree hr m p hpm hpriv).2

end PrivateVariableSquarefree

/-! ### 4. Concrete witness on `MvPolynomial (Fin 3) ℚ` -/

section ConcreteWitness

/-- Concrete witness on `MvPolynomial (Fin 3) ℚ` for the path edge ideal `(x₀ x₁, x₁ x₂)`:
`polyPd = 1` and `polyReg = 2`. -/
theorem witness_bettiSplitting_fin3_rat :
    let m : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
    polyPd (ofIdealObj (Fin 3) ℚ (squarefreeFamilyIdeal m)
      (isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) ℚ
        (isMonomialIdeal_squarefreeFamilyIdeal m))) = 1 ∧
    polyReg (ofIdealObj (Fin 3) ℚ (squarefreeFamilyIdeal m)
      (isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) ℚ
        (isMonomialIdeal_squarefreeFamilyIdeal m))) = 2 := by
  intro m
  let p : Fin 2 → Fin 3 := ![0, 2]
  have hpm : ∀ t, p t ∈ m t := by decide
  have hpriv : ∀ s t, s ≠ t → p t ∉ m s := by decide
  have hcard : (Finset.univ.biUnion m).card = 3 := by decide
  have ⟨hpd, hreg⟩ := polyPd_and_polyReg_ofIdealObj_privateVarSquarefree (k := ℚ)
    (by omega : 1 ≤ 2) m p hpm hpriv
  rw [hcard] at hreg
  exact ⟨hpd, by simpa using hreg⟩

end ConcreteWitness

end TauCeti
