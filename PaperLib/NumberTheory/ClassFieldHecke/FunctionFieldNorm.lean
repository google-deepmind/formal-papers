/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldHerbrand
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldZeta
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.NumberTheory.LocalField.Norm.Open
import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree

/-!
# The Second Fundamental Inequality and Cohomology of Global Function Fields

This module proves the analytic second fundamental inequality
`[C_F : N_{L/F}(C_L)] ≤ [L : F]` for every finite Galois extension `L / F` of global function
fields, using the ray-class zeta and L-series estimates from `FunctionFieldZeta`.

Combined with the Herbrand quotient computation in `FunctionFieldHerbrand` and TauCeti's
prime-degree reduction (`Formation.PrimeDegree`), this immediately yields:
- Equality `[C_F : N_{L/F}(C_L)] = [L : F]` for cyclic layers of `ffGlobalFormation hK`,
- Vanishing of `H¹` for every normal layer of `ffGlobalFormation hK`,
- `#H²(Lay, ffGlobalFormation hK) ∣ Lay.degree` for every normal layer.
-/

public section

noncomputable section

open CategoryTheory Filter Topology TauCeti.AlgebraicGeometry

namespace TauCeti.FunctionField

open TauCeti.ClassFieldTheory

/-! ### 1. Local unit filtration and good moduli -/

section LocalBridge

variable {k F L : Type*} [Field k] [Finite k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- An element `u : P.Completionˣ` with `u - 1` in the `n`-th filtration step (`n ≥ 1`) lies in
TauCeti's local unit filtration `unitFiltration P.Completion n`. -/
theorem mem_unitFiltration_completion_of_sub_one_mem_filtration (hF : IsFunctionField k F)
    (P : Place k F) {n : ℕ} (hn : 1 ≤ n) {u : P.Completionˣ}
    (hu : (u : P.Completion) - 1 ∈ P.completionPlace.filtration (n : ℤ)) :
    let _ := isNonarchimedeanLocalField_completion hF P
    u ∈ TauCeti.unitFiltration P.Completion n := by
  let _ := isNonarchimedeanLocalField_completion hF P
  dsimp only
  rcases eq_or_ne u 1 with rfl | hne
  · exact OneMemClass.one_mem _
  · rw [TauCeti.mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one (by omega) hne]
    have hx0 : (u : P.Completion) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (Units.ext h)
    have hnv : TauCeti.normalizedValuationWithZero P.Completion ((u : P.Completion) - 1) =
        WithZero.exp (P.completionPlace.ord ((u : P.Completion) - 1)) := by
      rw [normalizedValuationWithZero_completion, ← P.completionPlace_valuation,
        P.completionPlace.valuation_eq_exp_neg_ord hx0, ← WithZero.exp_neg, neg_neg]
    rw [hnv, WithZero.log_exp]
    exact (P.completionPlace.mem_filtration_iff_le_ord hx0).mp hu

omit [Finite k] in
/-- A unit of `P.Completion` whose `completionPlace.ord` is `0` has both itself and its inverse in
`P.completionPlace.integers`. -/
private theorem mem_integers_of_ord_eq_zero {P : Place k F} {u : P.Completionˣ}
    (hord : P.completionPlace.ord (u : P.Completion) = 0) :
    (u : P.Completion) ∈ P.completionPlace.integers ∧
      ((u⁻¹ : P.Completionˣ) : P.Completion) ∈ P.completionPlace.integers := by
  refine ⟨P.completionPlace.mem_integers_iff_ord_nonneg.mpr (by omega),
    P.completionPlace.mem_integers_iff_ord_nonneg.mpr ?_⟩
  rw [Units.val_inv_eq_inv_val, P.completionPlace.ord_inv, hord, neg_zero]

omit [Finite k] in
private theorem finite_placesAbove [FiniteDimensional F L] (S : Finset (Place k F)) :
    {Q : Place k L | Q.restrict k F ∈ S}.Finite := by
  refine (S.finite_toSet.biUnion fun P _ ↦
    Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P).subset fun Q hQ ↦ ?_
  rw [Set.mem_iUnion₂]
  exact ⟨Q.restrict k F, hQ, rfl⟩

/-- For any finite Galois extension `L / F` of global function fields, there exists a nonempty
finite set `S` of places of `F` containing all ramified places, a modulus `m : Place k F → ℕ`
with `m P ≥ 1` on `S`, and a choice of place `qP P` of `L` above each `P` such that
`unitFiltration P.Completion (m P) ≤ normGroup P.Completion (qP P).1.Completion` for all `P ∈ S`. -/
private theorem exists_good_modulus [FiniteDimensional F L] [IsGalois F L]
    (hF : IsFunctionField k F) :
    ∃ (S : Finset (Place k F)) (_ : S.Nonempty) (m : Place k F → ℕ) (_ : ∀ P ∈ S, 1 ≤ m P)
      (qP : ∀ P : Place k F, {Q : Place k L // Q.restrict k F = P}),
      (∀ Q : Place k L, Q.restrict k F ∉ S → Place.ramificationIdx F Q = 1) ∧
      (∀ P ∈ S,
        let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
        let _ := P.finiteDimensional_completion (qP P).val (qP P).property
        let _ := isNonarchimedeanLocalField_completion hF P
        let _ := isNonarchimedeanLocalField_completion (hF.finite_extension (E := L)) (qP P).val
        TauCeti.unitFiltration P.Completion (m P) ≤
          TauCeti.normGroup P.Completion (qP P).val.Completion) := by
  classical
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  have hram : {Q : Place k L | Place.ramificationIdx F Q ≠ 1}.Finite :=
    Place.finite_setOf_ramificationIdx_ne_one (k := k) (F := F) (k' := k) (F' := L) hF
  let Sram : Finset (Place k F) := (hram.image fun Q : Place k L ↦ Q.restrict k F).toFinset
  obtain ⟨P₀⟩ := Place.nonempty hF
  let S : Finset (Place k F) := insert P₀ Sram
  have hSne : S.Nonempty := Finset.insert_nonempty P₀ Sram
  let qP : ∀ P : Place k F, {Q : Place k L // Q.restrict k F = P} := fun P ↦
    let h := Place.restrict_surjective_of_finiteDimensional (k' := k) hF hL P
    ⟨h.choose, h.choose_spec⟩
  have hn_ex (P : Place k F) : ∃ n : ℕ,
      let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
      let _ := P.finiteDimensional_completion (qP P).val (qP P).property
      let _ := isNonarchimedeanLocalField_completion hF P
      let _ := isNonarchimedeanLocalField_completion hL (qP P).val
      TauCeti.unitFiltration P.Completion n ≤
        TauCeti.normGroup P.Completion (qP P).val.Completion := by
    let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
    let _ := P.finiteDimensional_completion (qP P).val (qP P).property
    let _ := isNonarchimedeanLocalField_completion hF P
    let _ := isNonarchimedeanLocalField_completion hL (qP P).val
    have _ : ValuativeExtension P.Completion (qP P).val.Completion :=
      completionValuativeExtension P (qP P).val (qP P).property
    have _ : Algebra.IsSeparable P.Completion (qP P).val.Completion :=
      (isGalois_completion P (qP P).val (qP P).property).to_isSeparable
    exact TauCeti.exists_unitFiltration_le_normGroup (K := P.Completion) (L :=
        (qP P).val.Completion)
  let m : Place k F → ℕ := fun P ↦ max 1 (hn_ex P).choose
  refine ⟨S, hSne, m, fun _ _ ↦ le_max_left 1 _, qP, ?_, ?_⟩
  · intro Q hQ
    by_contra hne
    apply hQ
    exact Finset.mem_insert_of_mem (Set.Finite.mem_toFinset _ |>.mpr ⟨Q, hne, rfl⟩)
  · intro P _
    let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
    let _ := P.finiteDimensional_completion (qP P).val (qP P).property
    let _ := isNonarchimedeanLocalField_completion hF P
    let _ := isNonarchimedeanLocalField_completion hL (qP P).val
    exact (TauCeti.unitFiltration_antitone (K := P.Completion) (le_max_right 1 _)).trans
      (hn_ex P).choose_spec

/-- Every idele of `F` that is congruent to `1 (mod m(P))` on `S` and a local unit outside `S`
lies in the range of the global idele norm `ffIdeleNorm k F L hF`. -/
private theorem idele_mem_range_ffIdeleNorm_of_local [FiniteDimensional F L]
    (hF : IsFunctionField k F) {S : Finset (Place k F)} {m : Place k F → ℕ}
    (hm : ∀ P ∈ S, 1 ≤ m P)
    (qP : ∀ P : Place k F, {Q : Place k L // Q.restrict k F = P})
    (hunram : ∀ Q : Place k L, Q.restrict k F ∉ S → Place.ramificationIdx F Q = 1)
    (hnorm : ∀ P ∈ S,
      let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
      let _ := P.finiteDimensional_completion (qP P).val (qP P).property
      let _ := isNonarchimedeanLocalField_completion hF P
      let _ := isNonarchimedeanLocalField_completion (hF.finite_extension (E := L)) (qP P).val
      TauCeti.unitFiltration P.Completion (m P) ≤
        TauCeti.normGroup P.Completion (qP P).val.Completion)
    {a : FunctionFieldIdeleGroup k F}
    (hS : ∀ P ∈ S, a.val P - 1 ∈ P.completionPlace.filtration (m P))
    (hout : ∀ P ∉ S, P.completionPlace.ord (a.val P) = 0) :
    a ∈ (ffIdeleNorm k F L hF).toMonoidHom.range := by
  classical
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  have ha0 (P : Place k F) : a.val P ≠ 0 :=
    left_ne_zero_of_mul_eq_one (congrArg (fun z : FunctionFieldAdeleRing k F ↦ z P) a.val_inv)
  let aU (P : Place k F) : P.Completionˣ := Units.mk0 (a.val P) (ha0 P)
  have hlift (P : Place k F) :
      ∃ u : (qP P).val.Completionˣ,
        (let _ := P.completionExtensionAlgebra (qP P).val (qP P).property;
          let _ := P.finiteDimensional_completion (qP P).val (qP P).property;
          Algebra.normUnits P.Completion u = aU P) ∧
        (P ∉ S → (u : (qP P).val.Completion) ∈ (qP P).val.completionPlace.integers ∧
          ((u⁻¹ : (qP P).val.Completionˣ) : (qP P).val.Completion) ∈
            (qP P).val.completionPlace.integers) := by
    let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
    let _ := P.finiteDimensional_completion (qP P).val (qP P).property
    let _ := isNonarchimedeanLocalField_completion hF P
    let _ := isNonarchimedeanLocalField_completion hL (qP P).val
    have _ : ValuativeExtension P.Completion (qP P).val.Completion :=
      completionValuativeExtension P (qP P).val (qP P).property
    by_cases hPS : P ∈ S
    · have hmem : aU P ∈ TauCeti.unitFiltration P.Completion (m P) :=
        mem_unitFiltration_completion_of_sub_one_mem_filtration hF P (hm P hPS) (hS P hPS)
      obtain ⟨u, hu⟩ := TauCeti.mem_normGroup_iff.mp (hnorm P hPS hmem)
      exact ⟨u, Units.ext (by simpa [Algebra.coe_normUnits] using hu), fun hnot ↦ (hnot hPS).elim⟩
    · have _ : TauCeti.IsUnramified P.Completion (qP P).val.Completion :=
        (isUnramified_completion_iff P (qP P).val (qP P).property).mpr
          (hunram (qP P).val ((qP P).property.symm ▸ hPS))
      have hmem0 : aU P ∈ TauCeti.unitFiltration P.Completion 0 :=
        (mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mpr (hout P hPS)
      rw [← TauCeti.map_normUnits_unitFiltration P.Completion (qP P).val.Completion 0] at hmem0
      obtain ⟨u, hu0, hunorm⟩ := hmem0
      refine ⟨u, hunorm, fun _ ↦ mem_integers_of_ord_eq_zero ?_⟩
      exact (mem_unitFiltration_zero_completion_iff_ord_eq_zero (qP P).val).mp hu0
  let uP (P : Place k F) : (qP P).val.Completionˣ := (hlift P).choose
  let yfun : ∀ Q : Place k L, Q.Completion := fun Q ↦
    if h : Q = (qP (Q.restrict k F)).val then
      h ▸ (uP (Q.restrict k F) : (qP (Q.restrict k F)).val.Completion)
    else 1
  let yinvfun : ∀ Q : Place k L, Q.Completion := fun Q ↦
    if h : Q = (qP (Q.restrict k F)).val then
      h ▸ (((uP (Q.restrict k F))⁻¹ : (qP (Q.restrict k F)).val.Completionˣ) :
        (qP (Q.restrict k F)).val.Completion)
    else 1
  have hmem_eqRec {P₁ P₂ : Place k L} (h : P₁ = P₂) {x : P₂.Completion}
      (hx : x ∈ P₂.completionPlace.integers) :
      (h ▸ x : P₁.Completion) ∈ P₁.completionPlace.integers := by
    subst h; exact hx
  have hmul_eqRec {P₁ P₂ : Place k L} (h : P₁ = P₂) (v : P₂.Completionˣ) :
      (h ▸ (v : P₂.Completion) : P₁.Completion) *
        (h ▸ ((v⁻¹ : P₂.Completionˣ) : P₂.Completion) : P₁.Completion) = 1 := by
    subst h; exact Units.mul_inv v
  have hy_mem : ∀ᶠ Q : Place k L in Filter.cofinite, yfun Q ∈ Q.completionPlace.integers := by
    refine Filter.mem_cofinite.mpr ((finite_placesAbove (F := F) (L := L) S).subset fun Q hQ ↦ ?_)
    change Q.restrict k F ∈ S
    by_contra hnot
    apply hQ
    change yfun Q ∈ Q.completionPlace.integers
    dsimp only [yfun]
    split_ifs with h
    · exact hmem_eqRec h ((hlift (Q.restrict k F)).choose_spec.2 hnot).1
    · exact one_mem _
  have hyinv_mem : ∀ᶠ Q : Place k L in Filter.cofinite, yinvfun Q ∈ Q.completionPlace.integers := by
    refine Filter.mem_cofinite.mpr ((finite_placesAbove (F := F) (L := L) S).subset fun Q hQ ↦ ?_)
    change Q.restrict k F ∈ S
    by_contra hnot
    apply hQ
    change yinvfun Q ∈ Q.completionPlace.integers
    dsimp only [yinvfun]
    split_ifs with h
    · exact hmem_eqRec h ((hlift (Q.restrict k F)).choose_spec.2 hnot).2
    · exact one_mem _
  let yAd : FunctionFieldAdeleRing k L := ⟨yfun, hy_mem⟩
  let yInvAd : FunctionFieldAdeleRing k L := ⟨yinvfun, hyinv_mem⟩
  have hy_mul : yAd * yInvAd = 1 := by
    ext Q
    change yfun Q * yinvfun Q = 1
    dsimp only [yfun, yinvfun]
    split_ifs with h
    · exact hmul_eqRec h (uP (Q.restrict k F))
    · exact mul_one 1
  have hy_inv_mul : yInvAd * yAd = 1 := by
    rw [mul_comm]; exact hy_mul
  let y : FunctionFieldIdeleGroup k L := ⟨yAd, yInvAd, hy_mul, hy_inv_mul⟩
  refine ⟨y, Units.ext ?_⟩
  ext P
  change (ffIdeleNorm k F L hF y).val P = a.val P
  rw [coe_ffIdeleNorm, ffAdeleNorm_apply]
  rw [finprod_eq_single _ (qP P)]
  · change (let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
      Algebra.norm P.Completion (yfun (qP P).val)) = a.val P
    have heqRec_apply : ∀ {P₁ P₂ : Place k F} (hP : P₁ = P₂)
        (hQ : (qP P₂).val = (qP P₁).val),
        (hQ ▸ (uP P₁ : (qP P₁).val.Completion)) = (uP P₂ : (qP P₂).val.Completion) := by
      rintro P₁ _ rfl _; rfl
    have hyval : yfun (qP P).val = (uP P : (qP P).val.Completion) := by
      dsimp only [yfun]
      have hcond : (qP P).val = (qP ((qP P).val.restrict k F)).val := by rw [(qP P).property]
      simp only [hcond, ↓reduceDIte]
      exact heqRec_apply (qP P).property hcond
    rw [hyval]
    let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
    let _ := P.finiteDimensional_completion (qP P).val (qP P).property
    have hnm := congrArg Units.val (hlift P).choose_spec.1
    simpa [uP, aU, Algebra.coe_normUnits] using hnm
  · rintro ⟨Q, hQP⟩ hne
    have hneQ : Q ≠ (qP (Q.restrict k F)).val := by
      intro h
      apply hne
      apply Subtype.ext
      exact h.trans (congrArg (fun R ↦ (qP R).val) hQP)
    change (let _ := P.completionExtensionAlgebra Q hQP
      Algebra.norm P.Completion (yfun Q)) = 1
    have hy1 : yfun Q = 1 := by simp only [yfun, hneQ, ↓reduceDIte]
    rw [hy1]
    let _ := P.completionExtensionAlgebra Q hQP
    exact map_one _

/-- For an unramified place `P` of `F` with `Q ∣ P` and uniformizer `πP` of `P.Completion`,
`(ofPlaceCompletionUnits P πP) ^ Q.relativeDegree k F` lies in the range of `ffIdeleNorm`. -/
private theorem ofPlaceCompletionUnits_pow_relativeDegree_mem_range_ffIdeleNorm
    [FiniteDimensional F L] (hF : IsFunctionField k F) (P : Place k F) (Q : Place k L)
    (hQ : Q.restrict k F = P) (hram : Place.ramificationIdx F Q = 1) (πP : P.Completionˣ) :
    (ofPlaceCompletionUnits P πP) ^ Q.relativeDegree k F ∈
      (ffIdeleNorm k F L hF).toMonoidHom.range := by
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  let _ := P.completionExtensionAlgebra Q hQ
  let _ := isNonarchimedeanLocalField_completion hF P
  let _ := isNonarchimedeanLocalField_completion hL Q
  have _ : ValuativeExtension P.Completion Q.Completion := completionValuativeExtension P Q hQ
  have _ : FiniteDimensional P.Completion Q.Completion := P.finiteDimensional_completion Q hQ
  have _ : TauCeti.IsUnramified P.Completion Q.Completion :=
    (isUnramified_completion_iff P Q hQ).mpr hram
  have hdvd : (TauCeti.inertiaDegree P.Completion Q.Completion : ℤ) ∣
      (TauCeti.normalizedValuation P.Completion (πP ^ Q.relativeDegree k F)).toAdd := by
    rw [map_pow, toAdd_pow, nsmul_eq_mul, inertiaDegree_completion P Q hQ]
    exact dvd_mul_right _ _
  obtain ⟨u, hu⟩ := TauCeti.mem_normGroup_iff.mp
    ((TauCeti.mem_normGroup_iff_dvd_normalizedValuation (K := P.Completion) (L := Q.Completion)).mpr
      hdvd)
  have hu' : Algebra.normUnits P.Completion u = πP ^ Q.relativeDegree k F :=
    Units.ext (by simpa [Algebra.coe_normUnits] using hu)
  refine ⟨ofPlaceCompletionUnits Q u, ?_⟩
  change ffIdeleNorm k F L hF (ofPlaceCompletionUnits Q u) = _
  rw [ffIdeleNorm_ofPlaceCompletionUnits k F L hF P Q hQ u, hu', map_pow]

end LocalBridge

/-! ### 2. Surjection from the ray class group to the norm quotient -/

section RayToNorm

variable {k F L : Type*} [Field k] [Finite k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- Choose a local uniformizer `π P : P.Completionˣ` with `P.completionPlace.ord (π P) = 1`. -/
private def chosenUniformizer (P : Place k F) : P.Completionˣ :=
  Units.mk0 (P.completionPlace.exists_ne_zero_ord_eq 1).choose
    (P.completionPlace.exists_ne_zero_ord_eq 1).choose_spec.1

omit [Finite k] in
private theorem ord_chosenUniformizer (P : Place k F) :
    P.completionPlace.ord (chosenUniformizer P : P.Completion) = 1 :=
  (P.completionPlace.exists_ne_zero_ord_eq 1).choose_spec.2

omit [Finite k] in
private theorem adele_finset_prod_apply {ι : Type*} (s : Finset ι)
    (f : ι → FunctionFieldAdeleRing k F) (P : Place k F) :
    (∏ i ∈ s, f i) P = ∏ i ∈ s, f i P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [RestrictedProduct.one_apply]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, RestrictedProduct.mul_apply, ih]

omit [Finite k] in
private theorem divisor_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Divisor k F)
    (P : Place k F) : (∑ i ∈ s, f i).coeff P = ∑ i ∈ s, (f i).coeff P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [WeilDivisor.coeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, WeilDivisor.coeff_add, ih]

/-- Map a divisor `D : divAway S` to the idele `∏_{P ∈ supp D} (π_P)^{coeff_P(D)}`. -/
private def ideleOfDivAway (S : Finset (Place k F)) :
    Multiplicative (divAway S) →* FunctionFieldIdeleGroup k F where
  toFun D := ∏ P ∈ (Multiplicative.toAdd D).val.support,
    ofPlaceCompletionUnits P ((chosenUniformizer P) ^ ((Multiplicative.toAdd D).val.coeff P))
  map_one' := by
    change ∏ P ∈ (0 : Divisor k F).support, _ = 1
    refine Finset.prod_eq_one fun P hP ↦ ?_
    simp at hP
  map_mul' A B := by
    classical
    apply Units.ext
    ext P
    have hval (D : Divisor k F) :
        (∏ Q ∈ D.support, ofPlaceCompletionUnits Q ((chosenUniformizer Q) ^ D.coeff Q)).val P =
          ((chosenUniformizer P : P.Completion) ^ D.coeff P) := by
      rw [show (∏ Q ∈ D.support,
            ofPlaceCompletionUnits Q ((chosenUniformizer Q) ^ D.coeff Q)).val =
          ∏ Q ∈ D.support,
            (ofPlaceCompletionUnits Q ((chosenUniformizer Q) ^ D.coeff Q)).val from
        map_prod (Units.coeHom _) _ _, adele_finset_prod_apply]
      by_cases hP : P ∈ D.support
      · rw [Finset.prod_eq_single P]
        · rw [ofPlaceCompletionUnits_val_same, Units.val_zpow_eq_zpow_val]
        · intro Q _ hQP
          exact ofPlaceCompletionUnits_val_of_ne hQP.symm _
        · intro hnot; exact (hnot hP).elim
      · have hc0 : D.coeff P = 0 := not_not.mp (mt WeilDivisor.mem_support_iff.mpr hP)
        rw [hc0, zpow_zero]
        refine Finset.prod_eq_one fun Q hQ ↦ ?_
        have hQP : Q ≠ P := fun h ↦ hP (h ▸ hQ)
        exact ofPlaceCompletionUnits_val_of_ne hQP.symm _
    change (∏ Q ∈ ((Multiplicative.toAdd A).val + (Multiplicative.toAdd B).val).support,
        ofPlaceCompletionUnits Q
          ((chosenUniformizer Q) ^ ((Multiplicative.toAdd A).val +
            (Multiplicative.toAdd B).val).coeff Q)).val P =
      ((∏ Q ∈ (Multiplicative.toAdd A).val.support,
        ofPlaceCompletionUnits Q ((chosenUniformizer Q) ^ (Multiplicative.toAdd A).val.coeff Q)) *
      (∏ Q ∈ (Multiplicative.toAdd B).val.support,
        ofPlaceCompletionUnits Q
          ((chosenUniformizer Q) ^ (Multiplicative.toAdd B).val.coeff Q))).val P
    rw [Units.val_mul, RestrictedProduct.mul_apply, hval, hval, hval, WeilDivisor.coeff_add,
      zpow_add₀ (chosenUniformizer P).ne_zero]

omit [Finite k] in
private theorem ideleOfDivAway_val (S : Finset (Place k F)) (D : divAway S) (P : Place k F) :
    (ideleOfDivAway S (Multiplicative.ofAdd D)).val P =
      (chosenUniformizer P : P.Completion) ^ (D.val.coeff P) := by
  classical
  change (∏ Q ∈ D.val.support,
    ofPlaceCompletionUnits Q ((chosenUniformizer Q) ^ D.val.coeff Q)).val P = _
  rw [show (∏ Q ∈ D.val.support,
        ofPlaceCompletionUnits Q ((chosenUniformizer Q) ^ D.val.coeff Q)).val =
      ∏ Q ∈ D.val.support,
        (ofPlaceCompletionUnits Q ((chosenUniformizer Q) ^ D.val.coeff Q)).val from
    map_prod (Units.coeHom _) _ _, adele_finset_prod_apply]
  by_cases hP : P ∈ D.val.support
  · rw [Finset.prod_eq_single P]
    · rw [ofPlaceCompletionUnits_val_same, Units.val_zpow_eq_zpow_val]
    · intro Q _ hQP
      exact ofPlaceCompletionUnits_val_of_ne hQP.symm _
    · intro hnot; exact (hnot hP).elim
  · have hc0 : D.val.coeff P = 0 := not_not.mp (mt WeilDivisor.mem_support_iff.mpr hP)
    rw [hc0, zpow_zero]
    refine Finset.prod_eq_one fun Q hQ ↦ ?_
    have hQP : Q ≠ P := fun h ↦ hP (h ▸ hQ)
    exact ofPlaceCompletionUnits_val_of_ne hQP.symm _

omit [Finite k] in
private theorem ideleOfDivAway_ofPoint (S : Finset (Place k F)) (P : Place k F) (hP : P ∉ S) :
    ideleOfDivAway S (Multiplicative.ofAdd (divAwayOfPoint S P hP)) =
      ofPlaceCompletionUnits P (chosenUniformizer P) := by
  apply Units.ext
  ext Q
  rw [ideleOfDivAway_val]
  by_cases hQP : Q = P
  · subst hQP
    simp [coe_divAwayOfPoint]
  · simp [coe_divAwayOfPoint, WeilDivisor.coeff_ofPoint_of_ne hQP,
      ofPlaceCompletionUnits_val_of_ne hQP]

/-- The divisor of an idele `u` supported away from `S`. -/
private def divAwayOfIdele (S : Finset (Place k F)) (u : FunctionFieldIdeleGroup k F) :
    divAway S := by
  classical
  let T : Finset (Place k F) := (hasFiniteSupport_completionOrd_mul_degree u).toFinset
  refine ⟨∑ P ∈ T.filter (· ∉ S),
    (P.completionPlace.ord (u.val P)) • WeilDivisor.ofPoint P, ?_⟩
  intro P hPS
  rw [divisor_coeff_finset_sum]
  refine Finset.sum_eq_zero fun Q hQ ↦ ?_
  have hQnot : Q ∉ S := (Finset.mem_filter.mp hQ).2
  have hPQ : P ≠ Q := fun h ↦ hQnot (h ▸ hPS)
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPQ, mul_zero]

omit [Finite k] in
private theorem coeff_divAwayOfIdele_of_not_mem (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (u : FunctionFieldIdeleGroup k F) {P : Place k F} (hP : P ∉ S) :
    (divAwayOfIdele S u).val.coeff P = P.completionPlace.ord (u.val P) := by
  classical
  dsimp only [divAwayOfIdele]
  rw [divisor_coeff_finset_sum]
  by_cases hPT : P ∈ (hasFiniteSupport_completionOrd_mul_degree u).toFinset
  · rw [Finset.sum_eq_single P]
    · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
    · intro Q _ hQP
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQP.symm, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨hPT, hP⟩)).elim
  · have hdeg_pos : 0 < P.degree :=
      lt_of_lt_of_le Nat.zero_lt_one (P.one_le_degree_of_isFunctionField hF)
    have hord0 : P.completionPlace.ord (u.val P) = 0 := by
      have h := mt (Set.Finite.mem_toFinset _).mpr hPT
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or] at h
      by_contra hne
      exact h ⟨hdeg_pos.ne', hne⟩
    rw [hord0]
    refine Finset.sum_eq_zero fun Q hQ ↦ ?_
    have hQP : P ≠ Q := fun h ↦ hPT (h ▸ (Finset.mem_filter.mp hQ).1)
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero]

/-- Given a good modulus `(S, m, qP)` for a finite extension `L / F`, the ray class group
`Multiplicative (RayCl hF S m hm)` surjects onto the norm quotient `C_F ⧸ N_{L/F}(C_L)`, sending
every place `P ∉ S` to the class of `ofPlaceCompletionUnits P (chosenUniformizer P)`. -/
private theorem exists_surjective_rayToNormQuot [FiniteDimensional F L]
    (hF : IsFunctionField k F) {S : Finset (Place k F)} (hSne : S.Nonempty)
    {m : Place k F → ℕ} (hm : ∀ P ∈ S, 1 ≤ m P)
    (qP : ∀ P : Place k F, {Q : Place k L // Q.restrict k F = P})
    (hunram : ∀ Q : Place k L, Q.restrict k F ∉ S → Place.ramificationIdx F Q = 1)
    (hnorm : ∀ P ∈ S,
      let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
      let _ := P.finiteDimensional_completion (qP P).val (qP P).property
      let _ := isNonarchimedeanLocalField_completion hF P
      let _ := isNonarchimedeanLocalField_completion (hF.finite_extension (E := L)) (qP P).val
      TauCeti.unitFiltration P.Completion (m P) ≤
        TauCeti.normGroup P.Completion (qP P).val.Completion) :
    ∃ φ : Multiplicative (RayCl hF S m hm) →*
      (FunctionFieldIdeleClassGroup hF ⧸
        (ffIdeleClassNorm (L := L) hF).toMonoidHom.range),
      Function.Surjective φ ∧
      ∀ (P : Place k F) (hP : P ∉ S),
        φ (rayPlaceClass hF S m hm P hP) =
          QuotientGroup.mk (QuotientGroup.mk (ofPlaceCompletionUnits P (chosenUniformizer P))) := by
  let N := (ffIdeleClassNorm (L := L) hF).toMonoidHom.range
  let baseHom : divAway S →+ Additive (FunctionFieldIdeleClassGroup hF ⧸ N) :=
    AddMonoidHom.mk' (fun D ↦ Additive.ofMul
      (QuotientGroup.mk (QuotientGroup.mk (ideleOfDivAway S (Multiplicative.ofAdd D)))))
      fun A B ↦ by
        rw [← ofMul_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← map_mul, ← ofAdd_add]
  have hker : rayPrincipalSubgroup hF S m hm ≤ baseHom.ker := by
    rintro D ⟨x, hxD, hx⟩
    change Additive.ofMul (QuotientGroup.mk
      (QuotientGroup.mk (ideleOfDivAway S (Multiplicative.ofAdd D)))) = 0
    apply Additive.toMul.injective
    rw [toMul_ofMul, toMul_zero, QuotientGroup.eq_one_iff]
    let b : FunctionFieldIdeleGroup k F :=
      functionFieldPrincipalIdeleHom hF x * (ideleOfDivAway S (Multiplicative.ofAdd D))⁻¹
    have hb_mem : b ∈ (ffIdeleNorm k F L hF).toMonoidHom.range := by
      refine idele_mem_range_ffIdeleNorm_of_local hF hm qP hunram hnorm (a := b) ?_ ?_
      · intro P hPS
        have hD0 : D.val.coeff P = 0 := D.property P hPS
        have hbP : b.val P = P.completionEmbedding (x : F) := by
          dsimp only [b]
          rw [Units.val_mul, RestrictedProduct.mul_apply, functionFieldPrincipalIdeleHom_val_apply]
          have hinv : ((ideleOfDivAway S (Multiplicative.ofAdd D))⁻¹).val P = 1 := by
            have h1 : (ideleOfDivAway S (Multiplicative.ofAdd D)).val P = 1 := by
              rw [ideleOfDivAway_val, hD0, zpow_zero]
            have hprod := congrArg (fun z : FunctionFieldAdeleRing k F ↦ z P)
              (ideleOfDivAway S (Multiplicative.ofAdd D)).val_inv
            rw [RestrictedProduct.mul_apply, h1, one_mul] at hprod
            exact hprod
          rw [hinv, mul_one]
        rw [hbP, ← map_one P.completionEmbedding, ← map_sub,
          P.completionEmbedding_mem_filtration_iff]
        exact hx P hPS
      · intro P hPnot
        have hmul := congrArg (fun z : FunctionFieldAdeleRing k F ↦ z P)
          (ideleOfDivAway S (Multiplicative.ofAdd D)).val_inv
        rw [RestrictedProduct.mul_apply, RestrictedProduct.one_apply] at hmul
        have hinv : ((ideleOfDivAway S (Multiplicative.ofAdd D))⁻¹).val P =
            ((chosenUniformizer P : P.Completion) ^ D.val.coeff P)⁻¹ := by
          apply eq_inv_of_mul_eq_one_right
          rw [← ideleOfDivAway_val S D P]
          exact hmul
        have hbP : b.val P = P.completionEmbedding (x : F) *
            ((chosenUniformizer P : P.Completion) ^ D.val.coeff P)⁻¹ := by
          dsimp only [b]
          rw [Units.val_mul, RestrictedProduct.mul_apply, functionFieldPrincipalIdeleHom_val_apply,
            hinv]
        rw [hbP, P.completionPlace.ord_mul (by simp [x.ne_zero])
            (inv_ne_zero (zpow_ne_zero _ (chosenUniformizer P).ne_zero)),
          P.ord_completionEmbedding, P.completionPlace.ord_inv, P.completionPlace.ord_zpow,
          ord_chosenUniformizer, mul_one, hxD, Divisor.coeff_principal, add_neg_cancel]
    have hcb : (b : FunctionFieldIdeleClassGroup hF) ∈ N := by
      dsimp only [N]
      rw [range_ffIdeleClassNorm]
      exact ⟨b, hb_mem, rfl⟩
    have hprinc : (functionFieldPrincipalIdeleHom hF x : FunctionFieldIdeleClassGroup hF) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
    have hceq : (b : FunctionFieldIdeleClassGroup hF) =
        ((ideleOfDivAway S (Multiplicative.ofAdd D) : FunctionFieldIdeleClassGroup hF))⁻¹ := by
      dsimp only [b]
      rw [QuotientGroup.mk_mul, hprinc, one_mul, QuotientGroup.mk_inv]
    rw [hceq, Subgroup.inv_mem_iff] at hcb
    exact hcb
  let φAdd : RayCl hF S m hm →+ Additive (FunctionFieldIdeleClassGroup hF ⧸ N) :=
    QuotientAddGroup.lift (rayPrincipalSubgroup hF S m hm) baseHom hker
  let φ : Multiplicative (RayCl hF S m hm) →* (FunctionFieldIdeleClassGroup hF ⧸ N) :=
    { toFun := fun c ↦ Additive.toMul (φAdd (Multiplicative.toAdd c))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [map_add] }
  refine ⟨φ, ?_, ?_⟩
  · intro q
    induction q using QuotientGroup.induction_on with | H c =>
    induction c using QuotientGroup.induction_on with | H z =>
    have hz0 (P : Place k F) : z.val P ≠ 0 :=
      left_ne_zero_of_mul_eq_one (congrArg (fun a : FunctionFieldAdeleRing k F ↦ a P) z.val_inv)
    have happrox (P : Place k F) : ∃ fP : F,
        (z.val P)⁻¹ - P.completionEmbedding fP ∈
          P.completionPlace.filtration ((m P : ℤ) - P.completionPlace.ord (z.val P)) :=
      P.exists_sub_completionEmbedding_mem_filtration (z.val P)⁻¹ _
    let f : Place k F → F := fun P ↦ (happrox P).choose
    obtain ⟨x, hx⟩ := Place.exists_forall_mem_ord_sub_eq S f
      (fun P ↦ (m P : ℤ) - P.completionPlace.ord (z.val P))
    have hzmul (P : Place k F) (hPS : P ∈ S) :
        z.val P * P.completionEmbedding x - 1 ∈ P.completionPlace.filtration (m P) := by
      have hfP : (z.val P)⁻¹ - P.completionEmbedding (f P) ∈
          P.completionPlace.filtration ((m P : ℤ) - P.completionPlace.ord (z.val P)) :=
        (happrox P).choose_spec
      have hzfilt : z.val P ∈ P.completionPlace.filtration (P.completionPlace.ord (z.val P)) :=
        P.completionPlace.mem_filtration_ord (z.val P)
      have hterm1 : 1 - z.val P * P.completionEmbedding (f P) ∈
          P.completionPlace.filtration (m P) := by
        have h := P.completionPlace.mul_mem_filtration hzfilt hfP
        rw [add_sub_cancel, mul_sub, mul_inv_cancel₀ (hz0 P)] at h
        exact h
      have hxf : P.completionEmbedding (x - f P) ∈
          P.completionPlace.filtration ((m P : ℤ) - P.completionPlace.ord (z.val P)) := by
        rw [P.completionEmbedding_mem_filtration_iff]
        have h := P.mem_filtration_ord (x - f P)
        rwa [hx P hPS] at h
      have hterm2 : z.val P * P.completionEmbedding (x - f P) ∈
          P.completionPlace.filtration (m P) := by
        have h := P.completionPlace.mul_mem_filtration hzfilt hxf
        rwa [add_sub_cancel] at h
      have hident : z.val P * P.completionEmbedding x - 1 =
          z.val P * P.completionEmbedding (x - f P) -
            (1 - z.val P * P.completionEmbedding (f P)) := by
        rw [map_sub]; ring
      rw [hident]
      exact (P.completionPlace.filtration (m P)).sub_mem hterm2 hterm1
    have hx0 : x ≠ 0 := by
      obtain ⟨P₀, hP₀⟩ := hSne
      intro hxzero
      have h1 := hzmul P₀ hP₀
      rw [hxzero, map_zero, mul_zero, zero_sub] at h1
      have hneg := (P₀.completionPlace.filtration (m P₀)).neg_mem h1
      rw [neg_neg] at hneg
      have hle : (m P₀ : ℤ) ≤ P₀.completionPlace.ord (1 : P₀.Completion) :=
        (P₀.completionPlace.mem_filtration_iff_le_ord one_ne_zero).mp hneg
      rw [P₀.completionPlace.ord_one] at hle
      have hm1 := hm P₀ hP₀
      omega
    let u : FunctionFieldIdeleGroup k F :=
      z * functionFieldPrincipalIdeleHom hF (Units.mk0 x hx0)
    let D : divAway S := divAwayOfIdele S u
    let b : FunctionFieldIdeleGroup k F := u * (ideleOfDivAway S (Multiplicative.ofAdd D))⁻¹
    have hb_mem : b ∈ (ffIdeleNorm k F L hF).toMonoidHom.range := by
      refine idele_mem_range_ffIdeleNorm_of_local hF hm qP hunram hnorm (a := b) ?_ ?_
      · intro P hPS
        have hD0 : D.val.coeff P = 0 := D.property P hPS
        have hinv : ((ideleOfDivAway S (Multiplicative.ofAdd D))⁻¹).val P = 1 := by
          have h1 : (ideleOfDivAway S (Multiplicative.ofAdd D)).val P = 1 := by
            rw [ideleOfDivAway_val, hD0, zpow_zero]
          have hprod := congrArg (fun a : FunctionFieldAdeleRing k F ↦ a P)
            (ideleOfDivAway S (Multiplicative.ofAdd D)).val_inv
          rw [RestrictedProduct.mul_apply, h1, one_mul] at hprod
          exact hprod
        have hbP : b.val P = z.val P * P.completionEmbedding x := by
          dsimp only [b, u]
          rw [Units.val_mul, RestrictedProduct.mul_apply, hinv, mul_one, Units.val_mul,
            RestrictedProduct.mul_apply, functionFieldPrincipalIdeleHom_val_apply, Units.val_mk0]
        rw [hbP]
        exact hzmul P hPS
      · intro P hPnot
        have hu0 : u.val P ≠ 0 :=
          left_ne_zero_of_mul_eq_one (congrArg (fun a : FunctionFieldAdeleRing k F ↦ a P) u.val_inv)
        have hmul := congrArg (fun a : FunctionFieldAdeleRing k F ↦ a P)
          (ideleOfDivAway S (Multiplicative.ofAdd D)).val_inv
        rw [RestrictedProduct.mul_apply, RestrictedProduct.one_apply] at hmul
        have hinv : ((ideleOfDivAway S (Multiplicative.ofAdd D))⁻¹).val P =
            ((chosenUniformizer P : P.Completion) ^ D.val.coeff P)⁻¹ := by
          apply eq_inv_of_mul_eq_one_right
          rw [← ideleOfDivAway_val S D P]
          exact hmul
        have hbP : b.val P = u.val P *
            ((chosenUniformizer P : P.Completion) ^ D.val.coeff P)⁻¹ := by
          dsimp only [b]
          rw [Units.val_mul, RestrictedProduct.mul_apply, hinv]
        rw [hbP, P.completionPlace.ord_mul hu0
            (inv_ne_zero (zpow_ne_zero _ (chosenUniformizer P).ne_zero)),
          P.completionPlace.ord_inv, P.completionPlace.ord_zpow, ord_chosenUniformizer, mul_one,
          coeff_divAwayOfIdele_of_not_mem hF S u hPnot, add_neg_cancel]
    refine ⟨Multiplicative.ofAdd (QuotientAddGroup.mk D), ?_⟩
    change QuotientGroup.mk (QuotientGroup.mk (ideleOfDivAway S (Multiplicative.ofAdd D))) =
      QuotientGroup.mk (QuotientGroup.mk z)
    rw [QuotientGroup.eq]
    have hcb : (b : FunctionFieldIdeleClassGroup hF) ∈ N := by
      dsimp only [N]
      rw [range_ffIdeleClassNorm]
      exact ⟨b, hb_mem, rfl⟩
    have hprinc : (functionFieldPrincipalIdeleHom hF (Units.mk0 x hx0) :
        FunctionFieldIdeleClassGroup hF) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨Units.mk0 x hx0, rfl⟩
    have hu_eq : (u : FunctionFieldIdeleClassGroup hF) = (z : FunctionFieldIdeleClassGroup hF) := by
      dsimp only [u]
      rw [QuotientGroup.mk_mul, hprinc, mul_one]
    have hbeq : (b : FunctionFieldIdeleClassGroup hF) =
        (z : FunctionFieldIdeleClassGroup hF) *
          ((ideleOfDivAway S (Multiplicative.ofAdd D) : FunctionFieldIdeleClassGroup hF))⁻¹ := by
      dsimp only [b]
      rw [QuotientGroup.mk_mul, hu_eq, QuotientGroup.mk_inv]
    rw [hbeq, mul_comm] at hcb
    exact hcb
  · intro P hP
    change QuotientGroup.mk
      (QuotientGroup.mk (ideleOfDivAway S (Multiplicative.ofAdd (divAwayOfPoint S P hP)))) = _
    rw [ideleOfDivAway_ofPoint]

/-- The norm quotient `C_F ⧸ N_{L/F}(C_L)` is finite. -/
private theorem finite_normQuotient_of_surjective_ray [FiniteDimensional F L]
    (hF : IsFunctionField k F) {S : Finset (Place k F)} {m : Place k F → ℕ}
    (hm : ∀ P ∈ S, 1 ≤ m P)
    (φ : Multiplicative (RayCl hF S m hm) →*
      (FunctionFieldIdeleClassGroup hF ⧸
        (ffIdeleClassNorm (L := L) hF).toMonoidHom.range))
    (hφ : Function.Surjective φ) :
    Finite (FunctionFieldIdeleClassGroup hF ⧸
      (ffIdeleClassNorm (L := L) hF).toMonoidHom.range) := by
  let N := (ffIdeleClassNorm (L := L) hF).toMonoidHom.range
  let n := Module.finrank F L
  have hn : 0 < n := Module.finrank_pos
  have hpow (g : FunctionFieldIdeleClassGroup hF ⧸ N) : g ^ n = 1 := by
    induction g using QuotientGroup.induction_on with | H c =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨ffIdeleClassExtension hF c, ffIdeleClassNorm_ffIdeleClassExtension hF c⟩
  have _ : Finite (rayDeg hF S m hm).ker := finite_ker_rayDeg hF S m hm
  have hrange : ∃ (d : ℤ) (g₀ : RayCl hF S m hm),
      rayDeg hF S m hm g₀ = d ∧ ∀ c : RayCl hF S m hm, d ∣ rayDeg hF S m hm c := by
    have _ : IsAddCyclic (rayDeg hF S m hm).range := inferInstance
    obtain ⟨⟨d, hdmem⟩, hdgen⟩ := IsAddCyclic.exists_generator (α := (rayDeg hF S m hm).range)
    obtain ⟨g₀, hg₀⟩ := hdmem
    refine ⟨d, g₀, hg₀, fun c ↦ ?_⟩
    obtain ⟨t, ht⟩ := hdgen ⟨rayDeg hF S m hm c, ⟨c, rfl⟩⟩
    exact ⟨t, by simpa [zsmul_eq_mul, mul_comm] using (congrArg Subtype.val ht).symm⟩
  obtain ⟨d, g₀, hg₀, hdvd⟩ := hrange
  let f : Fin n × (rayDeg hF S m hm).ker → FunctionFieldIdeleClassGroup hF ⧸ N :=
    fun p ↦ φ (Multiplicative.ofAdd (p.1.val • g₀ + p.2.val))
  refine Finite.of_surjective f fun g ↦ ?_
  obtain ⟨c, rfl⟩ := hφ g
  let cA : RayCl hF S m hm := Multiplicative.toAdd c
  obtain ⟨t, ht⟩ := hdvd cA
  have hr : cA - t • g₀ ∈ (rayDeg hF S m hm).ker := by
    change rayDeg hF S m hm (cA - t • g₀) = 0
    rw [map_sub, map_zsmul, hg₀, smul_eq_mul, ht, mul_comm, sub_self]
  let rem : ℤ := t % (n : ℤ)
  have hrem0 : 0 ≤ rem := Int.emod_nonneg t (Nat.cast_ne_zero.mpr hn.ne')
  have hremlt : rem < (n : ℤ) := Int.emod_lt_of_pos t (Nat.cast_pos.mpr hn)
  let j : Fin n := ⟨rem.toNat, by omega⟩
  refine ⟨⟨j, ⟨cA - t • g₀, hr⟩⟩, ?_⟩
  have hcA : cA = t • g₀ + (cA - t • g₀) := by abel
  have hq : t = (n : ℤ) * (t / (n : ℤ)) + (j.val : ℤ) := by
    have h := Int.mul_ediv_add_emod t (n : ℤ)
    have hrem_eq : (j.val : ℤ) = rem := Int.toNat_of_nonneg hrem0
    omega
  change φ (Multiplicative.ofAdd (j.val • g₀ + (cA - t • g₀))) = φ (Multiplicative.ofAdd cA)
  nth_rw 2 [hcA]
  rw [ofAdd_add, ofAdd_add, map_mul, map_mul, ofAdd_nsmul, ofAdd_zsmul, map_pow, map_zpow]
  congr 1
  rw [hq, zpow_add, zpow_mul, zpow_natCast, hpow, one_zpow, one_mul, zpow_natCast]

end RayToNorm

/-! ### 3. Analytic second fundamental inequality -/

section AnalyticSecondInequality

variable {k F L : Type*} [Field k] [Finite k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- **The Analytic Second Fundamental Inequality**: for any finite Galois extension `L / F` of
global function fields over a finite field `k`, `[C_F : N_{L/F}(C_L)] ≤ [L : F]`. -/
theorem index_range_ffIdeleClassNorm_le_finrank [FiniteDimensional F L] [IsGalois F L]
    (hF : IsFunctionField k F) :
    (ffIdeleClassNorm (L := L) hF).toMonoidHom.range.index ≤ Module.finrank F L := by
  classical
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  obtain ⟨S, hSne, m, hm, qP, hunram, hnorm⟩ := exists_good_modulus (L := L) hF
  obtain ⟨φ, hφsurj, hφplace⟩ :=
    exists_surjective_rayToNormQuot (L := L) hF hSne hm qP hunram hnorm
  let N := (ffIdeleClassNorm (L := L) hF).toMonoidHom.range
  let G := FunctionFieldIdeleClassGroup hF ⧸ N
  have _ : Finite G := finite_normQuotient_of_surjective_ray (L := L) hF hm φ hφsurj
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  let n : ℕ := Module.finrank F L
  have hn : 0 < n := Module.finrank_pos
  let h : ℕ := Fintype.card G
  have hh_eq : N.index = h := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [hh_eq]
  -- Every place `P ∉ S` has `orderOf (φ (rayPlaceClass P)) ∣ f(Q ∣ P)`.
  have hord_dvd (P : Place k F) (hP : P ∉ S) :
      orderOf (φ (rayPlaceClass hF S m hm P hP)) ∣ (qP P).val.relativeDegree k F := by
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [hφplace P hP, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
      range_ffIdeleClassNorm]
    refine ⟨(ofPlaceCompletionUnits P (chosenUniformizer P)) ^
        (qP P).val.relativeDegree k F, ?_, rfl⟩
    exact ofPlaceCompletionUnits_pow_relativeDegree_mem_range_ffIdeleNorm hF P (qP P).val
        (qP P).property
      (hunram (qP P).val ((qP P).property.symm ▸ hP)) (chosenUniformizer P)
  let SL : Finset (Place k L) := (finite_placesAbove (F := F) (L := L) S).toFinset
  -- Step 1: Finite Euler product inequality for fixed `0 ≤ t < |k|⁻¹` and `M : ℕ`.
  have hfin_ineq {t : ℝ} (ht0 : 0 ≤ t) (htq : (Nat.card k : ℝ) * t < 1) (M : ℕ) :
      (rayZetaEulerProd (placesAwayLe hL SL M) t) ^ h ≤
        (∏ ψ : G →* ℂˣ,
          ‖rayEulerProd hF S m hm (placesAwayLe hF S M)
            (Finset.disjoint_left.mpr fun P hP ↦ ((mem_placesAwayLe_iff hF S M P).mp hP).2)
            t (ψ.comp φ)‖) ^ n := by
    have hq_ge1 : (1 : ℝ) ≤ (Nat.card k : ℝ) := by
      have : 1 ≤ Nat.card k := Nat.card_pos (α := k)
      exact_mod_cast this
    have ht1 : t < 1 := by nlinarith
    let TF : Finset (Place k F) := placesAwayLe hF S M
    have hTS : Disjoint TF S :=
      Finset.disjoint_left.mpr fun P hP ↦ ((mem_placesAwayLe_iff hF S M P).mp hP).2
    let TLabove : Finset (Place k L) := (finite_placesAbove (F := F) (L := L) TF).toFinset
    have hsub : placesAwayLe hL SL M ⊆ TLabove := by
      intro Q hQ
      rw [mem_placesAwayLe_iff] at hQ
      rw [Set.Finite.mem_toFinset]
      change Q.restrict k F ∈ TF
      rw [mem_placesAwayLe_iff]
      have hdeg_le : (Q.restrict k F).degree ≤ Q.degree := by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree (k := k) (F := F) (P' := Q)]
        exact Nat.le_mul_of_pos_right _
          (lt_of_lt_of_le Nat.zero_lt_one (Place.one_le_relativeDegree k F Q))
      refine ⟨hdeg_le.trans hQ.1, fun hPS ↦ hQ.2 ?_⟩
      exact (Set.Finite.mem_toFinset _).mpr hPS
    have hge1 (Q : Place k L) : (1 : ℝ) ≤ (1 - t ^ Q.degree)⁻¹ := by
      have hpos : 0 < 1 - t ^ Q.degree := by
        have hQpos : 0 < Q.degree :=
          lt_of_lt_of_le Nat.zero_lt_one (Q.one_le_degree_of_isFunctionField hL)
        have hlt : t ^ Q.degree < 1 := pow_lt_one₀ ht0 ht1 hQpos.ne'
        linarith
      rw [one_le_inv₀ hpos]
      have hnn : 0 ≤ t ^ Q.degree := pow_nonneg ht0 _
      linarith
    have hzeta_le : rayZetaEulerProd (placesAwayLe hL SL M) t ≤ rayZetaEulerProd TLabove t :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        (fun Q _ ↦ le_trans zero_le_one (hge1 Q)) fun Q _ _ ↦ hge1 Q
    have hzeta_nn : 0 ≤ rayZetaEulerProd (placesAwayLe hL SL M) t :=
      Finset.prod_nonneg fun Q _ ↦ le_trans zero_le_one (hge1 Q)
    refine (pow_le_pow_left₀ hzeta_nn hzeta_le h).trans ?_
    -- Group `rayZetaEulerProd TLabove t` by `P ∈ TF`.
    have hgroup : rayZetaEulerProd TLabove t =
        ∏ P ∈ TF, ∏ Q ∈ TLabove.filter (fun Q ↦ Q.restrict k F = P), (1 - t ^ Q.degree)⁻¹ := by
      have hmap : ∀ Q ∈ TLabove, Q.restrict k F ∈ TF := fun Q hQ ↦ by
        simpa [TLabove] using hQ
      exact (Finset.prod_fiberwise_of_maps_to hmap _).symm
    rw [hgroup, ← Finset.prod_pow]
    -- Rewrite RHS as a product over `P ∈ TF` using `Finset.prod_comm`.
    have hrhs : (∏ ψ : G →* ℂˣ, ‖rayEulerProd hF S m hm TF hTS t (ψ.comp φ)‖) ^ n =
        ∏ P ∈ TF.attach,
          (∏ ψ : G →* ℂˣ,
            ‖((1 : ℂ) - (((ψ (φ (rayPlaceClass hF S m hm P.val
              (Finset.disjoint_left.mp hTS P.property)))) : ℂˣ) : ℂ) *
                  (t : ℂ) ^ P.val.degree)⁻¹‖) ^ n := by
      have hcomm : (∏ ψ : G →* ℂˣ, ‖rayEulerProd hF S m hm TF hTS t (ψ.comp φ)‖) =
          ∏ P ∈ TF.attach, ∏ ψ : G →* ℂˣ,
            ‖((1 : ℂ) - (((ψ (φ (rayPlaceClass hF S m hm P.val
              (Finset.disjoint_left.mp hTS P.property)))) : ℂˣ) : ℂ) *
                  (t : ℂ) ^ P.val.degree)⁻¹‖ := by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun ψ _ ↦ ?_
        rw [rayEulerProd_def, norm_prod]
        rfl
      rw [hcomm, Finset.prod_pow]
    rw [hrhs, ← TF.prod_attach (fun P ↦
      (∏ Q ∈ TLabove.filter (fun Q ↦ Q.restrict k F = P), (1 - t ^ Q.degree)⁻¹) ^ h)]
    refine Finset.prod_le_prod₀ (fun P _ ↦ pow_nonneg (Finset.prod_nonneg fun Q _ ↦
      le_trans zero_le_one (hge1 Q)) h) fun ⟨P, hPTF⟩ _ ↦ ?_
    have hPnot : P ∉ S := Finset.disjoint_left.mp hTS hPTF
    let Q₀ := (qP P).val
    have hQ₀ : Q₀.restrict k F = P := (qP P).property
    let fP : ℕ := Q₀.relativeDegree k F
    have hfP_pos : 0 < fP :=
      lt_of_lt_of_le Nat.zero_lt_one (Place.one_le_relativeDegree k F Q₀)
    let rP : ℕ := {Q : Place k L | Q.restrict k F = P}.ncard
    have hram1 : Place.ramificationIdx F Q₀ = 1 := hunram Q₀ (hQ₀.symm ▸ hPnot)
    have hrf : rP * fP = n := by
      have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k)
        (F := F) Q₀
      rwa [hQ₀, hram1, one_mul] at hfund
    have hfib_eq : TLabove.filter (fun Q ↦ Q.restrict k F = P) =
        (Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P).toFinset := by
      ext Q
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, TLabove, Set.mem_ofPred_eq]
      exact ⟨fun hQ ↦ hQ.2, fun hQ ↦ ⟨hQ.symm ▸ hPTF, hQ⟩⟩
    have hfib_prod : (∏ Q ∈ TLabove.filter (fun Q ↦ Q.restrict k F = P), (1 - t ^ Q.degree)⁻¹) =
        (1 - t ^ (P.degree * fP))⁻¹ ^ rP := by
      rw [hfib_eq]
      have hterm : ∀ Q ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P).toFinset,
          (1 - t ^ Q.degree)⁻¹ = (1 - t ^ (P.degree * fP))⁻¹ := by
        intro Q hQ
        have hQP : Q.restrict k F = P := (Set.Finite.mem_toFinset _).mp hQ
        have hrel : Q.relativeDegree k F = fP :=
          Place.relativeDegree_eq_of_restrict_eq (hQP.trans hQ₀.symm)
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree (k := k) (F := F) (P' := Q),
          hQP, hrel]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        ← Set.ncard_eq_toFinset_card _ (Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P)]
    rw [hfib_prod, ← pow_mul]
    -- Evaluate the character product using `prod_char_one_sub`.
    let gP : G := φ (rayPlaceClass hF S m hm P hPnot)
    let dP : ℕ := orderOf gP
    have hdP_pos : 0 < dP := orderOf_pos gP
    have hdP_dvd_h : dP ∣ h := orderOf_dvd_card
    obtain ⟨kP, hkP⟩ := hord_dvd P hPnot
    have hkP' : fP = dP * kP := hkP
    have hkP_pos : 1 ≤ kP := by
      by_contra h0
      have hk0 : kP = 0 := by omega
      rw [hk0, mul_zero] at hkP'
      exact hfP_pos.ne' hkP'
    have hchar_prod : (∏ ψ : G →* ℂˣ,
        ‖((1 : ℂ) - ((ψ gP : ℂˣ) : ℂ) * (t : ℂ) ^ P.degree)⁻¹‖) =
        (1 - t ^ (P.degree * dP))⁻¹ ^ (h / dP) := by
      have h1 := prod_char_one_sub gP ((t : ℂ) ^ P.degree)
      have hnorm_prod : (∏ ψ : G →* ℂˣ, ‖((1 : ℂ) - ((ψ gP : ℂˣ) : ℂ) * (t : ℂ) ^ P.degree)‖) =
          (1 - t ^ (P.degree * dP)) ^ (h / dP) := by
        rw [← norm_prod, h1, norm_pow, ← pow_mul]
        have hpos : 0 ≤ 1 - t ^ (P.degree * dP) := by
          have hle : t ^ (P.degree * dP) ≤ 1 := pow_le_one₀ ht0 ht1.le
          linarith
        have hcast : ((1 : ℂ) - (t : ℂ) ^ (P.degree * dP)) =
            ((1 - t ^ (P.degree * dP) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos]
      rw [inv_pow, ← hnorm_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun ψ _ ↦ by rw [norm_inv]
    rw [hchar_prod, ← pow_mul]
    -- Compare `(1 - t^(deg P * fP))⁻¹ ^ (rP * h)` with `(1 - t^(deg P * dP))⁻¹ ^ ((h / dP) * n)`.
    have hexp : (h / dP) * n = kP * (rP * h) := by
      have h1 : (h / dP) * dP = h := Nat.div_mul_cancel hdP_dvd_h
      calc (h / dP) * n
          = (h / dP) * (rP * (dP * kP)) := by rw [← hrf, hkP']
        _ = kP * (rP * ((h / dP) * dP)) := by ring
        _ = kP * (rP * h) := by rw [h1]
    rw [hexp, show (1 - t ^ (P.degree * dP))⁻¹ ^ (kP * (rP * h)) =
        ((1 - t ^ (P.degree * dP))⁻¹ ^ kP) ^ (rP * h) from pow_mul _ _ _]
    have hPpos : 0 < P.degree :=
      lt_of_lt_of_le Nat.zero_lt_one (P.one_le_degree_of_isFunctionField hF)
    have hpos_f : 0 < 1 - t ^ (P.degree * fP) := by
      have hlt : t ^ (P.degree * fP) < 1 :=
        pow_lt_one₀ ht0 ht1 (Nat.mul_pos hPpos hfP_pos).ne'
      linarith
    refine pow_le_pow_left₀ (inv_nonneg.mpr hpos_f.le) ?_ (rP * h)
    rw [inv_pow]
    have hx0 : 0 ≤ t ^ (P.degree * dP) := pow_nonneg ht0 _
    have hx1 : t ^ (P.degree * dP) ≤ 1 := pow_le_one₀ ht0 ht1.le
    have hpos_d : 0 < (1 - t ^ (P.degree * dP)) ^ kP := by
      refine pow_pos ?_ kP
      have hlt : t ^ (P.degree * dP) < 1 :=
        pow_lt_one₀ ht0 ht1 (Nat.mul_pos hPpos hdP_pos).ne'
      linarith
    rw [inv_le_inv₀ hpos_f hpos_d]
    have hineq := one_sub_pow_le_one_sub_pow hx0 hx1 hkP_pos
    rwa [← pow_mul, mul_assoc, ← hkP'] at hineq
  -- Step 2: Pass `M → ∞` to obtain `(rayZetaAway SL t) ^ h ≤ (∏ ψ, ‖rayLSeries t (ψ ∘ φ)‖) ^ n`.
  have hfin_comp (ψ : G →* ℂˣ) (c : Multiplicative (RayCl hF S m hm)) :
      IsOfFinOrder ((ψ.comp φ) c) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf (φ c), orderOf_pos _, by
      change ψ (φ c) ^ orderOf (φ c) = 1
      rw [← map_pow, pow_orderOf_eq_one, map_one]⟩
  have htendsto_prod (s : Finset (G →* ℂˣ)) (f : (G →* ℂˣ) → ℕ → ℝ) (g : (G →* ℂˣ) → ℝ)
      (hfg : ∀ ψ ∈ s, Tendsto (f ψ) atTop (nhds (g ψ))) :
      Tendsto (fun M : ℕ ↦ ∏ ψ ∈ s, f ψ M) atTop (nhds (∏ ψ ∈ s, g ψ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hfg a (Finset.mem_insert_self a s)).mul
        (ih fun ψ hψ ↦ hfg ψ (Finset.mem_insert_of_mem hψ))
  have hseries_ineq {t : ℝ} (ht0 : 0 ≤ t) (htq : (Nat.card k : ℝ) * t < 1) :
      (rayZetaAway SL t) ^ h ≤
        (∏ ψ : G →* ℂˣ, ‖rayLSeries hF S m hm t (ψ.comp φ)‖) ^ n := by
    have hLHS : Tendsto (fun M : ℕ ↦ (rayZetaEulerProd (placesAwayLe hL SL M) t) ^ h)
        atTop (nhds ((rayZetaAway SL t) ^ h)) :=
      (tendsto_rayZetaEulerProd_rayZetaAway hL SL ht0 htq).pow h
    have hRHS : Tendsto (fun M : ℕ ↦
        (∏ ψ : G →* ℂˣ,
          ‖rayEulerProd hF S m hm (placesAwayLe hF S M)
            (Finset.disjoint_left.mpr fun P hP ↦ ((mem_placesAwayLe_iff hF S M P).mp hP).2)
            t (ψ.comp φ)‖) ^ n)
        atTop (nhds ((∏ ψ : G →* ℂˣ, ‖rayLSeries hF S m hm t (ψ.comp φ)‖) ^ n)) := by
      refine (htendsto_prod Finset.univ _ _ fun ψ _ ↦ ?_).pow n
      exact (tendsto_rayEulerProd_rayLSeries hF S m hm ht0 htq (hfin_comp ψ)).norm
    exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall (hfin_ineq ht0 htq))
  -- Step 3: Uniform bounds on `rayLSeries t (ψ ∘ φ)` for `ψ ≠ 1`, and pole bounds.
  obtain ⟨cLoL, _, hcLoL, _, hZL⟩ := exists_rayZetaAway_bounds hL SL
  obtain ⟨_, cHiF, _, hcHiF, hZF⟩ := exists_rayZetaAway_bounds hF S
  have hB_ex (ψ : G →* ℂˣ) : ∃ B : ℝ, 0 ≤ B ∧ (ψ ≠ 1 →
      ∀ t : ℝ, 0 ≤ t → (Nat.card k : ℝ) * t < 1 →
        ‖rayLSeries hF S m hm t (ψ.comp φ)‖ ≤ B) := by
    by_cases hψ : ψ = 1
    · exact ⟨0, le_rfl, fun hne ↦ (hne hψ).elim⟩
    · have hne_comp : ψ.comp φ ≠ 1 := by
        intro heq
        apply hψ
        refine MonoidHom.ext fun g ↦ ?_
        obtain ⟨c, rfl⟩ := hφsurj g
        exact DFunLike.congr_fun heq c
      obtain ⟨B, hB0, hB⟩ :=
        exists_norm_rayLSeries_le_of_ne_one hF hSne m hm (hfin_comp ψ) hne_comp
      exact ⟨B, hB0, fun _ ↦ hB⟩
  let B : ℝ := ∏ ψ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, (hB_ex ψ).choose
  have hB0 : 0 ≤ B := Finset.prod_nonneg fun ψ _ ↦ (hB_ex ψ).choose_spec.1
  have hray1 {t : ℝ} (ht0 : 0 ≤ t) :
      ‖rayLSeries hF S m hm t ((1 : G →* ℂˣ).comp φ)‖ = rayZetaAway S t := by
    have heq : rayLSeries hF S m hm t ((1 : G →* ℂˣ).comp φ) = ((rayZetaAway S t : ℝ) : ℂ) := by
      rw [rayLSeries_def, rayZetaAway_def, Complex.ofReal_tsum]
      refine tsum_congr fun D ↦ by simp
    have hnn : 0 ≤ rayZetaAway S t := tsum_nonneg fun _ ↦ pow_nonneg ht0 _
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hnn]
  -- Step 4: Compare pole orders as `t → |k|⁻¹⁻`.
  by_contra hlt
  push Not at hlt
  let q : ℝ := (Nat.card k : ℝ)
  have hqpos : 0 < q := by
    change (0 : ℝ) < (Nat.card k : ℝ)
    exact_mod_cast Nat.card_pos (α := k)
  let M : ℝ := (cHiF * B) ^ n
  have hM0 : 0 ≤ M := pow_nonneg (mul_nonneg hcHiF.le hB0) n
  have hcLo_pow : 0 < cLoL ^ h := pow_pos hcLoL h
  let ε : ℝ := min (1 / 2 : ℝ) (cLoL ^ h / (2 * (M + 1)))
  have hε0 : 0 < ε := lt_min (by positivity) (div_pos hcLo_pow (by positivity))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_small : ε ≤ cLoL ^ h / (2 * (M + 1)) := min_le_right _ _
  let t : ℝ := (1 - ε) / q
  have hqt : q * t = 1 - ε := mul_div_cancel₀ (1 - ε) hqpos.ne'
  have h1sub : 1 - q * t = ε := by linarith
  have ht_lo : (2 * q)⁻¹ ≤ t := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hqpos]
    nlinarith
  have ht0 : 0 ≤ t := le_trans (by positivity) ht_lo
  have htq : q * t < 1 := by linarith
  have hZ_lo : cLoL / ε ≤ rayZetaAway SL t := h1sub ▸ (hZL t ht_lo htq).1
  have hZ_hi : rayZetaAway S t ≤ cHiF / ε := h1sub ▸ (hZF t ht_lo htq).2
  have hprod_le : (∏ ψ : G →* ℂˣ, ‖rayLSeries hF S m hm t (ψ.comp φ)‖) ≤ (cHiF / ε) * B := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : G →* ℂˣ)), hray1 ht0]
    refine mul_le_mul hZ_hi ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ψ hψ ↦
      (hB_ex ψ).choose_spec.2 (Finset.ne_of_mem_erase hψ) t ht0 htq
  have hineq_t : (cLoL / ε) ^ h ≤ ((cHiF / ε) * B) ^ n :=
    (pow_le_pow_left₀ (by positivity) hZ_lo h).trans
      ((hseries_ineq ht0 htq).trans
        (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hprod_le n))
  rw [div_pow, mul_pow, div_pow, div_mul_eq_mul_div, ← mul_pow] at hineq_t
  have hmul_ε := mul_le_mul_of_nonneg_right hineq_t (pow_nonneg hε0.le h)
  rw [div_mul_cancel₀ _ (pow_ne_zero h hε0.ne')] at hmul_ε
  have hsplit : ε ^ h = ε ^ n * ε ^ (h - n) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
  rw [hsplit, div_mul_eq_mul_div, mul_comm (ε ^ n), ← mul_assoc,
    mul_div_cancel_right₀ _ (pow_ne_zero n hε0.ne')] at hmul_ε
  have hε_pow_le : ε ^ (h - n) ≤ ε := by
    have h1 : 1 ≤ h - n := by omega
    calc ε ^ (h - n) ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le (by linarith) h1
      _ = ε := pow_one ε
  have hbound : M * ε ^ (h - n) ≤ cLoL ^ h / 2 := by
    have h1 : M * ε ^ (h - n) ≤ (M + 1) * ε := by
      have h2 : M * ε ^ (h - n) ≤ (M + 1) * ε ^ (h - n) := by nlinarith [pow_nonneg hε0.le (h - n)]
      exact h2.trans (mul_le_mul_of_nonneg_left hε_pow_le (by linarith))
    have h3 : (M + 1) * ε ≤ (M + 1) * (cLoL ^ h / (2 * (M + 1))) :=
      mul_le_mul_of_nonneg_left hε_small (by linarith)
    have h4 : (M + 1) * (cLoL ^ h / (2 * (M + 1))) = cLoL ^ h / 2 := by
      field_simp [show M + 1 ≠ 0 by linarith]
    linarith
  linarith

end AnalyticSecondInequality

/-! ### 4. Cohomological consequences for `ffGlobalFormation hK` -/

section FormationCohomology

open _root_.IntermediateField

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

private theorem natCard_normQuotient_ffGlobalFormation_le_degree_of_eq
    (hK : IsFunctionField Fq K) (Lay : NormalLayer (AbsoluteGaloisGroup K))
    {F L : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K F] [FiniteDimensional K L] [Algebra F L]
    [IsScalarTower F L (SeparableClosure K)] [IsScalarTower Fq F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hF : fixedField Lay.ground.toSubgroup = F) (hL : fixedField Lay.top.toSubgroup = L) :
    Nat.card (Lay.NormQuotient (ffGlobalFormation hK)) ≤ Lay.degree := by
  let e := Lay.galEquivOfFixedField hF hL
  have hcard : Nat.card (Lay.NormQuotient (ffGlobalFormation hK)) =
      (ffIdeleClassNorm (L := L) (hK.finite_extension (E := F))).toMonoidHom.range.index := by
    rw [Subgroup.index_eq_card]
    exact (Nat.card_congr (ffIdeleClassNormQuotientEquiv hK Lay hF hL).toEquiv).symm.trans
      (Nat.card_congr Additive.ofMul.symm)
  rw [hcard, NormalLayer.degree_eq_natCard_gal, Nat.card_congr e.toEquiv,
    IsGalois.card_aut_eq_finrank]
  exact index_range_ffIdeleClassNorm_le_finrank (L := L) (hK.finite_extension (E := F))

/-- **The second fundamental inequality on an arbitrary normal layer of `ffGlobalFormation hK`.** -/
theorem natCard_normQuotient_ffGlobalFormation_le_degree (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) :
    Nat.card (Lay.NormQuotient (ffGlobalFormation hK)) ≤ Lay.degree := by
  have hle : fixedField Lay.ground.toSubgroup ≤ fixedField Lay.top.toSubgroup :=
    fixedField_le (OpenSubgroup.toSubgroup_le.2 Lay.top_le_ground)
  let _ := ffInclAlg hle
  have _ : IsScalarTower (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup)
      (SeparableClosure K) := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have _ : IsScalarTower Fq (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup) :=
    ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : IsScalarTower K (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup) :=
    ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : FiniteDimensional (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup) :=
    Module.Finite.of_restrictScalars_finite K _ _
  have _ := Lay.isGalois_of_fixedField rfl rfl
  exact natCard_normQuotient_ffGlobalFormation_le_degree_of_eq hK Lay rfl rfl

/-- **Equality of the norm index and degree on every cyclic layer of `ffGlobalFormation hK`.** -/
theorem natCard_normQuotient_ffGlobalFormation_eq_degree_of_isCyclic (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) [IsCyclic Lay.Gal] :
    Nat.card (Lay.NormQuotient (ffGlobalFormation hK)) = Lay.degree :=
  le_antisymm (natCard_normQuotient_ffGlobalFormation_le_degree hK Lay)
    (degree_le_natCard_normQuotient_ffGlobalFormation_of_isCyclic hK Lay)

/-- **Vanishing of `H¹` for every normal layer of `ffGlobalFormation hK`.** -/
theorem subsingleton_h1_ffGlobalFormation (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) :
    Subsingleton (Lay.H (ffGlobalFormation hK) 1) :=
  Lay.subsingleton_h1_of_herbrandQuotient_of_prime_degree (ffGlobalFormation hK)
    fun L' _ _ hp ↦
      have _ : IsCyclic L'.Gal := NormalLayer.isCyclic_gal_of_prime_degree hp
      ⟨herbrandQuotient_rep_ffGlobalFormation_eq_degree hK L',
        (natCard_normQuotient_ffGlobalFormation_eq_degree_of_isCyclic hK L').dvd⟩

/-- **The order of `H²` divides the degree for every normal layer of `ffGlobalFormation hK`.** -/
theorem natCard_H2_ffGlobalFormation_dvd_degree (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) :
    Nat.card (Lay.H (ffGlobalFormation hK) 2) ∣ Lay.degree :=
  Lay.natCard_H2_dvd_degree_of_herbrandQuotient_of_prime_degree (ffGlobalFormation hK)
    fun L' _ _ hp ↦
      have _ : IsCyclic L'.Gal := NormalLayer.isCyclic_gal_of_prime_degree hp
      ⟨herbrandQuotient_rep_ffGlobalFormation_eq_degree hK L',
        (natCard_normQuotient_ffGlobalFormation_eq_degree_of_isCyclic hK L').dvd⟩

end FormationCohomology

end TauCeti.FunctionField
