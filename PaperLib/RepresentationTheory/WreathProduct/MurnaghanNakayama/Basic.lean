module

public import PaperLib.RepresentationTheory.WreathProduct.Irreducible.Classification

import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Closed Murnaghan–Nakayama Rule for Finite Wreath Products

This module establishes the conjugacy-class character evaluation
`RepresentationTheory.WreathProduct.classCharacter`, the homogeneous wreath Specht character
formula, and Stembridge's closed signed ribbon-tableau character formula for
`RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize` and
`RepresentationTheory.WreathProduct.spechtKerberFDRep`.

## Main declarations

* `RepresentationTheory.WreathProduct.classCharacter`,
  `RepresentationTheory.WreathProduct.classCharacter_def`,
  `RepresentationTheory.WreathProduct.classCharacter_mk`,
  `RepresentationTheory.WreathProduct.classCharacter_mk_one`:
  conjugacy-class character evaluation on `ConjClasses G`.
* `RepresentationTheory.WreathProduct.character_homogeneousSpechtFDRep_of_isCycleOrdering`:
  homogeneous wreath Specht character formula.
* `RepresentationTheory.WreathProduct.character_spechtKerberFDRepOfSize`,
  `RepresentationTheory.WreathProduct.character_spechtKerberFDRep`,
  `RepresentationTheory.WreathProduct.size_update_of_card_add`:
  Stembridge's closed ribbon-tableau character rule and single-step multipartition size update.

## References

* Ron M. Adin, Yuval Roichman, *On characters of wreath products*, arXiv:2107.11899 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory MonoidalCategory
open scoped BigOperators TensorProduct

namespace RepresentationTheory.WreathProduct

/-! ### 1. Conjugacy-Class Character Evaluation and Homogeneous Wreath Specht Formula -/

section Homogeneous

/-- Conjugacy-class evaluation of the complex character of `E : FDRep ℂ G`. -/
noncomputable def classCharacter {G : Type*} [Group G] (E : FDRep ℂ G) (γ : ConjClasses G) : ℂ :=
  TauCeti.ClassFunction.toConjClasses (TauCeti.ClassFunction.ofFDRep E) γ

/-- Definitional unfolding of `RepresentationTheory.WreathProduct.classCharacter`. -/
theorem classCharacter_def {G : Type*} [Group G] (E : FDRep ℂ G) (γ : ConjClasses G) :
    classCharacter E γ =
      TauCeti.ClassFunction.toConjClasses (TauCeti.ClassFunction.ofFDRep E) γ := (rfl)

/-- Evaluating `classCharacter E` on `ConjClasses.mk g` returns `E.character g`. -/
@[simp, grind =]
theorem classCharacter_mk {G : Type*} [Group G] (E : FDRep ℂ G) (g : G) :
    classCharacter E (ConjClasses.mk g) = E.character g := by
  rw [classCharacter_def, TauCeti.ClassFunction.toConjClasses_mk,
    TauCeti.ClassFunction.ofFDRep_apply]

/-- Evaluating `classCharacter E` on the identity class `ConjClasses.mk 1` returns
`Module.finrank ℂ E`. -/
theorem classCharacter_mk_one {G : Type*} [Group G] (E : FDRep ℂ G) :
    classCharacter E (ConjClasses.mk 1) = (Module.finrank ℂ E : ℂ) := by
  rw [classCharacter_mk, FDRep.char_one]

/-- **Homogeneous wreath Specht character formula**: for
`π : TauCeti.WreathProduct G (Fin mu.card)` equipped with an ordered cycle decomposition
`hc : IsCycleOrdering π c`, the character of `homogeneousSpechtFDRep E mu` at `π` factors as the
product of `classCharacter E` over the ordered cycle classes of `π` times the signed
ribbon-tableau sum of shape `mu`. -/
theorem character_homogeneousSpechtFDRep_of_isCycleOrdering {G : Type*} [Group G]
    (E : FDRep ℂ G) (mu : YoungDiagram) (π : TauCeti.WreathProduct G (Fin mu.card))
    {s : ℕ} {c : Fin s → Finset (Fin mu.card)} (hc : IsCycleOrdering π c) :
    (homogeneousSpechtFDRep E mu).character π =
      (∏ q : Fin s, classCharacter E (orderedCycleClass π hc q)) *
        ∑ T : {T : mu.RibbonTableau s // T.stepLen = fun q ↦ (c q).card},
          (-1 : ℂ) ^ (∑ q : Fin s, T.val.stepHeight q) := by
  classical
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin mu.card)) :=
    Finite.of_surjective (Quotient.mk'' : Fin mu.card → _) Quotient.mk''_surjective
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin mu.card)) :=
    Fintype.ofFinite _
  let e := cycleOrderingEquiv π ⟨c, hc⟩
  rw [character_homogeneousSpechtFDRep]; congr 1
  · rw [Representation.char_wreathTensor_eq_prod]
    refine (Fintype.prod_equiv e (fun q ↦ classCharacter E (orderedCycleClass π hc q))
      (fun O ↦ π.orbitChar E.ρ O) fun q ↦ ?_).symm
    let x := (hc.nonempty q).choose; have hx : x ∈ c q := (hc.nonempty q).choose_spec
    rw [orderedCycleClass_eq_mk_cycleWord π hc hx, classCharacter_mk,
      cycleOrderingEquiv_apply_eq_mk hc hx, TauCeti.WreathProduct.orbitChar_mk]; rfl
  · rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_eq_value]
    have hparts : Multiset.ofList (List.ofFn (fun q : Fin s ↦ (c q).card)) =
        ((TauCeti.partitionEquivConjClasses mu.card).symm (ConjClasses.mk π.right)).parts := by
      have hcard (q : Fin s) : Nat.card (e q).orbit = (c q).card := by
        have hsymm : (cycleOrderingEquiv π).symm e = ⟨c, hc⟩ :=
          (cycleOrderingEquiv π).symm_apply_apply _
        have hc_eq := card_cycleOrderingEquiv_symm π e q; rw [hsymm] at hc_eq; exact hc_eq.symm
      rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, ← Equiv.Perm.fullCycleType_def,
        Equiv.Perm.fullCycleType_eq_map_card_orbit]
      have h1 : ∀ inst : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right)
            (Fin mu.card)),
          Multiset.ofList (List.ofFn fun q ↦ (c q).card) =
            Multiset.map (fun ω ↦ Nat.card ω.orbit) (@Finset.univ _ inst).val := by
        intro inst
        rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map, Fin.univ_def]
        change Multiset.ofList (List.ofFn fun q ↦ (c q).card) =
          Multiset.ofList ((List.finRange s).map fun q ↦ Nat.card (e q).orbit)
        rw [List.ofFn_eq_map]
        exact congrArg Multiset.ofList (List.map_congr_left fun q _ ↦ (hcard q).symm)
      exact h1 _
    have hspec := congrArg (Int.cast : ℤ → ℂ)
      (YoungDiagram.spechtCharValue_shapePartition_eq_sum_ribbonTableau mu _ _ hparts)
    push_cast at hspec; rw [hspec]
    exact Finset.sum_congr rfl fun T _ ↦ by rw [← Finset.prod_pow_eq_pow_sum]

end Homogeneous

/-! ### 2. Stembridge's Murnaghan–Nakayama Rule -/

section Stembridge

private def finCastOfEq {m n : ℕ} (h : m = n) (k : Fin m) : Fin n := ⟨k.val, h ▸ k.isLt⟩

private lemma zpow_inv_cancel_nat {α : Type*} (σ : Equiv.Perm α) (m : ℕ) (x : α) :
    (σ ^ (m + 1)) ((σ ^ Int.negSucc m) x) = x := by
  rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add,
    show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, zpow_zero, Equiv.Perm.coe_one, id_eq]

private lemma finset_univ_orbit_eq {G α : Type*} [Group G] [MulAction G α]
    (inst1 inst2 : Fintype (MulAction.orbitRel.Quotient G α)) :
    @Finset.univ _ inst1 = @Finset.univ _ inst2 := by ext; simp

private lemma mem_cycleOrdering_symm_mk {G : Type*} [Group G] {n t : ℕ}
    (π : TauCeti.WreathProduct G (Fin n)) {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c)
    (x : Fin n) : x ∈ c ((cycleOrderingEquiv π ⟨c, hc⟩).symm (Quotient.mk'' x)) := by
  let eOrd := cycleOrderingEquiv π ⟨c, hc⟩
  have h1 := (mem_cycleOrderingEquiv_symm_iff π eOrd (eOrd.symm (Quotient.mk'' x)) x).mpr
    (by rw [eOrd.apply_symm_apply]; exact MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
  have hsymm : (cycleOrderingEquiv π).symm eOrd = ⟨c, hc⟩ :=
    (cycleOrderingEquiv π).symm_apply_apply _
  rwa [hsymm] at h1

private instance instFiniteSemidirectProduct {N G : Type*} [Group N] [Group G]
    {φ : G →* MulAut N} [Finite N] [Finite G] : Finite (N ⋊[φ] G) :=
  Finite.of_equiv (N × G)
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun x ↦ ⟨x.left, x.right⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ SemidirectProduct.ext rfl rfl }

private noncomputable instance instInvertibleCardComplex (H : Type*) [Group H] [Finite H] :
    Invertible (Nat.card H : ℂ) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

private lemma exists_perm_preimage_eq {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) (φ : Fin n → Fin r)
    (hφ : ∀ j : Fin r, (Finset.univ.filter (fun x : Fin n ↦ φ x = j)).card = (lam.val j).card) :
    ∃ w : Equiv.Perm (Fin n), ∀ x : Fin n, sizedBlockLabel lam (w⁻¹ x) = φ x := by
  classical
  let ej (j : Fin r) : {x : Fin n // φ x = j} ≃ Fin (lam.val j).card :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, hφ j, Fintype.card_fin])
  let e0 : (Σ j : Fin r, Fin (lam.val j).card) ≃ Fin n :=
    (blockSigmaEquiv lam.val).trans (finCongr lam.property)
  let w : Equiv.Perm (Fin n) :=
    e0.symm.trans ((Equiv.sigmaCongrRight fun j ↦ (ej j).symm).trans (Equiv.sigmaFiberEquiv φ))
  refine ⟨w, fun x ↦ ?_⟩
  have hx : w⁻¹ x = e0 ⟨φ x, ej (φ x) ⟨x, rfl⟩⟩ := by
    apply w.injective; rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]; symm
    change (Equiv.sigmaFiberEquiv φ) ((Equiv.sigmaCongrRight fun j ↦ (ej j).symm)
      (e0.symm (e0 ⟨φ x, ej (φ x) ⟨x, rfl⟩⟩))) = x
    rw [e0.symm_apply_apply]; simp [Equiv.sigmaFiberEquiv]
  rw [hx, sizedBlockLabel_def]; simp [e0]

private lemma spechtProdChar_conj {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n})
    (σ τ : sizedYoungPermSubgroup lam) :
    spechtProdChar lam (τ⁻¹ * σ * τ) = spechtProdChar lam σ := by
  simp only [spechtProdChar_def]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply]
  simpa [inv_inv] using (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam.val j))).char_conj
    (sizedYoungPermMulEquiv lam σ j) ((sizedYoungPermMulEquiv lam τ j)⁻¹)

private lemma conj_mem_sizedYoungPermSubgroup_iff {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) (σ w : Equiv.Perm (Fin n)) :
    w⁻¹ * σ * w ∈ sizedYoungPermSubgroup lam ↔
      ∀ x : Fin n, sizedBlockLabel lam (w⁻¹ (σ x)) = sizedBlockLabel lam (w⁻¹ x) := by
  rw [mem_sizedYoungPermSubgroup_iff]; refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hy := h (w⁻¹ x); rwa [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply w, mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at hy
  · have hy := h (w y)
    rw [← Equiv.Perm.mul_apply w⁻¹ w y, inv_mul_cancel, Equiv.Perm.coe_one, id_eq] at hy
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; exact hy

private lemma sizedParabolicFDRep_char_conj_pair {G : Type*} [Group G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) (lamSub : {lam : MultiPartition r // MultiPartition.size lam = n})
    (π : TauCeti.WreathProduct G (Fin n)) (h : Fin n → G) (w : Equiv.Perm (Fin n))
    (hw : w⁻¹ * π.right * w ∈ sizedYoungPermSubgroup lamSub)
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n))] :
    (sizedParabolicFDRep E lamSub).character
        ⟨(⟨h, w⟩ : TauCeti.WreathProduct G (Fin n))⁻¹ * π * ⟨h, w⟩, by
          rw [mem_sizedYoungParabolic_iff]
          have hr : ((⟨h, w⟩ : TauCeti.WreathProduct G (Fin n))⁻¹ * π * ⟨h, w⟩).right =
              w⁻¹ * π.right * w := by simp [mul_assoc]
          rwa [hr]⟩ =
      spechtProdChar lamSub ⟨w⁻¹ * π.right * w, hw⟩ *
        ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n),
          (E (sizedBlockLabel lamSub (w⁻¹ (orbitBase π.right O)))).character
            (TauCeti.WreathProduct.cycleWord π (orbitBase π.right O)) := by
  classical
  let g : TauCeti.WreathProduct G (Fin n) := (⟨h, w⟩ : TauCeti.WreathProduct G (Fin n))⁻¹
  have hconj_eq :
      (⟨h, w⟩ : TauCeti.WreathProduct G (Fin n))⁻¹ * π * ⟨h, w⟩ = g * π * g⁻¹ := by simp [g]
  have hconj_right : (g * π * g⁻¹).right = w⁻¹ * π.right * w := by simp [g, mul_assoc]
  rw [show (⟨(⟨h, w⟩ : TauCeti.WreathProduct G (Fin n))⁻¹ * π * ⟨h, w⟩, by
      rw [mem_sizedYoungParabolic_iff]; rwa [hconj_eq, hconj_right]⟩ :
      sizedYoungParabolic G lamSub) =
      ⟨⟨(g * π * g⁻¹).left, (⟨w⁻¹ * π.right * w, hw⟩ : sizedYoungPermSubgroup lamSub).val⟩,
        (mem_sizedYoungParabolic_iff lamSub
          ⟨(g * π * g⁻¹).left, (⟨w⁻¹ * π.right * w, hw⟩ : sizedYoungPermSubgroup lamSub).val⟩).mpr
          hw⟩ from Subtype.ext (SemidirectProduct.ext
            (congrArg SemidirectProduct.left hconj_eq) hconj_right),
    character_sizedParabolicFDRep E lamSub (g * π * g⁻¹).left ⟨w⁻¹ * π.right * w, hw⟩]
  congr 1; simp only [orbitProdChar_def]
  let eOrb : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) ≃
      MulAction.orbitRel.Quotient (Subgroup.zpowers (w⁻¹ * π.right * w)) (Fin n) :=
    (conjOrbitEquiv g π).trans (Equiv.cast (congrArg
      (fun τ ↦ MulAction.orbitRel.Quotient (Subgroup.zpowers τ) (Fin n)) hconj_right))
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers (w⁻¹ * π.right * w)) (Fin n)) :=
    Fintype.ofFinite _
  rw [finset_univ_orbit_eq _ (Fintype.ofFinite _)]
  refine (Fintype.prod_equiv eOrb
    (fun O ↦ (E (sizedBlockLabel lamSub (w⁻¹ (orbitBase π.right O)))).character
      (TauCeti.WreathProduct.cycleWord π (orbitBase π.right O)))
    (fun O' ↦ (E (sizedBlockLabel lamSub (orbitBase (w⁻¹ * π.right * w) O'))).character
      (TauCeti.WreathProduct.cycleWord ⟨(g * π * g⁻¹).left, w⁻¹ * π.right * w⟩
        (orbitBase (w⁻¹ * π.right * w) O')))
    fun O ↦ ?_).symm
  change (E (sizedBlockLabel lamSub (w⁻¹ (orbitBase π.right O)))).character
      (TauCeti.WreathProduct.cycleWord π (orbitBase π.right O)) =
    (E (sizedBlockLabel lamSub (orbitBase (w⁻¹ * π.right * w) (conjOrbitEquiv g π O)))).character
      (TauCeti.WreathProduct.cycleWord ⟨(g * π * g⁻¹).left, w⁻¹ * π.right * w⟩
        (orbitBase (w⁻¹ * π.right * w) (conjOrbitEquiv g π O)))
  rw [show (⟨(g * π * g⁻¹).left, w⁻¹ * π.right * w⟩ : TauCeti.WreathProduct G (Fin n)) =
      g * π * g⁻¹ from
    SemidirectProduct.ext rfl hconj_right.symm]
  have hmem_orb : orbitBase (w⁻¹ * π.right * w) (conjOrbitEquiv g π O) ∈
      (conjOrbitEquiv g π O).orbit := orbitBase_mem _ _
  rw [orbit_conjOrbitEquiv] at hmem_orb; obtain ⟨y, hyO, hy_eq⟩ := hmem_orb
  have hy_ord : y ∈ MulAction.orbit (Subgroup.zpowers π.right) (orbitBase π.right O) := by
    rwa [← orbit_eq_orbit_orbitBase]
  obtain ⟨⟨_, z, rfl⟩, rfl⟩ := hy_ord
  have hinv_lbl (u : Fin n) :
      sizedBlockLabel lamSub (((w⁻¹ * π.right * w) ^ z) u) = sizedBlockLabel lamSub u := by
    have hnat (m : ℕ) (u : Fin n) :
        sizedBlockLabel lamSub (((w⁻¹ * π.right * w) ^ m) u) = sizedBlockLabel lamSub u := by
      induction m with | zero => rfl | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, (mem_sizedYoungPermSubgroup_iff lamSub _).mp hw, ih]
    cases z with | ofNat m => exact hnat m u | negSucc m =>
      have hc0 := hnat (m + 1) (((w⁻¹ * π.right * w) ^ Int.negSucc m) u)
      rwa [zpow_inv_cancel_nat, eq_comm] at hc0
  rw [show sizedBlockLabel lamSub (orbitBase (w⁻¹ * π.right * w) (conjOrbitEquiv g π O)) =
      sizedBlockLabel lamSub (w⁻¹ (orbitBase π.right O)) by
    rw [← hy_eq]; change sizedBlockLabel lamSub (w⁻¹ ((π.right ^ z) (orbitBase π.right O))) = _
    have hconj_z : (w⁻¹ * π.right * w) ^ z = w⁻¹ * (π.right ^ z) * w := by
      cases z with | ofNat m => exact conj_pow | negSucc m =>
        have hpos : (w⁻¹ * π.right * w) ^ (m + 1) = w⁻¹ * (π.right ^ (m + 1)) * w := by
          rw [← inv_inv w]; exact conj_pow
        rw [zpow_negSucc, zpow_negSucc, hpos, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
    rw [show w⁻¹ ((π.right ^ z) (orbitBase π.right O)) =
        (((w⁻¹ * π.right * w) ^ z) (w⁻¹ (orbitBase π.right O))) by
      rw [hconj_z, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply w,
        mul_inv_cancel, Equiv.Perm.coe_one, id_eq], hinv_lbl]]
  have hcw_conj :
      ConjClasses.mk
          (TauCeti.WreathProduct.cycleWord (g * π * g⁻¹)
            (orbitBase (w⁻¹ * π.right * w) (conjOrbitEquiv g π O))) =
        ConjClasses.mk (TauCeti.WreathProduct.cycleWord π (orbitBase π.right O)) := by
    have hmem1 : orbitBase (w⁻¹ * π.right * w) (conjOrbitEquiv g π O) ∈
        MulAction.orbit (Subgroup.zpowers (g * π * g⁻¹).right) (g.right (orbitBase π.right O)) := by
      have h1 := orbitBase_mem (w⁻¹ * π.right * w) (conjOrbitEquiv g π O)
      have h2 : (conjOrbitEquiv g π O).orbit =
          MulAction.orbit (Subgroup.zpowers (g * π * g⁻¹).right)
            (g.right (orbitBase π.right O)) := by
        conv_lhs => rw [← MulAction.orbitRel.Quotient.mem_orbit.mp (orbitBase_mem π.right O),
          conjOrbitEquiv_mk, MulAction.orbitRel.Quotient.orbit_mk]
      rwa [h2] at h1
    rw [mk_cycleWord_eq_of_mem_orbit (g * π * g⁻¹) hmem1, mk_cycleWord_conj_apply]
  obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hcw_conj)
  rw [← hu]; exact (E (sizedBlockLabel lamSub (w⁻¹ (orbitBase π.right O)))).char_conj _ u

private lemma sizedYoungPermMulEquiv_parts_eq {G : Type*} [Group G] {r n t : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n})
    (π : TauCeti.WreathProduct G (Fin n)) {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c)
    (w : Equiv.Perm (Fin n)) (hw : w⁻¹ * π.right * w ∈ sizedYoungPermSubgroup lam)
    (f : {f : Fin t → Fin r //
      ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), (c i).card) = (lam.val j).card})
    (hfw : ∀ (i : Fin t) (x : Fin n), x ∈ c i → sizedBlockLabel lam (w⁻¹ x) = f.val i)
    (j : Fin r) :
    (sizedYoungPermMulEquiv lam ⟨w⁻¹ * π.right * w, hw⟩ j).partition.parts =
      Multiset.ofList (List.ofFn ((fun i ↦
          (c i).card) ∘ MultiPartition.fiberOrderEmb f.val j)) := by
  classical
  let τ : Equiv.Perm (Fin (lam.val j).card) := sizedYoungPermMulEquiv lam ⟨w⁻¹ * π.right * w, hw⟩ j
  let e0 : (Σ i : Fin r, Fin (lam.val i).card) ≃ Fin n :=
    (blockSigmaEquiv lam.val).trans (finCongr lam.property)
  let eOrd := cycleOrderingEquiv π ⟨c, hc⟩
  have hact (k : Fin (lam.val j).card) : w (e0 ⟨j, τ k⟩) = π.right (w (e0 ⟨j, k⟩)) := by
    have h1 := blockSigmaEquiv_sizedYoungPermMulEquiv lam ⟨w⁻¹ * π.right * w, hw⟩ j k
    change e0 ⟨j, τ k⟩ = (w⁻¹ * π.right * w) (e0 ⟨j, k⟩) at h1
    rw [h1, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply w,
      mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
  have hact_zpow (z : ℤ) (k : Fin (lam.val j).card) :
      w (e0 ⟨j, (τ ^ z) k⟩) = (π.right ^ z) (w (e0 ⟨j, k⟩)) := by
    have hnat (m : ℕ) (k : Fin (lam.val j).card) :
        w (e0 ⟨j, (τ ^ m) k⟩) = (π.right ^ m) (w (e0 ⟨j, k⟩)) := by
      induction m with | zero => rfl | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hact, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
    cases z with | ofNat m => exact hnat m k | negSucc m =>
      apply (π.right ^ (m + 1)).injective
      change (π.right ^ (m + 1)) (w (e0 ⟨j, (τ ^ Int.negSucc m) k⟩)) =
        (π.right ^ (m + 1)) ((π.right ^ Int.negSucc m) (w (e0 ⟨j, k⟩)))
      rw [← hnat (m + 1), zpow_inv_cancel_nat, zpow_inv_cancel_nat]
  have hmem_c (k : Fin (lam.val j).card) :
      w (e0 ⟨j, k⟩) ∈ c (eOrd.symm (Quotient.mk'' (w (e0 ⟨j, k⟩)))) :=
    mem_cycleOrdering_symm_mk π hc _
  have hidx_j (k : Fin (lam.val j).card) :
      f.val (eOrd.symm (Quotient.mk'' (w (e0 ⟨j, k⟩)))) = j := by
    rw [← hfw _ _ (hmem_c k), sizedBlockLabel_def]; simp [e0]
  have hinv_orbit {i : Fin t} (hi : f.val i = j) {x : Fin n} (hx : x ∈ c i) :
      (e0.symm (w⁻¹ x)).1 = j := by
    simpa [e0, sizedBlockLabel_def, blockLabel_def] using (hfw i x hx).trans hi
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) (Fin (lam.val j).card)) :=
    Finite.of_surjective Quotient.mk'' Quotient.mk''_surjective
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) (Fin (lam.val j).card)) :=
    Fintype.ofFinite _
  let eOrb : MulAction.orbitRel.Quotient (Subgroup.zpowers τ) (Fin (lam.val j).card) ≃
      {i : Fin t // f.val i = j} :=
    Equiv.ofBijective
      (Quotient.lift (fun k ↦ ⟨eOrd.symm (Quotient.mk'' (w (e0 ⟨j, k⟩))), hidx_j k⟩)
        fun k₁ k₂ h ↦ Subtype.ext <| eOrd.injective <| by
          rw [eOrd.apply_symm_apply, eOrd.apply_symm_apply]
          obtain ⟨⟨_, z, rfl⟩, hz⟩ := MulAction.orbitRel_apply.mp h
          simp only [Subgroup.smul_def, Equiv.Perm.smul_def] at hz
          exact Quotient.sound (MulAction.orbitRel_apply.mpr
            ⟨⟨π.right ^ z, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z⟩, by
              simp only [Subgroup.smul_def, Equiv.Perm.smul_def]; rw [← hact_zpow, hz]⟩))
      ⟨fun O₁ O₂ h ↦ by
        induction O₁ using Quotient.inductionOn with | _ k₁ =>
          induction O₂ using Quotient.inductionOn with | _ k₂ =>
            have hq : Quotient.mk'' (w (e0 ⟨j, k₁⟩)) =
                (Quotient.mk'' (w (e0 ⟨j, k₂⟩)) :
                  MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) :=
              eOrd.symm.injective (congrArg Subtype.val h)
            obtain ⟨⟨_, z, rfl⟩, hz⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hq)
            simp only [Subgroup.smul_def, Equiv.Perm.smul_def] at hz
            refine Quotient.sound (MulAction.orbitRel_apply.mpr
              ⟨⟨τ ^ z, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z⟩, ?_⟩)
            simp only [Subgroup.smul_def, Equiv.Perm.smul_def]
            exact eq_of_heq (Sigma.mk.inj_iff.mp
              (e0.injective (w.injective ((hact_zpow z k₂).trans hz)))).2,
       fun ⟨i, hi⟩ ↦ by
        let x := (hc.nonempty i).choose; have hx : x ∈ c i := (hc.nonempty i).choose_spec
        let k : Fin (lam.val j).card :=
          finCastOfEq (congrArg (fun u ↦ (lam.val u).card) (hinv_orbit hi hx)) (e0.symm (w⁻¹ x)).2
        have hk_eq : w (e0 ⟨j, k⟩) = x := by
          have hp : (⟨j, k⟩ : Σ u : Fin r, Fin (lam.val u).card) = e0.symm (w⁻¹ x) := by
            rcases h0 : e0.symm (w⁻¹ x) with ⟨u, m⟩
            have hu : u = j := by rw [← hinv_orbit hi hx, h0]
            subst hu; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
            dsimp only [k, finCastOfEq]; rw [h0]
          rw [hp, e0.apply_symm_apply]; simp
        refine ⟨Quotient.mk'' k, Subtype.ext ?_⟩
        change eOrd.symm (Quotient.mk'' (w (e0 ⟨j, k⟩))) = i; rw [hk_eq]
        exact eOrd.injective
          ((eOrd.apply_symm_apply _).trans (cycleOrderingEquiv_apply_eq_mk hc hx).symm)⟩
  have hcard_orb (O : MulAction.orbitRel.Quotient (Subgroup.zpowers τ) (Fin (lam.val j).card)) :
      Nat.card O.orbit = (c (eOrb O).val).card := by
    induction O using Quotient.inductionOn with | _ k =>
      let i := eOrd.symm (Quotient.mk'' (w (e0 ⟨j, k⟩)))
      have horb_c : (c i : Set (Fin n)) =
          MulAction.orbit (Subgroup.zpowers π.right) (w (e0 ⟨j, k⟩)) := hc.coe_eq_orbit (hmem_c k)
      have hcard_c : Nat.card (MulAction.orbit (Subgroup.zpowers π.right) (w (e0 ⟨j, k⟩))) =
          (c i).card := by rw [← horb_c, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      change Nat.card (MulAction.orbitRel.Quotient.orbit
        (Quotient.mk'' k : MulAction.orbitRel.Quotient (Subgroup.zpowers τ)
          (Fin (lam.val j).card))) = (c i).card
      rw [← hcard_c, MulAction.orbitRel.Quotient.orbit_mk]
      have hpull (y : Fin n) (hy : y ∈ c i) :
          e0 ⟨j, finCastOfEq (congrArg (fun u ↦ (lam.val u).card) (hinv_orbit (hidx_j k) hy))
            (e0.symm (w⁻¹ y)).2⟩ = w⁻¹ y := by
        apply e0.symm.injective; rw [e0.symm_apply_apply]
        exact Sigma.ext (hinv_orbit (hidx_j k) hy).symm
          ((Fin.heq_ext_iff (congrArg (fun u ↦ (lam.val u).card)
            (hinv_orbit (hidx_j k) hy)).symm).mpr rfl)
      refine Nat.card_congr
        { toFun := fun u ↦ ⟨w (e0 ⟨j, u.val⟩), by
            obtain ⟨⟨_, z, rfl⟩, hz⟩ := u.property
            exact ⟨⟨π.right ^ z, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z⟩, by
              simp only [Subgroup.smul_def, Equiv.Perm.smul_def] at hz ⊢; rw [← hact_zpow, hz]⟩⟩
          invFun := fun y ↦ ⟨finCastOfEq (congrArg (fun u ↦ (lam.val u).card)
              (hinv_orbit (hidx_j k) ((Finset.mem_coe).mp (horb_c.symm ▸ y.property))))
            (e0.symm (w⁻¹ y.val)).2, by
            obtain ⟨⟨_, z, rfl⟩, hy⟩ := y.property
            simp only [Subgroup.smul_def, Equiv.Perm.smul_def] at hy
            refine ⟨⟨τ ^ z, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z⟩, ?_⟩
            simp only [Subgroup.smul_def, Equiv.Perm.smul_def]
            refine eq_of_heq (Sigma.mk.inj_iff.mp (e0.injective (w.injective ?_))).2
            change w (e0 ⟨j, (τ ^ z) k⟩) =
              w (e0 ⟨j, finCastOfEq (congrArg (fun u ↦ (lam.val u).card)
                (hinv_orbit (hidx_j k) ((Finset.mem_coe).mp (horb_c.symm ▸ y.property))))
                (e0.symm (w⁻¹ y.val)).2⟩)
            rw [hpull y.val ((Finset.mem_coe).mp (horb_c.symm ▸ y.property)), ← hy, hact_zpow]
            exact (w.apply_symm_apply _).symm⟩
          left_inv := fun u ↦ Subtype.ext (Fin.ext (by
            have h0 : e0.symm (w⁻¹ (w (e0 ⟨j, u.val⟩))) = ⟨j, u.val⟩ := by
              rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.coe_one, id_eq,
                e0.symm_apply_apply]
            dsimp only [finCastOfEq]; rw [h0]))
          right_inv := fun y ↦ Subtype.ext (by
            dsimp only; rw [hpull y.val ((Finset.mem_coe).mp (horb_c.symm ▸ y.property))]
            exact w.apply_symm_apply y.val) }
  let eFib : Fin (Finset.univ.filter (fun i ↦ f.val i = j)).card ≃ {i : Fin t // f.val i = j} :=
    Equiv.ofBijective
      (fun m ↦ ⟨MultiPartition.fiberOrderEmb f.val j m, MultiPartition.apply_fiberOrderEmb f.val j
          m⟩)
      ⟨fun _ _ h ↦ (MultiPartition.fiberOrderEmb f.val j).injective (congrArg Subtype.val h),
       fun ⟨i, hi⟩ ↦ by
        obtain ⟨m, -, hm⟩ := Finset.mem_map.mp (MultiPartition.map_fiberOrderEmb_univ f.val j ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        exact ⟨m, Subtype.ext hm⟩⟩
  rw [← Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_eq_map_card_orbit]
  have h1 : ∀ inst : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers τ)
        (Fin (lam.val j).card)),
      Multiset.map (fun ω ↦ Nat.card ω.orbit) (@Finset.univ _ inst).val =
        ↑(List.ofFn ((fun i ↦ (c i).card) ∘ MultiPartition.fiberOrderEmb f.val j)) := by
    intro inst
    conv_lhs =>
      arg 2; rw [← Finset.map_univ_equiv (eFib.trans eOrb.symm), Finset.map_val]
    have huniv_fin : ∀ (k : ℕ), (Finset.univ : Finset (Fin k)).val = ↑(List.finRange k) :=
      fun k ↦ by rw [Fin.univ_def]
    rw [huniv_fin, Multiset.map_coe, Multiset.map_coe, List.map_map, List.ofFn_eq_map]
    exact congrArg Multiset.ofList (List.map_congr_left fun m _ ↦ by
      dsimp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.trans_apply]
      rw [hcard_orb, Equiv.apply_symm_apply]; rfl)
  exact h1 _

private noncomputable def invLabelingVal {G : Type*} [Group G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) (lamSub : {lam : MultiPartition r // MultiPartition.size lam = n})
    (π : TauCeti.WreathProduct G (Fin n))
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n))]
    (φ : {φ : Fin n → Fin r //
      ∀ j : Fin r, (Finset.univ.filter (fun x : Fin n ↦ φ x = j)).card = (lamSub.val j).card})
    (hφ_inv : ∀ x : Fin n, φ.val (π.right x) = φ.val x) : ℂ :=
  let w₀ := (exists_perm_preimage_eq lamSub φ.val φ.property).choose
  have hw₀ : w₀⁻¹ * π.right * w₀ ∈ sizedYoungPermSubgroup lamSub :=
    (conj_mem_sizedYoungPermSubgroup_iff lamSub π.right w₀).mpr fun x ↦ by
      rw [(exists_perm_preimage_eq lamSub φ.val φ.property).choose_spec,
        (exists_perm_preimage_eq lamSub φ.val φ.property).choose_spec]; exact hφ_inv x
  spechtProdChar lamSub ⟨w₀⁻¹ * π.right * w₀, hw₀⟩ *
    ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n),
      (E (φ.val (orbitBase π.right O))).character
        (TauCeti.WreathProduct.cycleWord π (orbitBase π.right O))

private noncomputable def permBlockLabeling {r n : ℕ}
    (lamSub : {lam : MultiPartition r // MultiPartition.size lam = n}) (w : Equiv.Perm (Fin n)) :
    {φ : Fin n → Fin r //
      ∀ j : Fin r, (Finset.univ.filter (fun x : Fin n ↦ φ x = j)).card = (lamSub.val j).card} :=
  ⟨fun x ↦ sizedBlockLabel lamSub (w⁻¹ x), fun j ↦ by
    classical
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, ← card_blockLabel_fiber lamSub j]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨w⁻¹ x.val, x.property⟩
        invFun := fun y ↦ ⟨w y.val, by
          change sizedBlockLabel lamSub (w⁻¹ (w y.val)) = j
          rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.coe_one, id_eq]; exact y.property⟩
        left_inv := fun x ↦ Subtype.ext (w.apply_symm_apply x.val)
        right_inv := fun y ↦ Subtype.ext (w.symm_apply_apply y.val) }⟩

private lemma sum_perm_labeling_fiber {G : Type*} [Group G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) (lamSub : {lam : MultiPartition r // MultiPartition.size lam = n})
    (π : TauCeti.WreathProduct G (Fin n))
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n))]
    [DecidablePred (· ∈ sizedYoungPermSubgroup lamSub)]
    (φ : {φ : Fin n → Fin r //
      ∀ j : Fin r, (Finset.univ.filter (fun x : Fin n ↦ φ x = j)).card = (lamSub.val j).card}) :
    (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ permBlockLabeling lamSub w = φ),
      if hw : w⁻¹ * π.right * w ∈ sizedYoungPermSubgroup lamSub then
        spechtProdChar lamSub ⟨w⁻¹ * π.right * w, hw⟩ *
          ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n),
            (E (sizedBlockLabel lamSub (w⁻¹ (orbitBase π.right O)))).character
              (TauCeti.WreathProduct.cycleWord π (orbitBase π.right O))
      else 0) =
    (Nat.card (sizedYoungPermSubgroup lamSub) : ℂ) *
      if hφ_inv : ∀ x : Fin n, φ.val (π.right x) = φ.val x then invLabelingVal E lamSub π φ hφ_inv
      else 0 := by
  classical
  let _ : Fintype (sizedYoungPermSubgroup lamSub) :=
    Subtype.fintype (· ∈ sizedYoungPermSubgroup lamSub)
  let w₀ := (exists_perm_preimage_eq lamSub φ.val φ.property).choose
  have hw₀_spec : ∀ x : Fin n, sizedBlockLabel lamSub (w₀⁻¹ x) = φ.val x :=
    (exists_perm_preimage_eq lamSub φ.val φ.property).choose_spec
  have hmem_fib (w : Equiv.Perm (Fin n)) :
      w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ permBlockLabeling lamSub w = φ) ↔
        w₀⁻¹ * w ∈ sizedYoungPermSubgroup lamSub := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, permBlockLabeling, Subtype.ext_iff,
      funext_iff, mem_sizedYoungPermSubgroup_iff]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · have hy := h (w y)
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.coe_one, id_eq] at hy
      rw [Equiv.Perm.mul_apply, hw₀_spec]; exact hy.symm
    · have hx := h (w⁻¹ x); rw [Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply w, mul_inv_cancel,
        Equiv.Perm.coe_one, id_eq, hw₀_spec] at hx; exact hx.symm
  by_cases hφ_inv : ∀ x : Fin n, φ.val (π.right x) = φ.val x
  · rw [dite_eq_left hφ_inv]
    have hw₀ : w₀⁻¹ * π.right * w₀ ∈ sizedYoungPermSubgroup lamSub :=
      (conj_mem_sizedYoungPermSubgroup_iff lamSub π.right w₀).mpr fun x ↦ by
        rw [hw₀_spec, hw₀_spec]; exact hφ_inv x
    let σ₀ : sizedYoungPermSubgroup lamSub := ⟨w₀⁻¹ * π.right * w₀, hw₀⟩
    have hterm_w (w : Equiv.Perm (Fin n)) (hw_fib : w₀⁻¹ * w ∈ sizedYoungPermSubgroup lamSub) :
        (if hw : w⁻¹ * π.right * w ∈ sizedYoungPermSubgroup lamSub then
          spechtProdChar lamSub ⟨w⁻¹ * π.right * w, hw⟩ *
            ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n),
              (E (sizedBlockLabel lamSub (w⁻¹ (orbitBase π.right O)))).character
                (TauCeti.WreathProduct.cycleWord π (orbitBase π.right O))
        else 0) = invLabelingVal E lamSub π φ hφ_inv := by
      let τ : sizedYoungPermSubgroup lamSub := ⟨w₀⁻¹ * w, hw_fib⟩
      have hconj_eq : w⁻¹ * π.right * w = (τ⁻¹ * σ₀ * τ).val := by
        rw [show w = w₀ * τ.val by simp [τ, ← mul_assoc], mul_inv_rev]; simp [σ₀, mul_assoc]
      have hw_mem : w⁻¹ * π.right * w ∈ sizedYoungPermSubgroup lamSub := by
        rw [hconj_eq]; exact (τ⁻¹ * σ₀ * τ).property
      rw [dite_eq_left hw_mem,
        show (⟨w⁻¹ * π.right * w, hw_mem⟩ : sizedYoungPermSubgroup lamSub) = τ⁻¹ * σ₀ * τ from
          Subtype.ext hconj_eq]
      dsimp only [invLabelingVal]; rw [spechtProdChar_conj]; congr 1
      refine Finset.prod_congr rfl fun O _ ↦ ?_
      rw [show sizedBlockLabel lamSub (w⁻¹ (orbitBase π.right O)) = φ.val (orbitBase π.right O) from
        congrFun (congrArg Subtype.val (Finset.mem_filter.mp ((hmem_fib w).mpr hw_fib)).2) _]
    rw [Finset.sum_congr rfl fun w hw ↦ hterm_w w ((hmem_fib w).mp hw),
      Finset.sum_const, nsmul_eq_mul]; congr 1
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
    exact congrArg (Nat.cast : ℕ → ℂ) (Nat.card_congr
      ({ toFun := fun w ↦ ⟨w₀⁻¹ * w.val,
           (hmem_fib w.val).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ w.val, w.property⟩)⟩
         invFun := fun τ ↦ ⟨w₀ * τ.val,
           (Finset.mem_filter.mp ((hmem_fib (w₀ * τ.val)).mpr (by simp [τ.property]))).2⟩
         left_inv := fun w ↦ Subtype.ext (by simp)
         right_inv := fun τ ↦ Subtype.ext (by simp) } :
        {w : Equiv.Perm (Fin n) // permBlockLabeling lamSub w = φ} ≃
          sizedYoungPermSubgroup lamSub))
  · rw [dite_eq_right hφ_inv, mul_zero]
    refine Finset.sum_eq_zero fun w hw_fib ↦ dite_eq_right fun hw ↦ hφ_inv fun x ↦ ?_
    have hlbl_w : ∀ y : Fin n, sizedBlockLabel lamSub (w⁻¹ y) = φ.val y :=
      congrFun (congrArg Subtype.val (Finset.mem_filter.mp hw_fib).2)
    rw [← hlbl_w (π.right x), ← hlbl_w x]
    exact (conj_mem_sizedYoungPermSubgroup_iff lamSub π.right w).mp hw x

private noncomputable def invLabelingEquivStepAssign {G : Type*} [Group G] {r n t : ℕ}
    (lam : MultiPartition r) (π : TauCeti.WreathProduct G (Fin n))
    {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c) :
    {φ : {φ : Fin n → Fin r //
      ∀ j : Fin r, (Finset.univ.filter (fun x : Fin n ↦ φ x = j)).card = (lam j).card} //
      ∀ x : Fin n, φ.val (π.right x) = φ.val x} ≃
    {f : Fin t → Fin r //
      ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), (c i).card) = (lam j).card} :=
  let eOrd := cycleOrderingEquiv π ⟨c, hc⟩
  have hmem_symm (x : Fin n) : x ∈ c (eOrd.symm (Quotient.mk'' x)) :=
    mem_cycleOrdering_symm_mk π hc x
  have hconst_orbit (φ : {φ : {φ : Fin n → Fin r //
      ∀ j : Fin r, (Finset.univ.filter (fun x : Fin n ↦ φ x = j)).card = (lam j).card} //
      ∀ x : Fin n, φ.val (π.right x) = φ.val x}) (i : Fin t) {x : Fin n} (hx : x ∈ c i) :
      φ.val.val x = φ.val.val (orbitBase π.right (eOrd i)) := by
    have hpow (m : ℕ) (y : Fin n) : φ.val.val ((π.right ^ m) y) = φ.val.val y := by
      induction m with | zero => rfl | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply,
          φ.property, ih]
    have hy : x ∈ MulAction.orbit (Subgroup.zpowers π.right) (orbitBase π.right (eOrd i)) := by
      rw [← orbit_eq_orbit_orbitBase, cycleOrderingEquiv_apply_eq_mk hc hx,
        MulAction.orbitRel.Quotient.orbit_mk, ← hc.coe_eq_orbit hx]; exact Finset.mem_coe.mpr hx
    obtain ⟨⟨_, z, rfl⟩, rfl⟩ :=
        hy; change φ.val.val ((π.right ^ z) (orbitBase π.right (eOrd i))) = _
    cases z with | ofNat m => exact hpow m _ | negSucc m =>
      have hc0 := hpow (m + 1) ((π.right ^ Int.negSucc m) (orbitBase π.right (eOrd i)))
      rwa [zpow_inv_cancel_nat, eq_comm] at hc0
  { toFun := fun φ ↦
      ⟨fun i ↦ φ.val.val (orbitBase π.right (eOrd i)), fun j ↦ by
        rw [← φ.val.property j, ← Finset.card_biUnion
          (fun _ _ _ _ hij ↦ hc.pairwise_disjoint hij : ((Finset.univ.filter (fun i : Fin t ↦
            φ.val.val (orbitBase π.right (eOrd i)) = j)) : Set (Fin t)).PairwiseDisjoint c)]
        congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hxi⟩ ↦ by rwa [hconst_orbit φ i hxi], fun hx ↦
          ⟨eOrd.symm (Quotient.mk'' x), (hconst_orbit φ _ (hmem_symm x)).symm.trans hx,
            hmem_symm x⟩⟩⟩
    invFun := fun f ↦
      ⟨⟨fun x ↦ f.val (eOrd.symm (Quotient.mk'' x)), fun j ↦ by
        rw [← f.property j, ← Finset.card_biUnion
          (fun _ _ _ _ hij ↦ hc.pairwise_disjoint hij :
            ((Finset.univ.filter (fun i : Fin t ↦ f.val i = j)) : Set (Fin t)).PairwiseDisjoint c)]
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        refine ⟨fun hx ↦ ⟨eOrd.symm (Quotient.mk'' x), hx, hmem_symm x⟩, fun ⟨i, hi, hxi⟩ ↦ ?_⟩
        rw [eOrd.injective ((eOrd.apply_symm_apply _).trans
          (cycleOrderingEquiv_apply_eq_mk hc hxi).symm)]; exact hi⟩,
       fun x ↦ by
        dsimp only; rw [show (Quotient.mk'' (π.right x) :
          MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) = Quotient.mk'' x from
          Quotient.sound (MulAction.orbitRel_apply.mpr
            ⟨⟨π.right, Subgroup.mem_zpowers π.right⟩, rfl⟩)]⟩
    left_inv := fun φ ↦ Subtype.ext (Subtype.ext (funext fun x ↦
      (hconst_orbit φ _ (hmem_symm x)).symm))
    right_inv := fun f ↦ Subtype.ext (funext fun i ↦ by
      have hq : Quotient.mk'' (orbitBase π.right (eOrd i)) = eOrd i :=
        MulAction.orbitRel.Quotient.mem_orbit.mp (orbitBase_mem π.right (eOrd i))
      dsimp only; rw [hq, eOrd.symm_apply_apply]) }

/-- **Stembridge's Murnaghan–Nakayama rule** (closed ribbon-tableau sum): for a finite group `G`,
`E : Fin r → FDRep ℂ G`, an `r`-multipartition `lam` with `MultiPartition.size lam = n`, and
`π : TauCeti.WreathProduct G (Fin n)` equipped with an ordered cycle decomposition
`hc : IsCycleOrdering π c`, `(spechtKerberFDRepOfSize E n ⟨lam, hlam⟩).character π` equals the
signed ribbon-tableau sum over
`{T : MultiPartition.RibbonTableau lam t // T.stepLen = fun i ↦ (c i).card}`. -/
theorem character_spechtKerberFDRepOfSize {G : Type*} [Group G] [Finite G] {r n t : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : MultiPartition r) (hlam : MultiPartition.size lam = n)
    (π : TauCeti.WreathProduct G (Fin n)) {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c) :
    (spechtKerberFDRepOfSize E n ⟨lam, hlam⟩).character π =
      ∑ T : {T : MultiPartition.RibbonTableau lam t // T.stepLen = fun i ↦ (c i).card},
        (∏ i : Fin t, (-1 : ℂ) ^ T.val.stepHeight i) *
          ∏ i : Fin t, classCharacter (E (T.val.stepIndex i)) (orderedCycleClass π hc i) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (TauCeti.WreathProduct G (Fin n)) := Fintype.ofFinite _
  set lamSub : {lam : MultiPartition r // MultiPartition.size lam = n} := ⟨lam, hlam⟩
  let _ : Fintype (sizedYoungParabolic G lamSub) :=
    Subtype.fintype (· ∈ sizedYoungParabolic G lamSub)
  let _ : Fintype (sizedYoungPermSubgroup lamSub) :=
    Subtype.fintype (· ∈ sizedYoungPermSubgroup lamSub)
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) :=
    Finite.of_surjective (Quotient.mk'' : Fin n → _) Quotient.mk''_surjective
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) :=
    Fintype.ofFinite _
  rw [character_spechtKerberFDRepOfSize_eq_ind,
    TauCeti.character_ind (IsUnit.mk0 _ (Invertible.ne_zero _))]
  let eX : ((Fin n → G) × Equiv.Perm (Fin n)) ≃ TauCeti.WreathProduct G (Fin n) :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun x ↦ ⟨x.left, x.right⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ SemidirectProduct.ext rfl rfl }
  rw [← Equiv.sum_comp eX, Fintype.sum_prod_type, Finset.sum_comm]
  have hmem_iff (h : Fin n → G) (w : Equiv.Perm (Fin n)) :
      (eX (h, w))⁻¹ * π * eX (h, w) ∈ sizedYoungParabolic G lamSub ↔
        w⁻¹ * π.right * w ∈ sizedYoungPermSubgroup lamSub := by
    rw [mem_sizedYoungParabolic_iff]; dsimp only [eX]; simp [mul_assoc]
  have hsum_h (w : Equiv.Perm (Fin n)) :
      (∑ h : Fin n → G, if hx : (eX (h, w))⁻¹ * π * eX (h, w) ∈ sizedYoungParabolic G lamSub then
          (sizedParabolicFDRep E lamSub).character ⟨(eX (h, w))⁻¹ * π * eX (h, w), hx⟩ else 0) =
      (Nat.card G : ℂ) ^ n *
        if hw : w⁻¹ * π.right * w ∈ sizedYoungPermSubgroup lamSub then
          spechtProdChar lamSub ⟨w⁻¹ * π.right * w, hw⟩ *
            ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n),
              (E (sizedBlockLabel lamSub (w⁻¹ (orbitBase π.right O)))).character
                (TauCeti.WreathProduct.cycleWord π (orbitBase π.right O)) else 0 := by
    by_cases hw : w⁻¹ * π.right * w ∈ sizedYoungPermSubgroup lamSub
    · rw [dite_eq_left hw]
      have hconst (h : Fin n → G) :
          (if hx : (eX (h, w))⁻¹ * π * eX (h, w) ∈ sizedYoungParabolic G lamSub then
            (sizedParabolicFDRep E lamSub).character ⟨(eX (h, w))⁻¹ * π * eX (h, w), hx⟩
          else 0) =
          spechtProdChar lamSub ⟨w⁻¹ * π.right * w, hw⟩ *
            ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n),
              (E (sizedBlockLabel lamSub (w⁻¹ (orbitBase π.right O)))).character
                (TauCeti.WreathProduct.cycleWord π (orbitBase π.right O)) := by
        rw [dite_eq_left ((hmem_iff h w).mpr hw)]
        exact sizedParabolicFDRep_char_conj_pair E lamSub π h w hw
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Fintype.card_eq_nat_card]
    · rw [dite_eq_right hw, mul_zero]
      exact Finset.sum_eq_zero fun h _ ↦ dite_eq_right fun hx ↦ hw ((hmem_iff h w).mp hx)
  rw [show (∑ y : Equiv.Perm (Fin n), ∑ x : Fin n → G,
        if h : (eX (x, y))⁻¹ * π * eX (x, y) ∈ sizedYoungParabolic G lamSub then
          (sizedParabolicFDRep E lamSub).character ⟨(eX (x, y))⁻¹ * π * eX (x, y), h⟩ else 0) =
      ∑ w : Equiv.Perm (Fin n), (Nat.card G : ℂ) ^ n *
        if hw : w⁻¹ * π.right * w ∈ sizedYoungPermSubgroup lamSub then
          spechtProdChar lamSub ⟨w⁻¹ * π.right * w, hw⟩ *
            ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n),
              (E (sizedBlockLabel lamSub (w⁻¹ (orbitBase π.right O)))).character
                (TauCeti.WreathProduct.cycleWord π (orbitBase π.right O)) else 0 from
    Finset.sum_congr rfl fun w _ ↦ by convert hsum_h w]
  rw [← Finset.mul_sum, natCard_sizedYoungParabolic G lamSub, Nat.cast_mul, mul_inv,
    Nat.cast_pow, mul_comm ((Nat.card G : ℂ) ^ n)⁻¹,
    mul_assoc (Nat.card (sizedYoungPermSubgroup lamSub) : ℂ)⁻¹,
    ← mul_assoc ((Nat.card G : ℂ) ^ n)⁻¹,
    inv_mul_cancel₀ (pow_ne_zero _ (Invertible.ne_zero _)), one_mul,
    ← Finset.sum_fiberwise_of_maps_to (g := permBlockLabeling lamSub) (fun _ _ ↦ Finset.mem_univ _)]
  rw [show (∑ j : {φ : Fin n → Fin r //
        ∀ j : Fin r, (Finset.univ.filter (fun x : Fin n ↦ φ x = j)).card = (lamSub.val j).card},
      ∑ i ∈ Finset.univ.filter (fun i : Equiv.Perm (Fin n) ↦ permBlockLabeling lamSub i = j),
        if hw : i⁻¹ * π.right * i ∈ sizedYoungPermSubgroup lamSub then
          spechtProdChar lamSub ⟨i⁻¹ * π.right * i, hw⟩ *
            ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n),
              (E (sizedBlockLabel lamSub (i⁻¹ (orbitBase π.right O)))).character
                (TauCeti.WreathProduct.cycleWord π (orbitBase π.right O)) else 0) =
      ∑ φ : {φ : Fin n → Fin r //
        ∀ j : Fin r, (Finset.univ.filter (fun x : Fin n ↦ φ x = j)).card = (lamSub.val j).card},
        (Nat.card (sizedYoungPermSubgroup lamSub) : ℂ) *
          if hφ_inv : ∀ x : Fin n, φ.val (π.right x) = φ.val x then
            invLabelingVal E lamSub π φ hφ_inv else 0 from
    Finset.sum_congr rfl fun φ _ ↦ by convert sum_perm_labeling_fiber E lamSub π φ]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (Invertible.ne_zero _), one_mul]
  let Labeling := {φ : Fin n → Fin r //
    ∀ j : Fin r, (Finset.univ.filter (fun x : Fin n ↦ φ x = j)).card = (lam j).card}
  refine (Finset.sum_subset
    (Finset.filter_subset (fun φ : Labeling ↦ ∀ x : Fin n, φ.val (π.right x) = φ.val x) Finset.univ)
    fun φ _ hφ ↦
      dite_eq_right fun h ↦ hφ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).symm.trans ?_
  refine (Finset.sum_bij
    (i := fun φ hφ ↦ (⟨φ, (Finset.mem_filter.mp hφ).2⟩ :
      {φ : Labeling // ∀ x : Fin n, φ.val (π.right x) = φ.val x}))
    (g := fun φ : {φ : Labeling // ∀ x : Fin n, φ.val (π.right x) = φ.val x} ↦
      invLabelingVal E lamSub π φ.val φ.property)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun φ _ ↦ ⟨φ.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.property⟩, rfl⟩)
    (fun φ hφ ↦ dite_eq_left (Finset.mem_filter.mp hφ).2)).trans ?_
  let eAssign := invLabelingEquivStepAssign lam π hc; let eOrd := cycleOrderingEquiv π ⟨c, hc⟩
  refine (Equiv.sum_comp eAssign.symm
      (fun φ ↦ invLabelingVal E lamSub π φ.val φ.property)).symm.trans ?_
  have hmatch_f (f : {f : Fin t → Fin r //
      ∀ j : Fin r, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), (c i).card) = (lam j).card}) :
      invLabelingVal E lamSub π (eAssign.symm f).val (eAssign.symm f).property =
      (∏ i : Fin t, classCharacter (E (f.val i)) (orderedCycleClass π hc i)) *
        ∏ j : Fin r, (TauCeti.spechtCharValue (TauCeti.shapePartition (lam j))
          (MultiPartition.fiberPartition f j) : ℂ) := by
    dsimp only [invLabelingVal]; rw [mul_comm]; congr 1
    · rw [← Fintype.prod_equiv eOrd
        (fun i ↦ classCharacter (E (f.val i)) (orderedCycleClass π hc i))
        (fun O ↦ (E ((eAssign.symm f).val.val (orbitBase π.right O))).character
          (TauCeti.WreathProduct.cycleWord π (orbitBase π.right O))) fun i ↦ ?_]
      have hq : Quotient.mk'' (orbitBase π.right (eOrd i)) = eOrd i :=
        MulAction.orbitRel.Quotient.mem_orbit.mp (orbitBase_mem π.right (eOrd i))
      have hlbl : (eAssign.symm f).val.val (orbitBase π.right (eOrd i)) = f.val i := by
        change f.val (eOrd.symm (Quotient.mk'' (orbitBase π.right (eOrd i)))) = f.val i
        rw [hq, eOrd.symm_apply_apply]
      rw [hlbl, orderedCycleClass_def, ← hq, cycleClass_mk, classCharacter_mk, hq]
    · rw [spechtProdChar_def]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_eq_value]; congr 2
      apply Nat.Partition.ext
      rw [TauCeti.parts_partitionEquivConjClasses_symm_mk,
        MultiPartition.parts_fiberPartition (fun i ↦ hc.card_pos i) f j]
      refine sizedYoungPermMulEquiv_parts_eq lamSub π hc _ _ f (fun i x hxi ↦ ?_) j
      rw [(exists_perm_preimage_eq lamSub (eAssign.symm f).val.val
          (eAssign.symm f).val.property).choose_spec]
      change f.val (eOrd.symm (Quotient.mk'' x)) = f.val i
      rw [← cycleOrderingEquiv_apply_eq_mk hc hxi, eOrd.symm_apply_apply]
  simp_rw [hmatch_f]
  rw [← MultiPartition.sum_ribbonTableau_eq_sum_spechtCharValue lam t
    (fun i ↦ (c i).card) (fun i ↦ hc.card_pos i)
    (fun j i ↦ classCharacter (E j) (orderedCycleClass π hc i))]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [Finset.prod_mul_distrib, mul_comm]

/-- **Stembridge's Murnaghan–Nakayama rule** (unshifted `spechtKerberFDRep` form): for a finite
group `G`, `E : Fin r → FDRep ℂ G`, `lam : MultiPartition r`, and
`π : TauCeti.WreathProduct G (Fin (MultiPartition.size lam))` equipped with an ordered cycle
decomposition `hc : IsCycleOrdering π c`, `(spechtKerberFDRep E lam).character π` equals the
signed ribbon-tableau sum over
`{T : MultiPartition.RibbonTableau lam t // T.stepLen = fun i ↦ (c i).card}`. -/
theorem character_spechtKerberFDRep {G : Type*} [Group G] [Finite G] {r t : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : MultiPartition r)
    (π : TauCeti.WreathProduct G (Fin (MultiPartition.size lam)))
    {c : Fin t → Finset (Fin (MultiPartition.size lam))} (hc : IsCycleOrdering π c) :
    (spechtKerberFDRep E lam).character π =
      ∑ T : {T : MultiPartition.RibbonTableau lam t // T.stepLen = fun i ↦ (c i).card},
        (∏ i : Fin t, (-1 : ℂ) ^ T.val.stepHeight i) *
          ∏ i : Fin t, classCharacter (E (T.val.stepIndex i)) (orderedCycleClass π hc i) := by
  have hcongr_id (x : TauCeti.WreathProduct G (Fin (MultiPartition.size lam))) :
      (TauCeti.WreathProduct.congr (Equiv.refl (Fin (MultiPartition.size lam)))).toMonoidHom x =
        x := by
    dsimp only [MulEquiv.coe_toMonoidHom]; apply SemidirectProduct.ext
    · funext i; rw [TauCeti.WreathProduct.congr_left]; rfl
    · ext k; rw [TauCeti.WreathProduct.congr_right]; rfl
  rw [show (spechtKerberFDRep E lam).character π =
      (spechtKerberFDRepOfSize E (MultiPartition.size lam) ⟨lam, rfl⟩).character π by
    rw [spechtKerberFDRepOfSize_def, finCongr_refl, FDRep.character_actionRes, hcongr_id]]
  exact character_spechtKerberFDRepOfSize E lam rfl π hc

/-- Replacing component `j` of `lam : MultiPartition r` (of total size `n`) by a subdiagram `nu`
with `nu.card + m = (lam j).card` produces an `r`-multipartition of total size `n - m`. -/
theorem size_update_of_card_add {r n m : ℕ} {lam : MultiPartition r}
    (hlam : MultiPartition.size lam = n) {j : Fin r} {nu : YoungDiagram}
    (hcard : nu.card + m = (lam j).card) :
    MultiPartition.size (Function.update lam j nu) = n - m := by
  rw [MultiPartition.size_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  have hrest : ∑ k ∈ Finset.univ.erase j, (Function.update lam j nu k).card =
      ∑ k ∈ Finset.univ.erase j, (lam k).card :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hsum := hlam
  rw [MultiPartition.size_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
  rw [hrest]; omega

end Stembridge

end RepresentationTheory.WreathProduct

/-! ### Backward-compatibility shims -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.WreathProduct

/-- Compat shim for `RepresentationTheory.WreathProduct.classCharacter`. -/
noncomputable abbrev classCharacter {G : Type*} [Group G] (E : FDRep ℂ G)
    (γ : ConjClasses G) : ℂ :=
  RepresentationTheory.WreathProduct.classCharacter E γ

/-- Compat shim for `RepresentationTheory.WreathProduct.classCharacter_def`. -/
alias classCharacter_def := RepresentationTheory.WreathProduct.classCharacter_def

/-- Compat shim for `RepresentationTheory.WreathProduct.classCharacter_mk`. -/
alias classCharacter_mk := RepresentationTheory.WreathProduct.classCharacter_mk

/-- Compat shim for `RepresentationTheory.WreathProduct.classCharacter_mk_one`. -/
alias classCharacter_mk_one := RepresentationTheory.WreathProduct.classCharacter_mk_one

/-- Compat shim for
`RepresentationTheory.WreathProduct.character_homogeneousSpechtFDRep_of_isCycleOrdering`. -/
alias character_homogeneousSpechtFDRep_of_isCycleOrdering :=
  RepresentationTheory.WreathProduct.character_homogeneousSpechtFDRep_of_isCycleOrdering

/-- Compat shim for `RepresentationTheory.WreathProduct.character_spechtKerberFDRepOfSize`. -/
alias character_spechtKerberFDRepOfSize :=
  RepresentationTheory.WreathProduct.character_spechtKerberFDRepOfSize

/-- Compat shim for `RepresentationTheory.WreathProduct.character_spechtKerberFDRep`. -/
alias character_spechtKerberFDRep :=
  RepresentationTheory.WreathProduct.character_spechtKerberFDRep

/-- Compat shim for `RepresentationTheory.WreathProduct.size_update_of_card_add`. -/
alias size_update_of_card_add :=
  RepresentationTheory.WreathProduct.size_update_of_card_add

end TauCeti.WreathProduct
