module

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.RepresentationTheory.Quiver.McKayQuiver
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Connected

import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Character
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.IndexTwo
import TauCeti.RepresentationTheory.Induction.Mackey.Quaternion.Basic
import TauCeti.RepresentationTheory.SU2.TorusConjugacy

/-!
# Classical McKay Correspondence for Finite Subgroups of $\mathrm{SU}(2)$

Establishes the classical McKay correspondence relating finite subgroups of $\mathrm{SU}(2)$ and
their unit-quaternion models in `unitary ℍ[ℝ]` to the extended simply-laced Dynkin diagrams
$\widetilde{A}_{q-1}$, $\widetilde{D}_{q+2}$, $\widetilde{E}_6$, $\widetilde{E}_7$, and
$\widetilde{E}_8$ via the McKay matrix and McKay quiver of the natural two-dimensional
representation. All results are proved under standard Lean axioms.

## References

* José Luis Cisneros-Molina, Meral Tosun, *McKay quivers of small finite subgroups of
  $GL(2,\mathbb{C})$*, arXiv:2507.23171 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Quaternion Real
open Finset TauCeti Representation

namespace Matrix

/-- The central element `-1` in `Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
@[expose] def su2NegOne : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨-1, mem_specialUnitaryGroup_iff.mpr
    ⟨mem_unitaryGroup_iff.mpr (by simp), by simp [det_fin_two]⟩⟩

@[simp, grind =] theorem coe_su2NegOne : (su2NegOne : Matrix (Fin 2) (Fin 2) ℂ) = -1 := rfl
/-- `su2NegOne` is nontrivial in `Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
theorem su2NegOne_ne_one : su2NegOne ≠ 1 := fun h ↦ by
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0; norm_num [coe_su2NegOne] at h00
/-- Every `g : Matrix.specialUnitaryGroup (Fin 2) ℂ` with `g ^ 2 = 1` equals `1` or
`su2NegOne`. -/
theorem eq_one_or_eq_su2NegOne_of_sq_eq_one {g : specialUnitaryGroup (Fin 2) ℂ}
    (hsq : g ^ 2 = 1) : g = 1 ∨ g = su2NegOne := by
  obtain ⟨q, rfl⟩ := Quaternion.unitaryEquivSpecialUnitaryGroup.surjective g
  have h1 : q ^ 2 = 1 :=
    Quaternion.unitaryEquivSpecialUnitaryGroup.injective (by rw [map_pow, hsq, map_one])
  have hq : (q : ℍ[ℝ]) * (q : ℍ[ℝ]) = 1 := by
    simpa only [sq, Submonoid.coe_mul, OneMemClass.coe_one] using congrArg Subtype.val h1
  have hfac : ((q : ℍ[ℝ]) - 1) * ((q : ℍ[ℝ]) + 1) = 0 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, hq]; abel
  rcases mul_eq_zero.mp hfac with h1' | h2'
  · exact Or.inl (by rw [show q = 1 from Subtype.ext (sub_eq_zero.mp h1'), map_one])
  · exact Or.inr <| Subtype.ext <| by
      rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, eq_neg_of_add_eq_zero_left h2',
        map_neg, map_one, coe_su2NegOne]
/-- The natural two-dimensional representation of a subgroup `Γ` of `SU(2)` on `Fin 2 → ℂ`. -/
@[expose] def su2SubgroupNatRep (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) :
    Representation ℂ Γ (Fin 2 → ℂ) where
  toFun g := mulVecLin (g.val : Matrix (Fin 2) (Fin 2) ℂ)
  map_one' := by ext v i; simp [Module.End.one_eq_id]
  map_mul' g h := by ext v i; simp [Module.End.mul_eq_comp]
theorem su2SubgroupNatRep_def (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) :
    su2SubgroupNatRep Γ =
      { toFun := fun g ↦ mulVecLin (g.val : Matrix (Fin 2) (Fin 2) ℂ)
        map_one' := by ext v i; simp [Module.End.one_eq_id]
        map_mul' := fun g h ↦ by ext v i; simp [Module.End.mul_eq_comp] } := rfl
@[simp, grind =] theorem su2SubgroupNatRep_apply
    (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) (g : Γ) (v : Fin 2 → ℂ) :
    su2SubgroupNatRep Γ g v = (g.val : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := rfl
@[simp, grind =] theorem character_su2SubgroupNatRep
    (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) (g : Γ) :
    (su2SubgroupNatRep Γ).character g = trace (g.val : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Representation.character, su2SubgroupNatRep_def, MonoidHom.coe_mk, OneHom.coe_mk,
    trace_mulVecLin_eq]
/-- `su2SubgroupNatRep Γ` is faithful for every subgroup `Γ` of `SU(2)`. -/
theorem su2SubgroupNatRep_injective (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) :
    Function.Injective (su2SubgroupNatRep Γ) := fun _ _ hgh ↦ Subtype.ext <| Subtype.ext <|
  ext_of_mulVec_single fun j ↦ LinearMap.congr_fun hgh (Pi.single j 1)
/-- The character of `su2SubgroupNatRep Γ` is real-valued on all of `Γ`. -/
theorem conj_character_su2SubgroupNatRep
    (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) (g : Γ) :
    starRingEnd ℂ ((su2SubgroupNatRep Γ).character g) = (su2SubgroupNatRep Γ).character g :=
  character_su2SubgroupNatRep Γ g ▸ SU2.isSelfAdjoint_trace g.val
/-- For every finite subgroup `Γ` of `SU(2)`, its McKay quiver has a connected underlying
graph. -/
theorem connected_underlyingGraph_mcKayQuiver_su2SubgroupNatRep
    (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) [Finite Γ] :
    (TauCeti.Quiver.underlyingGraph (McKayQuiver (su2SubgroupNatRep Γ))).Connected :=
  (connected_underlyingGraph_mcKayQuiver_iff _).mpr (su2SubgroupNatRep_injective Γ)
/-- For every finite subgroup `Γ` of `SU(2)`, its McKay quiver is positively strongly
connected. -/
theorem isSStronglyConnected_mcKayQuiver_su2SubgroupNatRep
    (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) [Finite Γ] :
    Quiver.IsSStronglyConnected (McKayQuiver (su2SubgroupNatRep Γ)) :=
  (isSStronglyConnected_mcKayQuiver_iff _ (by simp)).mpr (su2SubgroupNatRep_injective Γ)
/-- For every finite subgroup `Γ` of `SU(2)`, its McKay matrix is symmetric. -/
theorem isSymm_mckayMatrix_su2SubgroupNatRep
    (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) [Finite Γ] :
    (su2SubgroupNatRep Γ).mckayMatrix.IsSymm :=
  isSymm_mckayMatrix_of_conj_char_eq _ (conj_character_su2SubgroupNatRep Γ)
/-- Whenever `su2NegOne ∈ Γ`, the McKay quiver of `su2SubgroupNatRep Γ` has no self-loops. -/
theorem mckayMultiplicity_su2SubgroupNatRep_self_of_neg_one_mem
    {Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)} (hneg : su2NegOne ∈ Γ)
    (χ : irreducibleCharacters ℂ Γ) : (su2SubgroupNatRep Γ).mckayMultiplicity χ χ = 0 :=
  mckayMultiplicity_self_eq_zero_of_mem_center_neg two_ne_zero (su2SubgroupNatRep Γ)
    (z := ⟨su2NegOne, hneg⟩)
    (Subgroup.mem_center_iff.mpr fun _ ↦ Subtype.ext <| Subtype.ext <| by simp [coe_su2NegOne])
    (fun _ ↦ by simp [coe_su2NegOne, neg_mulVec]) χ
/-- Every finite subgroup `Γ` of `SU(2)` of even order contains `su2NegOne`. -/
theorem su2NegOne_mem_of_even_card {Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)}
    [Finite Γ] (heven : Even (Nat.card Γ)) : su2NegOne ∈ Γ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Γ) 2 (even_iff_two_dvd.mp heven)
  rcases eq_one_or_eq_su2NegOne_of_sq_eq_one
    (congrArg Subtype.val (hz ▸ pow_orderOf_eq_one z)) with h1 | hneg
  · exfalso; have hz1 : z = 1 := Subtype.ext h1; rw [hz1, orderOf_one] at hz; omega
  · exact hneg ▸ z.property
/-- Every finite subgroup `Γ` of `SU(2)` of even order has a loopless McKay quiver. -/
theorem mckayMultiplicity_su2SubgroupNatRep_self_of_even_card
    {Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)} [Finite Γ]
    (heven : Even (Nat.card Γ)) (χ : irreducibleCharacters ℂ Γ) :
    (su2SubgroupNatRep Γ).mckayMultiplicity χ χ = 0 :=
  mckayMultiplicity_su2SubgroupNatRep_self_of_neg_one_mem (su2NegOne_mem_of_even_card heven) χ

/-! ### Shared Completeness and Extended Dynkin Graph Bridges -/

private lemma linearChar_mem_irr {G : Type*} [Group G] (φ : G →* ℂˣ) :
    (fun g : G ↦ ((φ g : ℂˣ) : ℂ)) ∈ irreducibleCharacters ℂ G :=
  (funext (FDRep.char_ofLinearCharacter φ)) ▸
    FDRep.character_mem_irreducibleCharacters (FDRep.ofLinearCharacter (k := ℂ) φ)
private lemma linearChar_mem_virt {G : Type*} [Group G] (φ : G →* ℂˣ) :
    (fun g : G ↦ ((φ g : ℂˣ) : ℂ)) ∈ virtualCharacters ℂ G :=
  (funext (FDRep.char_ofLinearCharacter φ)) ▸
    character_mem_virtualCharacters (FDRep.ofLinearCharacter (k := ℂ) φ)
private lemma charDeg_eq_of_one {G : Type*} [Group G] [Finite G]
    (χ : irreducibleCharacters ℂ G) {d : ℕ} (h1 : χ.val 1 = (d : ℂ)) :
    characterDegree ℂ ((finEquivIrreducibleCharacters ℂ G).symm χ) = d := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  have hone := irreducibleCharacter_one (k := ℂ) (G := G)
    ((finEquivIrreducibleCharacters ℂ G).symm χ)
  rw [← coe_finEquivIrreducibleCharacters_apply, Equiv.apply_symm_apply, h1] at hone
  exact Nat.cast_injective hone.symm
private lemma charDeg_eq_marks_of_one {G : Type*} [Group G] [Finite G]
    {t : AffineDynkinType} (e : Fin t.nodes ≃ irreducibleCharacters ℂ G)
    (i : Fin t.nodes) (h1 : (e i).val 1 = (t.marks i : ℂ)) :
    (characterDegree ℂ ((finEquivIrreducibleCharacters ℂ G).symm (e i)) : ℤ) = t.marks i := by
  have hnat : ((t.marks i).toNat : ℤ) = t.marks i := Int.toNat_of_nonneg (t.marks_pos i).le
  rw [charDeg_eq_of_one (e i) (by rw [h1, ← Int.cast_natCast (R := ℂ), hnat]), hnat]
private noncomputable def equivIrrOfDeg {G ι : Type*} [Group G] [Finite G] [Fintype ι]
    (c : ι → irreducibleCharacters ℂ G) (hc : Function.Injective c) (d : ι → ℕ)
    (hd : ∀ i, (c i).val 1 = (d i : ℂ)) (hsq : ∑ i : ι, d i ^ 2 = Nat.card G) :
    ι ≃ irreducibleCharacters ℂ G :=
  Equiv.ofBijective c ⟨hc, fun ψ ↦ by
    classical
    let _ : Invertible (Nat.card G : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
    let φ := finEquivIrreducibleCharacters ℂ G
    let emb : ι ↪ Fin (Nat.card (ConjClasses G)) :=
      ⟨fun i ↦ φ.symm (c i), φ.symm.injective.comp hc⟩
    have hsub : Finset.univ.map emb = Finset.univ := by
      by_contra hne; obtain ⟨k, hk⟩ : ∃ k, k ∉ Finset.univ.map emb := by
        by_contra! hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
      have hpos : 0 < characterDegree ℂ k ^ 2 := pow_pos (characterDegree_pos ℂ k) 2
      have hsum : ∑ x ∈ Finset.univ.map emb, characterDegree ℂ x ^ 2 = Nat.card G := by
        rw [Finset.sum_map]; exact (Finset.sum_congr rfl fun i _ ↦ by
          change characterDegree ℂ (φ.symm (c i)) ^ 2 = d i ^ 2
          rw [charDeg_eq_of_one (c i) (hd i)]).trans hsq
      have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ characterDegree ℂ x ^ 2)
        (Finset.subset_univ (insert k (Finset.univ.map emb)))
      rw [Finset.sum_insert hk, hsum, sum_characterDegree_sq_eq_card ℂ] at hle; omega
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp (hsub.symm ▸ Finset.mem_univ (φ.symm ψ))
    exact ⟨i, φ.symm.injective hi⟩⟩
private noncomputable def equivIrrOfVirtNormOne {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    (f : ι → G → ℂ) (d : ι → ℕ) (hvirt : ∀ i, f i ∈ virtualCharacters ℂ G)
    (hdeg : ∀ i, f i 1 = (d i : ℂ)) (hnorm : ∀ i, ∑ g : G, f i g * f i g⁻¹ = (Nat.card G : ℂ))
    (hinj : Function.Injective f) (hsq : ∑ i : ι, d i ^ 2 = Nat.card G) :
    ι ≃ irreducibleCharacters ℂ G :=
  equivIrrOfDeg (fun i ↦ ⟨f i, by
    let _ : Invertible (Nat.card G : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
    refine mem_irreducibleCharacters_of_characterPairing_self_eq_one
      (f := ⟨f i, virtualCharacters_le_classFunction (hvirt i)⟩) (hvirt i) ?_ (hdeg i)
    rw [ClassFunction.characterPairing_apply]
    change (Nat.card G : ℂ)⁻¹ * ∑ g : G, f i g * f i g⁻¹ = 1
    rw [hnorm i, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]⟩)
    (fun _ _ h ↦ hinj (congrArg Subtype.val h)) d hdeg hsq
private lemma mckayCartanOfAdj {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {t : AffineDynkinType} (ht : t.IsGraphical)
    {e : Fin t.nodes ≃ irreducibleCharacters ℂ G}
    (hsub : ρ.mckayMatrix.submatrix e e = t.graph.adjMatrix ℕ) :
    (ρ.mckayMatrix.submatrix e e).map Int.ofNat = (2 : ℤ) • 1 - t.cartanMatrix := by
  rw [hsub, AffineDynkinType.cartanMatrix_eq_graphCartanMatrix ht,
    SimpleGraph.graphCartanMatrix_eq_two_smul_one_sub_adjMatrix, sub_sub_cancel]
  ext u w; by_cases hadj : t.graph.Adj u w <;> simp [hadj]
private lemma mckayMult_eq_adj_of_cartan {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {t : AffineDynkinType} (ht : t.IsGraphical)
    {e : Fin t.nodes ≃ irreducibleCharacters ℂ G}
    (hC : (ρ.mckayMatrix.submatrix e e).map Int.ofNat = (2 : ℤ) • 1 - t.cartanMatrix)
    (i j : Fin t.nodes) : ρ.mckayMultiplicity (e i) (e j) = t.graph.adjMatrix ℕ i j := by
  have hent := congrFun (congrFun hC i) j
  rw [AffineDynkinType.cartanMatrix_eq_graphCartanMatrix ht,
    SimpleGraph.graphCartanMatrix_eq_two_smul_one_sub_adjMatrix, sub_sub_cancel] at hent
  simp only [map_apply, submatrix_apply, mckayMatrix_apply, Int.ofNat_eq_natCast,
    SimpleGraph.adjMatrix_apply] at hent ⊢
  by_cases hadj : t.graph.Adj i j <;> simp only [hadj, ↓reduceIte] at hent ⊢ <;>
    exact_mod_cast hent
private noncomputable def quiverEquivOfCartan {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) {t : AffineDynkinType} (ht : t.IsGraphical)
    (e : Fin t.nodes ≃ irreducibleCharacters ℂ G)
    (hC : (ρ.mckayMatrix.submatrix e e).map Int.ofNat = (2 : ℤ) • 1 - t.cartanMatrix) :
    Quiver.Equiv (McKayQuiver ρ) (DoubledQuiver t.graph) :=
  McKayQuiver.quiverEquivOfEquiv ρ ((DoubledQuiver.vertexEquiv t.graph).symm.trans e) fun u v ↦ by
    have hu := (DoubledQuiver.vertexEquiv_symm_apply t.graph u).symm
    have hv := (DoubledQuiver.vertexEquiv_symm_apply t.graph v).symm
    refine (Fintype.equivFin (u ⟶ v)).trans (finCongr ?_)
    rw [hu, hv, DoubledQuiver.card_hom_eq_adjMatrix, Equiv.trans_apply, ← hu, Equiv.trans_apply,
      ← hv]; exact (mckayMult_eq_adj_of_cartan ht hC _ _).symm

/-! ### Type $\widetilde{A}_{q-1}$: Finite Cyclic Subgroups of $\mathrm{SU}(2)$ -/

section CyclicTypeA

private noncomputable def cyclicGen (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) [IsCyclic Γ] :
    Γ := (IsCyclic.exists_generator (α := Γ)).choose
private lemma mem_zpowers_cyclicGen (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) [IsCyclic Γ]
    (x : Γ) : x ∈ Subgroup.zpowers (cyclicGen Γ) :=
  (IsCyclic.exists_generator (α := Γ)).choose_spec x
private noncomputable def cyclicRoot (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) [IsCyclic Γ] :
    Circle := (SU2.exists_isConj_torusHom (cyclicGen Γ).val).choose
private lemma orderOf_cyclicRoot (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ))
    [IsCyclic Γ] : orderOf (cyclicRoot Γ : ℂ) = Nat.card Γ := by
  obtain ⟨u, hu⟩ := isConj_iff.mp (SU2.exists_isConj_torusHom (cyclicGen Γ).val).choose_spec
  rw [show (cyclicRoot Γ : ℂ) = (Units.coeHom ℂ).comp Circle.toUnits (cyclicRoot Γ) from rfl,
    orderOf_injective ((Units.coeHom ℂ).comp Circle.toUnits) (Units.val_injective.comp
      fun _ _ h ↦ Subtype.ext (by simpa [Circle.toUnits_apply] using congrArg Units.val h)) _,
    ← orderOf_injective SU2.torusHom SU2.torusHom_injective (cyclicRoot Γ),
    ← show (MulAut.conj u).toMonoidHom (cyclicGen Γ).val = SU2.torusHom (cyclicRoot Γ) from hu,
    orderOf_injective (MulAut.conj u).toMonoidHom (MulAut.conj u).injective _,
    ← Subgroup.coe_subtype, orderOf_injective Γ.subtype Subtype.val_injective (cyclicGen Γ),
    ← Nat.card_zpowers, (Subgroup.eq_top_iff' _).mpr (mem_zpowers_cyclicGen Γ), Subgroup.card_top]
private lemma cyclicRoot_pow_card (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ))
    [IsCyclic Γ] (k : ℕ) : (Circle.toUnits (cyclicRoot Γ) ^ k) ^ Nat.card Γ = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; apply Units.ext
  change (((cyclicRoot Γ : ℂ) ^ Nat.card Γ) ^ k) = 1
  rw [← orderOf_cyclicRoot Γ, pow_orderOf_eq_one, one_pow]
private noncomputable def cyclicCharHom (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ))
    [Finite Γ] [IsCyclic Γ] (k : ℕ) : Γ →* ℂˣ :=
  (zmodMulEquivOfGenerator (mem_zpowers_cyclicGen Γ) rfl).symm.zmodCoordChar
    (cyclicRoot_pow_card Γ k)
private lemma cyclicCharHom_pow (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ))
    [Finite Γ] [IsCyclic Γ] (k m : ℕ) :
    ((cyclicCharHom Γ k ((cyclicGen Γ) ^ m) : ℂˣ) : ℂ) = ((cyclicRoot Γ : ℂ) ^ m) ^ k := by
  have : NeZero (Nat.card Γ) := ⟨Nat.card_pos.ne'⟩
  have hsymm : (zmodMulEquivOfGenerator (mem_zpowers_cyclicGen Γ) rfl).symm ((cyclicGen Γ) ^ m) =
      Multiplicative.ofAdd (m : ZMod (Nat.card Γ)) := by
    simpa using zmodMulEquivOfGenerator_symm_apply_zpow (mem_zpowers_cyclicGen Γ) rfl (m : ℤ)
  rw [cyclicCharHom, MulEquiv.zmodCoordChar_apply, hsymm, toAdd_ofAdd, ZMod.val_natCast,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  have hmod := pow_mod_orderOf (cyclicRoot Γ : ℂ) m; rw [orderOf_cyclicRoot] at hmod
  change (((cyclicRoot Γ : ℂ) ^ k) ^ (m % Nat.card Γ)) = _
  rw [← pow_mul, mul_comm k (m % Nat.card Γ), pow_mul, hmod]

/-- Explicit bijection `Fin (AffineDynkinType.A (Nat.card Γ - 1)).nodes ≃
TauCeti.irreducibleCharacters ℂ Γ` for finite cyclic `Γ ≤ SU(2)` (`2 ≤ Nat.card Γ`). -/
noncomputable def cyclicMcKayCharEquiv (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ))
    [Finite Γ] [IsCyclic Γ] (hq : 2 ≤ Nat.card Γ) :
    Fin (AffineDynkinType.A (Nat.card Γ - 1)).nodes ≃ irreducibleCharacters ℂ Γ :=
  equivIrrOfDeg
    (fun i ↦ ⟨fun g ↦ ((cyclicCharHom Γ i.val g : ℂˣ) : ℂ), linearChar_mem_irr _⟩)
    (fun i j hij ↦ by
      have hev : ((cyclicCharHom Γ i.val ((cyclicGen Γ) ^ 1) : ℂˣ) : ℂ) =
          ((cyclicCharHom Γ j.val ((cyclicGen Γ) ^ 1) : ℂˣ) : ℂ) := by
        rw [pow_one]; exact congrFun (congrArg Subtype.val hij) (cyclicGen Γ)
      rw [cyclicCharHom_pow, cyclicCharHom_pow, pow_one] at hev
      have hn : (AffineDynkinType.A (Nat.card Γ - 1)).nodes = Nat.card Γ := by
        rw [AffineDynkinType.nodes_A]; omega
      exact Fin.ext (pow_injOn_Iio_orderOf
        ((orderOf_cyclicRoot Γ).symm ▸ lt_of_lt_of_eq i.isLt hn)
        ((orderOf_cyclicRoot Γ).symm ▸ lt_of_lt_of_eq j.isLt hn) hev))
    (fun _ ↦ 1) (fun _ ↦ by simp)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, AffineDynkinType.nodes_A,
      smul_eq_mul]; omega)

/-- Under `cyclicMcKayCharEquiv`, the affine node maps to the trivial character. -/
theorem cyclicMcKayCharEquiv_affineNode (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ))
    [Finite Γ] [IsCyclic Γ] (hq : 2 ≤ Nat.card Γ) :
    cyclicMcKayCharEquiv Γ hq (AffineDynkinType.A (Nat.card Γ - 1)).affineNode =
      trivialIrreducibleCharacter ℂ Γ := by
  ext g; rw [AffineDynkinType.affineNode_A, coe_trivialIrreducibleCharacter, Pi.one_apply]
  change ((cyclicCharHom Γ 0 g : ℂˣ) : ℂ) = 1
  simp [cyclicCharHom, MulEquiv.zmodCoordChar_apply]

/-- Character values at `1` under `cyclicMcKayCharEquiv` match the marks of `Ã_{q-1}`. -/
theorem cyclicMcKayCharEquiv_one (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ))
    [Finite Γ] [IsCyclic Γ] (hq : 2 ≤ Nat.card Γ)
    (i : Fin (AffineDynkinType.A (Nat.card Γ - 1)).nodes) :
    (cyclicMcKayCharEquiv Γ hq i).val 1 = ((AffineDynkinType.A (Nat.card Γ - 1)).marks i : ℂ) := by
  rw [AffineDynkinType.marks_A_apply, Int.cast_one]
  exact show ((cyclicCharHom Γ i.val 1 : ℂˣ) : ℂ) = 1 from by simp

/-- The character degrees under `cyclicMcKayCharEquiv` match the marks of `Ã_{q-1}`. -/
theorem characterDegree_cyclicMcKayCharEquiv (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ))
    [Finite Γ] [IsCyclic Γ] (hq : 2 ≤ Nat.card Γ)
    (i : Fin (AffineDynkinType.A (Nat.card Γ - 1)).nodes) :
    (characterDegree ℂ ((finEquivIrreducibleCharacters ℂ Γ).symm
        (cyclicMcKayCharEquiv Γ hq i)) : ℤ) =
      (AffineDynkinType.A (Nat.card Γ - 1)).marks i :=
  charDeg_eq_marks_of_one _ i (cyclicMcKayCharEquiv_one Γ hq i)

private lemma cartanMatrix_A_of_eq_one {n : ℕ} (hn : n = 1)
    (i j : Fin (AffineDynkinType.A n).nodes) :
    (AffineDynkinType.A n).cartanMatrix i j = if i = j then 2 else -2 := by
  subst hn; exact AffineDynkinType.cartanMatrix_A_one_apply i j

/-- **Type $\widetilde{A}_{q-1}$ McKay–Cartan matrix identity** for finite cyclic `Γ ≤ SU(2)`. -/
theorem mckayMatrix_su2SubgroupNatRep_cyclic (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ))
    [Finite Γ] [IsCyclic Γ] (hq : 2 ≤ Nat.card Γ) :
    ((su2SubgroupNatRep Γ).mckayMatrix.submatrix
        (cyclicMcKayCharEquiv Γ hq) (cyclicMcKayCharEquiv Γ hq)).map Int.ofNat =
      (2 : ℤ) • 1 - (AffineDynkinType.A (Nat.card Γ - 1)).cartanMatrix := by
  have : NeZero (Nat.card Γ) := ⟨by omega⟩
  have hnodes : (AffineDynkinType.A (Nat.card Γ - 1)).nodes = Nat.card Γ := by
    rw [AffineDynkinType.nodes_A]; omega
  let succIdx (i : Fin (AffineDynkinType.A (Nat.card Γ - 1)).nodes) :
      Fin (AffineDynkinType.A (Nat.card Γ - 1)).nodes :=
    ⟨(i.val + 1) % Nat.card Γ, lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hnodes.symm⟩
  let predIdx (i : Fin (AffineDynkinType.A (Nat.card Γ - 1)).nodes) :
      Fin (AffineDynkinType.A (Nat.card Γ - 1)).nodes :=
    ⟨(i.val + Nat.card Γ - 1) % Nat.card Γ, lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hnodes.symm⟩
  let M : Matrix _ _ ℕ := Matrix.of fun i j ↦
    (if j = succIdx i then 1 else 0) + (if j = predIdx i then 1 else 0)
  have hsub : (su2SubgroupNatRep Γ).mckayMatrix.submatrix
      (cyclicMcKayCharEquiv Γ hq) (cyclicMcKayCharEquiv Γ hq) = M := by
    refine mckayMatrix_submatrix_eq_of_char_mul_eq_sum _ _ M fun i g ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (cyclicGen Γ) ^ m = g := by
      let eZ := zmodMulEquivOfGenerator (mem_zpowers_cyclicGen Γ) rfl
      refine ⟨(Multiplicative.toAdd (eZ.symm g)).val, ?_⟩
      have hz := zmodMulEquivOfGenerator_apply_ofAdd_intCast (mem_zpowers_cyclicGen Γ) rfl
        (Multiplicative.toAdd (eZ.symm g)).val
      rw [zpow_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd] at hz
      exact hz.symm.trans (eZ.apply_symm_apply g)
    obtain ⟨u, hu⟩ := isConj_iff.mp (SU2.exists_isConj_torusHom (cyclicGen Γ).val).choose_spec
    have hconj : IsConj ((cyclicGen Γ) ^ m).val (SU2.torusHom (cyclicRoot Γ ^ m)) :=
      isConj_iff.mpr ⟨u, by dsimp only [cyclicRoot]; rw [Subgroup.coe_pow, map_pow, ← hu]
                            exact map_pow (MulAut.conj u) _ m⟩
    set w : ℂ := (cyclicRoot Γ : ℂ) ^ m; have hw : w ≠ 0 := pow_ne_zero m (Circle.coe_ne_zero _)
    have hζq : w ^ Nat.card Γ = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← orderOf_cyclicRoot Γ, pow_orderOf_eq_one, one_pow]
    have hpow_mod (n : ℕ) : w ^ (n % Nat.card Γ) = w ^ n := by
      conv_rhs => rw [← Nat.mod_add_div n (Nat.card Γ), pow_add, pow_mul, hζq, one_pow, mul_one]
    have heval (k) : (cyclicMcKayCharEquiv Γ hq k).val ((cyclicGen Γ) ^ m) = w ^ k.val :=
      cyclicCharHom_pow Γ k.val m
    have hpred : w ^ (predIdx i).val = w⁻¹ * w ^ i.val := by
      rw [hpow_mod]; apply mul_left_cancel₀ hw
      rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul, ← pow_succ',
        show i.val + Nat.card Γ - 1 + 1 = i.val + Nat.card Γ by omega, pow_add, hζq, mul_one]
    have hsum_ite (k) : ∑ x, ((if x = k then (1 : ℕ) else 0 : ℕ) : ℂ) *
        (cyclicMcKayCharEquiv Γ hq x).val ((cyclicGen Γ) ^ m) = w ^ k.val := by
      rw [Finset.sum_eq_single k (fun _ _ hne ↦ by rw [ite_eq_right hne, Nat.cast_zero, zero_mul])
        (fun h ↦ (h (Finset.mem_univ k)).elim), ite_eq_left rfl, Nat.cast_one, one_mul, heval]
    simp only [M, of_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [hsum_ite (succIdx i), hsum_ite (predIdx i), character_su2SubgroupNatRep,
      SU2.trace_eq_of_isConj hconj, SU2.coe_torusHom, SU2.trace_torusMatrix, Circle.coe_pow,
      heval, (hpow_mod _).trans (pow_succ' w i.val), hpred]; ring
  rw [hsub]; ext i j; simp only [M, map_apply, of_apply, Int.ofNat_eq_natCast,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hi := lt_of_lt_of_eq i.isLt hnodes; have hj := lt_of_lt_of_eq j.isLt hnodes
  rcases eq_or_lt_of_le hq with hq2 | hq3
  · rw [cartanMatrix_A_of_eq_one (by omega) i j]; simp only [Fin.ext_iff, succIdx, predIdx, ← hq2]
    rcases (by omega : i.val = 0 ∨ i.val = 1) with hi' | hi' <;>
      rcases (by omega : j.val = 0 ∨ j.val = 1) with hj' | hj' <;> simp [hi', hj']
  · have hadj_iff := AffineDynkinType.graph_A_adj (n := Nat.card Γ - 1) (by omega) i j
    rw [AffineDynkinType.cartanMatrix_apply (by rw [AffineDynkinType.isGraphical_A]; omega) i j]
    simp only [Fin.ext_iff, succIdx, predIdx]
    have hs_eq : (i.val + 1) % Nat.card Γ = if i.val + 1 = Nat.card Γ then 0 else i.val + 1 := by
      split_ifs with h <;> [rw [h, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)]
    have hp_eq : (i.val + Nat.card Γ - 1) % Nat.card Γ =
        if i.val = 0 then Nat.card Γ - 1 else i.val - 1 := by
      split_ifs with h <;> [rw [h, zero_add];
        rw [show i.val + Nat.card Γ - 1 = i.val - 1 + Nat.card Γ by omega, Nat.add_mod_right]] <;>
        exact Nat.mod_eq_of_lt (by omega)
    rw [hs_eq, hp_eq]; split_ifs <;> (rw [hadj_iff] at *; omega)

/-- Every finite cyclic subgroup `Γ` of `SU(2)` with `2 ≤ Nat.card Γ` has a loopless McKay
quiver. -/
theorem mckayMultiplicity_su2SubgroupNatRep_self_of_isCyclic
    {Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)} [Finite Γ] [IsCyclic Γ]
    (hq : 2 ≤ Nat.card Γ) (χ : irreducibleCharacters ℂ Γ) :
    (su2SubgroupNatRep Γ).mckayMultiplicity χ χ = 0 := by
  let e := cyclicMcKayCharEquiv Γ hq; let i := e.symm χ; rw [← e.apply_symm_apply χ]
  have hent := congrFun (congrFun (mckayMatrix_su2SubgroupNatRep_cyclic Γ hq) i) i
  rw [map_apply, submatrix_apply, mckayMatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, ite_eq_left rfl, smul_eq_mul, mul_one,
    AffineDynkinType.cartanMatrix_apply_same, sub_self, Int.ofNat_eq_natCast] at hent
  exact_mod_cast hent

/-- The unique order-`2` central subgroup `Subgroup.closure {su2NegOne}` of `SU(2)`. -/
@[expose] def su2OrderTwoSubgroup : Subgroup (specialUnitaryGroup (Fin 2) ℂ) :=
  Subgroup.closure {su2NegOne}

/-- `su2OrderTwoSubgroup` is cyclic. -/
instance instIsCyclicSU2OrderTwoSubgroup : IsCyclic su2OrderTwoSubgroup := by
  rw [su2OrderTwoSubgroup, ← Subgroup.zpowers_eq_closure]; infer_instance

/-- `su2OrderTwoSubgroup` has order `2`. -/
theorem natCard_su2OrderTwoSubgroup : Nat.card su2OrderTwoSubgroup = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [su2OrderTwoSubgroup, ← Subgroup.zpowers_eq_closure, Nat.card_zpowers,
    orderOf_eq_prime (p := 2) (Subtype.ext (by simp [pow_two, coe_su2NegOne])) su2NegOne_ne_one]

/-- `su2OrderTwoSubgroup` is finite. -/
instance instFiniteSU2OrderTwoSubgroup : Finite su2OrderTwoSubgroup :=
  Nat.finite_of_card_ne_zero (by rw [natCard_su2OrderTwoSubgroup]; decide)

/-- For any subgroup `Γ ≤ SU(2)` of order `2` (`Ã_1`), off-diagonal McKay multiplicities equal
`2`. -/
theorem mckayMultiplicity_su2SubgroupNatRep_eq_two_of_card_eq_two
    {Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)} [Finite Γ] [IsCyclic Γ]
    (hq : Nat.card Γ = 2) {χ ψ : irreducibleCharacters ℂ Γ} (hne : χ ≠ ψ) :
    (su2SubgroupNatRep Γ).mckayMultiplicity χ ψ = 2 := by
  let e := cyclicMcKayCharEquiv Γ (by omega)
  have hne' : e.symm χ ≠ e.symm ψ := fun h ↦ hne (e.symm.injective h)
  have hent := congrFun (congrFun (mckayMatrix_su2SubgroupNatRep_cyclic Γ (by omega)) (e.symm χ))
    (e.symm ψ)
  rw [map_apply, submatrix_apply, mckayMatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, ite_eq_right hne', smul_eq_mul, mul_zero,
    cartanMatrix_A_of_eq_one (by omega), ite_eq_right hne', zero_sub, neg_neg,
    Int.ofNat_eq_natCast] at hent
  simpa only [Equiv.apply_symm_apply] using (by exact_mod_cast hent :
    (su2SubgroupNatRep Γ).mckayMultiplicity (e (e.symm χ)) (e (e.symm ψ)) = 2)

/-- On `su2OrderTwoSubgroup`, off-diagonal McKay multiplicities equal `2 ∉ ({0, 1} : Set ℕ)`. -/
theorem mckayMultiplicity_su2OrderTwoSubgroup_notMem_zero_one :
    ∃ χ ψ : irreducibleCharacters ℂ su2OrderTwoSubgroup, χ ≠ ψ ∧
      (su2SubgroupNatRep su2OrderTwoSubgroup).mckayMultiplicity χ ψ = 2 ∧
      (su2SubgroupNatRep su2OrderTwoSubgroup).mckayMultiplicity χ ψ ∉ ({0, 1} : Set ℕ) := by
  let e := cyclicMcKayCharEquiv su2OrderTwoSubgroup (by rw [natCard_su2OrderTwoSubgroup])
  let i0 : Fin (AffineDynkinType.A (Nat.card su2OrderTwoSubgroup - 1)).nodes := ⟨0, by simp⟩
  let i1 : Fin (AffineDynkinType.A (Nat.card su2OrderTwoSubgroup - 1)).nodes :=
    ⟨1, by rw [AffineDynkinType.nodes_A, natCard_su2OrderTwoSubgroup]; decide⟩
  have hne : e i0 ≠ e i1 := fun h ↦ absurd (congrArg Fin.val (e.injective h)) (by decide)
  have hm := mckayMultiplicity_su2SubgroupNatRep_eq_two_of_card_eq_two natCard_su2OrderTwoSubgroup
    hne; exact ⟨e i0, e i1, hne, hm, by rw [hm]; simp⟩

/-- For finite cyclic `Γ ≤ SU(2)` with `3 ≤ Nat.card Γ`, every McKay multiplicity is in `{0, 1}`. -/
theorem mckayMultiplicity_su2SubgroupNatRep_mem_zero_one_of_three_le
    {Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ)} [Finite Γ] [IsCyclic Γ]
    (hq : 3 ≤ Nat.card Γ) (χ ψ : irreducibleCharacters ℂ Γ) :
    (su2SubgroupNatRep Γ).mckayMultiplicity χ ψ ∈ ({0, 1} : Set ℕ) := by
  let e := cyclicMcKayCharEquiv Γ (by omega)
  have hm := mckayMult_eq_adj_of_cartan (by rw [AffineDynkinType.isGraphical_A]; omega)
    (mckayMatrix_su2SubgroupNatRep_cyclic Γ (by omega)) (e.symm χ) (e.symm ψ)
  rw [e.apply_symm_apply, e.apply_symm_apply, SimpleGraph.adjMatrix_apply] at hm
  rw [hm]; split_ifs <;> simp

/-- **Type $\widetilde{A}_{q-1}$ McKay quiver equivalence** for cyclic `Γ ≤ SU(2)` (`3 ≤ |Γ|`). -/
noncomputable def cyclicMcKayQuiverEquiv (Γ : Subgroup (specialUnitaryGroup (Fin 2) ℂ))
    [Finite Γ] [IsCyclic Γ] (hq : 3 ≤ Nat.card Γ) :
    Quiver.Equiv (McKayQuiver (su2SubgroupNatRep Γ))
      (DoubledQuiver (AffineDynkinType.A (Nat.card Γ - 1)).graph) :=
  quiverEquivOfCartan (su2SubgroupNatRep Γ) (by rw [AffineDynkinType.isGraphical_A]; omega)
    (cyclicMcKayCharEquiv Γ (by omega)) (mckayMatrix_su2SubgroupNatRep_cyclic Γ (by omega))

end CyclicTypeA
end Matrix

namespace Quaternion

/-- The natural two-dimensional complex representation of a subgroup `Γ : Subgroup (unitary ℍ[ℝ])`
on `Fin 2 → ℂ` via `Quaternion.toComplexMatrix`. -/
@[expose] noncomputable def unitaryQuatNatRep (Γ : Subgroup (unitary ℍ[ℝ])) :
    Representation ℂ Γ (Fin 2 → ℂ) where
  toFun g := Matrix.mulVecLin (toComplexMatrix (g.val : ℍ[ℝ]))
  map_one' := by ext v i; simp [Module.End.one_eq_id]
  map_mul' g h := by ext v i; simp [Module.End.mul_eq_comp]

theorem unitaryQuatNatRep_def (Γ : Subgroup (unitary ℍ[ℝ])) :
    unitaryQuatNatRep Γ =
      { toFun := fun g ↦ Matrix.mulVecLin (toComplexMatrix (g.val : ℍ[ℝ]))
        map_one' := by ext v i; simp [Module.End.one_eq_id]
        map_mul' := fun g h ↦ by ext v i; simp [Module.End.mul_eq_comp] } := rfl
@[simp, grind =] theorem unitaryQuatNatRep_apply (Γ : Subgroup (unitary ℍ[ℝ])) (g : Γ)
    (v : Fin 2 → ℂ) : unitaryQuatNatRep Γ g v = toComplexMatrix (g.val : ℍ[ℝ]) *ᵥ v := rfl
@[simp, grind =] theorem character_unitaryQuatNatRep (Γ : Subgroup (unitary ℍ[ℝ])) (g : Γ) :
    (unitaryQuatNatRep Γ).character g = ((2 * (g.val : ℍ[ℝ]).re : ℝ) : ℂ) := by
  rw [Representation.character, unitaryQuatNatRep_def, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.trace_mulVecLin_eq, trace_toComplexMatrix]
/-- `unitaryQuatNatRep Γ` is faithful for every subgroup `Γ` of `unitary ℍ[ℝ]`. -/
theorem unitaryQuatNatRep_injective (Γ : Subgroup (unitary ℍ[ℝ])) :
    Function.Injective (unitaryQuatNatRep Γ) := fun _ _ hgh ↦ Subtype.ext <| Subtype.ext <|
  toComplexMatrix_injective <| Matrix.ext_of_mulVec_single fun j ↦
    LinearMap.congr_fun hgh (Pi.single j 1)
/-- The character of `unitaryQuatNatRep Γ` is real-valued on all of `Γ`. -/
theorem conj_character_unitaryQuatNatRep (Γ : Subgroup (unitary ℍ[ℝ])) (g : Γ) :
    starRingEnd ℂ ((unitaryQuatNatRep Γ).character g) = (unitaryQuatNatRep Γ).character g := by
  rw [character_unitaryQuatNatRep, Complex.conj_ofReal]
/-- For every finite subgroup `Γ` of `unitary ℍ[ℝ]`, its McKay quiver has a connected underlying
graph. -/
theorem connected_underlyingGraph_mcKayQuiver_unitaryQuatNatRep
    (Γ : Subgroup (unitary ℍ[ℝ])) [Finite Γ] :
    (TauCeti.Quiver.underlyingGraph (McKayQuiver (unitaryQuatNatRep Γ))).Connected :=
  (connected_underlyingGraph_mcKayQuiver_iff _).mpr (unitaryQuatNatRep_injective Γ)
/-- For every finite subgroup `Γ` of `unitary ℍ[ℝ]`, its McKay quiver is positively strongly
connected. -/
theorem isSStronglyConnected_mcKayQuiver_unitaryQuatNatRep
    (Γ : Subgroup (unitary ℍ[ℝ])) [Finite Γ] :
    Quiver.IsSStronglyConnected (McKayQuiver (unitaryQuatNatRep Γ)) :=
  (isSStronglyConnected_mcKayQuiver_iff _ (by simp)).mpr (unitaryQuatNatRep_injective Γ)
/-- For every finite subgroup `Γ` of `unitary ℍ[ℝ]`, its McKay matrix is symmetric. -/
theorem isSymm_mckayMatrix_unitaryQuatNatRep (Γ : Subgroup (unitary ℍ[ℝ])) [Finite Γ] :
    (unitaryQuatNatRep Γ).mckayMatrix.IsSymm :=
  isSymm_mckayMatrix_of_conj_char_eq _ (conj_character_unitaryQuatNatRep Γ)
/-- Whenever `(-1 : unitary ℍ[ℝ]) ∈ Γ`, the McKay quiver of `unitaryQuatNatRep Γ` has no
self-loops. -/
theorem mckayMultiplicity_unitaryQuatNatRep_self_of_neg_one_mem
    {Γ : Subgroup (unitary ℍ[ℝ])} (hneg : (-1 : unitary ℍ[ℝ]) ∈ Γ)
    (χ : irreducibleCharacters ℂ Γ) : (unitaryQuatNatRep Γ).mckayMultiplicity χ χ = 0 :=
  mckayMultiplicity_self_eq_zero_of_mem_center_neg two_ne_zero (unitaryQuatNatRep Γ)
    (z := ⟨-1, hneg⟩)
    (Subgroup.mem_center_iff.mpr fun _ ↦ Subtype.ext <| Subtype.ext <| by simp [Unitary.coe_neg])
    (fun _ ↦ by simp [Unitary.coe_neg, Matrix.neg_mulVec]) χ
/-- Canonical group isomorphism from `Γ : Subgroup (unitary ℍ[ℝ])` onto its image in `SU(2)`. -/
@[expose] noncomputable def unitarySubgroupMapSU2Equiv (Γ : Subgroup (unitary ℍ[ℝ])) :
    Γ ≃* Γ.map unitaryEquivSpecialUnitaryGroup.toMonoidHom :=
  Subgroup.equivMapOfInjective Γ unitaryEquivSpecialUnitaryGroup.toMonoidHom
    unitaryEquivSpecialUnitaryGroup.injective
/-- Canonical McKay quiver equivalence between `unitaryQuatNatRep Γ` and `su2SubgroupNatRep`
of its image in `SU(2)`. -/
noncomputable def unitaryQuatNatRepMcKayQuiverEquivSU2 (Γ : Subgroup (unitary ℍ[ℝ])) [Finite Γ] :
    Quiver.Equiv (McKayQuiver (unitaryQuatNatRep Γ))
      (McKayQuiver
        (Matrix.su2SubgroupNatRep (Γ.map unitaryEquivSpecialUnitaryGroup.toMonoidHom))) := by
  have : Finite (Γ.map unitaryEquivSpecialUnitaryGroup.toMonoidHom) :=
    Finite.of_equiv Γ (unitarySubgroupMapSU2Equiv Γ).toEquiv
  have heq : unitaryQuatNatRep Γ =
      (Matrix.su2SubgroupNatRep (Γ.map unitaryEquivSpecialUnitaryGroup.toMonoidHom)).comp
        (unitarySubgroupMapSU2Equiv Γ).toMonoidHom :=
    MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦
      congrArg (· *ᵥ v) (coe_unitaryEquivSpecialUnitaryGroup_apply g.val).symm
  exact heq ▸ McKayQuiver.quiverEquivCompMulEquiv _ (unitarySubgroupMapSU2Equiv Γ)

/-! ### Type $\widetilde{D}_{q+2}$: Binary Dihedral Subgroups $D^*_{4q}$ ($q \ge 2$) -/

section BinaryDihedralTypeD

private lemma neg_one_pow_zmod_add (q : ℕ) [NeZero q] (i j : ZMod (2 * q)) :
    (-1 : ℂ) ^ (i + j).val = (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val := by
  have : NeZero (2 * q) := NeZero.mul; rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) (2 * q), pow_add, pow_mul, pow_mul,
    neg_one_sq, one_pow, one_pow, mul_one]
private lemma neg_one_pow_zmod_sub (q : ℕ) [NeZero q] (i j : ZMod (2 * q)) :
    (-1 : ℂ) ^ (i - j).val = (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val := by
  have h := neg_one_pow_zmod_add q (i - j) j; rw [sub_add_cancel] at h
  apply mul_right_cancel₀ (pow_ne_zero j.val (by norm_num : (-1 : ℂ) ≠ 0))
  rw [← h, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
private noncomputable def quatGroupOneDimHom (q : ℕ) [NeZero q] (s ε : Bool) :
    QuaternionGroup q →* ℂˣ where
  toFun g := let sgn : ℂ := if ε then -1 else 1; match g, s with
    | .a _, false => Units.mk0 1 one_ne_zero
    | .a i, true => Units.mk0 ((-1 : ℂ) ^ i.val) (by simp)
    | .xa _, false => Units.mk0 sgn (by cases ε <;> simp [sgn])
    | .xa i, true =>
      Units.mk0 (sgn * Complex.I ^ q * (-1 : ℂ) ^ i.val) (by cases ε <;> simp [sgn])
  map_one' := by rw [QuaternionGroup.one_def]; cases s <;> ext <;> simp
  map_mul' g h := by
    have : NeZero (2 * q) := NeZero.mul; have := NeZero.pos q
    have hqval : (q : ZMod (2 * q)).val = q := ZMod.val_natCast_of_lt (by omega)
    have hI2q : Complex.I ^ q * Complex.I ^ q = (-1 : ℂ) ^ q := by
      rw [← pow_add, ← two_mul, pow_mul, Complex.I_sq]
    have hsgn : (if ε then (-1 : ℂ) else 1) * (if ε then (-1 : ℂ) else 1) = 1 := by
      cases ε <;> norm_num
    ext; rcases g with i | i <;> rcases h with j | j <;> cases s <;>
      simp only [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
        QuaternionGroup.xa_mul_xa, Units.val_mul, Units.val_mk0, neg_one_pow_zmod_add,
        neg_one_pow_zmod_sub, hqval] <;> try ring1
    · exact hsgn.symm
    · linear_combination -((-1 : ℂ) ^ q * (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val) * hsgn -
        ((if ε then (-1 : ℂ) else 1) ^ 2 * (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val) * hI2q
private lemma quatRotRoot_pow (q m : ℕ) [NeZero q] :
    (Circle.toUnits (ZMod.toCircle (1 : ZMod (2 * q))) ^ m) ^ (2 * q) = 1 := by
  have : NeZero (2 * q) := NeZero.mul; rw [← pow_mul, mul_comm m, pow_mul]; apply Units.ext
  change (((ZMod.toCircle (1 : ZMod (2 * q)) : ℂ) ^ (2 * q)) ^ m) = 1
  rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one, Circle.coe_one, one_pow]
private noncomputable def quatGroupTwoDimFDRep (q m : ℕ) [NeZero q] :
    FDRep ℂ (QuaternionGroup q) :=
  indFDRep (FDRep.ofLinearCharacter (quaternionRotationChar (quatRotRoot_pow q m)))
private lemma simple_quatGroupTwoDimFDRep {q m : ℕ} [NeZero q] (hm1 : 1 ≤ m) (hm2 : m ≤ q - 1) :
    CategoryTheory.Simple (quatGroupTwoDimFDRep q m) := by
  have : NeZero (2 * q) := NeZero.mul
  refine (simple_indFDRep_ofLinearCharacter_quaternionRotations_iff _).mpr
    ⟨⟨.a 1, a_mem_quaternionRotations 1⟩, fun hsq ↦ ?_⟩
  rw [quaternionRotationChar_a, ZMod.val_one'' (by omega), pow_one, ← pow_mul] at hsq
  have hcz : (ZMod.toCircle (1 : ZMod (2 * q))) ^ (m * 2) = 1 := Subtype.ext <| by
    simpa [Circle.coe_pow, Circle.toUnits_apply] using congrArg Units.val hsq
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one] at hcz
  have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (m * 2) (2 * q)).mp
    (ZMod.injective_toCircle (hcz.trans (AddChar.map_zero_eq_one _).symm))); omega
private lemma char_quatGroupTwoDimFDRep_a (q m : ℕ) [NeZero q] (i : ZMod (2 * q)) :
    (quatGroupTwoDimFDRep q m).character (.a i) =
      (ZMod.toCircle i : ℂ) ^ m + (ZMod.toCircle (-i) : ℂ) ^ m := by
  have : NeZero (2 * q) := NeZero.mul
  rw [quatGroupTwoDimFDRep,
    character_indFDRep_ofLinearCharacter_eq_add_inv_of_mem_of_conj_eq_inv
      (index_quaternionRotations q) (xa_notMem_quaternionRotations 0)
      (fun _ hx ↦ conj_eq_inv_of_notMem_quaternionRotations (xa_notMem_quaternionRotations 0) hx)
      _ (a_mem_quaternionRotations i),
    quaternionRotationChar_a, Units.val_inv_eq_inv_val]
  have hi : (((Circle.toUnits (ZMod.toCircle (1 : ZMod (2 * q))) ^ m) ^ i.val : ℂˣ) : ℂ) =
      (ZMod.toCircle i : ℂ) ^ m := by
    rw [← pow_mul, mul_comm m, pow_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    change (((ZMod.toCircle (1 : ZMod (2 * q)) : ℂ) ^ i.val) ^ m) = _
    rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val]
  rw [hi, AddChar.map_neg_eq_inv, Circle.coe_inv, inv_pow]
private lemma char_quatGroupTwoDimFDRep_xa (q m : ℕ) [NeZero q] (i : ZMod (2 * q)) :
    (quatGroupTwoDimFDRep q m).character (.xa i) = 0 :=
  character_indFDRep_eq_zero_of_notMem_of_index_two (index_quaternionRotations q) _
    (xa_notMem_quaternionRotations i)
private noncomputable def dihedralChar (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (v : Fin (AffineDynkinType.D (q + 2)).nodes) : irreducibleCharacters ℂ (QuaternionGroup q) :=
  let mk1 s ε : irreducibleCharacters ℂ (QuaternionGroup q) :=
    ⟨fun g ↦ (quatGroupOneDimHom q s ε g : ℂ), Matrix.linearChar_mem_irr _⟩
  if hv0 : v.val = 0 then mk1 false false
  else if hv1 : v.val ≤ q - 1 then
    ⟨(quatGroupTwoDimFDRep q v.val).character,
      have := simple_quatGroupTwoDimFDRep (q := q) (m := v.val) (by omega) hv1
      FDRep.character_mem_irreducibleCharacters _⟩
  else if v.val = q then mk1 true false
  else if v.val = q + 1 then mk1 false true else mk1 true true
private lemma dihedralChar_a (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (v : Fin (AffineDynkinType.D (q + 2)).nodes) (i : ZMod (2 * q)) :
    (dihedralChar q hq v).val (.a i) =
      if v.val = 0 then 1
      else if v.val ≤ q - 1 then (ZMod.toCircle i : ℂ) ^ v.val + (ZMod.toCircle (-i) : ℂ) ^ v.val
      else if v.val = q then (-1 : ℂ) ^ i.val
      else if v.val = q + 1 then 1 else (-1 : ℂ) ^ i.val := by
  dsimp only [dihedralChar]; split_ifs <;>
    first | exact char_quatGroupTwoDimFDRep_a q v.val i | simp [quatGroupOneDimHom]
private lemma dihedralChar_xa (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (v : Fin (AffineDynkinType.D (q + 2)).nodes) (i : ZMod (2 * q)) :
    (dihedralChar q hq v).val (.xa i) =
      if v.val = 0 then 1
      else if v.val ≤ q - 1 then 0
      else if v.val = q then Complex.I ^ q * (-1 : ℂ) ^ i.val
      else if v.val = q + 1 then -1 else -Complex.I ^ q * (-1 : ℂ) ^ i.val := by
  dsimp only [dihedralChar]; split_ifs <;>
    first | exact char_quatGroupTwoDimFDRep_xa q v.val i | simp [quatGroupOneDimHom]
private lemma dihedralChar_injective (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    Function.Injective (dihedralChar q hq) := by
  have : NeZero (2 * q) := NeZero.mul; intro u w huw; apply Fin.ext
  have h1 := congrFun (congrArg Subtype.val huw) (.a 0)
  have ha1 := congrFun (congrArg Subtype.val huw) (.a 1)
  have hxa0 := congrFun (congrArg Subtype.val huw) (.xa 0)
  rw [dihedralChar_a, dihedralChar_a] at h1 ha1; rw [dihedralChar_xa, dihedralChar_xa] at hxa0
  have hu_lt := lt_of_lt_of_eq u.isLt (AffineDynkinType.nodes_D (q + 2))
  have hw_lt := lt_of_lt_of_eq w.isLt (AffineDynkinType.nodes_D (q + 2))
  have hval1 : ((1 : ZMod (2 * q)).val) = 1 := ZMod.val_one'' (by omega)
  have hIq : Complex.I ^ q ≠ 0 := pow_ne_zero q Complex.I_ne_zero
  split_ifs at h1 ha1 hxa0
  all_goals simp only [ZMod.val_zero, pow_zero, mul_one, neg_zero, AddChar.map_zero_eq_one,
      Circle.coe_one, one_pow, hval1, pow_one] at h1 ha1 hxa0
  all_goals try omega
  all_goals try norm_num at h1
  all_goals try norm_num at ha1
  all_goals try norm_num at hxa0
  · set z : Circle := ZMod.toCircle (1 : ZMod (2 * q))
    have htr_eq : (SU2.torusMatrix (z ^ u.val)).trace = (SU2.torusMatrix (z ^ w.val)).trace := by
      rw [SU2.trace_torusMatrix, SU2.trace_torusMatrix, Circle.coe_pow, Circle.coe_pow,
        ← inv_pow, ← inv_pow, ← Circle.coe_inv, ← AddChar.map_neg_eq_inv]; exact ha1
    have hord : orderOf z = 2 * q := by
      rw [← orderOf_injective SU2.torusHom SU2.torusHom_injective z,
        ← SU2.binaryDihedralRotation_def, SU2.orderOf_binaryDihedralRotation]
    rcases SU2.eq_or_eq_inv_of_trace_torusMatrix_eq htr_eq with heq | heq
    · refine pow_injOn_Iio_orderOf ?_ ?_ heq <;> exact hord ▸ by rw [Set.mem_Iio]; omega
    · exfalso; have hpow : z ^ (u.val + w.val) = 1 := by rw [pow_add, heq, inv_mul_cancel]
      have hle := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow); omega
  · exact absurd (by linear_combination hxa0 / 2) hIq
  · exact absurd (by linear_combination -hxa0 / 2) hIq

/-- Explicit bijection `Fin (AffineDynkinType.D (q + 2)).nodes ≃
TauCeti.irreducibleCharacters ℂ (binaryDihedralUnitarySubgroup q)` for `2 ≤ q`. -/
noncomputable def binaryDihedralMcKayCharEquiv (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    Fin (AffineDynkinType.D (q + 2)).nodes ≃
      irreducibleCharacters ℂ (binaryDihedralUnitarySubgroup q) :=
  (Matrix.equivIrrOfDeg (dihedralChar q hq) (dihedralChar_injective q hq)
    (fun v ↦ if 1 ≤ v.val ∧ v.val ≤ q - 1 then 2 else 1)
    (fun v ↦ by rw [QuaternionGroup.one_def, dihedralChar_a]; split_ifs <;>
      first | omega | (simp; norm_num) | simp)
    (by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
      have hcard : (Finset.univ.filter
          fun v : Fin (q + 3) ↦ 1 ≤ v.val ∧ v.val ≤ q - 1).card = q - 1 := by
        rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩,
          show (Finset.univ.filter fun v : Fin (q + 3) ↦ 1 ≤ v.val ∧ v.val ≤ q - 1).map
            ⟨Fin.val, Fin.val_injective⟩ = Finset.Icc 1 (q - 1) from Finset.ext fun k ↦ by
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coeFn_mk, Finset.mem_Icc]
              exact ⟨fun ⟨_, hv, hvk⟩ ↦ hvk ▸ hv, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩,
          Nat.card_Icc]; omega
      trans ∑ v : Fin (q + 3), (1 + if 1 ≤ v.val ∧ v.val ≤ q - 1 then (3 : ℕ) else 0)
      · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> norm_num
      · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          hcard, smul_eq_mul]; omega)).trans
    (irreducibleCharactersCompMulEquiv ℂ (binaryDihedralUnitaryEquiv q).symm)
private lemma coe_binaryDihedralMcKayCharEquiv (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (v : Fin (AffineDynkinType.D (q + 2)).nodes) (g : binaryDihedralUnitarySubgroup q) :
    (binaryDihedralMcKayCharEquiv q hq v).val g =
      (dihedralChar q hq v).val ((binaryDihedralUnitaryEquiv q).symm g) :=
  coe_irreducibleCharactersCompMulEquiv_apply (binaryDihedralUnitaryEquiv q).symm _ g

/-- Under `binaryDihedralMcKayCharEquiv`, the affine node maps to the trivial character. -/
theorem binaryDihedralMcKayCharEquiv_affineNode (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    binaryDihedralMcKayCharEquiv q hq (AffineDynkinType.D (q + 2)).affineNode =
      trivialIrreducibleCharacter ℂ (binaryDihedralUnitarySubgroup q) := by
  ext g; rw [coe_binaryDihedralMcKayCharEquiv, AffineDynkinType.affineNode_D,
    coe_trivialIrreducibleCharacter, Pi.one_apply]
  cases (binaryDihedralUnitaryEquiv q).symm g with
  | a _ => rw [dihedralChar_a]; simp | xa _ => rw [dihedralChar_xa]; simp
/-- Character values at `1` under `binaryDihedralMcKayCharEquiv` match the marks of `D̃_{q+2}`. -/
theorem binaryDihedralMcKayCharEquiv_one (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (v : Fin (AffineDynkinType.D (q + 2)).nodes) :
    (binaryDihedralMcKayCharEquiv q hq v).val 1 = ((AffineDynkinType.D (q + 2)).marks v : ℂ) := by
  rw [coe_binaryDihedralMcKayCharEquiv, map_one, QuaternionGroup.one_def, dihedralChar_a,
    AffineDynkinType.marks_D_apply, show q + 2 - 3 = q - 1 by omega]
  split_ifs <;> first | omega | (simp; norm_num) | simp
/-- The character degrees under `binaryDihedralMcKayCharEquiv` match the marks of `D̃_{q+2}`. -/
theorem characterDegree_binaryDihedralMcKayCharEquiv (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (v : Fin (AffineDynkinType.D (q + 2)).nodes) :
    (characterDegree ℂ ((finEquivIrreducibleCharacters ℂ (binaryDihedralUnitarySubgroup q)).symm
        (binaryDihedralMcKayCharEquiv q hq v)) : ℤ) =
      (AffineDynkinType.D (q + 2)).marks v :=
  Matrix.charDeg_eq_marks_of_one _ v (binaryDihedralMcKayCharEquiv_one q hq v)
private abbrev dMk (q k : ℕ) (hk : k < q + 3) : Fin (AffineDynkinType.D (q + 2)).nodes :=
  ⟨k, lt_of_lt_of_eq hk (AffineDynkinType.nodes_D (q + 2)).symm⟩
private def dProj (q : ℕ) (w : Fin (AffineDynkinType.D (q + 2)).nodes) : ℕ :=
  if w.val = q + 1 then 0 else if w.val = q + 2 then q else w.val
private def dSum (q : ℕ) (f : Fin (AffineDynkinType.D (q + 2)).nodes → ℂ) (k : ℕ) : ℂ :=
  ∑ w, if dProj q w = k then f w else 0
private lemma dProj_le (q : ℕ) (w : Fin (AffineDynkinType.D (q + 2)).nodes) : dProj q w ≤ q := by
  have := lt_of_lt_of_eq w.isLt (AffineDynkinType.nodes_D (q + 2))
  simp only [dProj]; split_ifs <;> omega
private lemma dSum_eq (q : ℕ) (hq : 2 ≤ q) (f : Fin (AffineDynkinType.D (q + 2)).nodes → ℂ)
    {k : ℕ} (hk : k ≤ q) : dSum q f k =
      if k = 0 then f (dMk q 0 (by omega)) + f (dMk q (q + 1) (by omega))
      else if k = q then f (dMk q q (by omega)) + f (dMk q (q + 2) (by omega))
      else f (dMk q k (by omega)) := by
  have hpair (a b : Fin (AffineDynkinType.D (q + 2)).nodes) (hab : a.val ≠ b.val)
      (hiff : ∀ w, dProj q w = k ↔ w = a ∨ w = b) : dSum q f k = f a + f b := by
    rw [dSum, Finset.sum_congr rfl fun w _ ↦ if_congr (hiff w) rfl rfl,
      ← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset _)) (fun w _ hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact ite_eq_right (not_or.mpr hw)),
      Finset.sum_pair (mt (congrArg Fin.val) hab), ite_eq_left (Or.inl rfl),
      ite_eq_left (Or.inr rfl)]
  have hnodes := AffineDynkinType.nodes_D (q + 2)
  split_ifs with hk0 hkq
  · exact hpair (dMk q 0 (by omega)) (dMk q (q + 1) (by omega)) (by dsimp [dMk]; omega) fun w ↦ by
      have := w.isLt; simp only [dProj, Fin.ext_iff, dMk, hk0]; split_ifs <;> omega
  · exact hpair (dMk q q (by omega)) (dMk q (q + 2) (by omega)) (by dsimp [dMk]; omega) fun w ↦ by
      have := w.isLt; simp only [dProj, Fin.ext_iff, dMk, hkq]; split_ifs <;> omega
  · rw [dSum, Finset.sum_eq_single (dMk q k (by omega)) (fun w _ hne ↦ ite_eq_right fun heq ↦
      hne <| Fin.ext <| by have := w.isLt; simp only [dProj] at heq; dsimp only [dMk]
                           split_ifs at heq <;> omega) (fun h ↦ (h (Finset.mem_univ _)).elim),
      ite_eq_left]; simp only [dProj]; split_ifs <;> omega
private lemma adj_D_iff_dProj (q : ℕ) (hq : 2 ≤ q)
    (u w : Fin (AffineDynkinType.D (q + 2)).nodes) :
    (AffineDynkinType.D (q + 2)).graph.Adj u w ↔
      dProj q u + 1 = dProj q w ∨ dProj q w + 1 = dProj q u := by
  have hd (v : Fin (AffineDynkinType.D (q + 2)).nodes) :
      (v.val = q + 1 ∧ dProj q v = 0) ∨ (v.val = q + 2 ∧ dProj q v = q) ∨
        (v.val ≤ q ∧ dProj q v = v.val) := by
    have hv := lt_of_lt_of_eq v.isLt (AffineDynkinType.nodes_D (q + 2))
    simp only [dProj]; split_ifs <;> omega
  have hu : u.val < q + 3 := lt_of_lt_of_eq u.isLt (AffineDynkinType.nodes_D (q + 2))
  have hw : w.val < q + 3 := lt_of_lt_of_eq w.isLt (AffineDynkinType.nodes_D (q + 2))
  have hadj : (AffineDynkinType.D (q + 2)).graph.Adj u w ↔ _ :=
    AffineDynkinType.graph_D_adj (n := q + 2) (by omega)
      (i := ⟨u.val, hu⟩) (j := ⟨w.val, hw⟩)
  rw [hadj]
  simp only [show q + 2 - 2 = q by omega, show q + 2 - 1 = q + 1 by omega,
    show q + 2 - 3 = q - 1 by omega]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      simp only [dProj] <;> split_ifs <;> omega
  · intro h
    rcases hd u with ⟨hu1, hud⟩ | ⟨hu2, hud⟩ | ⟨huq, hud⟩ <;>
      rcases hd w with ⟨hw1, hwd⟩ | ⟨hw2, hwd⟩ | ⟨hwq, hwd⟩ <;>
      simp only [hud, hwd] at h <;> rcases h with h | h <;> omega
private lemma sum_adj_D (q : ℕ) (hq : 2 ≤ q) (u : Fin (AffineDynkinType.D (q + 2)).nodes)
    (f : Fin (AffineDynkinType.D (q + 2)).nodes → ℂ) :
    ∑ w, ((AffineDynkinType.D (q + 2)).graph.adjMatrix ℕ u w : ℂ) * f w =
      if dProj q u = 0 then dSum q f 1 else if dProj q u = q then dSum q f (q - 1)
      else dSum q f (dProj q u - 1) + dSum q f (dProj q u + 1) := by
  have hpu_le := dProj_le q u
  trans ∑ w, if (AffineDynkinType.D (q + 2)).graph.Adj u w then f w else 0
  · exact Finset.sum_congr rfl fun w _ ↦ by
      rw [SimpleGraph.adjMatrix_apply]
      by_cases h : (AffineDynkinType.D (q + 2)).graph.Adj u w <;> simp [h]
  split_ifs with h0 hq'
  · exact Finset.sum_congr rfl fun w _ ↦ if_congr (by rw [adj_D_iff_dProj q hq, h0]; omega) rfl rfl
  · exact Finset.sum_congr rfl fun w _ ↦
      if_congr (by have := dProj_le q w; rw [adj_D_iff_dProj q hq, hq']; omega) rfl rfl
  · rw [dSum, dSum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by
      simp only [adj_D_iff_dProj q hq]; split_ifs <;> first | omega | ring

/-- **Type $\widetilde{D}_{q+2}$ McKay–Cartan matrix identity** on
`binaryDihedralUnitarySubgroup q` ($q \ge 2$). -/
theorem mckayMatrix_binaryDihedralUnitarySubgroup (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ((unitaryQuatNatRep (binaryDihedralUnitarySubgroup q)).mckayMatrix.submatrix
        (binaryDihedralMcKayCharEquiv q hq) (binaryDihedralMcKayCharEquiv q hq)).map Int.ofNat =
      (2 : ℤ) • 1 - (AffineDynkinType.D (q + 2)).cartanMatrix := by
  refine Matrix.mckayCartanOfAdj (AffineDynkinType.isGraphical_D _)
    (mckayMatrix_submatrix_eq_of_char_mul_eq_sum _ _ _ fun u g ↦ ?_)
  obtain ⟨x, rfl⟩ := (binaryDihedralUnitaryEquiv q).surjective g
  have hnat : (unitaryQuatNatRep (binaryDihedralUnitarySubgroup q)).character
      (binaryDihedralUnitaryEquiv q x) = (quatGroupTwoDimFDRep q 1).character x := by
    rw [character_unitaryQuatNatRep, ← trace_toComplexMatrix,
      ← coe_unitaryEquivSpecialUnitaryGroup_apply, coe_binaryDihedralUnitaryEquiv_apply]
    cases x with
    | a i => rw [SU2.binaryDihedralHom_a, SU2.coe_torusHom, SU2.trace_torusMatrix,
        char_quatGroupTwoDimFDRep_a, pow_one, pow_one, AddChar.map_neg_eq_inv, Circle.coe_inv]
    | xa i =>
      rw [SU2.binaryDihedralHom_xa, Submonoid.coe_mul, SU2.coe_weylElement_inv, SU2.coe_torusHom,
        char_quatGroupTwoDimFDRep_xa]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        SU2.torusMatrix_apply_zero_one, SU2.torusMatrix_apply_one_zero]
  simp_rw [hnat, coe_binaryDihedralMcKayCharEquiv, MulEquiv.symm_apply_apply]
  rw [sum_adj_D q hq u]; have hu := lt_of_lt_of_eq u.isLt (AffineDynkinType.nodes_D (q + 2))
  cases x with
  | xa i =>
    have hS0 {k : ℕ} (hk : k ≤ q) : dSum q (fun w ↦ (dihedralChar q hq w).val (.xa i)) k = 0 := by
      rw [dSum_eq q hq _ hk]
      split_ifs <;> simp only [dihedralChar_xa, dMk] <;>
        split_ifs <;> first | contradiction | omega | ring1
    have hle := dProj_le q u; rw [char_quatGroupTwoDimFDRep_xa, zero_mul]
    split_ifs
    · rw [hS0 (by omega)]
    · rw [hS0 (by omega)]
    · rw [hS0 (by omega), hS0 (by omega), add_zero]
  | a i =>
    set z : ℂ := (ZMod.toCircle i : ℂ); have hz0 : z ≠ 0 := Circle.coe_ne_zero _
    have hzi : (ZMod.toCircle (-i) : ℂ) = z⁻¹ := by rw [AddChar.map_neg_eq_inv, Circle.coe_inv]
    have hzq : z ^ q = (-1 : ℂ) ^ i.val := by
      have : NeZero (2 * q) := NeZero.mul
      rw [show (ZMod.toCircle i : ℂ) ^ q = ((ZMod.toCircle (q • i) : Circle) : ℂ) by
          rw [AddChar.map_nsmul_eq_pow, Circle.coe_pow],
        show q • i = i.val • (q : ZMod (2 * q)) by
          simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]; rw [mul_comm (q : ZMod (2 * q)) i],
        AddChar.map_nsmul_eq_pow, Circle.coe_pow, ZMod.coe_toCircle_natCast_self q]
    have hzq_inv : (z⁻¹) ^ q = z ^ q := mul_left_cancel₀ (pow_ne_zero q hz0) <| by
      rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow, ← pow_add, ← two_mul, mul_comm, pow_mul, hzq,
        ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hST {k : ℕ} (hk : k ≤ q) :
        dSum q (fun w ↦ (dihedralChar q hq w).val (.a i)) k = z ^ k + (z⁻¹) ^ k := by
      rw [dSum_eq q hq _ hk]; split_ifs with hk0 hkq
      · rw [dihedralChar_a, dihedralChar_a, hk0]; dsimp only [dMk]
        split_ifs <;> first | contradiction | omega | ring1
      · rw [dihedralChar_a, dihedralChar_a, hkq]; dsimp only [dMk]
        split_ifs <;> first | contradiction | omega | rw [← hzq, hzq_inv]
      · rw [dihedralChar_a, hzi]; dsimp only [dMk]; split_ifs <;> first | omega | rfl
    have hmul_sub (m : ℕ) (hm : 1 ≤ m) :
        z * (z⁻¹) ^ m = (z⁻¹) ^ (m - 1) ∧ z⁻¹ * z ^ m = z ^ (m - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact ⟨by rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz0, one_mul, Nat.add_sub_cancel],
        by rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz0, one_mul, Nat.add_sub_cancel]⟩
    rw [char_quatGroupTwoDimFDRep_a, pow_one, pow_one, hzi]
    have hdu : (dProj q u = 0 → u.val = 0 ∨ u.val = q + 1) ∧
        (dProj q u = q → u.val = q ∨ u.val = q + 2) ∧
        (dProj q u ≠ 0 → dProj q u ≠ q → 1 ≤ u.val ∧ u.val ≤ q - 1 ∧ dProj q u = u.val) := by
      simp only [dProj]; split_ifs <;> refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> omega
    split_ifs with h0 hq'
    · rw [dihedralChar_a, hzi, hST (by omega)]; have := hdu.1 h0
      split_ifs <;> first | omega | (simp; rfl)
    · rw [dihedralChar_a, hzi, hST (by omega)]; have := hdu.2.1 hq'
      have ⟨h1, h2⟩ := hmul_sub q (by omega)
      split_ifs <;> first | omega | (rw [← hzq, add_mul, h2, ← hzq_inv, h1]; ring1)
    · have hpu := hdu.2.2 h0 hq'; have ⟨h1, h2⟩ := hmul_sub u.val hpu.1
      rw [dihedralChar_a, hzi, hpu.2.2, hST (by omega), hST (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
      linear_combination (pow_succ' z u.val).symm + (pow_succ' (z⁻¹) u.val).symm + h1 + h2

/-- **Type $\widetilde{D}_{q+2}$ McKay quiver equivalence** on
`binaryDihedralUnitarySubgroup q` ($q \ge 2$). -/
noncomputable def binaryDihedralMcKayQuiverEquiv (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    Quiver.Equiv (McKayQuiver (unitaryQuatNatRep (binaryDihedralUnitarySubgroup q)))
      (DoubledQuiver (AffineDynkinType.D (q + 2)).graph) :=
  Matrix.quiverEquivOfCartan (unitaryQuatNatRep (binaryDihedralUnitarySubgroup q))
    (AffineDynkinType.isGraphical_D (q + 2)) (binaryDihedralMcKayCharEquiv q hq)
    (mckayMatrix_binaryDihedralUnitarySubgroup q hq)

end BinaryDihedralTypeD

/-! ### Types $\widetilde{E}_6$, $\widetilde{E}_7$, and $\widetilde{E}_8$ -/

section ExceptionalTypesE678

private lemma not_of_sum_ite_eq_zero {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (h : ∑ x : ι, (if P x then (1 : ℕ) else 0) = 0) (x : ι) : ¬ P x := fun hPx ↦ by
  have hle := Finset.single_le_sum (f := fun y ↦ if P y then (1 : ℕ) else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x); rw [ite_eq_left hPx, h] at hle; omega
private noncomputable def chebU : ℕ → ℝ → ℂ
  | 0, _ => 1 | 1, x => ((2 * x : ℝ) : ℂ)
  | n + 2, x => ((2 * x : ℝ) : ℂ) * chebU (n + 1) x - chebU n x
private lemma chebU_mul (n : ℕ) (x : ℝ) :
    ((2 * x : ℝ) : ℂ) * chebU (n + 1) x = chebU (n + 2) x + chebU n x := by
  simp only [chebU]; ring
private lemma chebU_one (d : ℕ) : chebU d 1 = (d + 1 : ℂ) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [chebU] | one => simp [chebU]; norm_num
  | more n ih0 ih1 => rw [chebU, ih0, ih1]; push_cast; ring
private lemma chebU_neg (d : ℕ) (x : ℝ) : chebU d (-x) = (-1 : ℂ) ^ d * chebU d x := by
  induction d using Nat.twoStepInduction with
  | zero => simp [chebU] | one => simp [chebU]
  | more n ih0 ih1 =>
    rw [chebU, ih0, ih1, chebU]; push_cast; rw [pow_succ _ (n + 1), pow_succ _ n]; ring
private lemma chebU_neg_one (d : ℕ) : chebU d (-1) = (-1 : ℂ) ^ d * (d + 1 : ℂ) := by
  rw [chebU_neg, chebU_one]
private lemma chebU_eval_zero_half :
    (chebU 0 0 = 1 ∧ chebU 1 0 = 0 ∧ chebU 2 0 = -1 ∧ chebU 3 0 = 0 ∧ chebU 4 0 = 1 ∧
      chebU 5 0 = 0 ∧ chebU 6 0 = -1 ∧ chebU 7 0 = 0 ∧ chebU 8 0 = 1 ∧ chebU 9 0 = 0) ∧
    (chebU 0 (1 / 2) = 1 ∧ chebU 1 (1 / 2) = 1 ∧ chebU 2 (1 / 2) = 0 ∧ chebU 3 (1 / 2) = -1 ∧
      chebU 4 (1 / 2) = -1 ∧ chebU 5 (1 / 2) = 0 ∧ chebU 6 (1 / 2) = 1 ∧ chebU 7 (1 / 2) = 1 ∧
      chebU 8 (1 / 2) = 0 ∧ chebU 9 (1 / 2) = -1) ∧
    (chebU 0 (-1 / 2) = 1 ∧ chebU 1 (-1 / 2) = -1 ∧ chebU 2 (-1 / 2) = 0 ∧ chebU 3 (-1 / 2) = 1 ∧
      chebU 4 (-1 / 2) = -1 ∧ chebU 5 (-1 / 2) = 0 ∧ chebU 6 (-1 / 2) = 1 ∧
      chebU 7 (-1 / 2) = -1 ∧ chebU 8 (-1 / 2) = 0 ∧ chebU 9 (-1 / 2) = 1) := by
  simp only [chebU]; push_cast; norm_num
private lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
private lemma sqrt5_sq : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
private lemma chebU_sqrt2_half : let sc : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    chebU 0 (Real.sqrt 2 / 2) = 1 ∧ chebU 1 (Real.sqrt 2 / 2) = sc ∧
      chebU 2 (Real.sqrt 2 / 2) = 1 ∧ chebU 3 (Real.sqrt 2 / 2) = 0 ∧
      chebU 4 (Real.sqrt 2 / 2) = -1 ∧ chebU 5 (Real.sqrt 2 / 2) = -sc := by
  have h1 : chebU 1 (Real.sqrt 2 / 2) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    simp only [chebU]; push_cast; ring
  have h2 : chebU 2 (Real.sqrt 2 / 2) = 1 := by
    rw [chebU, h1, chebU]; push_cast; linear_combination sqrt2_sq
  have h3 : chebU 3 (Real.sqrt 2 / 2) = 0 := by rw [chebU, h2, h1]; push_cast; ring
  have h4 : chebU 4 (Real.sqrt 2 / 2) = -1 := by rw [chebU, h3, h2]; ring
  exact ⟨rfl, h1, h2, h3, h4, by rw [chebU, h4, h3]; push_cast; ring⟩
private lemma chebU_mem_virt (Γ : Subgroup (unitary ℍ[ℝ])) (d : ℕ) :
    (fun g : Γ ↦ chebU d (g.val : ℍ[ℝ]).re) ∈ virtualCharacters ℂ Γ := by
  have h1 : (fun g : Γ ↦ chebU 1 (g.val : ℍ[ℝ]).re) ∈ virtualCharacters ℂ Γ :=
    (funext fun g ↦ (character_unitaryQuatNatRep Γ g).symm) ▸
      character_mem_virtualCharacters (FDRep.of (unitaryQuatNatRep Γ))
  induction d using Nat.twoStepInduction with
  | zero => exact one_mem_virtualCharacters | one => exact h1
  | more n ih0 ih1 => exact AddSubgroup.sub_mem _ (mul_mem_virtualCharacters h1 ih1) ih0
private lemma chebU_of_gold {r : ℝ} {c : ℂ} (h1 : chebU 1 r = c) (hc : c ^ 2 = c + 1) :
    chebU 0 r = 1 ∧ chebU 1 r = c ∧ chebU 2 r = c ∧ chebU 3 r = 1 ∧ chebU 4 r = 0 ∧
      chebU 5 r = -1 ∧ chebU 6 r = -c ∧ chebU 7 r = -c ∧ chebU 8 r = -1 ∧ chebU 9 r = 0 := by
  have hr : ((2 * r : ℝ) : ℂ) = c := h1
  have hadd (n) : chebU (n + 2) r = c * chebU (n + 1) r - chebU n r := by rw [← hr]; rfl
  have h2 : chebU 2 r = c := by rw [hadd 0, h1, show chebU 0 r = 1 from rfl]; linear_combination hc
  have h3 : chebU 3 r = 1 := by rw [hadd 1, h1, h2]; linear_combination hc
  have h4 : chebU 4 r = 0 := by rw [hadd 2, h3, h2]; ring
  have h5 : chebU 5 r = -1 := by rw [hadd 3, h4, h3, mul_zero, zero_sub]
  have h6 : chebU 6 r = -c := by rw [hadd 4, h5, h4]; ring
  have h7 : chebU 7 r = -c := by rw [hadd 5, h6, h5]; linear_combination -hc
  have h8 : chebU 8 r = -1 := by rw [hadd 6, h7, h6]; linear_combination -hc
  exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, by rw [hadd 7, h8, h7]; ring⟩
private lemma adjMatrix_sum_eq_nbrs {t : AffineDynkinType} {n : ℕ} (hn : t.nodes = n)
    (nbrs : Fin n → List (Fin n)) (hnodup : ∀ u, (nbrs u).Nodup)
    (hadj : ∀ u w : Fin n, t.graph.Adj (u.cast hn.symm) (w.cast hn.symm) ↔ w ∈ nbrs u)
    (u : Fin n) (f : Fin t.nodes → ℂ) :
    ∑ w : Fin t.nodes, ((t.graph.adjMatrix ℕ (u.cast hn.symm) w : ℕ) : ℂ) * f w =
      ((nbrs u).map (fun k ↦ f (k.cast hn.symm))).sum := by
  rw [← Equiv.sum_comp (finCongr hn.symm),
    ← Finset.sum_subset (Finset.subset_univ (nbrs u).toFinset) fun w _ hw ↦ by
      simp [SimpleGraph.adjMatrix_apply, hadj u w, List.mem_toFinset.not.mp hw],
    ← List.sum_toFinset _ (hnodup u)]
  exact Finset.sum_congr rfl fun w hw ↦ by
    simp [SimpleGraph.adjMatrix_apply, (hadj u w).mpr (List.mem_toFinset.mp hw)]
private noncomputable def omegaThree : ℂ := (ZMod.toCircle (1 : ZMod 3) : ℂ)
private lemma omegaThree_cube : omegaThree ^ 3 = 1 := by
  dsimp only [omegaThree]
  rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, show (3 : ℕ) • (1 : ZMod 3) = 0 by decide,
    AddChar.map_zero_eq_one, Circle.coe_one]
private lemma omegaThree_ne_one : omegaThree ≠ 1 := fun h ↦
  absurd (ZMod.injective_toCircle (Subtype.ext (by simpa [omegaThree] using h) :
    ZMod.toCircle (1 : ZMod 3) = ZMod.toCircle 0)) (by decide)
private lemma omegaThree_sum : 1 + omegaThree + omegaThree ^ 2 = 0 :=
  (mul_eq_zero.mp (by linear_combination omegaThree_cube)).resolve_left
    (sub_ne_zero.mpr omegaThree_ne_one)
private noncomputable def tetCubicHom : binaryTetrahedralSubgroup →* ℂˣ where
  toFun g := (Circle.toUnits (ZMod.toCircle (1 : ZMod 3))) ^
    (Multiplicative.toAdd (binaryTetrahedralCubicHom g)).val
  map_one' := by simp
  map_mul' g h := by
    have hpow : (Circle.toUnits (ZMod.toCircle (1 : ZMod 3))) ^ 3 = 1 :=
      Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact omegaThree_cube)
    rw [map_mul, toAdd_mul, ZMod.val_add, ← pow_add]
    set a := (Multiplicative.toAdd (binaryTetrahedralCubicHom g)).val +
      (Multiplicative.toAdd (binaryTetrahedralCubicHom h)).val
    conv_rhs => rw [← Nat.mod_add_div a 3, pow_add, pow_mul, hpow, one_pow, mul_one]
private noncomputable def e6ClassVal (i : Fin 7) (z : Multiplicative (ZMod 3)) (r : ℝ) : ℂ :=
  let w : ℂ := omegaThree ^ (Multiplicative.toAdd z).val; match i with
  | 0 => chebU 2 r | 1 => chebU 1 r | 2 => chebU 0 r
  | 3 => w * chebU 1 r | 4 => w | 5 => w ^ 2 * chebU 1 r | 6 => w ^ 2
private noncomputable def e6CharFun (i : Fin AffineDynkinType.E6.nodes)
    (g : binaryTetrahedralSubgroup) : ℂ :=
  e6ClassVal i (binaryTetrahedralCubicHom g) (g.val : ℍ[ℝ]).re
private lemma binaryTetrahedral_cases (g : binaryTetrahedralSubgroup) :
    (binaryTetrahedralCubicHom g = Multiplicative.ofAdd 0 ∧
        ((g.val : ℍ[ℝ]).re = 1 ∨ (g.val : ℍ[ℝ]).re = -1 ∨ (g.val : ℍ[ℝ]).re = 0)) ∨
      (binaryTetrahedralCubicHom g = Multiplicative.ofAdd 1 ∧
        ((g.val : ℍ[ℝ]).re = 1 / 2 ∨ (g.val : ℍ[ℝ]).re = -1 / 2)) ∨
      (binaryTetrahedralCubicHom g = Multiplicative.ofAdd 2 ∧
        ((g.val : ℍ[ℝ]).re = 1 / 2 ∨ (g.val : ℍ[ℝ]).re = -1 / 2)) := by
  classical
  have hsum := sum_binaryTetrahedralSubgroup_cubic_re (fun z r ↦
    if ¬((z = Multiplicative.ofAdd 0 ∧ (r = 1 ∨ r = -1 ∨ r = 0)) ∨
         (z = Multiplicative.ofAdd 1 ∧ (r = 1 / 2 ∨ r = -1 / 2)) ∨
         (z = Multiplicative.ofAdd 2 ∧ (r = 1 / 2 ∨ r = -1 / 2))) then (1 : ℕ) else 0)
  simp only [true_and, or_true, true_or, not_true_eq_false, ↓reduceIte, nsmul_eq_mul, mul_zero,
    add_zero] at hsum; exact Classical.not_not.mp (not_of_sum_ite_eq_zero _ hsum g)
private lemma e6CharFun_mem_virt (i : Fin AffineDynkinType.E6.nodes) :
    e6CharFun i ∈ virtualCharacters ℂ binaryTetrahedralSubgroup := by
  have hv1 : (fun g ↦ omegaThree ^ (Multiplicative.toAdd (binaryTetrahedralCubicHom g)).val) ∈
      virtualCharacters ℂ binaryTetrahedralSubgroup := by
    convert Matrix.linearChar_mem_virt tetCubicHom using 1; ext g
    simp [tetCubicHom, omegaThree, Units.val_pow_eq_pow_val]
  have hv2 : (fun g : binaryTetrahedralSubgroup ↦
      (omegaThree ^ (Multiplicative.toAdd (binaryTetrahedralCubicHom g)).val) ^ 2) ∈
      virtualCharacters ℂ binaryTetrahedralSubgroup := by
    convert mul_mem_virtualCharacters hv1 hv1 using 1; ext g; exact sq _
  have mv := chebU_mem_virt binaryTetrahedralSubgroup
  fin_cases i <;> dsimp only [e6CharFun, e6ClassVal]
  exacts [mv 2, mv 1, mv 0, mul_mem_virtualCharacters hv1 (mv 1), hv1,
    mul_mem_virtualCharacters hv2 (mv 1), hv2]
private lemma e6CharFun_one (i : Fin AffineDynkinType.E6.nodes) :
    e6CharFun i 1 = ((AffineDynkinType.E6.marks i).toNat : ℂ) := by
  have hm : (AffineDynkinType.E6.marks i).toNat = match i with
      | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 1 := by
    rw [AffineDynkinType.marks_E6]; fin_cases i <;> decide
  rw [hm]; fin_cases i <;> dsimp only [e6CharFun, e6ClassVal] <;>
    simp only [map_one, toAdd_one, ZMod.val_zero, pow_zero, one_mul,
      show ((1 : binaryTetrahedralSubgroup).val : ℍ[ℝ]).re = 1 from rfl, chebU_one] <;> norm_num
private lemma e6CharFun_norm (i : Fin AffineDynkinType.E6.nodes) :
    ∑ g : binaryTetrahedralSubgroup, e6CharFun i g * e6CharFun i g⁻¹ =
      (Nat.card binaryTetrahedralSubgroup : ℂ) := by
  rw [natCard_binaryTetrahedralSubgroup]
  simp_rw [show ∀ g, e6CharFun i g⁻¹ =
    e6ClassVal i (binaryTetrahedralCubicHom g)⁻¹ (g.val : ℍ[ℝ]).re from
    fun g ↦ by simp [e6CharFun, ← Unitary.star_eq_inv], e6CharFun,
    sum_binaryTetrahedralSubgroup_cubic_re (fun z r ↦ e6ClassVal i z r * e6ClassVal i z⁻¹ r)]
  have hvals : (Multiplicative.toAdd ((Multiplicative.ofAdd (0 : ZMod 3))⁻¹)).val = 0 ∧
      (Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ZMod 3))⁻¹)).val = 2 ∧
      (Multiplicative.toAdd ((Multiplicative.ofAdd (2 : ZMod 3))⁻¹)).val = 1 ∧
      (Multiplicative.toAdd (Multiplicative.ofAdd (0 : ZMod 3))).val = 0 ∧
      (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))).val = 1 ∧
      (Multiplicative.toAdd (Multiplicative.ofAdd (2 : ZMod 3))).val = 2 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  fin_cases i <;> dsimp only [e6ClassVal] <;> simp only [hvals, pow_zero, pow_one, nsmul_eq_mul,
    chebU_one, chebU_neg_one, chebU_eval_zero_half] <;> try (norm_num; done)
  exacts [by linear_combination 16 * omegaThree_cube, by linear_combination 16 * omegaThree_cube,
    by linear_combination 16 * (omegaThree ^ 3 + 1) * omegaThree_cube,
    by linear_combination 16 * (omegaThree ^ 3 + 1) * omegaThree_cube]
private lemma e6CharFun_injective : Function.Injective e6CharFun := fun i j hij ↦ by
  obtain ⟨g₁, hg₁⟩ := binaryTetrahedralCubicHom_surjective (Multiplicative.ofAdd 1)
  have hsgn_ne : ((2 * (g₁.val : ℍ[ℝ]).re : ℝ) : ℂ) ≠ 0 := by
    rcases binaryTetrahedral_cases g₁ with ⟨hc, _⟩ | ⟨_, h | h⟩ | ⟨hc, _⟩ <;>
      first | (rw [h]; norm_num)
            | exact absurd (Multiplicative.ofAdd.injective (hg₁.symm.trans hc)) (by decide)
  have hpow_inj : ∀ a b : Fin 3, omegaThree ^ a.val = omegaThree ^ b.val → a = b := fun a b h ↦ by
    have h12 : omegaThree ^ 2 ≠ 1 ∧ omegaThree ^ 2 ≠ omegaThree :=
      ⟨fun h1 ↦ omegaThree_ne_one (by linear_combination -omegaThree * h1 + omegaThree_cube),
       fun h1 ↦ omegaThree_ne_one (by linear_combination omegaThree ^ 2 * h1 -
         omegaThree_cube * (omegaThree - 1))⟩
    fin_cases a <;> fin_cases b <;> simp only [pow_zero, pow_one] at h <;>
      first | rfl | exact absurd h omegaThree_ne_one | exact absurd h.symm omegaThree_ne_one
            | exact absurd h h12.1 | exact absurd h.symm h12.1
            | exact absurd h h12.2 | exact absurd h.symm h12.2
  let m6 : Fin 7 → ℕ := fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 1
  let a : Fin 7 → Fin 3 := fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 2 | 6 => 2
  have hm6 (k : Fin 7) : (AffineDynkinType.E6.marks k).toNat = m6 k := by
    rw [AffineDynkinType.marks_E6]; fin_cases k <;> decide
  have hm : m6 i = m6 j := Nat.cast_injective (R := ℂ) <| by
    rw [← hm6 i, ← hm6 j, ← e6CharFun_one, ← e6CharFun_one, hij]
  have h0_uniq : ∀ u : Fin 7, m6 u = 3 → u = 0 := by decide
  refine (by decide : ∀ u w : Fin 7, m6 u = m6 w → a u = a w → u = w) i j hm (hpow_inj _ _ ?_)
  by_cases hi0 : i = 0; · subst hi0; rw [h0_uniq j hm.symm]; rfl
  have hj0 : j ≠ 0 := fun h ↦ hi0 (h0_uniq i (by rw [hm, h]; rfl))
  have hval (k : Fin 7) (hk : k ≠ 0) : e6CharFun k g₁ =
      (if m6 k = 2 then ((2 * (g₁.val : ℍ[ℝ]).re : ℝ) : ℂ) else 1) * omegaThree ^ (a k).val := by
    have hv1' : (1 : ZMod 3).val = 1 := rfl
    fin_cases k
    · exact absurd rfl hk
    all_goals simp [e6CharFun, e6ClassVal, a, m6, hg₁, hv1', chebU, mul_comm]
  have hg := congrFun hij g₁; rw [hval i hi0, hval j hj0, ← hm] at hg
  exact mul_left_cancel₀ (by split_ifs <;> [exact hsgn_ne; exact one_ne_zero]) hg

/-- Explicit bijection `Fin AffineDynkinType.E6.nodes ≃
TauCeti.irreducibleCharacters ℂ binaryTetrahedralSubgroup`. -/
noncomputable def binaryTetrahedralMcKayCharEquiv :
    Fin AffineDynkinType.E6.nodes ≃ irreducibleCharacters ℂ binaryTetrahedralSubgroup :=
  Matrix.equivIrrOfVirtNormOne e6CharFun (fun i ↦ (AffineDynkinType.E6.marks i).toNat)
    e6CharFun_mem_virt e6CharFun_one e6CharFun_norm e6CharFun_injective
    (by rw [natCard_binaryTetrahedralSubgroup, AffineDynkinType.marks_E6]; decide)

/-- Under `binaryTetrahedralMcKayCharEquiv`, the affine node maps to the trivial character. -/
theorem binaryTetrahedralMcKayCharEquiv_affineNode :
    binaryTetrahedralMcKayCharEquiv AffineDynkinType.E6.affineNode =
      trivialIrreducibleCharacter ℂ binaryTetrahedralSubgroup := by
  ext g; rw [AffineDynkinType.affineNode_E6, coe_trivialIrreducibleCharacter, Pi.one_apply]; rfl

/-- Character values at `1` under `binaryTetrahedralMcKayCharEquiv` match the marks of `Ẽ_6`. -/
theorem binaryTetrahedralMcKayCharEquiv_one (i : Fin AffineDynkinType.E6.nodes) :
    (binaryTetrahedralMcKayCharEquiv i).val 1 = ((AffineDynkinType.E6.marks i : ℤ) : ℂ) := by
  rw [show (binaryTetrahedralMcKayCharEquiv i).val 1 = e6CharFun i 1 from rfl, e6CharFun_one,
    ← Int.cast_natCast, Int.toNat_of_nonneg (AffineDynkinType.E6.marks_pos i).le]

/-- The character degrees under `binaryTetrahedralMcKayCharEquiv` match the marks of `Ẽ_6`. -/
theorem characterDegree_binaryTetrahedralMcKayCharEquiv (i : Fin AffineDynkinType.E6.nodes) :
    (characterDegree ℂ ((finEquivIrreducibleCharacters ℂ binaryTetrahedralSubgroup).symm
        (binaryTetrahedralMcKayCharEquiv i)) : ℤ) = AffineDynkinType.E6.marks i :=
  Matrix.charDeg_eq_marks_of_one _ i (binaryTetrahedralMcKayCharEquiv_one i)

/-- **Type $\widetilde{E}_6$ McKay–Cartan matrix identity** on `binaryTetrahedralSubgroup`. -/
theorem mckayMatrix_binaryTetrahedralSubgroup :
    ((unitaryQuatNatRep binaryTetrahedralSubgroup).mckayMatrix.submatrix
        binaryTetrahedralMcKayCharEquiv binaryTetrahedralMcKayCharEquiv).map Int.ofNat =
      (2 : ℤ) • 1 - AffineDynkinType.E6.cartanMatrix := by
  refine Matrix.mckayCartanOfAdj AffineDynkinType.isGraphical_E6
    (mckayMatrix_submatrix_eq_of_char_mul_eq_sum _ _ _ fun u g ↦ ?_)
  have hcoe (j) : (binaryTetrahedralMcKayCharEquiv j).val g = e6CharFun j g := rfl
  simp_rw [character_unitaryQuatNatRep, hcoe]; set r := (g.val : ℍ[ℝ]).re
  set w : ℂ := omegaThree ^ (Multiplicative.toAdd (binaryTetrahedralCubicHom g)).val
  have he6_rel : w * chebU 2 r = chebU 2 r ∧ chebU 3 r = (w + w ^ 2) * chebU 1 r := by
    have hv : (Multiplicative.toAdd (Multiplicative.ofAdd (0 : ZMod 3))).val = 0 ∧
        (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))).val = 1 ∧
        (Multiplicative.toAdd (Multiplicative.ofAdd (2 : ZMod 3))).val = 2 := ⟨rfl, rfl, rfl⟩
    have hw2 : omegaThree + omegaThree ^ 2 = -1 := by linear_combination omegaThree_sum
    have hw4 : omegaThree ^ 2 + (omegaThree ^ 2) ^ 2 = -1 := by
      linear_combination omegaThree * omegaThree_cube + omegaThree_sum
    rcases binaryTetrahedral_cases g with ⟨hc, hr | hr | hr⟩ | ⟨hc, hr | hr⟩ | ⟨hc, hr | hr⟩ <;>
      (dsimp only [w, r]; rw [hc, hr]; simp only [hv, pow_zero, pow_one, chebU_one,
        chebU_neg_one, chebU_eval_zero_half, hw2, hw4]; constructor <;> norm_num)
  let nbrs : Fin 7 → List (Fin 7) := fun
    | 0 => [1, 3, 5] | 1 => [0, 2] | 2 => [1] | 3 => [0, 4] | 4 => [3] | 5 => [0, 6] | 6 => [5]
  obtain ⟨u', rfl⟩ : ∃ u' : Fin 7, u'.cast AffineDynkinType.nodes_E6.symm = u :=
    ⟨u.cast AffineDynkinType.nodes_E6, rfl⟩
  rw [adjMatrix_sum_eq_nbrs AffineDynkinType.nodes_E6 nbrs (by intro v; fin_cases v <;> decide)
    (by intro a b; rw [AffineDynkinType.graph_E6_adj]; revert a b; decide) u']
  have hcast (k : Fin 7) : e6CharFun (k.cast AffineDynkinType.nodes_E6.symm) g =
      e6ClassVal k (binaryTetrahedralCubicHom g) r := rfl
  have h0r : chebU 0 r = 1 := rfl; have h1r : chebU 1 r = ((2 * r : ℝ) : ℂ) := rfl
  fin_cases u' <;> simp only [nbrs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, hcast] <;> dsimp only [e6ClassVal]
  exacts [by linear_combination chebU_mul 1 r + he6_rel.2, chebU_mul 0 r,
    by rw [h0r, h1r, mul_one], by linear_combination w * chebU_mul 0 r + w * h0r + he6_rel.1,
    by rw [h1r]; ring,
    by linear_combination w ^ 2 * chebU_mul 0 r + w ^ 2 * h0r + (w + 1) * he6_rel.1,
    by rw [h1r]; ring]

/-- **Type $\widetilde{E}_6$ McKay quiver equivalence** on `binaryTetrahedralSubgroup`. -/
noncomputable def binaryTetrahedralMcKayQuiverEquiv :
    Quiver.Equiv (McKayQuiver (unitaryQuatNatRep binaryTetrahedralSubgroup))
      (DoubledQuiver AffineDynkinType.E6.graph) :=
  Matrix.quiverEquivOfCartan (unitaryQuatNatRep binaryTetrahedralSubgroup)
    AffineDynkinType.isGraphical_E6 binaryTetrahedralMcKayCharEquiv
    mckayMatrix_binaryTetrahedralSubgroup

private noncomputable def octSignHom : binaryOctahedralSubgroup →* ℂˣ where
  toFun g := if binaryOctahedralSignHom g = Multiplicative.ofAdd 0 then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    have hor (x : binaryOctahedralSubgroup) : binaryOctahedralSignHom x = Multiplicative.ofAdd 0 ∨
        binaryOctahedralSignHom x = Multiplicative.ofAdd 1 := by
      rcases Multiplicative.ofAdd.surjective (binaryOctahedralSignHom x) with ⟨z, hz⟩
      fin_cases z <;> [left; right] <;> exact hz.symm
    rcases hor g with hg | hg <;> rcases hor h with hh | hh <;>
      simp [map_mul, hg, hh, ← ofAdd_add, show (1 : ZMod 2) + 1 = 0 from rfl]
private noncomputable def e7ClassVal (i : Fin 8) (z : Multiplicative (ZMod 2)) (r : ℝ) : ℂ :=
  let s : ℂ := if z = Multiplicative.ofAdd 0 then 1 else -1; match i with
  | 0 => chebU 3 r | 1 => chebU 4 r - s * chebU 2 r | 2 => chebU 2 r
  | 3 => chebU 1 r | 4 => chebU 0 r | 5 => s * chebU 2 r | 6 => s * chebU 1 r | 7 => s
private noncomputable def e7CharFun (i : Fin AffineDynkinType.E7.nodes)
    (g : binaryOctahedralSubgroup) : ℂ := e7ClassVal i (binaryOctahedralSignHom g) (g.val : ℍ[ℝ]).re
private lemma binaryOctahedral_cases (g : binaryOctahedralSubgroup) :
    (binaryOctahedralSignHom g = Multiplicative.ofAdd 0 ∧ ((g.val : ℍ[ℝ]).re = 1 ∨
        (g.val : ℍ[ℝ]).re = -1 ∨ (g.val : ℍ[ℝ]).re = 0 ∨ (g.val : ℍ[ℝ]).re = 1 / 2 ∨
        (g.val : ℍ[ℝ]).re = -1 / 2)) ∨
      (binaryOctahedralSignHom g = Multiplicative.ofAdd 1 ∧ ((g.val : ℍ[ℝ]).re = 0 ∨
        (g.val : ℍ[ℝ]).re = Real.sqrt 2 / 2 ∨ (g.val : ℍ[ℝ]).re = -Real.sqrt 2 / 2)) := by
  classical
  have hsum := sum_binaryOctahedralSubgroup_sign_re (fun z r ↦
    if ¬((z = Multiplicative.ofAdd 0 ∧ (r = 1 ∨ r = -1 ∨ r = 0 ∨ r = 1 / 2 ∨ r = -1 / 2)) ∨
         (z = Multiplicative.ofAdd 1 ∧ (r = 0 ∨ r = Real.sqrt 2 / 2 ∨ r = -Real.sqrt 2 / 2)))
    then (1 : ℕ) else 0)
  simp only [true_and, or_true, true_or, not_true_eq_false, ↓reduceIte, nsmul_eq_mul, mul_zero,
    add_zero] at hsum; exact Classical.not_not.mp (not_of_sum_ite_eq_zero _ hsum g)
private lemma e7CharFun_mem_virt (i : Fin AffineDynkinType.E7.nodes) :
    e7CharFun i ∈ virtualCharacters ℂ binaryOctahedralSubgroup := by
  have hv1 : (fun g : binaryOctahedralSubgroup ↦
      if binaryOctahedralSignHom g = Multiplicative.ofAdd 0 then (1 : ℂ) else -1) ∈
      virtualCharacters ℂ binaryOctahedralSubgroup := by
    convert Matrix.linearChar_mem_virt octSignHom using 1; ext g
    dsimp only [octSignHom, MonoidHom.coe_mk, OneHom.coe_mk]; split_ifs <;> simp
  have mv := chebU_mem_virt binaryOctahedralSubgroup
  fin_cases i <;> dsimp only [e7CharFun, e7ClassVal]
  exacts [mv 3, AddSubgroup.sub_mem _ (mv 4) (mul_mem_virtualCharacters hv1 (mv 2)), mv 2, mv 1,
    mv 0, mul_mem_virtualCharacters hv1 (mv 2), mul_mem_virtualCharacters hv1 (mv 1), hv1]
private lemma e7CharFun_one (i : Fin AffineDynkinType.E7.nodes) :
    e7CharFun i 1 = ((AffineDynkinType.E7.marks i).toNat : ℂ) := by
  have hm : (AffineDynkinType.E7.marks i).toNat = match i with
      | 0 => 4 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 3 | 6 => 2 | 7 => 1 := by
    rw [AffineDynkinType.marks_E7]; fin_cases i <;> decide
  rw [hm]; fin_cases i <;> dsimp only [e7CharFun, e7ClassVal] <;> simp only [map_one,
    show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 0 from rfl, ↓reduceIte,
    show ((1 : binaryOctahedralSubgroup).val : ℍ[ℝ]).re = 1 from rfl, chebU_one] <;> norm_num
private lemma e7CharFun_norm (i : Fin AffineDynkinType.E7.nodes) :
    ∑ g : binaryOctahedralSubgroup, e7CharFun i g * e7CharFun i g⁻¹ =
      (Nat.card binaryOctahedralSubgroup : ℂ) := by
  rw [natCard_binaryOctahedralSubgroup]
  simp_rw [show ∀ g, e7CharFun i g⁻¹ = e7ClassVal i (binaryOctahedralSignHom g)⁻¹ (g.val : ℍ[ℝ]).re
    from fun g ↦ by simp [e7CharFun, ← Unitary.star_eq_inv], e7CharFun,
    sum_binaryOctahedralSubgroup_sign_re (fun z r ↦ e7ClassVal i z r * e7ClassVal i z⁻¹ r)]
  have hi : (Multiplicative.ofAdd (0 : ZMod 2))⁻¹ = Multiplicative.ofAdd 0 ∧
      (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := ⟨rfl, rfl⟩
  have hne01 : Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd 0 := fun h ↦
    absurd (Multiplicative.ofAdd.injective h) (by decide)
  fin_cases i <;> dsimp only [e7ClassVal] <;> simp only [hi, hne01, ↓reduceIte, nsmul_eq_mul,
    neg_div, chebU_neg, chebU_sqrt2_half, chebU_one, chebU_eval_zero_half] <;>
    ring_nf <;> simp only [sqrt2_sq] <;> norm_num
private lemma e7CharFun_injective : Function.Injective e7CharFun := fun i j hij ↦ by
  let gNeg : binaryOctahedralSubgroup := ⟨-1, neg_one_mem_binaryOctahedralSubgroup⟩
  let gGen : binaryOctahedralSubgroup :=
    ⟨octahedralGen, octahedralGen_mem_binaryOctahedralSubgroup⟩
  have hm1_s : binaryOctahedralSignHom gNeg = Multiplicative.ofAdd 0 :=
    binaryOctahedralSignHom_apply_of_mem neg_one_mem_binaryTetrahedralSubgroup
  have hs_s : binaryOctahedralSignHom gGen = Multiplicative.ofAdd 1 :=
    binaryOctahedralSignHom_apply_of_notMem octahedralGen_notMem_binaryTetrahedralSubgroup
  have hne01 : Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd 0 := fun h ↦
    absurd (Multiplicative.ofAdd.injective h) (by decide)
  let c7 : Fin 8 → ℤ × ℤ := fun
    | 0 => (4, -4) | 1 => (2, 2) | 2 => (3, 3) | 3 => (2, -2) | 4 => (1, 1) | 5 => (3, 3)
    | 6 => (2, -2) | 7 => (1, 1)
  let s7 : Fin 8 → ℤ := fun
    | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => -1 | 6 => -1 | 7 => -1
  have hc (k : Fin 8) : e7CharFun k 1 = ((c7 k).1 : ℂ) ∧ e7CharFun k gNeg = ((c7 k).2 : ℂ) := by
    have hmr : (gNeg.val : ℍ[ℝ]).re = -1 := by simp [gNeg, Unitary.coe_neg]
    fin_cases k <;> dsimp only [e7CharFun, e7ClassVal, c7] <;> simp only [map_one,
      show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 0 from rfl,
      show ((1 : binaryOctahedralSubgroup).val : ℍ[ℝ]).re = 1 from rfl, hm1_s, hmr, ↓reduceIte,
      chebU_one, chebU_neg_one] <;> exact ⟨by norm_num, by norm_num⟩
  have hs (k : Fin 8) : e7CharFun k gGen =
      (s7 k : ℂ) * (if c7 k = (2, -2) then ((Real.sqrt 2 : ℝ) : ℂ) else 1) := by
    have hgr : (gGen.val : ℍ[ℝ]).re = Real.sqrt 2 / 2 := by simp [gGen, coe_octahedralGen]
    fin_cases k <;> dsimp only [e7CharFun, e7ClassVal, c7, s7] <;>
      simp only [hs_s, hgr, hne01, ↓reduceIte, chebU_sqrt2_half] <;> norm_num
  have hcij : c7 i = c7 j := Prod.ext (Int.cast_injective (by rw [← (hc i).1, ← (hc j).1, hij]))
    (Int.cast_injective (by rw [← (hc i).2, ← (hc j).2, hij]))
  have hsij : s7 i = s7 j := by
    have h2 := congrFun hij gGen; rw [hs i, hs j, ← hcij] at h2
    refine Int.cast_injective (mul_right_cancel₀ ?_ h2)
    split_ifs
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact one_ne_zero
  exact (by decide : ∀ u w : Fin 8, c7 u = c7 w → s7 u = s7 w → u = w) i j hcij hsij

/-- Explicit bijection `Fin AffineDynkinType.E7.nodes ≃
TauCeti.irreducibleCharacters ℂ binaryOctahedralSubgroup`. -/
noncomputable def binaryOctahedralMcKayCharEquiv :
    Fin AffineDynkinType.E7.nodes ≃ irreducibleCharacters ℂ binaryOctahedralSubgroup :=
  Matrix.equivIrrOfVirtNormOne e7CharFun (fun i ↦ (AffineDynkinType.E7.marks i).toNat)
    e7CharFun_mem_virt e7CharFun_one e7CharFun_norm e7CharFun_injective
    (by rw [natCard_binaryOctahedralSubgroup, AffineDynkinType.marks_E7]; decide)

/-- Under `binaryOctahedralMcKayCharEquiv`, the affine node maps to the trivial character. -/
theorem binaryOctahedralMcKayCharEquiv_affineNode :
    binaryOctahedralMcKayCharEquiv AffineDynkinType.E7.affineNode =
      trivialIrreducibleCharacter ℂ binaryOctahedralSubgroup := by
  ext g; rw [AffineDynkinType.affineNode_E7, coe_trivialIrreducibleCharacter, Pi.one_apply]; rfl

/-- Character values at `1` under `binaryOctahedralMcKayCharEquiv` match the marks of `Ẽ_7`. -/
theorem binaryOctahedralMcKayCharEquiv_one (i : Fin AffineDynkinType.E7.nodes) :
    (binaryOctahedralMcKayCharEquiv i).val 1 = ((AffineDynkinType.E7.marks i : ℤ) : ℂ) := by
  rw [show (binaryOctahedralMcKayCharEquiv i).val 1 = e7CharFun i 1 from rfl, e7CharFun_one,
    ← Int.cast_natCast, Int.toNat_of_nonneg (AffineDynkinType.E7.marks_pos i).le]

/-- The character degrees under `binaryOctahedralMcKayCharEquiv` match the marks of `Ẽ_7`. -/
theorem characterDegree_binaryOctahedralMcKayCharEquiv (i : Fin AffineDynkinType.E7.nodes) :
    (characterDegree ℂ ((finEquivIrreducibleCharacters ℂ binaryOctahedralSubgroup).symm
        (binaryOctahedralMcKayCharEquiv i)) : ℤ) = AffineDynkinType.E7.marks i :=
  Matrix.charDeg_eq_marks_of_one _ i (binaryOctahedralMcKayCharEquiv_one i)

/-- **Type $\widetilde{E}_7$ McKay–Cartan matrix identity** on `binaryOctahedralSubgroup`. -/
theorem mckayMatrix_binaryOctahedralSubgroup :
    ((unitaryQuatNatRep binaryOctahedralSubgroup).mckayMatrix.submatrix
        binaryOctahedralMcKayCharEquiv binaryOctahedralMcKayCharEquiv).map Int.ofNat =
      (2 : ℤ) • 1 - AffineDynkinType.E7.cartanMatrix := by
  refine Matrix.mckayCartanOfAdj AffineDynkinType.isGraphical_E7
    (mckayMatrix_submatrix_eq_of_char_mul_eq_sum _ _ _ fun u g ↦ ?_)
  have hcoe (j) : (binaryOctahedralMcKayCharEquiv j).val g = e7CharFun j g := rfl
  simp_rw [character_unitaryQuatNatRep, hcoe]; set r := (g.val : ℍ[ℝ]).re
  set s : ℂ := if binaryOctahedralSignHom g = Multiplicative.ofAdd 0 then 1 else -1
  have he7_rel : s * chebU 3 r = chebU 3 r ∧ chebU 5 r = s * chebU 3 r + s * chebU 1 r := by
    have hne01 : Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd 0 := fun h ↦
      absurd (Multiplicative.ofAdd.injective h) (by decide)
    rcases binaryOctahedral_cases g with ⟨hc, hr | hr | hr | hr | hr⟩ | ⟨hc, hr | hr | hr⟩ <;>
      (dsimp only [s, r]; rw [hc, hr]; simp only [hne01, ↓reduceIte, neg_div, chebU_neg,
        chebU_sqrt2_half, chebU_one, chebU_eval_zero_half]; constructor <;> ring)
  let nbrs : Fin 8 → List (Fin 8) := fun
    | 0 => [1, 2, 5] | 1 => [0] | 2 => [0, 3] | 3 => [2, 4] | 4 => [3] | 5 => [0, 6]
    | 6 => [5, 7] | 7 => [6]
  obtain ⟨u', rfl⟩ : ∃ u' : Fin 8, u'.cast AffineDynkinType.nodes_E7.symm = u :=
    ⟨u.cast AffineDynkinType.nodes_E7, rfl⟩
  rw [adjMatrix_sum_eq_nbrs AffineDynkinType.nodes_E7 nbrs (by intro v; fin_cases v <;> decide)
    (by intro a b; rw [AffineDynkinType.graph_E7_adj]; revert a b; decide) u']
  have hcast (k : Fin 8) : e7CharFun (k.cast AffineDynkinType.nodes_E7.symm) g =
      e7ClassVal k (binaryOctahedralSignHom g) r := rfl
  have h0r : chebU 0 r = 1 := rfl; have h1r : chebU 1 r = ((2 * r : ℝ) : ℂ) := rfl
  fin_cases u' <;> simp only [nbrs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, hcast] <;> dsimp only [e7ClassVal]
  exacts [by linear_combination chebU_mul 2 r,
    by linear_combination chebU_mul 3 r - s * chebU_mul 1 r + he7_rel.2,
    chebU_mul 1 r, chebU_mul 0 r, by rw [h0r, h1r, mul_one],
    by linear_combination s * chebU_mul 1 r + he7_rel.1,
    by linear_combination s * chebU_mul 0 r + s * h0r, by rw [h1r]; ring]

/-- **Type $\widetilde{E}_7$ McKay quiver equivalence** on `binaryOctahedralSubgroup`. -/
noncomputable def binaryOctahedralMcKayQuiverEquiv :
    Quiver.Equiv (McKayQuiver (unitaryQuatNatRep binaryOctahedralSubgroup))
      (DoubledQuiver AffineDynkinType.E7.graph) :=
  Matrix.quiverEquivOfCartan (unitaryQuatNatRep binaryOctahedralSubgroup)
    AffineDynkinType.isGraphical_E7 binaryOctahedralMcKayCharEquiv
    mckayMatrix_binaryOctahedralSubgroup

private noncomputable def e8ClassVal (i : Fin 9) (r : ℝ) : ℂ := match i with
  | 0 => chebU 5 r | 1 => chebU 6 r - chebU 8 r + chebU 4 r
  | 2 => chebU 8 r - chebU 4 r | 3 => chebU 7 r - chebU 5 r
  | 4 => chebU 4 r | 5 => chebU 3 r | 6 => chebU 2 r | 7 => chebU 1 r | 8 => chebU 0 r
private noncomputable def e8CharFun (i : Fin AffineDynkinType.E8.nodes)
    (g : binaryIcosahedralSubgroup) : ℂ := e8ClassVal i (g.val : ℍ[ℝ]).re
private lemma binaryIcosahedral_cases (g : binaryIcosahedralSubgroup) :
    (g.val : ℍ[ℝ]).re = 1 ∨ (g.val : ℍ[ℝ]).re = -1 ∨ (g.val : ℍ[ℝ]).re = 0 ∨
      (g.val : ℍ[ℝ]).re = 1 / 2 ∨ (g.val : ℍ[ℝ]).re = -1 / 2 ∨
      (g.val : ℍ[ℝ]).re = (1 + Real.sqrt 5) / 4 ∨ (g.val : ℍ[ℝ]).re = -((1 + Real.sqrt 5) / 4) ∨
      (g.val : ℍ[ℝ]).re = (Real.sqrt 5 - 1) / 4 ∨ (g.val : ℍ[ℝ]).re = -((Real.sqrt 5 - 1) / 4) := by
  classical
  have hsum := sum_binaryIcosahedralSubgroup_re (fun r ↦
    if ¬(r = 1 ∨ r = -1 ∨ r = 0 ∨ r = 1 / 2 ∨ r = -1 / 2 ∨ r = (1 + Real.sqrt 5) / 4 ∨
         r = -((1 + Real.sqrt 5) / 4) ∨ r = (Real.sqrt 5 - 1) / 4 ∨
         r = -((Real.sqrt 5 - 1) / 4)) then (1 : ℕ) else 0)
  simp only [or_true, true_or, not_true_eq_false, ↓reduceIte, nsmul_eq_mul, mul_zero,
    add_zero] at hsum; exact Classical.not_not.mp (not_of_sum_ite_eq_zero _ hsum g)
private lemma chebU_gold_neg (d : ℕ) :
    chebU d (-((1 + Real.sqrt 5) / 4)) = (-1 : ℂ) ^ d * chebU d ((1 + Real.sqrt 5) / 4) ∧
      chebU d ((Real.sqrt 5 - 1) / 4) = (-1 : ℂ) ^ d * chebU d (-((Real.sqrt 5 - 1) / 4)) :=
  ⟨chebU_neg d _, by rw [← chebU_neg, neg_neg]⟩
private lemma chebU_gold1 :
    let r := (1 + Real.sqrt 5) / 4; let c : ℂ := (1 + ((Real.sqrt 5 : ℝ) : ℂ)) / 2
    chebU 0 r = 1 ∧ chebU 1 r = c ∧ chebU 2 r = c ∧ chebU 3 r = 1 ∧ chebU 4 r = 0 ∧
      chebU 5 r = -1 ∧ chebU 6 r = -c ∧ chebU 7 r = -c ∧ chebU 8 r = -1 ∧ chebU 9 r = 0 :=
  chebU_of_gold (by simp only [chebU]; push_cast; ring) (by linear_combination sqrt5_sq / 4)
private lemma chebU_gold2 :
    let r := -((Real.sqrt 5 - 1) / 4); let c : ℂ := (1 - ((Real.sqrt 5 : ℝ) : ℂ)) / 2
    chebU 0 r = 1 ∧ chebU 1 r = c ∧ chebU 2 r = c ∧ chebU 3 r = 1 ∧ chebU 4 r = 0 ∧
      chebU 5 r = -1 ∧ chebU 6 r = -c ∧ chebU 7 r = -c ∧ chebU 8 r = -1 ∧ chebU 9 r = 0 :=
  chebU_of_gold (by simp only [chebU]; push_cast; ring) (by linear_combination sqrt5_sq / 4)
private lemma e8CharFun_mem_virt (i : Fin AffineDynkinType.E8.nodes) :
    e8CharFun i ∈ virtualCharacters ℂ binaryIcosahedralSubgroup := by
  have mv := chebU_mem_virt binaryIcosahedralSubgroup
  fin_cases i <;> dsimp only [e8CharFun, e8ClassVal]
  exacts [mv 5, AddSubgroup.add_mem _ (AddSubgroup.sub_mem _ (mv 6) (mv 8)) (mv 4),
    AddSubgroup.sub_mem _ (mv 8) (mv 4), AddSubgroup.sub_mem _ (mv 7) (mv 5),
    mv 4, mv 3, mv 2, mv 1, mv 0]
private lemma e8CharFun_one (i : Fin AffineDynkinType.E8.nodes) :
    e8CharFun i 1 = ((AffineDynkinType.E8.marks i).toNat : ℂ) := by
  have hm : (AffineDynkinType.E8.marks i).toNat = match i with
      | 0 => 6 | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 3 | 7 => 2 | 8 => 1 := by
    rw [AffineDynkinType.marks_E8]; fin_cases i <;> decide
  rw [hm]; fin_cases i <;> dsimp only [e8CharFun, e8ClassVal] <;> simp only [show
    ((1 : binaryIcosahedralSubgroup).val : ℍ[ℝ]).re = 1 from rfl, chebU_one] <;> norm_num
private lemma e8CharFun_norm (i : Fin AffineDynkinType.E8.nodes) :
    ∑ g : binaryIcosahedralSubgroup, e8CharFun i g * e8CharFun i g⁻¹ =
      (Nat.card binaryIcosahedralSubgroup : ℂ) := by
  rw [natCard_binaryIcosahedralSubgroup]
  simp_rw [show ∀ g : binaryIcosahedralSubgroup, e8CharFun i g⁻¹ =
    e8ClassVal i (g.val : ℍ[ℝ]).re from fun g ↦ by simp [e8CharFun, ← Unitary.star_eq_inv],
    e8CharFun, sum_binaryIcosahedralSubgroup_re (fun r ↦ e8ClassVal i r * e8ClassVal i r)]
  fin_cases i <;> dsimp only [e8ClassVal] <;> simp only [chebU_gold_neg, nsmul_eq_mul, chebU_one,
    chebU_neg_one, chebU_eval_zero_half, chebU_gold1, chebU_gold2] <;>
    ring_nf <;> simp only [sqrt5_sq] <;> norm_num
private lemma e8CharFun_injective : Function.Injective e8CharFun := fun i j hij ↦ by
  let gNeg : binaryIcosahedralSubgroup := ⟨-1, neg_one_mem_binaryIcosahedralSubgroup⟩
  let gGen : binaryIcosahedralSubgroup :=
    ⟨icosahedralGen, icosahedralGen_mem_binaryIcosahedralSubgroup⟩
  let c8 : Fin 9 → ℤ × ℤ := fun
    | 0 => (6, -6) | 1 => (3, 3) | 2 => (4, 4) | 3 => (2, -2) | 4 => (5, 5) | 5 => (4, -4)
    | 6 => (3, 3) | 7 => (2, -2) | 8 => (1, 1)
  have hc (k : Fin 9) : e8CharFun k 1 = ((c8 k).1 : ℂ) ∧ e8CharFun k gNeg = ((c8 k).2 : ℂ) := by
    have hmr : (gNeg.val : ℍ[ℝ]).re = -1 := by simp [gNeg, Unitary.coe_neg]
    fin_cases k <;> dsimp only [e8CharFun, e8ClassVal, c8] <;>
      rw [show ((1 : binaryIcosahedralSubgroup).val : ℍ[ℝ]).re = 1 from rfl, hmr] <;>
      simp only [chebU_one, chebU_neg_one] <;> exact ⟨by norm_num, by norm_num⟩
  have hcij : c8 i = c8 j := Prod.ext (Int.cast_injective (by rw [← (hc i).1, ← (hc j).1, hij]))
    (Int.cast_injective (by rw [← (hc i).2, ← (hc j).2, hij]))
  have hcases : ∀ u w : Fin 9, c8 u = c8 w →
      u = w ∨ (u = 1 ∧ w = 6) ∨ (u = 6 ∧ w = 1) ∨ (u = 3 ∧ w = 7) ∨ (u = 7 ∧ w = 3) := by decide
  have hg := congrFun hij gGen
  rcases hcases i j hcij with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  all_goals dsimp only [e8CharFun, e8ClassVal] at hg
            rw [show (gGen.val : ℍ[ℝ]).re = (Real.sqrt 5 - 1) / 4 by
              simp [gGen, coe_icosahedralGen]] at hg
            simp only [chebU_gold_neg, chebU_gold2] at hg
            exact absurd (by first | linear_combination hg | linear_combination -hg :
              ((Real.sqrt 5 : ℝ) : ℂ) = 0)
              (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')

/-- Explicit bijection `Fin AffineDynkinType.E8.nodes ≃
TauCeti.irreducibleCharacters ℂ binaryIcosahedralSubgroup`. -/
noncomputable def binaryIcosahedralMcKayCharEquiv :
    Fin AffineDynkinType.E8.nodes ≃ irreducibleCharacters ℂ binaryIcosahedralSubgroup :=
  Matrix.equivIrrOfVirtNormOne e8CharFun (fun i ↦ (AffineDynkinType.E8.marks i).toNat)
    e8CharFun_mem_virt e8CharFun_one e8CharFun_norm e8CharFun_injective
    (by rw [natCard_binaryIcosahedralSubgroup, AffineDynkinType.marks_E8]; decide)

/-- Under `binaryIcosahedralMcKayCharEquiv`, the affine node maps to the trivial character. -/
theorem binaryIcosahedralMcKayCharEquiv_affineNode :
    binaryIcosahedralMcKayCharEquiv AffineDynkinType.E8.affineNode =
      trivialIrreducibleCharacter ℂ binaryIcosahedralSubgroup := by
  ext g; rw [AffineDynkinType.affineNode_E8, coe_trivialIrreducibleCharacter, Pi.one_apply]; rfl
/-- Character values at `1` under `binaryIcosahedralMcKayCharEquiv` match the marks of `Ẽ_8`. -/
theorem binaryIcosahedralMcKayCharEquiv_one (i : Fin AffineDynkinType.E8.nodes) :
    (binaryIcosahedralMcKayCharEquiv i).val 1 = ((AffineDynkinType.E8.marks i : ℤ) : ℂ) := by
  rw [show (binaryIcosahedralMcKayCharEquiv i).val 1 = e8CharFun i 1 from rfl, e8CharFun_one,
    ← Int.cast_natCast, Int.toNat_of_nonneg (AffineDynkinType.E8.marks_pos i).le]
/-- The character degrees under `binaryIcosahedralMcKayCharEquiv` match the marks of `Ẽ_8`. -/
theorem characterDegree_binaryIcosahedralMcKayCharEquiv (i : Fin AffineDynkinType.E8.nodes) :
    (characterDegree ℂ ((finEquivIrreducibleCharacters ℂ binaryIcosahedralSubgroup).symm
        (binaryIcosahedralMcKayCharEquiv i)) : ℤ) = AffineDynkinType.E8.marks i :=
  Matrix.charDeg_eq_marks_of_one _ i (binaryIcosahedralMcKayCharEquiv_one i)
/-- **Type $\widetilde{E}_8$ McKay–Cartan matrix identity** on `binaryIcosahedralSubgroup`. -/
theorem mckayMatrix_binaryIcosahedralSubgroup :
    ((unitaryQuatNatRep binaryIcosahedralSubgroup).mckayMatrix.submatrix
        binaryIcosahedralMcKayCharEquiv binaryIcosahedralMcKayCharEquiv).map Int.ofNat =
      (2 : ℤ) • 1 - AffineDynkinType.E8.cartanMatrix := by
  refine Matrix.mckayCartanOfAdj AffineDynkinType.isGraphical_E8
    (mckayMatrix_submatrix_eq_of_char_mul_eq_sum _ _ _ fun u g ↦ ?_)
  have hcoe (j) : (binaryIcosahedralMcKayCharEquiv j).val g = e8CharFun j g := rfl
  simp_rw [character_unitaryQuatNatRep, hcoe]; set r := (g.val : ℍ[ℝ]).re
  have h9 : chebU 9 r = chebU 5 r + chebU 3 r := by
    rcases binaryIcosahedral_cases g with hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
      (dsimp only [r]; rw [hr]; simp only [chebU_gold_neg, chebU_one, chebU_neg_one,
        chebU_eval_zero_half, chebU_gold1, chebU_gold2]; norm_num)
  let nbrs : Fin 9 → List (Fin 9) := fun
    | 0 => [1, 2, 4] | 1 => [0] | 2 => [0, 3] | 3 => [2] | 4 => [0, 5] | 5 => [4, 6]
    | 6 => [5, 7] | 7 => [6, 8] | 8 => [7]
  obtain ⟨u', rfl⟩ : ∃ u' : Fin 9, u'.cast AffineDynkinType.nodes_E8.symm = u :=
    ⟨u.cast AffineDynkinType.nodes_E8, rfl⟩
  rw [adjMatrix_sum_eq_nbrs AffineDynkinType.nodes_E8 nbrs (by intro v; fin_cases v <;> decide)
    (by intro a b; rw [AffineDynkinType.graph_E8_adj]; revert a b; decide) u']
  have hcast (k : Fin 9) : e8CharFun (k.cast AffineDynkinType.nodes_E8.symm) g =
      e8ClassVal k r := rfl
  have h0r : chebU 0 r = 1 := rfl; have h1r : chebU 1 r = ((2 * r : ℝ) : ℂ) := rfl
  fin_cases u' <;> simp only [nbrs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, hcast] <;> dsimp only [e8ClassVal]
  exacts [by linear_combination chebU_mul 4 r,
    by linear_combination chebU_mul 5 r - chebU_mul 7 r + chebU_mul 3 r - h9,
    by linear_combination chebU_mul 7 r - chebU_mul 3 r + h9,
    by linear_combination chebU_mul 6 r - chebU_mul 4 r,
    chebU_mul 3 r, chebU_mul 2 r, chebU_mul 1 r, chebU_mul 0 r, by rw [h0r, h1r, mul_one]]
/-- **Type $\widetilde{E}_8$ McKay quiver equivalence** on `binaryIcosahedralSubgroup`. -/
noncomputable def binaryIcosahedralMcKayQuiverEquiv :
    Quiver.Equiv (McKayQuiver (unitaryQuatNatRep binaryIcosahedralSubgroup))
      (DoubledQuiver AffineDynkinType.E8.graph) :=
  Matrix.quiverEquivOfCartan (unitaryQuatNatRep binaryIcosahedralSubgroup)
    AffineDynkinType.isGraphical_E8 binaryIcosahedralMcKayCharEquiv
    mckayMatrix_binaryIcosahedralSubgroup
end ExceptionalTypesE678
end Quaternion

