module

public import PaperLib.RingTheory.GradedResolution.HomogeneousDepth

import PaperLib.RingTheory.Depth.Exact
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Rauf's Colon Lemma, Herzog's Squarefree Depth Bound, and Concrete Witnesses

Building on `PaperLib.RingTheory.GradedResolution.HomogeneousDepth`, this module proves Rauf's
Proposition 1.2 for monomial ideals, Herzog's degree lower bound on the depth of squarefree
monomial ideals, and concrete `[Nontrivial]` witnesses over `ℚ`:

- **Rauf's colon lemma** (`MvPolynomial.IsMonomialIdeal.sup_X_eq_map_comap_rename_subtype_val`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.colon_X_eq_map_comap_rename_subtype_val`,
  `MvPolynomial.IsMonomialIdeal.depth_idealOfVars_quotient_le_colon_X`,
  `MvPolynomial.IsMonomialIdeal.depth_idealOfVars_le_colon_X`): for any monomial ideal `I` of
  `S = MvPolynomial V K` (`K : Type u`, `V : Type v` finite) and variable `v : V`,
  `depth_𝔪 (S ⧸ I) ≤ depth_𝔪 (S ⧸ I.colon {X v})` and `depth_𝔪 I ≤ depth_𝔪 (I.colon {X v})`.
- **Herzog's squarefree depth lower bound**
  (`MvPolynomial.depth_idealOfVars_ge_of_squarefree_degree_ge`): if every generator in
  `s : Set (Finset V)` has cardinality at least `d`, then
  `(d : ℕ∞) ≤ depth_𝔪 (Ideal.span ((squarefreeMonomial K) '' s))`.
- **Concrete `[Nontrivial]` witnesses** (`MvPolynomial.witness_depth_idealOfVars_finTwo_rat`,
  `MvPolynomial.witness_rauf_herzog_finThree_rat`): explicit computations on `ℚ[X₀, X₁]` and
  `ℚ[X₀, X₁, X₂]` verifying `depth_idealOfVars_self`, equality and strict inequality in Rauf's
  Proposition 1.2, and Herzog's lower bound on the path edge ideal `(X₀ * X₁, X₁ * X₂)`.

## Main declarations

* `MvPolynomial.IsMonomialIdeal.sup_X_eq_map_comap_rename_subtype_val`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.colon_X_eq_map_comap_rename_subtype_val`,
  `MvPolynomial.IsMonomialIdeal.depth_idealOfVars_quotient_le_colon_X`,
  `MvPolynomial.IsMonomialIdeal.depth_idealOfVars_le_colon_X`
* `MvPolynomial.depth_idealOfVars_ge_of_squarefree_degree_ge`
* `MvPolynomial.witness_depth_idealOfVars_finTwo_rat`,
  `MvPolynomial.witness_rauf_herzog_finThree_rat`

## References

* Dorin Popescu, *Depth and minimal number of generators of square free monomial ideals*,
  arXiv:1107.2621 (2011) (source licensed under CC-PDDC).
-/

@[expose] public section

open scoped BigOperators DirectSum Pointwise

universe u v

namespace MvPolynomial

/-! ### 1. Rauf's colon-ideal depth inequality and squarefree colon/sup identities -/

section RaufProposition

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def evNe {R V : Type*} [CommRing R] (v : V) :
    MvPolynomial V R →+* MvPolynomial {u : V // u ≠ v} R :=
  (aeval fun u : V ↦ by classical exact if h : u = v then 0 else X ⟨u, h⟩).toRingHom

private lemma evNe_comp_rename {R V : Type*} [CommRing R] (v : V) :
    (evNe (R := R) v).comp (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom =
      RingHom.id (MvPolynomial {u : V // u ≠ v} R) := by
  classical
  exact MvPolynomial.ringHom_ext (fun c ↦ by simp [evNe])
    fun ⟨u, hu⟩ ↦ by simp [evNe, hu]

private lemma evNe_X_self {R V : Type*} [CommRing R] (v : V) :
    evNe (R := R) v (X v) = 0 := by
  classical
  simp [evNe]

private lemma evNe_X_of_ne {R V : Type*} [CommRing R] {u v : V} (huv : u ≠ v) :
    evNe (R := R) v (X u) = X ⟨u, huv⟩ := by
  classical
  simp [evNe, huv]

private lemma ker_evNe {R V : Type*} [CommRing R] (v : V) :
    RingHom.ker (evNe (R := R) v) = Ideal.span {(X v : MvPolynomial V R)} := by
  classical
  let ιRing : MvPolynomial {u : V // u ≠ v} R →+* MvPolynomial V R :=
    (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
  have hsub : ∀ f : MvPolynomial V R,
      f - ιRing (evNe v f) ∈ Ideal.span {(X v : MvPolynomial V R)} := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C c =>
        have hc : ιRing (evNe v (C c)) = C c := by simp [evNe, ιRing]
        rw [hc, sub_self]; exact Submodule.zero_mem _
      | add p q hp hq =>
        rw [map_add, map_add, add_sub_add_comm]; exact Submodule.add_mem _ hp hq
      | mul_X p u hp =>
        by_cases huv : u = v
        · rw [huv]
          have h0 : evNe v (p * X v) = 0 := by simp [evNe]
          rw [h0, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
        · have hx : ιRing (evNe v (p * X u)) = ιRing (evNe v p) * X u := by
            rw [map_mul, map_mul, show evNe v (X u) = X ⟨u, huv⟩ by simp [evNe, huv]]
            simp [ιRing]
          rw [hx, ← sub_mul]; exact Ideal.mul_mem_right _ _ hp
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker] at hf
    simpa [hf] using hsub f
  · rintro _ rfl; simp [evNe, RingHom.mem_ker]

private lemma isMonomialIdeal_comap_rename_subtype_val {R V : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} (hI : IsMonomialIdeal I) (v : V) :
    IsMonomialIdeal (I.comap (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom) :=
  isMonomialIdeal_iff.mpr fun f' hf' m' hm' ↦ by
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_monomial]
    have hm_supp : m'.mapDomain Subtype.val ∈
        (rename (Subtype.val : {u : V // u ≠ v} → V) f').support := by
      rw [mem_support_iff, coeff_rename_mapDomain Subtype.val Subtype.val_injective]
      exact mem_support_iff.mp hm'
    exact hI.mem_iff.mp hf' _ hm_supp

private lemma mapDomain_comapDomain_subtype_ne {V : Type*} (v : V) {α : V →₀ ℕ} (hα : α v = 0) :
    (α.comapDomain (Subtype.val : {u : V // u ≠ v} → V)
      Subtype.val_injective.injOn).mapDomain Subtype.val = α := by
  classical
  ext u
  by_cases huv : u = v
  · rw [huv, hα, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨⟨w, hw⟩, hwu⟩; exact hw hwu
  · rw [show u = (⟨u, huv⟩ : {w : V // w ≠ v}).val from rfl,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective, Finsupp.comapDomain_apply]

/-- **Monomial variable-addition identity.** For any monomial ideal `I` and variable `v : V`,
`I ⊔ Ideal.span {X v} = (I ∩ S').map ι ⊔ Ideal.span {X v}`,
where `S' = MvPolynomial {u // u ≠ v} R`. -/
theorem IsMonomialIdeal.sup_X_eq_map_comap_rename_subtype_val {R V : Type*}
    [CommSemiring R] {I : Ideal (MvPolynomial V R)} (hI : IsMonomialIdeal I) (v : V) :
    I ⊔ Ideal.span {X v} =
      (I.comap (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom).map
          (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom ⊔
        Ideal.span {X v} := by
  refine le_antisymm (sup_le ?_ le_sup_right)
    (sup_le (Ideal.map_comap_le.trans le_sup_left) le_sup_right)
  conv_lhs => rw [hI.eq_span_monomial]
  rw [Ideal.span_le]
  rintro _ ⟨α, hα, rfl⟩
  by_cases hαv : α v = 0
  · let α' : {u : V // u ≠ v} →₀ ℕ :=
      α.comapDomain (Subtype.val : {u : V // u ≠ v} → V) Subtype.val_injective.injOn
    have hmap : rename (Subtype.val : {u : V // u ≠ v} → V) (monomial α' (1 : R)) =
        monomial α (1 : R) := by rw [rename_monomial, mapDomain_comapDomain_subtype_ne v hαv]
    refine Ideal.mem_sup_left ?_
    dsimp only; rw [← hmap]
    refine Ideal.mem_map_of_mem _ ?_
    change rename (Subtype.val : {u : V // u ≠ v} → V) (monomial α' (1 : R)) ∈ I
    rw [hmap]; exact hα
  · have hmul : monomial α (1 : R) = monomial (α - Finsupp.single v 1) (1 : R) * X v := by
      rw [X, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le]
      exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hαv)
    dsimp only; rw [hmul]
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

private lemma sum_single_one_apply {ι : Type*} [DecidableEq ι] (A : Finset ι) (i : ι) :
    (∑ j ∈ A, Finsupp.single j 1) i = if i ∈ A then 1 else 0 := by
  rw [sum_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · exact fun hnot ↦ absurd hi hnot
  · exact Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne (fun h : i = j ↦ hi (h ▸ hj))

/-- **Squarefree colon extension identity.** For any squarefree monomial ideal `I` and variable
`v : V`, `I.colon {X v}` is extended from `MvPolynomial {u : V // u ≠ v} R`. -/
theorem IsSquarefreeMonomialIdeal.colon_X_eq_map_comap_rename_subtype_val {R V : Type*}
    [CommSemiring R] {I : Ideal (MvPolynomial V R)} (hI : IsSquarefreeMonomialIdeal I) (v : V) :
    I.colon {X v} =
      ((I.colon {X v}).comap (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom).map
        (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom := by
  classical
  refine le_antisymm ?_ Ideal.map_comap_le
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact fun x _ ↦ Subsingleton.elim x 0 ▸ Submodule.zero_mem _
  have hcol_mon : IsMonomialIdeal (I.colon {X v}) := by
    rw [show (X v : MvPolynomial V R) = monomial (Finsupp.single v 1) 1 from rfl]
    exact hI.isMonomialIdeal.isMonomialIdeal_colon_singleton_monomial (Finsupp.single v 1)
  conv_lhs => rw [hcol_mon.eq_span_monomial]
  rw [Ideal.span_le]
  rintro _ ⟨α, hα, rfl⟩
  let α' : V →₀ ℕ := α.update v 0
  have hα'_le : α' ≤ α := fun u ↦ by by_cases huv : u = v <;> simp [α', huv]
  have hα'_col : monomial α' (1 : R) ∈ I.colon {X v} := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul]
    rw [Set.mem_ofPred_eq, Submodule.mem_colon_singleton, smul_eq_mul, X,
      monomial_mul_monomial, one_mul] at hα
    obtain ⟨s, rfl⟩ := isSquarefreeMonomialIdeal_iff.mp hI
    have hsupp : α + Finsupp.single v 1 ∈ (monomial (α + Finsupp.single v 1) (1 : R)).support := by
      rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
    have hI_eq : Ideal.span ((squarefreeMonomial R) '' s) =
        Ideal.span ((fun β : V →₀ ℕ ↦ monomial β (1 : R)) ''
          ((fun A : Finset V ↦ ∑ i ∈ A, Finsupp.single i 1) '' s)) := by
      congr 1; ext p; simp [Set.mem_image, squarefreeMonomial_eq_monomial]
    rw [hI_eq, mem_ideal_span_monomial_image] at hα ⊢
    intro m hm
    rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    obtain ⟨β, ⟨A, hAs, rfl⟩, hβ_le⟩ := hα _ hsupp
    refine ⟨∑ i ∈ A, Finsupp.single i 1, ⟨A, hAs, rfl⟩, fun u ↦ ?_⟩
    have hβu := hβ_le u
    rw [sum_single_one_apply] at hβu ⊢
    by_cases huv : u = v
    · subst huv; split_ifs <;> simp
    · simp only [add_apply, Finsupp.single_apply, huv, ↓reduceIte, add_zero] at hβu
      simpa [α', huv] using hβu
  let α'' : {u : V // u ≠ v} →₀ ℕ :=
    α'.comapDomain (Subtype.val : {u : V // u ≠ v} → V) Subtype.val_injective.injOn
  have hmap : rename (Subtype.val : {u : V // u ≠ v} → V) (monomial α'' (1 : R)) =
      monomial α' (1 : R) := by
    rw [rename_monomial, mapDomain_comapDomain_subtype_ne v (by simp [α'])]
  have hmem' : monomial α' (1 : R) ∈
      ((I.colon {X v}).comap (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom).map
        (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom := by
    rw [← hmap]; refine Ideal.mem_map_of_mem _ ?_
    change (rename (Subtype.val : {u : V // u ≠ v} → V)) (monomial α'' 1) ∈ I.colon {X v}
    rw [hmap]; exact hα'_col
  exact monomial_one_mem_of_le hα'_le hmem'

private lemma eval_ne_mem_comap_of_isMonomialIdeal {R V : Type*} [CommRing R]
    {I : Ideal (MvPolynomial V R)} (hI : IsMonomialIdeal I) (v : V) :
    ∀ f ∈ I, evNe v f ∈ I.comap (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom := by
  classical
  intro f hf
  rw [Ideal.mem_comap, f.as_sum, map_sum, map_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hmI : monomial m (1 : R) ∈ I := hI.mem_iff.mp hf m hm
  by_cases hmv : m v = 0
  · let m' : {u : V // u ≠ v} →₀ ℕ :=
      m.comapDomain (Subtype.val : {u : V // u ≠ v} → V) Subtype.val_injective.injOn
    have hm_eq : rename (Subtype.val : {u : V // u ≠ v} → V) (monomial m' (f.coeff m)) =
        monomial m (f.coeff m) := by rw [rename_monomial, mapDomain_comapDomain_subtype_ne v hmv]
    have hev_m : evNe v (monomial m (f.coeff m)) = monomial m' (f.coeff m) := by
      have h1 : monomial m (f.coeff m) =
          C (f.coeff m) * rename (Subtype.val : {u : V // u ≠ v} → V) (monomial m' 1) := by
        rw [rename_monomial, mapDomain_comapDomain_subtype_ne v hmv, C_mul_monomial, mul_one]
      rw [h1, map_mul, show evNe v (C (f.coeff m)) = C (f.coeff m) by simp [evNe]]
      have hcomp := RingHom.congr_fun (evNe_comp_rename (R := R) v) (monomial m' 1)
      simp only [RingHom.comp_apply, RingHom.id_apply] at hcomp
      change C (f.coeff m) * evNe v ((rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
        (monomial m' 1)) = _
      rw [hcomp, C_mul_monomial, mul_one]
    change (rename (Subtype.val : {u : V // u ≠ v} → V)) (evNe v (monomial m (f.coeff m))) ∈ I
    rw [hev_m, hm_eq, ← mul_one (f.coeff m), ← C_mul_monomial]
    exact Ideal.mul_mem_left _ _ hmI
  · have hmul : monomial m (f.coeff m) =
        monomial (m - Finsupp.single v 1) (f.coeff m) * X v := by
      rw [X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le]
      exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmv)
    rw [hmul, map_mul, show evNe v (X v) = 0 by simp [evNe], mul_zero, map_zero]
    exact I.zero_mem

/-- **Rauf's colon-ideal depth inequality (quotient form).** Over a field `K` and finite variable
type `V`, for every monomial ideal `I` of `S = MvPolynomial V K` and variable `v : V`,
`depth_𝔪 (S ⧸ I) ≤ depth_𝔪 (S ⧸ I.colon {X v})`. -/
theorem IsMonomialIdeal.depth_idealOfVars_quotient_le_colon_X {K : Type u} {V : Type v} [Field K]
    [Finite V] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (v : V) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) ≤
      (idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I.colon {X v})) := by
  classical
  let S := MvPolynomial V K; let V' := {u : V // u ≠ v}; let S' := MvPolynomial V' K
  let 𝔪 := idealOfVars V K; let 𝔪' := coordVarIdeal K {u : V | u ≠ v}; let 𝔪S' := idealOfVars V' K
  let ιRing : S' →+* S := (rename (Subtype.val : V' → V)).toRingHom
  let I' : Ideal S' := I.comap ιRing
  have hI'_mon : IsMonomialIdeal I' := isMonomialIdeal_comap_rename_subtype_val hI v
  let _ : Algebra S' S := ιRing.toAlgebra
  let _ : Module S' (S ⧸ I) := Module.compHom (S ⧸ I) ιRing
  let _ : IsScalarTower S' S (S ⧸ I) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hmap_mS' : 𝔪S'.map ιRing = 𝔪' := by
    dsimp [𝔪', 𝔪S']
    rw [coordVarIdeal_def]
    change (Ideal.span (Set.range X)).map ιRing = Ideal.span (X '' {u : V | u ≠ v})
    rw [Ideal.map_span]
    congr 1; ext p
    simp only [Set.mem_image, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
      exact ⟨u, hu, (rename_X Subtype.val ⟨u, hu⟩).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨X ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, rename_X Subtype.val ⟨u, hu⟩⟩
  have hres : 𝔪S'.depth (ModuleCat.of S' (S ⧸ I)) = 𝔪'.depth (ModuleCat.of S (S ⧸ I)) :=
    hmap_mS' ▸ Ideal.depth_restrictScalars_eq_map 𝔪S'
  let ιQ_hom : S' ⧸ I' →+* S ⧸ I := Ideal.Quotient.lift I' ((Ideal.Quotient.mk I).comp ιRing)
    fun _ hx ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr hx
  let ιQ : S' ⧸ I' →ₗ[S'] S ⧸ I :=
    { toFun := ιQ_hom, map_add' := ιQ_hom.map_add
      map_smul' := fun r x ↦ by
        change ιQ_hom (Ideal.Quotient.mk I' r * x) = _
        rw [ιQ_hom.map_mul]; rfl }
  let pQ_hom : S ⧸ I →+* S' ⧸ I' := Ideal.Quotient.lift I ((Ideal.Quotient.mk I').comp (evNe v))
    fun f hf ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr (eval_ne_mem_comap_of_isMonomialIdeal hI v f hf)
  let pQ : S ⧸ I →ₗ[S'] S' ⧸ I' :=
    { toFun := pQ_hom, map_add' := pQ_hom.map_add
      map_smul' := fun r x ↦ by
        change pQ_hom (Ideal.Quotient.mk I (ιRing r) * x) = _
        have hcomp := RingHom.congr_fun (evNe_comp_rename (R := K) v) r
        simp only [RingHom.comp_apply, RingHom.id_apply] at hcomp
        rw [pQ_hom.map_mul, show pQ_hom (Ideal.Quotient.mk I (ιRing r)) = Ideal.Quotient.mk I' r by
          change Ideal.Quotient.mk I' (evNe v (ιRing r)) = _; rw [hcomp]]
        rfl }
  have hret : pQ.comp ιQ = LinearMap.id := by
    apply LinearMap.ext; intro x
    induction x using Submodule.Quotient.induction_on with | H r =>
    change Ideal.Quotient.mk I' (evNe v (ιRing r)) = Ideal.Quotient.mk I' r
    have hcomp := RingHom.congr_fun (evNe_comp_rename (R := K) v) r
    simp only [RingHom.comp_apply, RingHom.id_apply] at hcomp; rw [hcomp]
  have hcodim : 𝔪.depth (ModuleCat.of S (S ⧸ I)) ≤
      𝔪.depth (ModuleCat.of S (S ⧸ (I ⊔ Ideal.span {X v}))) + 1 := by
    calc 𝔪.depth (ModuleCat.of S (S ⧸ I))
        ≤ 𝔪'.depth (ModuleCat.of S (S ⧸ I)) + 1 :=
          depth_idealOfVars_quotient_le_coordVarIdeal_ne_add_one v hI.isHomogeneous
      _ = 𝔪S'.depth (ModuleCat.of S' (S ⧸ I)) + 1 := by rw [hres]
      _ ≤ 𝔪S'.depth (ModuleCat.of S' (S' ⧸ I')) + 1 := by
          gcongr; exact Ideal.depth_le_of_retract 𝔪S' ιQ pQ hret
      _ = 𝔪.depth (ModuleCat.of S (S ⧸ (I ⊔ Ideal.span {X v}))) + 1 := by
          rw [← depth_idealOfVars_quotient_map_rename_subtype_val_sup_X v hI'_mon.isHomogeneous,
            hI.sup_X_eq_map_comap_rename_subtype_val v]
  let f : S ⧸ I.colon {X v} →ₗ[S] S ⧸ I :=
    Submodule.liftQ (I.colon {X v}) (I.mkQ.comp (LinearMap.mulLeft S (X v))) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, mul_comm]; exact Submodule.mem_colon_singleton.mp hx
  let g : S ⧸ I →ₗ[S] S ⧸ (I ⊔ Ideal.span {X v}) :=
    Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {X v})
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx; induction x using Submodule.Quotient.induction_on with | H a =>
    change I.mkQ (X v * a) = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mul_comm] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_colon_singleton.mpr hx)
  have hfg_ex : Function.Exact f g := by
    intro x; induction x using Submodule.Quotient.induction_on with | H a =>
    change Submodule.mkQ (I ⊔ Ideal.span {X v}) a = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
    refine ⟨fun ⟨b, hbI, c, hcu, hba⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hcu
      refine ⟨Ideal.Quotient.mk (I.colon {X v}) r, ?_⟩
      change Ideal.Quotient.mk I (X v * r) = Ideal.Quotient.mk I a
      rw [Ideal.Quotient.eq, ← hba, mul_comm (X v) r]
      simpa [sub_eq_add_neg] using I.neg_mem hbI
    · induction z using Submodule.Quotient.induction_on with | H r =>
      change Ideal.Quotient.mk I (X v * r) = Ideal.Quotient.mk I a at hz
      rw [Ideal.Quotient.eq] at hz
      exact ⟨a - X v * r, by simpa using I.neg_mem hz, X v * r,
        Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self (X v)), by ring⟩
  exact (le_inf le_rfl hcodim).trans (Ideal.depth_min_snd_trd_add_one_le_fst_of_exact 𝔪 f g hfg_ex
    hf_inj (Submodule.factor_surjective _))

/-- **Rauf's colon-ideal depth inequality (ideal form).** Over a field `K` and finite variable type
`V`, for every monomial ideal `I` of `S = MvPolynomial V K` and variable `v : V`,
`depth_𝔪 I ≤ depth_𝔪 (I.colon {X v})`. -/
theorem IsMonomialIdeal.depth_idealOfVars_le_colon_X {K : Type u} {V : Type v} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (v : V) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) I) ≤
      (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (I.colon {X v} : Ideal _)) := by
  let S := MvPolynomial V K; let 𝔪 := idealOfVars V K
  by_cases hI_bot : I = ⊥
  · subst hI_bot
    have hcol_bot : (⊥ : Ideal S).colon {X v} = ⊥ := by
      ext f; simp [Submodule.mem_colon_singleton, X_ne_zero v]
    rw [hcol_bot]
  by_cases hI_top : I = ⊤
  · subst hI_top; rw [Submodule.top_colon]
  by_cases hcol_top : I.colon {X v} = ⊤
  · have : Fintype V := Fintype.ofFinite V
    let eT : (I.colon {X v} : Ideal S) ≃ₗ[S] S :=
      (LinearEquiv.ofEq _ ⊤ hcol_top).trans Submodule.topEquiv
    rw [Ideal.depth_eq_of_linearEquiv 𝔪 eT, depth_idealOfVars_self,
      depth_idealOfVars_ideal_eq_depth_quotient_add_one hI.isHomogeneous hI_bot hI_top]
    exact Order.add_one_le_of_lt (depth_idealOfVars_quotient_lt_card hI.isHomogeneous hI_bot hI_top)
  have hcol_bot : I.colon {X v} ≠ ⊥ := fun hb ↦
    hI_bot (le_antisymm (hb ▸ Ideal.le_colon) bot_le)
  have hcol_mon : IsMonomialIdeal (I.colon {X v}) := by
    rw [show (X v : S) = monomial (Finsupp.single v 1) 1 from rfl]
    exact hI.isMonomialIdeal_colon_singleton_monomial (Finsupp.single v 1)
  rw [depth_idealOfVars_ideal_eq_depth_quotient_add_one hI.isHomogeneous hI_bot hI_top,
    depth_idealOfVars_ideal_eq_depth_quotient_add_one hcol_mon.isHomogeneous hcol_bot hcol_top]
  gcongr; exact hI.depth_idealOfVars_quotient_le_colon_X v

end RaufProposition

/-! ### 2. Herzog's squarefree depth lower bound -/

section HerzogSquarefreeDepth

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma colon_X_squarefree_eq_map_span {K : Type u} {V : Type v} [Field K]
    (v : V) (s : Set (Finset V)) :
    let V' := {u : V // u ≠ v}
    let emb : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let sCol : Set (Finset V') := by
      classical exact {B : Finset V' | B.map emb ∈ s ∨ insert v (B.map emb) ∈ s}
    (Ideal.span ((squarefreeMonomial K) '' s)).colon {X v} =
      (Ideal.span ((squarefreeMonomial K) '' sCol)).map
        (rename (Subtype.val : V' → V)).toRingHom := by
  classical
  intro V' emb sCol
  let I : Ideal (MvPolynomial V K) := Ideal.span ((squarefreeMonomial K) '' s)
  let J' : Ideal (MvPolynomial V' K) := Ideal.span ((squarefreeMonomial K) '' sCol)
  have hI_sqf : IsSquarefreeMonomialIdeal I := isSquarefreeMonomialIdeal_span_image s
  have hJ'_mon : IsMonomialIdeal J' := (isSquarefreeMonomialIdeal_span_image sCol).isMonomialIdeal
  rw [hI_sqf.colon_X_eq_map_comap_rename_subtype_val v]
  congr 1
  have hcol_mon : IsMonomialIdeal (I.colon {X v}) := by
    rw [show (X v : MvPolynomial V K) = monomial (Finsupp.single v 1) 1 from rfl]
    exact hI_sqf.isMonomialIdeal.isMonomialIdeal_colon_singleton_monomial _
  refine ((isMonomialIdeal_comap_rename_subtype_val hcol_mon v).ext_iff hJ'_mon).mpr fun β ↦ ?_
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_monomial,
    Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul]
  have hI_eq : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) ''
      ((fun A : Finset V ↦ ∑ i ∈ A, Finsupp.single i 1) '' s)) := by
    dsimp [I]; congr 1; ext p; simp [Set.mem_image, squarefreeMonomial_eq_monomial]
  have hJ'_eq : J' = Ideal.span ((fun γ : V' →₀ ℕ ↦ monomial γ (1 : K)) ''
      ((fun B : Finset V' ↦ ∑ u ∈ B, Finsupp.single u 1) '' sCol)) := by
    dsimp [J']; congr 1; ext p; simp [Set.mem_image, squarefreeMonomial_eq_monomial]
  rw [hI_eq, hJ'_eq, mem_ideal_span_monomial_image, mem_ideal_span_monomial_image]
  have hsupp₁ : β.mapDomain Subtype.val + Finsupp.single v 1 ∈
      (monomial (β.mapDomain Subtype.val + Finsupp.single v 1) (1 : K)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  have hsupp₂ : β ∈ (monomial β (1 : K)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    obtain ⟨γ, ⟨A, hAs, rfl⟩, hγ_le⟩ := h _ hsupp₁
    let B : Finset V' := (A.erase v).subtype (· ≠ v)
    have hB_map : B.map emb = A.erase v := by
      ext u; simp only [B, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ Finset.mem_subtype.mp hw,
        fun h ↦ ⟨⟨u, (Finset.mem_erase.mp h).1⟩, Finset.mem_subtype.mpr h, rfl⟩⟩
    have hB_mem : B ∈ sCol := by
      dsimp [sCol]; rw [hB_map]
      exact if hvA : v ∈ A then Or.inr (by simpa [Finset.insert_erase hvA] using hAs)
        else Or.inl (by simpa [Finset.erase_eq_of_notMem hvA] using hAs)
    refine ⟨∑ u ∈ B, Finsupp.single u 1, ⟨B, hB_mem, rfl⟩, fun u ↦ ?_⟩
    rw [sum_single_one_apply]
    split_ifs with huB
    · have hγu := hγ_le u.val
      have huA := Finset.erase_subset v A (Finset.mem_subtype.mp huB)
      simp only [sum_single_one_apply, huA, ↓reduceIte, add_apply,
        Finsupp.mapDomain_apply_of_injective Subtype.val_injective, Finsupp.single_apply,
        u.property, add_zero] at hγu
      exact hγu
    · exact Nat.zero_le _
  · rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    obtain ⟨γ, ⟨B, hBs, rfl⟩, hγ_le⟩ := h _ hsupp₂
    rcases hBs with hBs | hBs
    · refine ⟨∑ i ∈ B.map emb, Finsupp.single i 1, ⟨B.map emb, hBs, rfl⟩, fun i ↦ ?_⟩
      rw [sum_single_one_apply]; split_ifs with hi
      · obtain ⟨u, huB, rfl⟩ := Finset.mem_map.mp hi
        have hγu := hγ_le u
        simp only [sum_single_one_apply, huB, ↓reduceIte] at hγu
        dsimp [emb]
        rw [add_apply, Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
        exact hγu.trans (Nat.le_add_right _ _)
      · exact Nat.zero_le _
    · refine ⟨∑ i ∈ insert v (B.map emb), Finsupp.single i 1,
        ⟨insert v (B.map emb), hBs, rfl⟩, fun i ↦ ?_⟩
      rw [sum_single_one_apply]; split_ifs with hi
      · rw [add_apply]
        rcases Finset.mem_insert.mp hi with rfl | hi_map
        · simp
        · obtain ⟨u, huB, rfl⟩ := Finset.mem_map.mp hi_map
          have hγu := hγ_le u
          simp only [sum_single_one_apply, huB, ↓reduceIte] at hγu
          dsimp [emb]
          rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
          exact hγu.trans (Nat.le_add_right _ _)
      · exact Nat.zero_le _

private lemma comap_squarefree_eq_span {K : Type u} {V : Type v} [Field K]
    (v : V) (s : Set (Finset V)) :
    let V' := {u : V // u ≠ v}
    let emb : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let s' : Set (Finset V') := {B : Finset V' | B.map emb ∈ s}
    (Ideal.span ((squarefreeMonomial K) '' s)).comap
        (rename (Subtype.val : V' → V)).toRingHom =
      Ideal.span ((squarefreeMonomial K) '' s') := by
  classical
  intro V' emb s'
  let I : Ideal (MvPolynomial V K) := Ideal.span ((squarefreeMonomial K) '' s)
  let I' : Ideal (MvPolynomial V' K) := Ideal.span ((squarefreeMonomial K) '' s')
  have hI_mon : IsMonomialIdeal I := (isSquarefreeMonomialIdeal_span_image s).isMonomialIdeal
  have hI'_mon : IsMonomialIdeal I' := (isSquarefreeMonomialIdeal_span_image s').isMonomialIdeal
  refine ((isMonomialIdeal_comap_rename_subtype_val hI_mon v).ext_iff hI'_mon).mpr fun β ↦ ?_
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_monomial]
  have hI_eq : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) ''
      ((fun A : Finset V ↦ ∑ i ∈ A, Finsupp.single i 1) '' s)) := by
    dsimp [I]; congr 1; ext p; simp [Set.mem_image, squarefreeMonomial_eq_monomial]
  have hI'_eq : I' = Ideal.span ((fun γ : V' →₀ ℕ ↦ monomial γ (1 : K)) ''
      ((fun B : Finset V' ↦ ∑ u ∈ B, Finsupp.single u 1) '' s')) := by
    dsimp [I']; congr 1; ext p; simp [Set.mem_image, squarefreeMonomial_eq_monomial]
  rw [hI_eq, hI'_eq, mem_ideal_span_monomial_image, mem_ideal_span_monomial_image]
  have hsupp₁ : β.mapDomain Subtype.val ∈ (monomial (β.mapDomain Subtype.val) (1 : K)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  have hsupp₂ : β ∈ (monomial β (1 : K)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    obtain ⟨γ, ⟨A, hAs, rfl⟩, hγ_le⟩ := h _ hsupp₁
    have hvA : v ∉ A := fun hvA ↦ by
      have hγv := hγ_le v
      rw [Finsupp.mapDomain_of_notMem_range] at hγv
      · simp only [sum_single_one_apply, hvA, ↓reduceIte] at hγv; omega
      · rintro ⟨⟨w, hw⟩, hwu⟩; exact hw hwu
    let B : Finset V' := A.subtype (· ≠ v)
    have hB_map : B.map emb = A := by
      ext u; simp only [B, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨w, hw, hwu⟩ ↦ hwu ▸ Finset.mem_subtype.mp hw,
        fun huA ↦ ⟨⟨u, fun h ↦ hvA (h ▸ huA)⟩, Finset.mem_subtype.mpr huA, rfl⟩⟩
    refine ⟨∑ u ∈ B, Finsupp.single u 1, ⟨B, by simpa [s', hB_map] using hAs, rfl⟩, fun u ↦ ?_⟩
    rw [sum_single_one_apply]; split_ifs with huB
    · have hγu := hγ_le u.val
      simp only [sum_single_one_apply, Finset.mem_subtype.mp huB, ↓reduceIte,
        Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at hγu
      exact hγu
    · exact Nat.zero_le _
  · rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    obtain ⟨γ, ⟨B, hBs, rfl⟩, hγ_le⟩ := h _ hsupp₂
    refine ⟨∑ i ∈ B.map emb, Finsupp.single i 1, ⟨B.map emb, hBs, rfl⟩, fun i ↦ ?_⟩
    rw [sum_single_one_apply]; split_ifs with hi
    · obtain ⟨u, huB, rfl⟩ := Finset.mem_map.mp hi
      have hγu := hγ_le u
      simp only [sum_single_one_apply, huB, ↓reduceIte] at hγu
      dsimp [emb]
      rwa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    · exact Nat.zero_le _

private noncomputable def colonXEquivInfX {K : Type u} {V : Type v} [Field K]
    (I : Ideal (MvPolynomial V K)) (v : V) :
    (I.colon {X v} : Ideal (MvPolynomial V K)) ≃ₗ[MvPolynomial V K]
      (I ⊓ Ideal.span {X v} : Ideal (MvPolynomial V K)) :=
  let f : (I.colon {X v} : Ideal (MvPolynomial V K)) →ₗ[MvPolynomial V K]
      (I ⊓ Ideal.span {X v} : Ideal (MvPolynomial V K)) :=
    { toFun := fun y ↦ ⟨X v * y.val,
        ⟨mul_comm (X v) y.val ▸ Submodule.mem_colon_singleton.mp y.property,
          Ideal.mul_mem_right y.val _ (Ideal.mem_span_singleton_self (X v))⟩⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (mul_add (X v) y₁.val y₂.val)
      map_smul' := fun r y ↦ Subtype.ext (by change X v * (r * y.val) = r * (X v * y.val); ring) }
  LinearEquiv.ofBijective f
    ⟨fun y₁ y₂ h ↦ by
      have h' : X v * y₁.val = X v * y₂.val := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel₀ (X_ne_zero v) h'),
     fun ⟨z, hzI, hzX⟩ ↦ by
       obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hzX
       exact ⟨⟨y, Submodule.mem_colon_singleton.mpr hzI⟩, Subtype.ext (mul_comm (X v) y)⟩⟩

private noncomputable def idealInfSpanX {K : Type u} {V : Type v} [CommRing K]
    (I : Ideal (MvPolynomial V K)) (v : V) : Submodule (MvPolynomial V K) I :=
  Submodule.comap I.subtype (I ⊓ Ideal.span {X v} : Ideal (MvPolynomial V K))

private lemma depth_map_ringHom.{w} {A B M N : Type w} [CommRing A] [CommRing B]
    [IsNoetherianRing B] (f : A →+* B) (I : Ideal A) (J : Ideal B) (hIJ : I.map f = J)
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [Module.Finite B N]
    (φ : M ≃+ N) (hsmul : ∀ (a : A) (m : M), φ (a • m) = f a • φ m) :
    Ideal.depth I (ModuleCat.of A M) = Ideal.depth J (ModuleCat.of B N) := by
  let _ : Algebra A B := f.toAlgebra
  let _ : Module A N := Module.compHom N f
  let _ : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let φL : M ≃ₗ[A] N := { φ with map_smul' := hsmul }
  subst hIJ
  exact (Ideal.depth_eq_of_linearEquiv I φL).trans (Ideal.depth_restrictScalars_eq_map I)

private lemma depth_ideal_quot_inf_X_eq_comap {K : Type u} {V : Type v} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (v : V) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (I ⧸ idealInfSpanX I v)) =
      (idealOfVars {u : V // u ≠ v} K).depth (ModuleCat.of (MvPolynomial {u : V // u ≠ v} K)
        (I.comap (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom :
          Ideal (MvPolynomial {u : V // u ≠ v} K))) := by
  classical
  let S := MvPolynomial V K; let V' := {u : V // u ≠ v}; let S' := MvPolynomial V' K
  let 𝔪 := idealOfVars V K; let 𝔪' := idealOfVars V' K
  let ιRing : S' →+* S := (rename (Subtype.val : V' → V)).toRingHom
  let I' : Ideal S' := I.comap ιRing
  let φAdd : I →+ I' :=
    { toFun := fun x ↦ ⟨evNe v x.val, eval_ne_mem_comap_of_isMonomialIdeal hI v x.val x.property⟩
      map_zero' := Subtype.ext (map_zero (evNe v))
      map_add' := fun x y ↦ Subtype.ext ((evNe v).map_add x.val y.val) }
  have hker : AddMonoidHom.ker φAdd = (idealInfSpanX I v).toAddSubgroup := by
    ext ⟨x, hx⟩
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, Submodule.mem_toAddSubgroup,
      idealInfSpanX, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf]
    change evNe v x = 0 ↔ x ∈ I ∧ x ∈ Ideal.span {(X v : S)}
    rw [← RingHom.mem_ker, ker_evNe]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hsurj : Function.Surjective φAdd := fun ⟨y, hy⟩ ↦
    ⟨⟨ιRing y, hy⟩, Subtype.ext (RingHom.congr_fun (evNe_comp_rename (R := K) v) y)⟩
  let eAdd : (I ⧸ idealInfSpanX I v) ≃+ I' :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φAdd hsurj)
  have hmap_m : 𝔪.map (evNe (R := K) v) = 𝔪' := by
    change (Ideal.span (Set.range (X : V → S))).map (evNe (R := K) v) =
      Ideal.span (Set.range (X : V' → S'))
    rw [Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      by_cases huv : u = v
      · rw [huv, evNe_X_self]; exact Ideal.zero_mem _
      · rw [evNe_X_of_ne huv]; exact Ideal.subset_span ⟨(⟨u, huv⟩ : V'), rfl⟩
    · rintro _ ⟨⟨u, hu⟩, rfl⟩
      exact Ideal.subset_span ⟨X u, ⟨u, rfl⟩, evNe_X_of_ne hu⟩
  refine depth_map_ringHom (evNe (R := K) v) 𝔪 𝔪' hmap_m eAdd fun r x ↦ ?_
  induction x using Submodule.Quotient.induction_on with | H x =>
  change eAdd (Submodule.Quotient.mk (r • x)) = evNe v r • eAdd (Submodule.Quotient.mk x)
  apply Subtype.ext
  change evNe v (r * x.val) = evNe v r * evNe v x.val
  exact (evNe v).map_mul r x.val

/-- **Herzog's squarefree depth lower bound.** Over a field `K` and finite variable type `V`, if
every generator in `s : Set (Finset V)` has cardinality at least `d`, then the squarefree monomial
ideal `I = Ideal.span ((squarefreeMonomial K) '' s)` satisfies `(d : ℕ∞) ≤ depth_𝔪 I`. -/
theorem depth_idealOfVars_ge_of_squarefree_degree_ge {K : Type u} {V : Type v} [Field K] [Finite V]
    (d : ℕ) (s : Set (Finset V)) (hs : ∀ A ∈ s, d ≤ A.card) :
    (d : ℕ∞) ≤ (idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K) (Ideal.span ((squarefreeMonomial K) '' s))) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices key : ∀ (n : ℕ) (V : Type v) [Fintype V], Fintype.card V = n →
      ∀ (d : ℕ) (s : Set (Finset V)), (∀ A ∈ s, d ≤ A.card) →
      (d : ℕ∞) ≤ (idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (Ideal.span ((squarefreeMonomial K) '' s))) from
    key (Fintype.card V) V rfl d s hs
  intro n
  induction n with
  | zero =>
    intro V _ hcard d s hs
    cases d with
    | zero => exact zero_le
    | succ d' =>
      have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
        have hle := hs A hA; have hA0 : A.card ≤ Fintype.card V := A.card_le_univ; omega
      subst hs_empty
      have hbot : (Ideal.span ((squarefreeMonomial K) '' (∅ : Set (Finset V))) :
          Ideal (MvPolynomial V K)) = ⊥ := by simp
      have : Subsingleton (Ideal.span ((squarefreeMonomial K) '' (∅ : Set (Finset V))) :
          Ideal (MvPolynomial V K)) := hbot ▸ inferInstance
      rw [Ideal.depth_eq_top_of_subsingleton]; exact le_top
  | succ m ih =>
    intro V _ hcard d s hs
    cases d with
    | zero => exact zero_le
    | succ d' =>
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (hcard ▸ Nat.succ_pos m : 0 < Fintype.card V)
      let S := MvPolynomial V K; let V' := {u : V // u ≠ v}; let S' := MvPolynomial V' K
      let 𝔪 := idealOfVars V K; let 𝔪' := idealOfVars V' K
      let emb : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      let I : Ideal S := Ideal.span ((squarefreeMonomial K) '' s)
      have hcard' : Fintype.card V' = m := by
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        have h := Fintype.card_subtype_compl (fun u : V ↦ u = v)
        rw [show Fintype.card {u : V // u = v} = 1 from Fintype.card_unique,
          Fintype.card_congr (Equiv.refl V'), hcard] at h
        omega
      let sCol : Set (Finset V') := {B : Finset V' | B.map emb ∈ s ∨ insert v (B.map emb) ∈ s}
      let J' : Ideal S' := Ideal.span ((squarefreeMonomial K) '' sCol)
      have hJ'_hom : J'.IsHomogeneous (homogeneousSubmodule V' K) :=
        (isSquarefreeMonomialIdeal_span_image sCol).isHomogeneous
      have hsCol_deg : ∀ B ∈ sCol, d' ≤ B.card := by
        intro B hB; rcases hB with hB | hB
        · have h := hs _ hB; rw [Finset.card_map] at h; omega
        · have h := hs _ hB
          have hvB : v ∉ B.map emb := fun hm ↦ by
            obtain ⟨⟨_, hu⟩, _, hwu⟩ := Finset.mem_map.mp hm; exact hu hwu
          rw [Finset.card_insert_of_notMem hvB, Finset.card_map] at h; omega
      have hinf_ge : ((d' + 1 : ℕ) : ℕ∞) ≤
          𝔪.depth (ModuleCat.of S (I ⊓ Ideal.span {X v} : Ideal S)) := by
        rw [← Ideal.depth_eq_of_linearEquiv 𝔪 (colonXEquivInfX I v),
          colon_X_squarefree_eq_map_span v s,
          depth_idealOfVars_ideal_map_rename_subtype_val v hJ'_hom, Nat.cast_succ]
        gcongr
        exact ih V' hcard' d' sCol hsCol_deg
      let s' : Set (Finset V') := {B : Finset V' | B.map emb ∈ s}
      let I' : Ideal S' := Ideal.span ((squarefreeMonomial K) '' s')
      have hI'_ge : ((d' + 1 : ℕ) : ℕ∞) ≤ 𝔪'.depth (ModuleCat.of S' I') :=
        ih V' hcard' (d' + 1) s' fun B hB ↦ by simpa [Finset.card_map] using hs _ hB
      have hI_mon : IsMonomialIdeal I := (isSquarefreeMonomialIdeal_span_image s).isMonomialIdeal
      have hquot_ge : ((d' + 1 : ℕ) : ℕ∞) ≤ 𝔪.depth (ModuleCat.of S (I ⧸ idealInfSpanX I v)) := by
        rw [depth_ideal_quot_inf_X_eq_comap hI_mon v]
        have hcomap_eq : I.comap (rename (Subtype.val : V' → V)).toRingHom = I' :=
          comap_squarefree_eq_span v s
        rw [← hcomap_eq] at hI'_ge
        exact hI'_ge
      let incl : (I ⊓ Ideal.span {X v} : Ideal S) →ₗ[S] I := Submodule.inclusion inf_le_left
      let proj : I →ₗ[S] I ⧸ idealInfSpanX I v := (idealInfSpanX I v).mkQ
      have hexact : Function.Exact incl proj := fun x ↦ by
        refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
        · change (idealInfSpanX I v).mkQ x = 0 at hx
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, idealInfSpanX,
            Submodule.mem_comap] at hx
          exact ⟨⟨x.val, hx⟩, rfl⟩
        · rw [← hy]
          change (idealInfSpanX I v).mkQ (incl y) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, idealInfSpanX,
            Submodule.mem_comap]
          exact y.property
      exact (le_inf hinf_ge hquot_ge).trans
        (Ideal.depth_min_fst_trd_le_snd_of_exact 𝔪 incl proj hexact
          (Submodule.inclusion_injective inf_le_left) (Submodule.mkQ_surjective _))

end HerzogSquarefreeDepth

/-! ### 3. Concrete `[Nontrivial]` polynomial depth witnesses over `ℚ` -/

section ConcreteWitnesses

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma depth_idealOfVars_quotient_self {V : Type*} :
    (idealOfVars V ℚ).depth
      (ModuleCat.of (MvPolynomial V ℚ) (MvPolynomial V ℚ ⧸ idealOfVars V ℚ)) = 0 := by
  rw [Ideal.depth_eq_zero_iff_torsionBySet_ne_bot, Submodule.ne_bot_iff]
  refine ⟨Ideal.Quotient.mk (idealOfVars V ℚ) 1, ?_, ?_⟩
  · rw [Submodule.mem_torsionBySet_iff]; rintro ⟨r, hr⟩
    change Ideal.Quotient.mk (idealOfVars V ℚ) (r * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact hr
  · rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact (isMaximal_idealOfVars V ℚ).isPrime.one_notMem

private lemma depth_idealOfVars_quotient_span_X_finTwo (v : Fin 2) :
    (idealOfVars (Fin 2) ℚ).depth (ModuleCat.of (MvPolynomial (Fin 2) ℚ)
      (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {(X v : MvPolynomial (Fin 2) ℚ)})) = 1 := by
  let V' := {u : Fin 2 // u ≠ v}
  have h := depth_idealOfVars_quotient_map_rename_subtype_val_sup_X v
    (Ideal.IsHomogeneous.bot (homogeneousSubmodule V' ℚ))
  rw [Ideal.map_bot, bot_sup_eq] at h; rw [h]
  rw [Ideal.depth_eq_of_linearEquiv _ (Submodule.quotEquivOfEqBot (⊥ : Ideal (MvPolynomial V' ℚ))
    rfl), depth_idealOfVars_self]
  have hc := Fintype.card_subtype_compl (fun u : Fin 2 ↦ u = v)
  rw [show Fintype.card {u : Fin 2 // u = v} = 1 from Fintype.card_unique, Fintype.card_fin] at hc
  rw [show Fintype.card V' = 1 by omega, Nat.cast_one]

/-- Concrete `[Nontrivial]` witness on `ℚ[X₀, X₁]`: `idealOfVars` has self-depth `2`, while for
the non-squarefree monomial ideal `I = (X₀ ^ 2, X₀ * X₁)`, Rauf's colon-ideal depth inequality
gives equality `0 = 0` at `X₀` and strict inequality `0 < 1` at `X₁`. -/
theorem witness_depth_idealOfVars_finTwo_rat :
    let S := MvPolynomial (Fin 2) ℚ
    let 𝔪 := idealOfVars (Fin 2) ℚ
    let I : Ideal S := Ideal.span {X 0 ^ 2, X 0 * X 1}
    𝔪.depth (ModuleCat.of S S) = 2 ∧
      IsMonomialIdeal I ∧
      𝔪.depth (ModuleCat.of S (S ⧸ I)) = 0 ∧
      𝔪.depth (ModuleCat.of S (S ⧸ I.colon {X 0})) = 0 ∧
      𝔪.depth (ModuleCat.of S (S ⧸ I)) < 𝔪.depth (ModuleCat.of S (S ⧸ I.colon {X 1})) ∧
      𝔪.depth (ModuleCat.of S (S ⧸ I.colon {X 1})) = 1 := by
  classical
  intro S 𝔪 I
  have hself : 𝔪.depth (ModuleCat.of S S) = 2 := by
    simpa using depth_idealOfVars_self (K := ℚ) (V := Fin 2)
  have hI_eq : I = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1}) := by
    dsimp [I]; congr 1; ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    have hmul : (X (0 : Fin 2) : S) * X 1 =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      rw [X, X, monomial_mul_monomial, mul_one]
    rw [X_pow_eq_monomial, hmul]
    exact ⟨fun h ↦ h.elim (fun hp ↦ hp ▸ ⟨_, Or.inl rfl, rfl⟩) (fun hp ↦ hp ▸ ⟨_, Or.inr rfl, rfl⟩),
      by rintro ⟨_, (rfl | rfl), rfl⟩ <;> simp⟩
  have hI_mon : IsMonomialIdeal I := hI_eq ▸ isMonomialIdeal_span_monomial_image _
  have hI_mem_iff (α : Fin 2 →₀ ℕ) :
      monomial α (1 : ℚ) ∈ I ↔ 2 ≤ α 0 ∨ (1 ≤ α 0 ∧ 1 ≤ α 1) := by
    rw [hI_eq, mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, Finsupp.single_le_iff]
    refine or_congr Iff.rfl ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> simp <;> omega⟩
    · have := h 0; simp at this; omega
    · have := h 1; simp at this; omega
  have hm_mon : IsMonomialIdeal 𝔪 := by
    have h := isMonomialIdeal_coordVarIdeal ℚ (Set.univ : Set (Fin 2))
    rwa [coordVarIdeal_univ] at h
  have hcol0_mon : IsMonomialIdeal (I.colon {X 0}) := by
    rw [show (X (0 : Fin 2) : S) = monomial (Finsupp.single 0 1) 1 from rfl]
    exact hI_mon.isMonomialIdeal_colon_singleton_monomial _
  have hcol0 : I.colon {X 0} = 𝔪 := by
    refine (hcol0_mon.ext_iff hm_mon).mpr fun α ↦ ?_
    dsimp [𝔪]
    rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul,
      hI_mem_iff, ← coordVarIdeal_univ ℚ (ι := Fin 2), mem_coordVarIdeal_iff, support_monomial,
      ite_eq_right one_ne_zero]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_univ, true_and, add_apply,
      Finsupp.single_apply, Fin.isValue]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h0 | ⟨_, h1⟩
      · exact ⟨0, by simp at h0; omega⟩
      · exact ⟨1, by simp at h1; omega⟩
    · obtain ⟨i, hi⟩ := h
      fin_cases i
      · exact Or.inl (by simp at hi ⊢; omega)
      · exact Or.inr ⟨by simp, by simp at hi ⊢; omega⟩
  have hcol1_mon : IsMonomialIdeal (I.colon {X 1}) := by
    rw [show (X (1 : Fin 2) : S) = monomial (Finsupp.single 1 1) 1 from rfl]
    exact hI_mon.isMonomialIdeal_colon_singleton_monomial _
  have hspan0_mon : IsMonomialIdeal (Ideal.span {(X (0 : Fin 2) : S)}) := by
    rw [← Set.image_singleton (f := X), ← coordVarIdeal_def]
    exact isMonomialIdeal_coordVarIdeal ℚ {0}
  have hcol1 : I.colon {X 1} = Ideal.span {X 0} := by
    refine (hcol1_mon.ext_iff hspan0_mon).mpr fun α ↦ ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul,
      hI_mem_iff, ← Set.image_singleton (f := X),
      mem_ideal_span_X_image, support_monomial, ite_eq_right one_ne_zero]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_singleton_iff, exists_eq_left,
      add_apply, Finsupp.single_apply, Fin.isValue]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero]
    omega
  have hdepth_I : 𝔪.depth (ModuleCat.of S (S ⧸ I)) = 0 := by
    rw [Ideal.depth_eq_zero_iff_torsionBySet_ne_bot, Submodule.ne_bot_iff]
    refine ⟨Ideal.Quotient.mk I (X 0), ?_, ?_⟩
    · rw [Submodule.mem_torsionBySet_iff]; rintro ⟨r, hr⟩
      rw [← hcol0] at hr
      change Ideal.Quotient.mk I (r * X 0) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul] at hr
      exact mul_comm r (X 0) ▸ hr
    · rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
      intro hmem
      have h0 := (hI_mem_iff (Finsupp.single 0 1)).mp (by simpa [X] using hmem)
      simp at h0
  have hdepth_col0 : 𝔪.depth (ModuleCat.of S (S ⧸ I.colon {X 0})) = 0 := by
    rw [hcol0]; exact depth_idealOfVars_quotient_self
  have hdepth_col1 : 𝔪.depth (ModuleCat.of S (S ⧸ I.colon {X 1})) = 1 := by
    rw [hcol1]; exact depth_idealOfVars_quotient_span_X_finTwo 0
  refine ⟨hself, hI_mon, hdepth_I, hdepth_col0, ?_, hdepth_col1⟩
  rw [hdepth_I, hdepth_col1]; decide

/-- Concrete `[Nontrivial]` witness on `ℚ[X₀, X₁, X₂]` for the path edge ideal
`I = (X₀ * X₁, X₁ * X₂)`: verifies `depth_idealOfVars_self = 3`, Mayer–Vietoris quotient depth
`depth (S ⧸ I) = 1`, equality `1 = 1` at `X₁` and strict inequality `1 < 2` at `X₀` in Rauf's
colon-ideal depth inequality, and Herzog's squarefree depth lower bound `2 ≤ depth I` (attained
with `depth I = 2`). -/
theorem witness_rauf_herzog_finThree_rat :
    let S := MvPolynomial (Fin 3) ℚ
    let 𝔪 := idealOfVars (Fin 3) ℚ
    let s : Set (Finset (Fin 3)) := {{0, 1}, {1, 2}}
    let I : Ideal S := Ideal.span ((squarefreeMonomial ℚ) '' s)
    𝔪.depth (ModuleCat.of S S) = 3 ∧
      I = Ideal.span {X 0 * X 1, X 1 * X 2} ∧
      𝔪.depth (ModuleCat.of S (S ⧸ I)) = 1 ∧
      𝔪.depth (ModuleCat.of S (S ⧸ I.colon {X 1})) = 1 ∧
      𝔪.depth (ModuleCat.of S (S ⧸ I)) < 𝔪.depth (ModuleCat.of S (S ⧸ I.colon {X 0})) ∧
      𝔪.depth (ModuleCat.of S (S ⧸ I.colon {X 0})) = 2 ∧
      (2 : ℕ∞) ≤ 𝔪.depth (ModuleCat.of S I) ∧
      𝔪.depth (ModuleCat.of S I) = 2 := by
  classical
  intro S 𝔪 s I
  have hself : 𝔪.depth (ModuleCat.of S S) = 3 := by
    simpa using depth_idealOfVars_self (K := ℚ) (V := Fin 3)
  have hI_sqf : IsSquarefreeMonomialIdeal I := isSquarefreeMonomialIdeal_span_image s
  have hI_mon : IsMonomialIdeal I := hI_sqf.isMonomialIdeal
  have hI_span : I = Ideal.span {X 0 * X 1, X 1 * X 2} := by
    dsimp [I, s]; congr 1; ext p
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    have h01 : squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)) = X 0 * X 1 := by
      rw [squarefreeMonomial_def, Finset.prod_pair (by decide)]
    have h12 : squarefreeMonomial ℚ ({1, 2} : Finset (Fin 3)) = X 1 * X 2 := by
      rw [squarefreeMonomial_def, Finset.prod_pair (by decide)]
    refine ⟨?_, ?_⟩
    · rintro ⟨A, rfl | rfl, rfl⟩
      · exact Or.inl h01
      · exact Or.inr h12
    · rintro (rfl | rfl)
      · exact ⟨{0, 1}, Or.inl rfl, h01⟩
      · exact ⟨{1, 2}, Or.inr rfl, h12⟩
  have hI_mem_iff (α : Fin 3 →₀ ℕ) :
      monomial α (1 : ℚ) ∈ I ↔ (1 ≤ α 0 ∧ 1 ≤ α 1) ∨ (1 ≤ α 1 ∧ 1 ≤ α 2) := by
    have hI_eq : I = Ideal.span ((fun γ : Fin 3 →₀ ℕ ↦ monomial γ (1 : ℚ)) ''
        {Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 1 + Finsupp.single 2 1}) := by
      rw [hI_span]; congr 1; ext p
      have h01 : (X (0 : Fin 3) : S) * X 1 =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
        rw [X, X, monomial_mul_monomial, mul_one]
      have h12 : (X (1 : Fin 3) : S) * X 2 =
          monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
        rw [X, X, monomial_mul_monomial, mul_one]
      rw [h01, h12]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
      exact ⟨fun h ↦ h.elim (fun hp ↦ hp ▸ ⟨_, Or.inl rfl, rfl⟩)
          (fun hp ↦ hp ▸ ⟨_, Or.inr rfl, rfl⟩),
        by rintro ⟨_, (rfl | rfl), rfl⟩ <;> simp⟩
    rw [hI_eq, mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left]
    exact or_congr
      ⟨fun h ↦ ⟨by have := h 0; simp at this; omega, by have := h 1; simp at this; omega⟩,
        fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> simp <;> omega⟩
      ⟨fun h ↦ ⟨by have := h 1; simp at this; omega, by have := h 2; simp at this; omega⟩,
        fun ⟨h1, h2⟩ i ↦ by fin_cases i <;> simp <;> omega⟩
  let J₁ : Ideal S := coordVarIdeal ℚ {1}; let J₂ : Ideal S := coordVarIdeal ℚ {0, 2}
  have hI_eq_inf : I = J₁ ⊓ J₂ := by
    refine (hI_mon.ext_iff ((isMonomialIdeal_coordVarIdeal ℚ _).inf
      (isMonomialIdeal_coordVarIdeal ℚ _))).mpr fun α ↦ ?_
    rw [Submodule.mem_inf, hI_mem_iff, mem_coordVarIdeal_iff, mem_coordVarIdeal_iff,
      support_monomial, ite_eq_right one_ne_zero]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_singleton_iff, Set.mem_insert_iff,
      exists_eq_left]
    refine ⟨fun h ↦ ?_, fun ⟨h1, i, hi, hai⟩ ↦ ?_⟩
    · rcases h with ⟨h0, h1⟩ | ⟨h1, h2⟩
      · exact ⟨by omega, 0, Or.inl rfl, by omega⟩
      · exact ⟨by omega, 2, Or.inr rfl, by omega⟩
    · rcases hi with rfl | rfl
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  have hcol1 : I.colon {X 1} = J₂ := by
    have hcol1_mon : IsMonomialIdeal (I.colon {X 1}) := by
      rw [show (X (1 : Fin 3) : S) = monomial (Finsupp.single 1 1) 1 from rfl]
      exact hI_mon.isMonomialIdeal_colon_singleton_monomial _
    refine (hcol1_mon.ext_iff (isMonomialIdeal_coordVarIdeal ℚ _)).mpr fun α ↦ ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul, hI_mem_iff,
      mem_coordVarIdeal_iff, support_monomial, ite_eq_right one_ne_zero]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      add_apply, Finsupp.single_apply]
    refine ⟨fun h ↦ ?_, fun ⟨i, hi, hai⟩ ↦ ?_⟩
    · rcases h with ⟨h0, _⟩ | ⟨_, h2⟩
      · exact ⟨0, Or.inl rfl, by simp only [Fin.reduceEq, ↓reduceIte, add_zero] at h0; omega⟩
      · exact ⟨2, Or.inr rfl, by simp only [Fin.reduceEq, ↓reduceIte, add_zero] at h2; omega⟩
    · rcases hi with rfl | rfl
      · exact Or.inl ⟨by simp only [Fin.reduceEq, ↓reduceIte, add_zero]; omega, by simp⟩
      · exact Or.inr ⟨by simp, by simp only [Fin.reduceEq, ↓reduceIte, add_zero]; omega⟩
  have hcol0 : I.colon {X 0} = J₁ := by
    have hcol0_mon : IsMonomialIdeal (I.colon {X 0}) := by
      rw [show (X (0 : Fin 3) : S) = monomial (Finsupp.single 0 1) 1 from rfl]
      exact hI_mon.isMonomialIdeal_colon_singleton_monomial _
    refine (hcol0_mon.ext_iff (isMonomialIdeal_coordVarIdeal ℚ _)).mpr fun α ↦ ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul, hI_mem_iff,
      mem_coordVarIdeal_iff, support_monomial, ite_eq_right one_ne_zero]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_singleton_iff, exists_eq_left,
      add_apply, Finsupp.single_apply]
    refine ⟨fun h ↦ ?_, fun h1 ↦ Or.inl ⟨by simp, by simp; omega⟩⟩
    rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ <;>
      · simp only [Fin.reduceEq, ↓reduceIte, add_zero] at h1; omega
  have hJ₁_eq : J₁ = (⊥ : Ideal (MvPolynomial {u : Fin 3 // u ≠ 1} ℚ)).map
      (rename Subtype.val).toRingHom ⊔ Ideal.span {X (1 : Fin 3)} := by
    dsimp [J₁]; rw [coordVarIdeal_def]; simp
  have hdepth_J₁ : 𝔪.depth (ModuleCat.of S (S ⧸ J₁)) = 2 := by
    rw [hJ₁_eq, depth_idealOfVars_quotient_map_rename_subtype_val_sup_X 1
      (Ideal.IsHomogeneous.bot _)]
    let S₁ := MvPolynomial {u : Fin 3 // u ≠ 1} ℚ
    rw [Ideal.depth_eq_of_linearEquiv _ (Submodule.quotEquivOfEqBot (⊥ : Ideal S₁) rfl),
      depth_idealOfVars_self]
    have hc := Fintype.card_subtype_compl (fun u : Fin 3 ↦ u = 1)
    rw [show Fintype.card {u : Fin 3 // u = 1} = 1 from Fintype.card_unique, Fintype.card_fin] at hc
    rw [show Fintype.card {u : Fin 3 // u ≠ 1} = 2 by omega]; rfl
  let V₁ := {u : Fin 3 // u ≠ 1}; let u0 : V₁ := ⟨0, by decide⟩; let u2 : V₁ := ⟨2, by decide⟩
  let K₁ : Ideal (MvPolynomial V₁ ℚ) := Ideal.span {X u0, X u2}
  have hK₁_hom : K₁.IsHomogeneous (homogeneousSubmodule V₁ ℚ) :=
    Ideal.homogeneous_span _ _ (by rintro _ (rfl | rfl) <;> exact ⟨1, isHomogeneous_X ℚ _⟩)
  have hJ₂_eq : J₂ = K₁.map (rename Subtype.val).toRingHom := by
    dsimp [J₂, K₁]; rw [coordVarIdeal_def, Ideal.map_span, Set.image_pair]; simp [u0, u2]
  have hdepth_J₂ : 𝔪.depth (ModuleCat.of S (S ⧸ J₂)) = 1 := by
    rw [hJ₂_eq, depth_idealOfVars_quotient_map_rename_subtype_val 1 hK₁_hom]
    have hK₁_eq : K₁ = idealOfVars V₁ ℚ := by
      refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro _ (rfl | rfl) <;> exact Ideal.subset_span (Set.mem_range_self _)
      · rintro _ ⟨⟨i, hi⟩, rfl⟩
        fin_cases i
        · exact Ideal.subset_span (Or.inl rfl)
        · exact absurd rfl hi
        · exact Ideal.subset_span (Or.inr rfl)
    rw [hK₁_eq, depth_idealOfVars_quotient_self, zero_add]
  have hsup : J₁ ⊔ J₂ = 𝔪 := by
    dsimp [J₁, J₂, 𝔪]; rw [← coordVarIdeal_union, ← coordVarIdeal_univ ℚ]
    congr 1; ext i; fin_cases i <;> simp
  have hdepth_sup : 𝔪.depth (ModuleCat.of S (S ⧸ (J₁ ⊔ J₂))) = 0 := by
    rw [hsup]; exact depth_idealOfVars_quotient_self
  have hdepth_I : 𝔪.depth (ModuleCat.of S (S ⧸ I)) = 1 := by
    rw [hI_eq_inf]
    have hlt : 𝔪.depth (ModuleCat.of S (S ⧸ (J₁ ⊔ J₂))) <
        𝔪.depth (ModuleCat.of S (S ⧸ J₁)) ⊓ 𝔪.depth (ModuleCat.of S (S ⧸ J₂)) := by
      rw [hdepth_sup, hdepth_J₁, hdepth_J₂]; decide
    rw [Ideal.depth_inf_quotient_eq_succ_of_lt 𝔪 J₁ J₂ hlt, hdepth_sup, zero_add]
  have hI_bot : I ≠ ⊥ := fun hb ↦ by
    have hmem := (hI_mem_iff (Finsupp.single 0 1 + Finsupp.single 1 1)).mpr (by simp)
    rw [hb, Ideal.mem_bot] at hmem
    have hc := congrArg (fun p : S ↦ p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hmem
    simp at hc
  have hI_top : I ≠ ⊤ := fun ht ↦ by
    have hmem : (1 : S) ∈ I := ht ▸ Submodule.mem_top
    have hmem' : monomial (0 : Fin 3 →₀ ℕ) (1 : ℚ) ∈ I := by rwa [← one_def]
    have h0 := (hI_mem_iff 0).mp hmem'
    simp at h0
  have hdepth_ideal : 𝔪.depth (ModuleCat.of S I) = 2 := by
    rw [depth_idealOfVars_ideal_eq_depth_quotient_add_one hI_mon.isHomogeneous hI_bot hI_top,
      hdepth_I]; rfl
  have hherzog : (2 : ℕ∞) ≤ 𝔪.depth (ModuleCat.of S I) :=
    depth_idealOfVars_ge_of_squarefree_degree_ge 2 s (by rintro A (rfl | rfl) <;> decide)
  refine ⟨hself, hI_span, hdepth_I, hcol1 ▸ hdepth_J₂, ?_, hcol0 ▸ hdepth_J₁, hherzog, hdepth_ideal⟩
  rw [hdepth_I, hcol0, hdepth_J₁]; decide

end ConcreteWitnesses

end MvPolynomial
