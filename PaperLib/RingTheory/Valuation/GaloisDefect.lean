module

public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Valuation.FundamentalInequality
public import Mathlib.FieldTheory.Galois.Basic

import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Galois Transitivity, Orbit Divisibility, and Prime-Degree Defect

Galois action on the extension fiber `A.extensions L` of an arbitrary-rank valuation subring
`A : ValuationSubring K` along a finite normal or Galois extension `L / K`: preservation of `e`
and `f` under `L ≃ₐ[K] L`, Galois transitivity on `A.extensions L`, separating elements outside
the decomposition group, the normal fundamental inequality `g * e * f ≤ [L : K]`, orbit-stabilizer
divisibility `g ∣ |Aut_K(L)|`, valuation defect, the unconditional prime-degree Galois identity
`d * g * e * f = p` and 4-way classification in all residue characteristics, and witnesses over `ℚ`.

## Main declarations

* `ValuationSubring.comap_algEquiv_mem_extensions`,
  `ValuationSubring.ramificationIndexOver_comap_algEquiv`,
  `ValuationSubring.ramificationIndex_eq_of_comap_algEquiv`,
  `ValuationSubring.residueDegree_eq_of_comap_algEquiv`,
  `ValuationSubring.ramificationIndex_eq_addSubgroup_index_additive`,
  `ValuationSubring.ramificationIndex_eq_relIndex_of_addValuation`: Galois action, invariance of
  `e` and `f`, and additive valuation index bridges.
* `ValuationSubring.exists_algEquiv_comap_eq`: Galois transitivity on extensions in finite normal
  extensions.
* `ValuationSubring.exists_element_lt_outside_decompositionGroup`: separating elements outside the
  decomposition group.
* `ValuationSubring.ramificationIndex_eq_of_normal`,
  `ValuationSubring.residueDegree_eq_of_normal`,
  `ValuationSubring.extensionCount_mul_ramificationIndex_mul_residueDegree_le_finrank`,
  `ValuationSubring.extensionCount_dvd_card_aut`, `ValuationSubring.extensionCount_dvd_finrank`:
  constancy of `e` and `f`, `g * e * f ≤ [L : K]`, and orbit-stabilizer divisibility.
* `ValuationSubring.uniqueExtensionDefect`, `ValuationSubring.defect`: valuation defect quotients.
* `ValuationSubring.ramificationIndex_eq_one_or_eq_prime_of_subsingleton`,
  `ValuationSubring.residueDegree_eq_one_or_eq_prime_of_subsingleton`,
  `ValuationSubring.ramificationIndex_mul_residueDegree_dvd_prime_of_subsingleton`,
  `ValuationSubring.uniqueExtensionDefect_mul_eq_prime_of_subsingleton`,
  `ValuationSubring.defect_mul_eq_prime_of_subsingleton`,
  `ValuationSubring.extensionCount_eq_one_or_eq_prime`,
  `ValuationSubring.prime_galois_ramification_residue_defect_cases`,
  `ValuationSubring.defect_mul_extensionCount_mul_eq_prime`: prime-degree Galois dichotomies,
  4-way classification, and `d * g * e * f = p`.
* `ValuationSubring.galois_adjoinRoot_six_witnesses`: concrete splitting and inert witnesses over
  `ℚ(√6) / ℚ`.
-/

public section
universe u v
open IsLocalRing Polynomial
open Finset (mem_image mem_univ mem_insert mem_range mem_insert_self mem_insert_of_mem sum_congr)
open scoped IntermediateField

namespace ValuationSubring

/-! ### 1. Galois Action on Extensions and Invariance of `e` and `f` -/

section GaloisAction
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- Pulling back `B ∈ A.extensions L` along `σ : L ≃ₐ[K] L` stays in `A.extensions L`. -/
theorem comap_algEquiv_mem_extensions {A : ValuationSubring K} {B : ValuationSubring L}
    (hB : B ∈ A.extensions L) (σ : L ≃ₐ[K] L) : B.comap (σ : L →+* L) ∈ A.extensions L := by
  rw [mem_extensions_iff] at hB ⊢
  ext x; change σ (algebraMap K L x) ∈ B ↔ x ∈ A; rw [σ.commutes]
  exact Set.ext_iff.mp (congrArg (fun V : ValuationSubring K ↦ (V : Set K)) hB) x

theorem comap_algEquiv_mul (B : ValuationSubring L) (σ τ : L ≃ₐ[K] L) :
    B.comap ((σ * τ : L ≃ₐ[K] L) : L →+* L) = (B.comap (σ : L →+* L)).comap (τ : L →+* L) := by
  ext x; change (σ * τ) x ∈ B ↔ σ (τ x) ∈ B; rw [AlgEquiv.mul_apply]

theorem comap_algEquiv_inv_eq_iff (B : ValuationSubring L) (σ : L ≃ₐ[K] L) :
    B.comap ((σ⁻¹ : L ≃ₐ[K] L) : L →+* L) = B ↔ B.comap (σ : L →+* L) = B := by
  constructor <;> intro h <;> ext x
  · simpa [mem_comap] using (congrArg (fun V : ValuationSubring L ↦ σ x ∈ V) h).symm
  · simpa [mem_comap] using (congrArg (fun V : ValuationSubring L ↦ σ⁻¹ x ∈ V) h).symm

private def comapAlgEquivRingEquiv (B : ValuationSubring L) (σ : L ≃ₐ[K] L) :
    B.comap (σ : L →+* L) ≃+* B where
  toFun x := ⟨σ x.val, x.property⟩; invFun y := ⟨σ.symm y.val, by simp [mem_comap]⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (σ.apply_symm_apply y.val)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _); map_add' _ _ := Subtype.ext (map_add σ _ _)

private noncomputable def uVal (C : ValuationSubring L) : Lˣ →* C.ValueGroupˣ where
  toFun x := Units.mk0 (C.valuation x) (C.valuation.ne_zero_iff.mpr x.ne_zero)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

private theorem uVal_surjective (C : ValuationSubring L) : Function.Surjective (uVal C) :=
  fun g ↦ by
    obtain ⟨x, hx⟩ := C.valuation_surjective (g : C.ValueGroup)
    exact ⟨Units.mk0 x (by rintro rfl; exact g.ne_zero (by simpa using hx.symm)), Units.ext hx⟩

private theorem val_eq_one_iff_mem (C : ValuationSubring L) (x : Lˣ) :
    C.valuation (x : L) = 1 ↔ (x : L) ∈ C ∧ (x : L)⁻¹ ∈ C := by
  rw [le_antisymm_iff, C.valuation_le_one_iff,
    ← inv_le_one₀ (pos_iff_ne_zero.mpr (C.valuation.ne_zero_iff.mpr x.ne_zero)), ← map_inv₀,
    C.valuation_le_one_iff]

/-- Bridge to `AddSubgroup.index` on `Additive B.ValueGroupˣ`. -/
theorem ramificationIndex_eq_addSubgroup_index_additive (A : ValuationSubring K)
    (B : ValuationSubring L) [A.valuation.HasExtension B.valuation] :
    A.ramificationIndex B = (B.valueGroupSubgroup K).toAddSubgroup.index := by
  rw [ramificationIndex_eq_ramificationIndexOver, ramificationIndexOver_def]; rfl

/-- Bridge to additive valuations: if `v, w` extend with `x ∈ B ↔ 0 ≤ w x` and value groups
`G_K, G_L : AddSubgroup Γ`, then `A.ramificationIndex B = G_K.relIndex G_L`. -/
theorem ramificationIndex_eq_relIndex_of_addValuation {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (A : ValuationSubring K) (B : ValuationSubring L)
    [A.valuation.HasExtension B.valuation]
    (v : AddValuation K (WithTop Γ)) (w : AddValuation L (WithTop Γ))
    (hwv : ∀ x : K, w (algebraMap K L x) = v x)
    (hBw : ∀ x : L, x ∈ B ↔ (0 : WithTop Γ) ≤ w x) (G_K G_L : AddSubgroup Γ)
    (hG_K : (G_K : Set Γ) = {γ : Γ | ∃ x : K, v x = (γ : WithTop Γ)})
    (hG_L : (G_L : Set Γ) = {γ : Γ | ∃ x : L, w x = (γ : WithTop Γ)}) :
    A.ramificationIndex B = G_K.relIndex G_L := by
  let u : Lˣ → Γ := fun x ↦ (w x).untop (w.ne_top_iff.mpr x.ne_zero)
  have hu : ∀ x : Lˣ, (u x : WithTop Γ) = w x := fun x ↦ WithTop.coe_untop _ _
  have hu_mul : ∀ x y : Lˣ, u (x * y) = u x + u y := fun x y ↦
    WithTop.coe_inj.mp (by rw [WithTop.coe_add, hu, hu, hu, Units.val_mul, w.map_mul])
  have hu_one : u 1 = 0 := WithTop.coe_inj.mp (by rw [hu, Units.val_one, w.map_one]; rfl)
  let φ : Lˣ →* Multiplicative G_L :=
    { toFun := fun x ↦ Multiplicative.ofAdd ⟨u x, by
        change u x ∈ (G_L : Set Γ); rw [hG_L]; exact ⟨x, (hu x).symm⟩⟩
      map_one' := Multiplicative.toAdd.injective (Subtype.ext hu_one)
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (Subtype.ext (hu_mul x y)) }
  have hφ_surj : Function.Surjective φ := fun g ↦ by
    have hg : ((Multiplicative.toAdd g : G_L) : Γ) ∈ (G_L : Set Γ) :=
        (Multiplicative.toAdd g).property
    rw [hG_L] at hg; obtain ⟨x, hx⟩ := hg
    exact ⟨Units.mk0 x (w.ne_top_iff.mp (hx ▸ WithTop.coe_ne_top)),
      Multiplicative.toAdd.injective (Subtype.ext (WithTop.coe_inj.mp ((hu _).trans hx)))⟩
  have hker : (uVal B).ker = φ.ker := by
    ext x; rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Units.ext_iff]
    have hinv : u x⁻¹ = -u x :=
      eq_neg_of_add_eq_zero_left (by rw [← hu_mul, inv_mul_cancel, hu_one])
    change B.valuation (x : L) = 1 ↔ φ x = 1
    rw [val_eq_one_iff_mem, hBw, hBw, ← Units.val_inv_eq_inv_val, ← hu x, ← hu x⁻¹, hinv,
      ← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_le_coe, Left.nonneg_neg_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ Multiplicative.toAdd.injective (Subtype.ext (le_antisymm h2 h1)),
      fun h0 ↦ by
        rw [show u x =
            0 from congrArg (fun z : Multiplicative G_L ↦ (Multiplicative.toAdd z).val) h0]
        exact ⟨le_rfl, le_rfl⟩⟩
  let S : Subgroup Lˣ := (Units.map (algebraMap K L).toMonoidHom).range
  have hS₁ : S.map (uVal B) = B.valueGroupSubgroup K := by
    ext g; rw [Subgroup.mem_map, mem_valueGroupSubgroup_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hg⟩; exact ⟨k.val, k.ne_zero, by rw [← hg]; rfl⟩
    · rintro ⟨k, hk, heq⟩; exact ⟨_, ⟨Units.mk0 k hk, rfl⟩, Units.ext heq⟩
  have hmap : S.map φ = AddSubgroup.toSubgroup (G_K.addSubgroupOf G_L) := by
    ext g; rw [Subgroup.mem_map]; refine ⟨fun ⟨x, hx, hgk⟩ ↦ ?_, fun hg ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := hx; rw [← hgk]; change u _ ∈ (G_K : Set Γ)
      rw [hG_K]; exact ⟨k, (hwv k).symm.trans (hu (Units.map (algebraMap K L).toMonoidHom k)).symm⟩
    · have hg' : ((Multiplicative.toAdd g : G_L) : Γ) ∈ (G_K : Set Γ) := hg
      rw [hG_K] at hg'; obtain ⟨k, hk⟩ := hg'
      have hk0 : k ≠ 0 := v.ne_top_iff.mp (hk ▸ WithTop.coe_ne_top)
      exact ⟨Units.map (algebraMap K L).toMonoidHom (Units.mk0 k hk0), ⟨Units.mk0 k hk0, rfl⟩,
        Multiplicative.toAdd.injective (Subtype.ext (WithTop.coe_inj.mp
          ((hu _).trans (by simpa [hwv] using hk))))⟩
  rw [ramificationIndex_eq_ramificationIndexOver, ramificationIndexOver_def, ← hS₁,
    ← Subgroup.index_comap_of_surjective _ (uVal_surjective B), Subgroup.comap_map_eq, hker,
    ← Subgroup.comap_map_eq, Subgroup.index_comap_of_surjective _ hφ_surj, hmap]; rfl

/-- Pulling back `B` along `σ : L ≃ₐ[K] L` preserves `ramificationIndexOver`. -/
theorem ramificationIndexOver_comap_algEquiv (B : ValuationSubring L) (σ : L ≃ₐ[K] L) :
    (B.comap (σ : L →+* L)).ramificationIndexOver K = B.ramificationIndexOver K := by
  let σU : Lˣ ≃* Lˣ := Units.mapEquiv σ.toMulEquiv
  let φ₁ : Lˣ →* (B.comap (σ : L →+* L)).ValueGroupˣ := uVal (B.comap (σ : L →+* L))
  let φ₂ : Lˣ →* B.ValueGroupˣ := (uVal B).comp σU.toMonoidHom
  have hker : φ₁.ker = φ₂.ker := by
    ext x; rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Units.ext_iff, Units.ext_iff]
    change (B.comap (σ : L →+* L)).valuation (x : L) = 1 ↔ B.valuation (σU x : L) = 1
    rw [val_eq_one_iff_mem, val_eq_one_iff_mem]; simp [σU, mem_comap]
  let S : Subgroup Lˣ := (Units.map (algebraMap K L).toMonoidHom).range
  have hS₁ : S.map φ₁ = (B.comap (σ : L →+* L)).valueGroupSubgroup K := by
    ext g; rw [Subgroup.mem_map, mem_valueGroupSubgroup_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hg⟩; exact ⟨k.val, k.ne_zero, by rw [← hg]; rfl⟩
    · rintro ⟨k, hk, heq⟩; exact ⟨_, ⟨Units.mk0 k hk, rfl⟩, Units.ext heq⟩
  have hS₂ : S.map φ₂ = B.valueGroupSubgroup K := by
    ext g; rw [Subgroup.mem_map, mem_valueGroupSubgroup_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hg⟩
      exact ⟨k.val, k.ne_zero, (congrArg B.valuation (σ.commutes k.val).symm).trans
        (congrArg Units.val hg)⟩
    · rintro ⟨k, hk, heq⟩
      exact ⟨_, ⟨Units.mk0 k hk, rfl⟩, Units.ext (by
        change B.valuation (σ (algebraMap K L k)) = g; rw [σ.commutes, heq])⟩
  rw [ramificationIndexOver_def, ramificationIndexOver_def, ← hS₁, ← hS₂,
    ← Subgroup.index_comap_of_surjective _ (uVal_surjective _), Subgroup.comap_map_eq, hker,
    ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ (show Function.Surjective φ₂ from
      (uVal_surjective B).comp σU.surjective)]

/-- Pulling back `B` along `σ : L ≃ₐ[K] L` preserves `ramificationIndex`. -/
theorem ramificationIndex_eq_of_comap_algEquiv (A : ValuationSubring K) {B B' : ValuationSubring L}
    [A.valuation.HasExtension B.valuation] [A.valuation.HasExtension B'.valuation]
    (σ : L ≃ₐ[K] L) (h : B' = B.comap (σ : L →+* L)) :
    A.ramificationIndex B' = A.ramificationIndex B := by
  subst h; simp only [ramificationIndex_eq_ramificationIndexOver]
  exact ramificationIndexOver_comap_algEquiv B σ

/-- Pulling back `B` along `σ : L ≃ₐ[K] L` preserves `residueDegree`. -/
theorem residueDegree_eq_of_comap_algEquiv (A : ValuationSubring K) {B B' : ValuationSubring L}
    [A.valuation.HasExtension B.valuation] [A.valuation.HasExtension B'.valuation]
    (σ : L ≃ₐ[K] L) (h : B' = B.comap (σ : L →+* L)) :
    A.residueDegree B' = A.residueDegree B := by
  subst h; rw [residueDegree_def, residueDegree_def]
  refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl (ResidueField A))
    (ResidueField.mapEquiv (comapAlgEquivRingEquiv B σ)) (RingHom.ext fun r ↦ ?_)
  obtain ⟨a, rfl⟩ := residue_surjective r
  change algebraMap (ResidueField A) (ResidueField B) (residue A a) =
    ResidueField.map (comapAlgEquivRingEquiv B σ : _ →+* B)
      (algebraMap (ResidueField A) (ResidueField (B.comap (σ : L →+* L))) (residue A a))
  rw [ResidueField.algebraMap_residue, ResidueField.algebraMap_residue, ResidueField.map_residue]
  exact congrArg (residue B) (Subtype.ext (σ.commutes a.val).symm)
end GaloisAction

/-! ### 2. Galois Transitivity, Orbit Divisibility, and Separating Elements -/

section GaloisTransitivity
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

private theorem exists_sep_orbit {A : ValuationSubring K} {B₁ B₂ : ValuationSubring L}
    (h1 : B₁ ∈ A.extensions L) (h2 : B₂ ∈ A.extensions L) :
    ∃ x : L, B₁.valuation x = 1 ∧
      ∀ σ : L ≃ₐ[K] L, B₂.comap (σ : L →+* L) ≠ B₁ → B₂.valuation (σ x) < 1 := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  let S : Finset (ValuationSubring L) :=
    insert B₁ (Finset.univ.image fun σ : L ≃ₐ[K] L ↦ B₂.comap (σ : L →+* L))
  have hS : ∀ C ∈ S, C.comap (algebraMap K L) = A := fun C hC ↦
    (mem_insert.mp hC).elim (fun h ↦ h ▸ (mem_extensions_iff.mp h1)) fun hm ↦
      let ⟨σ, _, hσ⟩ := mem_image.mp hm
      hσ ▸ (mem_extensions_iff.mp (comap_algEquiv_mem_extensions h2 σ))
  obtain ⟨e, he⟩ := ValuationSubring.exists_valuation_eq_one_and_lt_one A S hS
  refine ⟨e B₁, (he B₁ (mem_insert_self _ _)).1, fun σ hne ↦ ?_⟩
  have hlt := (he B₁ (mem_insert_self _ _)).2 _
    (mem_insert_of_mem (mem_image.mpr ⟨σ, mem_univ σ, rfl⟩)) hne
  rwa [← mem_nonunits_iff, mem_nonunits_comap, mem_nonunits_iff] at hlt

private theorem coeff_prod_X_sub_C_val {B : ValuationSubring L} (m : Multiset L)
    (hm : ∀ r ∈ m, B.valuation r < 1) :
    ∀ j, B.valuation ((m.map fun r ↦ X - C r).prod.coeff j) ≤ 1 ∧
      (j < m.card → B.valuation ((m.map fun r ↦ X - C r).prod.coeff j) < 1) := by
  induction m using Multiset.induction_on with
  | empty => intro j; simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
             exact ⟨by split_ifs <;> simp, fun h ↦ (Nat.not_lt_zero j h).elim⟩
  | cons r s ih =>
    have hr := hm r (Multiset.mem_cons_self r s)
    have hs := ih fun a ha ↦ hm a (Multiset.mem_cons_of_mem ha)
    intro j; rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul]
    cases j with
    | zero =>
      rw [mul_comm X, coeff_mul_X_zero, zero_sub, Valuation.map_neg, map_mul]
      have hlt : B.valuation r * B.valuation ((s.map fun a ↦ X - C a).prod.coeff 0) < 1 :=
        (mul_le_of_le_one_right' (hs 0).1).trans_lt hr
      exact ⟨hlt.le, fun _ ↦ hlt⟩
    | succ k =>
      rw [mul_comm X, coeff_mul_X]
      have hmul : B.valuation (r * (s.map fun a ↦ X - C a).prod.coeff (k + 1)) < 1 := by
        rw [map_mul]; exact (mul_le_of_le_one_right' (hs (k + 1)).1).trans_lt hr
      refine ⟨(B.valuation.map_sub _ _).trans (max_le (hs k).1 hmul.le), fun hj ↦ ?_⟩
      rw [Multiset.card_cons] at hj
      exact (B.valuation.map_sub _ _).trans_lt (max_lt ((hs k).2 (Nat.lt_of_succ_lt_succ hj)) hmul)

/-- **Galois transitivity on extensions.** In a finite normal extension `L / K`, any two
valuation subrings of `L` with the same contraction to `K` are conjugate by some `σ : L ≃ₐ[K] L`. -/
theorem exists_algEquiv_comap_eq [Normal K L] {B₁ B₂ : ValuationSubring L}
    (h : B₁.comap (algebraMap K L) = B₂.comap (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, B₂.comap (σ : L →+* L) = B₁ := by
  classical
  by_contra hnone; push Not at hnone
  obtain ⟨x, hx1, hsep⟩ := exists_sep_orbit (A := B₁.comap (algebraMap K L))
    (mem_extensions_iff.mpr rfl) (mem_extensions_iff.mpr h.symm)
  let p : K[X] := minpoly K x; have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hp_mon : p.Monic := minpoly.monic hint
  have hsplits : (p.map (algebraMap K L)).Splits := (inferInstance : Normal K L).splits x
  have hroot_lt : ∀ r ∈ (p.map (algebraMap K L)).roots, B₂.valuation r < 1 := fun r hr ↦ by
    have hrt : aeval r p = 0 := by
      have := (Polynomial.mem_roots (hp_mon.map _).ne_zero).mp hr
      rwa [IsRoot.def, eval_map, ← aeval_def] at this
    let pb := IntermediateField.adjoin.powerBasis hint
    have hy : aeval r (minpoly K pb.gen) = 0 := by
      rwa [IntermediateField.adjoin.powerBasis_gen, ← minpoly.algebraMap_eq
        (algebraMap K⟮x⟯ L).injective, IntermediateField.AdjoinSimple.algebraMap_gen]
    let φ : K⟮x⟯ →ₐ[K] L := pb.lift r hy
    let σ : L ≃ₐ[K] L := AlgEquiv.ofBijective (φ.liftNormal L) (AlgHom.normal_bijective K L L _)
    have hσx : σ x = r := by
      change (φ.liftNormal L) (algebraMap K⟮x⟯ L (IntermediateField.AdjoinSimple.gen K x)) = r
      rw [φ.liftNormal_commutes L (IntermediateField.AdjoinSimple.gen K x)]; exact pb.lift_gen r hy
    exact hσx ▸ hsep σ (hnone σ)
  have hprod := Polynomial.Splits.eq_prod_roots hsplits; rw [hp_mon.map _, C_1, one_mul] at hprod
  have hcard_r : (p.map (algebraMap K L)).roots.card = p.natDegree := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hp_mon.natDegree_map]
  have hcoeff_lt : ∀ j < p.natDegree, B₁.valuation (algebraMap K L (p.coeff j)) < 1 := fun j hj ↦ by
    have hB₂_lt : B₂.valuation (algebraMap K L (p.coeff j)) < 1 := by
      rw [← Polynomial.coeff_map, hprod]
      exact (coeff_prod_X_sub_C_val _ hroot_lt j).2 (hcard_r.symm ▸ hj)
    rwa [← mem_nonunits_iff, ← mem_nonunits_comap, ← h, mem_nonunits_comap, mem_nonunits_iff]
      at hB₂_lt
  have hsum_zero : x ^ p.natDegree +
      ∑ j ∈ Finset.range p.natDegree, algebraMap K L (p.coeff j) * x ^ j = 0 := by
    have ha := minpoly.aeval K x
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hp_mon.coeff_natDegree, one_smul, add_comm] at ha
    simpa only [Algebra.smul_def] using ha
  have htail : B₁.valuation (∑ j ∈ Finset.range p.natDegree, algebraMap K L (p.coeff j) * x ^ j) <
      B₁.valuation (x ^ p.natDegree) := by
    rw [map_pow, hx1, one_pow]
    exact Valuation.map_sum_lt _ one_ne_zero fun j hj ↦ by
      rw [map_mul, map_pow, hx1, one_pow, mul_one]; exact hcoeff_lt j (mem_range.mp hj)
  have hv := B₁.valuation.map_add_eq_of_lt_left htail
  rw [hsum_zero, map_zero, map_pow, hx1, one_pow] at hv; exact zero_ne_one hv

/-- Separating element outside the decomposition group for finite `L / K`. -/
theorem exists_element_lt_outside_decompositionGroup (A : ValuationSubring K)
    (B : ValuationSubring L) (hB : B ∈ A.extensions L) :
    ∃ y : L, y ∈ B ∧ B.valuation y = 1 ∧
      ∀ σ : L ≃ₐ[K] L, B.comap (σ : L →+* L) ≠ B → B.valuation (σ y) < 1 := by
  obtain ⟨y, hy1, hlt⟩ := exists_sep_orbit hB hB
  exact ⟨y, (B.valuation_le_one_iff _).mp hy1.le, hy1, hlt⟩

/-- In a finite normal extension `L / K`, all extensions of `A` share the same `e`. -/
theorem ramificationIndex_eq_of_normal [Normal K L] {A : ValuationSubring K}
    {B₁ B₂ : ValuationSubring L} [A.valuation.HasExtension B₁.valuation]
    [A.valuation.HasExtension B₂.valuation] : A.ramificationIndex B₁ = A.ramificationIndex B₂ := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comap_eq
    ((mem_extensions_iff.mp ((A.hasExtension_valuation_iff B₁).mp inferInstance)).trans
      (mem_extensions_iff.mp ((A.hasExtension_valuation_iff B₂).mp inferInstance)).symm)
  exact ramificationIndex_eq_of_comap_algEquiv A σ hσ.symm

/-- In a finite normal extension `L / K`, all extensions of `A` share the same `f`. -/
theorem residueDegree_eq_of_normal [Normal K L] {A : ValuationSubring K}
    {B₁ B₂ : ValuationSubring L} [A.valuation.HasExtension B₁.valuation]
    [A.valuation.HasExtension B₂.valuation] : A.residueDegree B₁ = A.residueDegree B₂ := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comap_eq
    ((mem_extensions_iff.mp ((A.hasExtension_valuation_iff B₁).mp inferInstance)).trans
      (mem_extensions_iff.mp ((A.hasExtension_valuation_iff B₂).mp inferInstance)).symm)
  exact residueDegree_eq_of_comap_algEquiv A σ hσ.symm

/-- In a finite normal extension `L / K`, `g * e * f ≤ [L : K]`. -/
theorem extensionCount_mul_ramificationIndex_mul_residueDegree_le_finrank [Normal K L]
    (A : ValuationSubring K) (B : ValuationSubring L) [A.valuation.HasExtension B.valuation] :
    A.extensionCount L * A.ramificationIndex B * A.residueDegree B ≤ Module.finrank K L := by
  classical
  let _ : Fintype (A.extensions L) := A.finite_extensions.fintype
  have hsum := A.fintype_sum_ramificationIndex_mul_residueDegree_le_finrank (L := L)
  have hconst : ∀ C : A.extensions L,
      A.ramificationIndex C.val * A.residueDegree C.val =
          A.ramificationIndex B * A.residueDegree B :=
    fun C ↦ by rw [ramificationIndex_eq_of_normal (B₁ := C.val) (B₂ := B),
      residueDegree_eq_of_normal (B₁ := C.val) (B₂ := B)]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, ← extensionCount_def] at hsum
  rwa [mul_assoc]

/-- In a finite normal extension `L / K`, `g = A.extensionCount L` divides `|Aut_K(L)|`. -/
theorem extensionCount_dvd_card_aut [Normal K L] (A : ValuationSubring K) :
    A.extensionCount L ∣ Nat.card (L ≃ₐ[K] L) := by
  obtain ⟨B, hB⟩ := A.extensions_nonempty (L := L)
  let D : Subgroup (L ≃ₐ[K] L) :=
    { carrier := {σ | B.comap (σ : L →+* L) = B}
      one_mem' := by ext x; simp [mem_comap]
      mul_mem' := fun {σ τ} hσ hτ ↦ by
        change B.comap ((σ * τ : L ≃ₐ[K] L) : L →+* L) = B; rw [comap_algEquiv_mul, hσ, hτ]
      inv_mem' := fun {σ} hσ ↦ (comap_algEquiv_inv_eq_iff B σ).mpr hσ }
  let f : (L ≃ₐ[K] L) ⧸ D → A.extensions L := fun q ↦ Quotient.liftOn' q
    (fun σ : L ≃ₐ[K] L ↦ (⟨B.comap ((σ⁻¹ : L ≃ₐ[K] L) : L →+* L),
      comap_algEquiv_mem_extensions hB σ⁻¹⟩ : A.extensions L))
    fun σ₁ σ₂ hrel ↦ Subtype.ext <| by
      have hmem : σ₂⁻¹ * σ₁ ∈ D := D.inv_mem (QuotientGroup.leftRel_apply.mp hrel)
      have h1 : (B.comap ((σ₂⁻¹ : L ≃ₐ[K] L) : L →+* L)).comap (σ₁ : L →+* L) = B := by
        rw [← comap_algEquiv_mul]; exact hmem
      have h2 := congrArg (fun V : ValuationSubring L ↦ V.comap ((σ₁⁻¹ : L ≃ₐ[K] L) : L →+* L)) h1
      simpa only [← comap_algEquiv_mul, mul_assoc, mul_inv_cancel, mul_one] using h2.symm
  have hbij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun C ↦ ?_⟩
    · obtain ⟨σ₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨σ₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      rw [QuotientGroup.eq]
      have hval : B.comap ((σ₁⁻¹ : L ≃ₐ[K] L) : L →+* L) = B.comap ((σ₂⁻¹ : L ≃ₐ[K] L) : L →+* L) :=
        congrArg Subtype.val hq
      have hD : σ₂⁻¹ * σ₁ ∈ D := by
        change B.comap ((σ₂⁻¹ * σ₁ : L ≃ₐ[K] L) : L →+* L) = B
        rw [comap_algEquiv_mul, ← hval, ← comap_algEquiv_mul, inv_mul_cancel]; ext x; simp
      simpa using D.inv_mem hD
    · obtain ⟨τ, hτ⟩ := exists_algEquiv_comap_eq
        ((mem_extensions_iff.mp C.property).trans (mem_extensions_iff.mp hB).symm)
      exact ⟨QuotientGroup.mk τ⁻¹, Subtype.ext (by simpa [f] using hτ)⟩
  have hcard : A.extensionCount L = D.index := by
    rw [extensionCount_def, Subgroup.index, ← Nat.card_congr (Equiv.ofBijective f hbij)]
  rw [hcard]; exact D.index_dvd_card

/-- In a finite Galois extension `L / K`, `A.extensionCount L ∣ [L : K]`. -/
theorem extensionCount_dvd_finrank [IsGalois K L] (A : ValuationSubring K) :
    A.extensionCount L ∣ Module.finrank K L := by
  rw [← IsGalois.card_aut_eq_finrank]; exact A.extensionCount_dvd_card_aut
end GaloisTransitivity

/-! ### 3. Defect and Prime-Degree Galois Classification `d * g * e * f = p` -/

section DefectAndPrimeDegree
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

section DefectDefs
variable (A : ValuationSubring K) (B : ValuationSubring L) [A.valuation.HasExtension B.valuation]
/-- Unique-extension defect quotient `[L : K] / (e * f)`. -/
noncomputable def uniqueExtensionDefect : ℕ :=
  Module.finrank K L / (A.ramificationIndex B * A.residueDegree B)

theorem uniqueExtensionDefect_def : A.uniqueExtensionDefect B =
    Module.finrank K L / (A.ramificationIndex B * A.residueDegree B) := by rfl

/-- Defect quotient `[L : K] / (g * e * f)` for finite normal extensions. -/
noncomputable def defect : ℕ :=
  Module.finrank K L / (A.extensionCount L * A.ramificationIndex B * A.residueDegree B)

theorem defect_def : A.defect B =
    Module.finrank K L / (A.extensionCount L * A.ramificationIndex B * A.residueDegree B) := by rfl
end DefectDefs

theorem uniqueExtensionDefect_eq_defect_of_subsingleton {A : ValuationSubring K}
    (hsub : Subsingleton (A.extensions L)) (B : ValuationSubring L)
    [A.valuation.HasExtension B.valuation] : A.uniqueExtensionDefect B = A.defect B := by
  rw [uniqueExtensionDefect_def, defect_def, A.extensionCount_eq_one_of_subsingleton hsub, one_mul]

private theorem not_valuation_algEquiv_lt [FiniteDimensional K L] {B : ValuationSubring L}
    (σ : L ≃ₐ[K] L) (hBσ : B.comap (σ : L →+* L) = B) (z : L)
    (h : B.valuation (σ z) < B.valuation z) : False := by
  have hmono : ∀ a b, B.valuation a < B.valuation b → B.valuation (σ a) < B.valuation (σ b) :=
    fun a b hab ↦ by
      have hb0 : b ≠ 0 := by rintro rfl; simp at hab
      rw [← div_lt_one₀ (pos_iff_ne_zero.mpr (B.valuation.ne_zero_iff.mpr hb0)), ← map_div₀,
        ← mem_nonunits_iff] at hab
      rw [← div_lt_one₀ (pos_iff_ne_zero.mpr (B.valuation.ne_zero_iff.mpr
        ((map_ne_zero_iff σ σ.injective).mpr hb0))), ← map_div₀, ← map_div₀ σ, ← mem_nonunits_iff]
      exact mem_nonunits_comap.mp (hBσ.symm ▸ hab)
  have hiter : ∀ k, B.valuation ((σ ^ (k + 1)) z) < B.valuation z :=
    Nat.rec (by simpa using h) fun _ ih ↦ by
      rw [pow_succ', AlgEquiv.mul_apply]; exact (hmono _ _ ih).trans h
  have hpos := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  have hloop := hiter (orderOf σ - 1)
  rw [show orderOf σ - 1 + 1 = orderOf σ by omega, pow_orderOf_eq_one, AlgEquiv.one_apply] at hloop
  exact lt_irrefl _ hloop

/-- Any `σ : L ≃ₐ[K] L` fixing `B` in a finite extension preserves `B.valuation`. -/
theorem valuation_algEquiv_eq_of_comap_eq [FiniteDimensional K L] {B : ValuationSubring L}
    {σ : L ≃ₐ[K] L} (hBσ : B.comap (σ : L →+* L) = B) (z : L) :
    B.valuation (σ z) = B.valuation z := by
  rcases lt_trichotomy (B.valuation (σ z)) (B.valuation z) with hlt | heq | hgt
  · exact (not_valuation_algEquiv_lt σ hBσ z hlt).elim
  · exact heq
  · exact (not_valuation_algEquiv_lt σ⁻¹ ((comap_algEquiv_inv_eq_iff B σ).mpr hBσ) (σ z)
      (by simpa using hgt)).elim

private theorem exists_algebraMap_eq_of_gal_invariant [FiniteDimensional K L] [IsGalois K L]
    {x : L} (hx : ∀ τ : Gal(L/K), τ x = x) : ∃ c : K, algebraMap K L c = x := by
  refine IntermediateField.mem_bot.mp ?_
  rw [← IsGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot,
    IntermediateField.mem_fixedField_iff]; exact fun τ _ ↦ hx τ

private theorem exists_algebraMap_eq_gal_prod [FiniteDimensional K L] [IsGalois K L]
    [Fintype Gal(L/K)] (x : L) : ∃ c : K, algebraMap K L c = ∏ σ : Gal(L/K), σ x :=
  exists_algebraMap_eq_of_gal_invariant fun τ ↦ by
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ by simp [AlgEquiv.mul_apply]

private def galSubringHom {B : ValuationSubring L} (σ : Gal(L/K))
    (hBσ : B.comap (σ : L →+* L) = B) : B →+* B where
  toFun x := ⟨σ x.val, mem_comap.mp (by rw [hBσ]; exact x.property)⟩
  map_one' := Subtype.ext (map_one σ); map_mul' _ _ := Subtype.ext (map_mul σ _ _)
  map_zero' := Subtype.ext (map_zero σ); map_add' _ _ := Subtype.ext (map_add σ _ _)

private theorem isLocalHom_galSubringHom [FiniteDimensional K L] {B : ValuationSubring L}
    (σ : Gal(L/K)) (hBσ : B.comap (σ : L →+* L) = B) : IsLocalHom (galSubringHom σ hBσ) where
  map_nonunit x hx := (B.valuation_eq_one_iff x).mpr (by
    have h := (B.valuation_eq_one_iff _).mp hx
    rwa [show ((galSubringHom σ hBσ x : B) : L) = σ x.val from rfl,
      valuation_algEquiv_eq_of_comap_eq hBσ x.val] at h)

private lemma coeff_X_sub_C_pow {E : Type*} [CommRing E] [IsDomain E] (w : E) :
    ∀ m : ℕ, ((X - C w : E[X]) ^ (m + 1)).coeff m = -((m + 1 : ℕ) : E) * w :=
  Nat.rec (by simp) fun k ih ↦ by
    have hd : ((X - C w : E[X]) ^ (k + 1)).natDegree = k + 1 := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have hlc := ((monic_X_sub_C w).pow (k + 1)).coeff_natDegree; rw [hd] at hlc
    rw [pow_succ, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C, ih, hlc]; push_cast; ring

private lemma natDegree_eq_prime_of_pow_mem_range {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (p : ℕ) [Fact p.Prime] [CharP F p] {w : E}
    (hw_not : w ∉ Set.range (algebraMap F E)) (hwp : w ^ p ∈ Set.range (algebraMap F E)) :
    (minpoly F w).natDegree = p := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  obtain ⟨r₀, hr₀⟩ := hwp; have hint_w : IsIntegral F w := Algebra.IsIntegral.isIntegral w
  let Pw := minpoly F w; have hPwm : Pw.Monic := minpoly.monic hint_w
  have hdvd : Pw.map (algebraMap F E) ∣ (X - C w) ^ p := by
    have hm1 := Polynomial.map_dvd (algebraMap F E)
      (minpoly.dvd F w (by simp [hr₀] : aeval w (X ^ p - C r₀) = 0))
    rwa [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hr₀, C_pow, ← sub_pow_char] at hm1
  obtain ⟨m, hm_le, hassoc⟩ := (dvd_prime_pow (Polynomial.prime_X_sub_C w) p).mp hdvd
  have hmap := Polynomial.eq_of_monic_of_associated (hPwm.map _) ((monic_X_sub_C w).pow m) hassoc
  have hm_eq : m = Pw.natDegree := by
    have h := congrArg natDegree hmap
    rw [hPwm.natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at h; exact h.symm
  have hm_pos : 0 < m := hm_eq ▸ minpoly.natDegree_pos hint_w
  rw [← hm_eq]; by_contra hne_p
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hcm := congrArg (fun P ↦ P.coeff k) hmap; rw [coeff_map, coeff_X_sub_C_pow] at hcm
  have hmE : ((k + 1 : ℕ) : E) ≠ 0 := by
    rw [← map_natCast (algebraMap F E)]
    exact (map_ne_zero_iff _ (algebraMap F E).injective).mpr (by
      rw [ne_eq, CharP.cast_eq_zero_iff F p (k + 1)]
      exact Nat.not_dvd_of_pos_of_lt hm_pos (lt_of_le_of_ne hm_le hne_p))
  refine hw_not ⟨-((k + 1 : ℕ) : F)⁻¹ * Pw.coeff k, ?_⟩
  rw [map_mul, map_neg, map_inv₀, map_natCast, hcm]; field_simp [hmE]

private theorem comap_gal_eq_self {A : ValuationSubring K} (hsub : Subsingleton (A.extensions L))
    (B : ValuationSubring L) [A.valuation.HasExtension B.valuation] (σ : Gal(L/K)) :
    B.comap (σ : L →+* L) = B :=
  let hB := (A.hasExtension_valuation_iff B).mp inferInstance
  congrArg Subtype.val (hsub.elim ⟨_, comap_algEquiv_mem_extensions hB σ⟩ ⟨B, hB⟩)

section PrimeGalois
variable [FiniteDimensional K L] [IsGalois K L] {p : ℕ} (hp : p.Prime)
  (hfin : Module.finrank K L = p) {A : ValuationSubring K} (hsub : Subsingleton (A.extensions L))
  (B : ValuationSubring L) [A.valuation.HasExtension B.valuation]
include hp hfin hsub

/-- **Prime-degree Galois ramification dichotomy**: `e(B / A) ∈ {1, p}`. -/
theorem ramificationIndex_eq_one_or_eq_prime_of_subsingleton :
    A.ramificationIndex B = 1 ∨ A.ramificationIndex B = p := by
  classical
  by_cases he1 : A.ramificationIndex B = 1; · exact Or.inl he1
  right; let H := B.valueGroupSubgroup K
  have hcard : Fintype.card Gal(L/K) = p := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hfin]
  have hpow : ∀ u : B.ValueGroupˣ, u ^ p ∈ H := fun u ↦ by
    obtain ⟨z, hz⟩ := B.valuation_surjective (u : B.ValueGroup)
    have hz0 : z ≠ 0 := fun h0 ↦ u.ne_zero (by simpa [h0] using hz.symm)
    obtain ⟨c, hc⟩ := exists_algebraMap_eq_gal_prod (K := K) z
    have hNz : (∏ σ : Gal(L/K), σ z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun σ _ ↦ (map_ne_zero_iff σ σ.injective).mpr hz0
    rw [mem_valueGroupSubgroup_iff]; refine ⟨c, fun h0 ↦ hNz (by rw [← hc, h0, map_zero]), ?_⟩
    rw [hc, map_prod]; simp_rw [fun σ : Gal(L/K) ↦
      valuation_algEquiv_eq_of_comap_eq (comap_gal_eq_self hsub B σ) z,
      Finset.prod_const, Finset.card_univ, hcard, hz]; rfl
  obtain ⟨q, hq1⟩ : ∃ q : B.ValueGroupˣ ⧸ H, q ≠ 1 := by
    by_contra! hall; exact (ramificationIndex_eq_one_iff A B).not.mp he1
      (by ext u; simp only [Subgroup.mem_top, iff_true]
          exact (QuotientGroup.eq_one_iff u).mp (hall _))
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  have hord : orderOf (QuotientGroup.mk (s := H) u) = p :=
    ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (by
      rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff (u ^ p)).mpr (hpow u)))
      ).resolve_left fun h1 ↦ hq1 (orderOf_eq_one_iff.mp h1)
  have hdvd : p ∣ A.ramificationIndex B := by
    rw [ramificationIndex_eq_ramificationIndexOver, ramificationIndexOver_def, Subgroup.index,
      ← hord]; exact orderOf_dvd_natCard _
  have hle := A.ramificationIndex_mul_residueDegree_le_finrank B; rw [hfin] at hle
  have hf1 := A.one_le_residueDegree B
  exact le_antisymm (by nlinarith) (Nat.le_of_dvd (A.one_le_ramificationIndex B) hdvd)

/-- **Prime-degree Galois residue-degree dichotomy (all residue characteristics)**:
`f(B / A) ∈ {1, p}`. -/
theorem residueDegree_eq_one_or_eq_prime_of_subsingleton :
    A.residueDegree B = 1 ∨ A.residueDegree B = p := by
  classical
  by_cases hf1 : A.residueDegree B = 1; · exact Or.inl hf1
  right; let ι := algebraMap (ResidueField A) (ResidueField B)
  have hB_ext : B.comap (algebraMap K L) = A :=
    mem_extensions_iff.mp ((A.hasExtension_valuation_iff B).mp inferInstance)
  have hBσ := comap_gal_eq_self hsub B
  let φ : Gal(L/K) → (ResidueField B →+* ResidueField B) := fun σ ↦
    let _ := isLocalHom_galSubringHom σ (hBσ σ); ResidueField.map (galSubringHom σ (hBσ σ))
  have hφ_res : ∀ σ x, φ σ (residue B x) = residue B (galSubringHom σ (hBσ σ) x) :=
    fun σ x ↦ let _ := isLocalHom_galSubringHom σ (hBσ σ); ResidueField.map_residue _ x
  have hφ_mul : ∀ σ τ x, φ (σ * τ) x = φ σ (φ τ x) := fun σ τ x ↦ by
    obtain ⟨y, rfl⟩ := residue_surjective x; rw [hφ_res, hφ_res, hφ_res]
    exact congrArg (residue B) (Subtype.ext (AlgEquiv.mul_apply σ τ y.val))
  have hφ_one : ∀ x, φ 1 x = x := fun x ↦ by
    obtain ⟨y, rfl⟩ := residue_surjective x; rw [hφ_res]
    exact congrArg (residue B) (Subtype.ext (AlgEquiv.one_apply y.val))
  have hφ_comm : ∀ σ r, φ σ (ι r) = ι r := fun σ r ↦ by
    obtain ⟨a, rfl⟩ := residue_surjective r; rw [ResidueField.algebraMap_residue, hφ_res]
    exact congrArg (residue B) (Subtype.ext (σ.commutes a.val))
  have hcard : Nat.card Gal(L/K) = p := by rw [IsGalois.card_aut_eq_finrank, hfin]
  have hle_p : A.residueDegree B ≤ p := by
    have hle := A.ramificationIndex_mul_residueDegree_le_finrank B; rw [hfin] at hle
    have he1 := A.one_le_ramificationIndex B; nlinarith
  have := A.finiteDimensional_residueField B
  have hdeg_le : ∀ z : ResidueField B, (minpoly (ResidueField A) z).natDegree ≤ A.residueDegree B :=
    fun z ↦ by
      rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z), residueDegree_def]
      exact Submodule.finrank_le (IntermediateField.adjoin (ResidueField A) {z}).toSubmodule
  by_cases hact : ∃ (σ : Gal(L/K)) (x : ResidueField B), φ σ x ≠ x
  · obtain ⟨σ₀, x₀, hx₀⟩ := hact
    let S : Subgroup Gal(L/K) :=
      { carrier := {σ | φ σ x₀ = x₀}, one_mem' := hφ_one x₀
        mul_mem' := fun {σ τ} hσ hτ ↦ by change φ (σ * τ) x₀ = x₀; rw [hφ_mul, hτ, hσ]
        inv_mem' := fun {σ} hσ ↦ by
          change φ σ⁻¹ x₀ = x₀; rw [← hσ, ← hφ_mul, inv_mul_cancel, hφ_one, hσ] }
    have hS_bot : S = ⊥ := ((Nat.dvd_prime hp).mp
      (hcard ▸ Subgroup.card_subgroup_dvd_card S)).elim Subgroup.card_eq_one.mp fun hpS ↦
        (hx₀ (show σ₀ ∈ S from (Subgroup.eq_top_of_card_eq S (hpS.trans hcard.symm)) ▸
          Subgroup.mem_top σ₀)).elim
    have hinj : Function.Injective (fun σ : Gal(L/K) ↦ φ σ x₀) := fun σ₁ σ₂ heq ↦ by
      dsimp only at heq
      have hm : σ₁⁻¹ * σ₂ ∈ S := by
        change φ (σ₁⁻¹ * σ₂) x₀ = x₀; rw [hφ_mul, ← heq, ← hφ_mul, inv_mul_cancel, hφ_one]
      rwa [hS_bot, Subgroup.mem_bot, inv_mul_eq_one] at hm
    have hint : IsIntegral (ResidueField A) x₀ := Algebra.IsIntegral.isIntegral x₀
    let P₀ := minpoly (ResidueField A) x₀
    have himg : (Finset.univ.image fun σ : Gal(L/K) ↦ φ σ x₀) ⊆ (P₀.map ι).roots.toFinset := by
      intro w hw; obtain ⟨σ, -, rfl⟩ := mem_image.mp hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ((minpoly.monic hint).map _).ne_zero,
        IsRoot.def, eval_map]
      have hcomp : (φ σ).comp ι = ι := RingHom.ext (hφ_comm σ)
      rw [show eval₂ ι (φ σ x₀) P₀ = φ σ (aeval x₀ P₀) by rw [aeval_def, hom_eval₂, hcomp],
        minpoly.aeval, map_zero]
    have hp_le : p ≤ P₀.natDegree := by
      calc p = (Finset.univ.image fun σ : Gal(L/K) ↦ φ σ x₀).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
              ← Nat.card_eq_fintype_card, hcard]
        _ ≤ (P₀.map ι).roots.toFinset.card := Finset.card_le_card himg
        _ ≤ (P₀.map ι).natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
        _ = P₀.natDegree := (minpoly.monic hint).natDegree_map _
    exact le_antisymm hle_p (hp_le.trans (hdeg_le x₀))
  push Not at hact; have hnot_surj := mt (A.residueDegree_eq_one_iff_surjective B).mpr hf1
  by_cases hchar : (p : ResidueField A) = 0
  · have : Fact p.Prime := ⟨hp⟩
    have : CharP (ResidueField A) p := ((Nat.dvd_prime hp).mp (ringChar.dvd hchar)).resolve_left
      (fun h1 ↦ by
        have h01 : ((1 : ℕ) : ResidueField A) = 0 := by
          have := ringChar.spec (ResidueField A) 1; rw [h1] at this; exact this.mpr dvd_rfl
        simp at h01) ▸ ringChar.charP _
    obtain ⟨w, hw_not⟩ : ∃ w : ResidueField B, w ∉ Set.range ι := by
      by_contra! hall; exact hnot_surj fun w ↦ hall w
    obtain ⟨u, rfl⟩ := residue_surjective w
    obtain ⟨c, hc⟩ := exists_algebraMap_eq_gal_prod (K := K) u.val
    let nmB : B := ∏ σ : Gal(L/K), galSubringHom σ (hBσ σ) u
    have hnm : (nmB : L) = ∏ σ : Gal(L/K), σ u.val := by
      change B.subtype nmB = _; rw [map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ rfl
    have hcA : c ∈ A := by rw [← hB_ext, mem_comap, hc, ← hnm]; exact nmB.property
    have hpow : ι (residue A ⟨c, hcA⟩) = (residue B u) ^ p := by
      rw [ResidueField.algebraMap_residue, show algebraMap A B ⟨c, hcA⟩ = nmB from
        Subtype.ext (hc.trans hnm.symm)]
      simp only [nmB, map_prod, ← hφ_res, hact, Finset.prod_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard]
    exact le_antisymm hle_p
      ((natDegree_eq_prime_of_pow_mem_range p hw_not ⟨residue A ⟨c, hcA⟩, hpow⟩) ▸ hdeg_le _)
  · exfalso; apply hnot_surj; intro w; obtain ⟨u, rfl⟩ := residue_surjective w
    obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_gal_invariant (K := K) (x := ∑ σ : Gal(L/K), σ u.val)
      fun τ ↦ by
        rw [map_sum]
        exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ by simp [AlgEquiv.mul_apply]
    let trB : B := ∑ σ : Gal(L/K), galSubringHom σ (hBσ σ) u
    have htr : (trB : L) = ∑ σ : Gal(L/K), σ u.val := by
      change B.subtype trB = _; rw [map_sum]; exact sum_congr rfl fun _ _ ↦ rfl
    have hcA : c ∈ A := by rw [← hB_ext, mem_comap, hc, ← htr]; exact trB.property
    have hres_tr : ι (residue A ⟨c, hcA⟩) = (p : ResidueField B) * residue B u := by
      rw [ResidueField.algebraMap_residue, show algebraMap A B ⟨c, hcA⟩ = trB from
        Subtype.ext (hc.trans htr.symm)]
      simp only [trB, map_sum, ← hφ_res, hact, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Nat.card_eq_fintype_card, hcard]
    have hpB : (p : ResidueField B) ≠ 0 := by
      rw [← map_natCast ι]; exact (map_ne_zero_iff _ ι.injective).mpr hchar
    refine ⟨(p : ResidueField A)⁻¹ * residue A ⟨c, hcA⟩, ?_⟩
    rw [map_mul, map_inv₀, map_natCast, show algebraMap _ _ (residue A ⟨c, hcA⟩) =
      ι (residue A ⟨c, hcA⟩) from rfl, hres_tr, ← mul_assoc, inv_mul_cancel₀ hpB, one_mul]

/-- In a prime-degree Galois extension with unique extension `B`, `e * f ∣ p`. -/
theorem ramificationIndex_mul_residueDegree_dvd_prime_of_subsingleton :
    A.ramificationIndex B * A.residueDegree B ∣ p := by
  have he := ramificationIndex_eq_one_or_eq_prime_of_subsingleton hp hfin hsub B
  have hf := residueDegree_eq_one_or_eq_prime_of_subsingleton hp hfin hsub B
  have hle := (A.ramificationIndex_mul_residueDegree_le_finrank B).trans_eq hfin
  rcases he with he | he <;> rcases hf with hf | hf <;> simp [he, hf] at hle ⊢
  nlinarith [hp.one_lt]

/-- **Prime-degree Galois defect identity (`uniqueExtensionDefect`)**: `d * e * f = p`. -/
theorem uniqueExtensionDefect_mul_eq_prime_of_subsingleton :
    A.uniqueExtensionDefect B * A.ramificationIndex B * A.residueDegree B = p := by
  rw [mul_assoc, uniqueExtensionDefect_def, hfin]
  exact Nat.div_mul_cancel
    (ramificationIndex_mul_residueDegree_dvd_prime_of_subsingleton hp hfin hsub B)

/-- **Prime-degree Galois defect identity (`defect`)**: `d * e * f = p`. -/
theorem defect_mul_eq_prime_of_subsingleton :
    A.defect B * A.ramificationIndex B * A.residueDegree B = p := by
  rw [← uniqueExtensionDefect_eq_defect_of_subsingleton hsub B]
  exact uniqueExtensionDefect_mul_eq_prime_of_subsingleton hp hfin hsub B
end PrimeGalois

section PrimeGaloisGeneral
variable [FiniteDimensional K L] [IsGalois K L] {p : ℕ} (hp : p.Prime)
  (hfin : Module.finrank K L = p) {A : ValuationSubring K}
  (B : ValuationSubring L) [A.valuation.HasExtension B.valuation]
include hp hfin

/-- In a prime-degree Galois extension, `A.extensionCount L ∈ {1, p}`. -/
theorem extensionCount_eq_one_or_eq_prime :
    A.extensionCount L = 1 ∨ A.extensionCount L = p :=
  (Nat.dvd_prime hp).mp (hfin ▸ A.extensionCount_dvd_finrank)

/-- **Prime-degree Galois 4-way classification**: for `[L : K] = p` prime and `L / K` Galois,
exactly one of `g`, `e`, `f`, `d` equals `p` and the other three equal `1`. -/
theorem prime_galois_ramification_residue_defect_cases :
    (A.extensionCount L = p ∧ A.ramificationIndex B = 1 ∧
        A.residueDegree B = 1 ∧ A.defect B = 1) ∨
      (A.extensionCount L = 1 ∧ A.ramificationIndex B = p ∧
        A.residueDegree B = 1 ∧ A.defect B = 1) ∨
      (A.extensionCount L = 1 ∧ A.ramificationIndex B = 1 ∧
        A.residueDegree B = p ∧ A.defect B = 1) ∨
      (A.extensionCount L = 1 ∧ A.ramificationIndex B = 1 ∧
        A.residueDegree B = 1 ∧ A.defect B = p) := by
  have hg := extensionCount_eq_one_or_eq_prime (A := A) hp hfin
  have hle := (A.extensionCount_mul_ramificationIndex_mul_residueDegree_le_finrank B).trans_eq hfin
  have he1 := A.one_le_ramificationIndex B; have hf1 := A.one_le_residueDegree B
  rcases hg with hg1 | hgp
  · have hfinE : Finite (A.extensions L) := A.finite_extensions.to_subtype
    have hsub : Subsingleton (A.extensions L) :=
      (Finite.card_le_one_iff_subsingleton (α := A.extensions L)).mp
        (by rw [← extensionCount_def, hg1])
    have he := ramificationIndex_eq_one_or_eq_prime_of_subsingleton hp hfin hsub B
    have hf := residueDegree_eq_one_or_eq_prime_of_subsingleton hp hfin hsub B
    have hd := defect_mul_eq_prime_of_subsingleton hp hfin hsub B
    rcases he with he | he <;> rcases hf with hf | hf
    · exact Or.inr (Or.inr (Or.inr ⟨hg1, he, hf, by rw [he, hf, mul_one, mul_one] at hd; exact hd⟩))
    · have hd1 : A.defect B = 1 := by
        rw [he, hf, mul_one] at hd; exact mul_right_cancel₀ hp.ne_zero (hd.trans (one_mul p).symm)
      exact Or.inr (Or.inr (Or.inl ⟨hg1, he, hf, hd1⟩))
    · have hd1 : A.defect B = 1 := by
        rw [he, hf, mul_one] at hd; exact mul_right_cancel₀ hp.ne_zero (hd.trans (one_mul p).symm)
      exact Or.inr (Or.inl ⟨hg1, he, hf, hd1⟩)
    · exfalso; rw [hg1, he, hf, one_mul] at hle; nlinarith [hp.one_lt]
  · rw [hgp, mul_assoc] at hle
    have hef_le : A.ramificationIndex B * A.residueDegree B ≤ 1 := by nlinarith [hp.pos]
    have hef1 : A.ramificationIndex B = 1 ∧ A.residueDegree B = 1 :=
      ⟨by nlinarith, by nlinarith⟩
    refine Or.inl ⟨hgp, hef1.1, hef1.2, ?_⟩
    rw [defect_def, hfin, hgp, hef1.1, hef1.2, mul_one, mul_one, Nat.div_self hp.pos]

/-- **Unconditional prime-degree Galois defect identity**: `d * g * e * f = p`. -/
theorem defect_mul_extensionCount_mul_eq_prime :
    A.defect B * A.extensionCount L * A.ramificationIndex B * A.residueDegree B = p := by
  rcases prime_galois_ramification_residue_defect_cases (A := A) hp hfin B with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp [h1, h2, h3, h4]
end PrimeGaloisGeneral
end DefectAndPrimeDegree

/-! ### 4. Concrete Galois Witnesses over `ℚ` -/

section Witnesses
/-- Galois witness over `ℚ`: `AdjoinRoot (X ^ 2 - C 6 : ℚ[X])` is Galois over `ℚ`, every
extension of `ratFiveValuationSubring` has `(g, e, f, d) = (2, 1, 1, 1)`, and `⊤` has
`(g, e, f, d) = (1, 1, 2, 1)`. -/
theorem galois_adjoinRoot_six_witnesses :
    let L := AdjoinRoot (X ^ 2 - C 6 : ℚ[X])
    have : Fact (Irreducible (X ^ 2 - C 6 : ℚ[X])) := ⟨irreducible_X_sq_sub_six_rat⟩
    have : (⊤ : ValuationSubring ℚ).valuation.HasExtension (⊤ : ValuationSubring L).valuation :=
      ((⊤ : ValuationSubring ℚ).hasExtension_valuation_iff ⊤).mpr
        (mem_extensions_iff.mpr (by ext x; simp))
    IsGalois ℚ L ∧
      (∀ (B : ValuationSubring L) [ratFiveValuationSubring.valuation.HasExtension B.valuation],
        ratFiveValuationSubring.extensionCount L = 2 ∧
          ratFiveValuationSubring.ramificationIndex B = 1 ∧
          ratFiveValuationSubring.residueDegree B = 1 ∧
          ratFiveValuationSubring.defect B = 1) ∧
      ((⊤ : ValuationSubring ℚ).extensionCount L = 1 ∧
        (⊤ : ValuationSubring ℚ).ramificationIndex (⊤ : ValuationSubring L) = 1 ∧
        (⊤ : ValuationSubring ℚ).residueDegree (⊤ : ValuationSubring L) = 2 ∧
        (⊤ : ValuationSubring ℚ).defect (⊤ : ValuationSubring L) = 1) := by
  intro L _ _
  have hfd : FiniteDimensional ℚ L :=
    (AdjoinRoot.powerBasis irreducible_X_sq_sub_six_rat.ne_zero).finite
  have hfin : Module.finrank ℚ L = 2 := by
    rw [(AdjoinRoot.powerBasis irreducible_X_sq_sub_six_rat.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]; compute_degree!
  let α : L := AdjoinRoot.root (X ^ 2 - C 6 : ℚ[X])
  have hα2 : α ^ 2 = 6 := sub_eq_zero.mp <| by
    have h0 := AdjoinRoot.eval₂_root (X ^ 2 - C 6 : ℚ[X])
    simpa [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] using h0
  have hmap : (X ^ 2 - C 6 : ℚ[X]).map (algebraMap ℚ L) = (X - C α) * (X + C α) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C,
      show (algebraMap ℚ L) 6 = α ^ 2 from (map_ofNat _ 6).trans hα2.symm, map_pow]
    ring
  have hsp : Polynomial.IsSplittingField ℚ L (X ^ 2 - C 6 : ℚ[X]) :=
    { splits' := by
        rw [hmap, show X + C α = X - C (-α) by rw [map_neg, sub_neg_eq_add]]
        exact (Polynomial.Splits.X_sub_C α).mul (Polynomial.Splits.X_sub_C (-α))
      adjoin_rootSet' := top_unique fun x _ ↦ by
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
        rw [show AdjoinRoot.mk _ p = aeval α p from (AdjoinRoot.aeval_eq p).symm]
        exact Algebra.adjoin_mono
          (Set.singleton_subset_iff.mpr <| by
            rw [Polynomial.mem_rootSet_of_ne irreducible_X_sq_sub_six_rat.ne_zero]
            simpa [aeval_sub, aeval_X, aeval_C] using sub_eq_zero.mpr hα2)
          (Polynomial.aeval_mem_adjoin_singleton ℚ α) }
  have hnorm : Normal ℚ L := Normal.of_isSplittingField (X ^ 2 - C 6 : ℚ[X])
  have hgal : IsGalois ℚ L := ⟨⟩
  refine ⟨hgal, fun B _ ↦ ?_, ?_⟩
  · have hg2 : ratFiveValuationSubring.extensionCount L = 2 :=
      extensionCount_ratFiveValuationSubring_eq_two
    rcases prime_galois_ramification_residue_defect_cases
      (A := ratFiveValuationSubring) Nat.prime_two hfin B with
      h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; omega; omega; omega]
  · have hni : ¬ (⊤ : ValuationSubring ℚ).IsImmediateExtension (⊤ : ValuationSubring L) :=
      not_isImmediateExtension_top_rat_adjoinRoot
    have he1 : (⊤ : ValuationSubring ℚ).ramificationIndex (⊤ : ValuationSubring L) = 1 := by
      rw [ramificationIndex_eq_one_iff]; ext g; simp only [Subgroup.mem_top, iff_true]
      rw [mem_valueGroupSubgroup_iff]
      refine ⟨1, one_ne_zero, ?_⟩
      obtain ⟨x, hx⟩ :=
        (⊤ : ValuationSubring L).valuation_surjective (g : (⊤ : ValuationSubring L).ValueGroup)
      have hx0 : x ≠ 0 := by rintro rfl; exact g.ne_zero (by simpa using hx.symm)
      rw [← hx, map_one, map_one]
      exact ((⊤ : ValuationSubring L).valuation_eq_one_iff ⟨x, trivial⟩).mp
        (isUnit_iff_exists_inv.mpr ⟨⟨x⁻¹, trivial⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩) |>.symm
    rcases prime_galois_ramification_residue_defect_cases
      (A := (⊤ : ValuationSubring ℚ)) Nat.prime_two hfin (⊤ : ValuationSubring L) with
      ⟨_, he, hf, _⟩ | ⟨_, he, _, _⟩ | h | ⟨_, he, hf, _⟩
    · exact (hni ((isImmediateExtension_iff _ _).mpr ⟨he, hf⟩)).elim
    · omega
    · exact h
    · exact (hni ((isImmediateExtension_iff _ _).mpr ⟨he, hf⟩)).elim
end Witnesses
end ValuationSubring
