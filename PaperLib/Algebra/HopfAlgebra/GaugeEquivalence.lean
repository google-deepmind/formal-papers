module

public import PaperLib.Algebra.HopfAlgebra.TwistedModuleEquiv

/-!
# Gauge Equivalence of Hopf Algebras and Tannakian Twist Reconstruction

Over a commutative ring $R$ and $R$-bialgebras $A, A'$, specialized in the reconstruction theorems
to finite-dimensional Hopf algebras over a field $k$, this module defines the gauge equivalence
relation `HopfAlgebra.IsGaugeEquivalent` and proves the Tannakian twist-reconstruction theorems of
Kashina–Montgomery–Ng and Ng–Schauenburg under standard Lean axioms:

1. **Gauge equivalence relation**: `HopfAlgebra.IsGaugeEquivalent R A A'`, its equivalence
   properties (`refl`, `symm`, `trans`), and invariance under bialgebra isomorphisms and Drinfeld
   twisting.
2. **Dimension invariance and regular-object transport**: for any $k$-linear strong monoidal
   equivalence `E : FDModCat k A ≌ FDModCat k A'` between finite-dimensional Hopf algebras over a
   field $k$, `finrank_map_eq` (`dim_k E(V) = dim_k V`), `finrank_eq_of_monoidalEquiv`
   (`dim_k A = dim_k A'`), and `nonempty_regular_iso_of_monoidalEquiv`
   (`E(regular k A) ≅ regular k A'`).
3. **Tannakian twist reconstruction**: `exists_drinfeldTwist_bialgEquiv_natIso_of_monoidalEquiv`
   constructs a normalized Drinfeld twist `J : TwistCocycle k A`, a $k$-bialgebra isomorphism
   `σ : A' ≃ₐc[k] TwistDeform J`, and a monoidal natural isomorphism
   `(J.twistedBialgEquiv σ).functor ≅ E.functor` (plus character transport
   `exists_drinfeldTwist_bialgEquiv_comapIso_of_monoidalEquiv`), characterizing
   `IsGaugeEquivalent k A A'` as `∃ J, Nonempty (A' ≃ₐc[k] TwistDeform J)`.
4. **Concrete witnesses**: non-trivial gauge equivalence on $\mathbb{Q}[V_4]$ via
   `kleinFourDrinfeldTwist`, and non-gauge-equivalence between $\mathbb{Q}[V_4]$ and
   `SweedlerFour ℚ`.

## Main declarations

- `HopfAlgebra.IsGaugeEquivalent`, `HopfAlgebra.isGaugeEquivalent_iff`,
  `HopfAlgebra.IsGaugeEquivalent.refl`, `HopfAlgebra.IsGaugeEquivalent.symm`,
  `HopfAlgebra.IsGaugeEquivalent.trans`, `HopfAlgebra.IsGaugeEquivalent.of_bialgEquiv`,
  `HopfAlgebra.IsGaugeEquivalent.drinfeldTwistDeform`,
  `HopfAlgebra.IsGaugeEquivalent.of_drinfeldTwist_bialgEquiv`.
- `HopfAlgebra.finrank_map_eq`, `HopfAlgebra.finrank_eq_of_monoidalEquiv`,
  `HopfAlgebra.nonempty_regular_iso_of_monoidalEquiv`.
- `HopfAlgebra.exists_drinfeldTwist_bialgEquiv_natIso_of_monoidalEquiv`,
  `HopfAlgebra.exists_drinfeldTwist_bialgEquiv_comapIso_of_monoidalEquiv`,
  `HopfAlgebra.isGaugeEquivalent_iff_exists_drinfeldTwist_bialgEquiv`,
  `HopfAlgebra.finrank_eq_of_isGaugeEquivalent`,
  `HopfAlgebra.nonempty_algEquiv_of_isGaugeEquivalent`.
- `HopfAlgebra.kleinFour_isGaugeEquivalent_twistDeform`,
  `HopfAlgebra.not_isGaugeEquivalent_kleinFour_sweedlerFour`.

## Formalization notes

None.

## References

* Zhihua Wang, Gongxiang Liu, Libin Li, *Invariants from the Sweedler power maps on integrals*,
  arXiv:2201.10710 (2022) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct Coalgebra BigOperators

universe u v

namespace HopfAlgebra

open Bialgebra

/-! ### 1. Gauge Equivalence Predicate on Bialgebras -/

section GaugeEquivalenceRelation

/-- Two `R`-bialgebras `A` and `A'` are gauge equivalent (`HopfAlgebra.IsGaugeEquivalent R A A'`)
if there exists an `R`-linear strong monoidal equivalence between their categories of finite left
modules `Bialgebra.FDModCat R A` and `Bialgebra.FDModCat R A'`. -/
def IsGaugeEquivalent (R : Type u) (A A' : Type v) [CommRing R] [Ring A] [Bialgebra R A]
    [Ring A'] [Bialgebra R A'] : Prop :=
  ∃ (E : FDModCat R A ≌ FDModCat R A') (_ : E.functor.Linear R), Nonempty E.functor.Monoidal

/-- Equational characterization of `HopfAlgebra.IsGaugeEquivalent`. -/
@[grind =] theorem isGaugeEquivalent_iff {R : Type u} {A A' : Type v} [CommRing R]
    [Ring A] [Bialgebra R A] [Ring A'] [Bialgebra R A'] :
    IsGaugeEquivalent R A A' ↔
      ∃ (E : FDModCat R A ≌ FDModCat R A') (_ : E.functor.Linear R),
        Nonempty E.functor.Monoidal := Iff.rfl

namespace IsGaugeEquivalent

variable {R : Type u} [CommRing R]

/-- Any `R`-linear strong monoidal equivalence `FDModCat R A ≌ FDModCat R A'` witnesses
`IsGaugeEquivalent R A A'`. -/
theorem of_monoidalEquiv {A A' : Type v} [Ring A] [Bialgebra R A] [Ring A'] [Bialgebra R A']
    (E : FDModCat R A ≌ FDModCat R A') [E.functor.Linear R] [E.functor.Monoidal] :
    IsGaugeEquivalent R A A' := ⟨E, inferInstance, ⟨inferInstance⟩⟩

/-- Gauge equivalence of `R`-bialgebras is reflexive. -/
theorem refl (A : Type v) [Ring A] [Bialgebra R A] : IsGaugeEquivalent R A A :=
  ⟨CategoryTheory.Equivalence.refl, ⟨fun {_ _} _ _ ↦ rfl⟩, ⟨inferInstance⟩⟩

/-- Gauge equivalence of `R`-bialgebras is symmetric. -/
theorem symm {A A' : Type v} [Ring A] [Bialgebra R A] [Ring A'] [Bialgebra R A']
    (h : IsGaugeEquivalent R A A') : IsGaugeEquivalent R A' A := by
  obtain ⟨E, _, ⟨_⟩⟩ := h
  exact ⟨E.symm, inferInstanceAs (E.inverse.Linear R), ⟨E.inverseMonoidal⟩⟩

/-- Gauge equivalence of `R`-bialgebras is transitive. -/
theorem trans {A A' A'' : Type v} [Ring A] [Bialgebra R A] [Ring A'] [Bialgebra R A']
    [Ring A''] [Bialgebra R A''] (h₁ : IsGaugeEquivalent R A A')
    (h₂ : IsGaugeEquivalent R A' A'') : IsGaugeEquivalent R A A'' := by
  obtain ⟨E₁, _, ⟨_⟩⟩ := h₁; obtain ⟨E₂, _, ⟨_⟩⟩ := h₂
  exact ⟨E₁.trans E₂, inferInstanceAs ((E₁.functor ⋙ E₂.functor).Linear R), ⟨inferInstance⟩⟩

/-- Any `R`-bialgebra isomorphism `e : A' ≃ₐc[R] A` induces `IsGaugeEquivalent R A A'`. -/
theorem of_bialgEquiv {A A' : Type v} [Ring A] [Bialgebra R A] [Ring A'] [Bialgebra R A']
    (e : A' ≃ₐc[R] A) : IsGaugeEquivalent R A A' :=
  have _ : (FDModCat.comapBialgEquiv e).functor.Linear R :=
    inferInstanceAs ((FDModCat.comapAlgHom e.toAlgEquiv.toAlgHom).Linear R)
  of_monoidalEquiv (FDModCat.comapBialgEquiv e)

/-- Twisting an `R`-bialgebra `A` by any normalized Drinfeld twist `J : TwistCocycle R A` yields a
gauge-equivalent `R`-bialgebra `TwistDeform J`. -/
theorem drinfeldTwistDeform {A : Type v} [Ring A] [Bialgebra R A] (J : TwistCocycle R A) :
    IsGaugeEquivalent R A (TwistDeform J) := of_monoidalEquiv J.fdModCatEquiv

/-- If `σ : A' ≃ₐc[R] TwistDeform J` is an `R`-bialgebra isomorphism for a normalized
Drinfeld twist `J : TwistCocycle R A`, then `A` and `A'` are gauge equivalent over `R`. -/
theorem of_drinfeldTwist_bialgEquiv {A A' : Type v} [Ring A] [Bialgebra R A]
    [Ring A'] [Bialgebra R A'] (J : TwistCocycle R A) (σ : A' ≃ₐc[R] TwistDeform J) :
    IsGaugeEquivalent R A A' := of_monoidalEquiv (J.twistedBialgEquiv σ)

end IsGaugeEquivalent

end GaugeEquivalenceRelation

/-! ### 2. Dimension Preservation and Regular-Object Transport over a Field -/

section DimensionAndRegular

variable {k : Type u} {A A' : Type v} [Field k]
  [Ring A] [HopfAlgebra k A] [FiniteDimensional k A] [Ring A'] [HopfAlgebra k A']

private lemma nontrivial_of_bialgebra (k₀ : Type*) (B : Type*) [Field k₀] [Ring B]
    [Bialgebra k₀ B] : Nontrivial B :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (α := k₀) (by simpa using congrArg (Coalgebra.counit (R := k₀)) h)⟩⟩

private lemma finrank_regular_eq (B : Type v) [Ring B] [Algebra k B] [FiniteDimensional k B] :
    Module.finrank k (FDModCat.regular k B) = Module.finrank k B :=
  (ULift.moduleEquiv : ULift.{u} B ≃ₗ[k] B).finrank_eq

private lemma finrank_pi_fin {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (n : ℕ) : Module.finrank k (Fin n → M) = n * Module.finrank k M := by
  induction n with
  | zero =>
    have _ : Subsingleton (Fin 0 → M) := ⟨fun f g ↦ funext fun i ↦ i.elim0⟩
    rw [Module.finrank_zero_of_subsingleton, zero_mul]
  | succ n ih =>
    let e : (Fin (n + 1) → M) ≃ₗ[k] (M × (Fin n → M)) :=
      ⟨⟨⟨fun f ↦ (f 0, fun i ↦ f i.succ), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun p ↦ Fin.cases p.1 p.2,
       fun f ↦ by ext i; cases i using Fin.cases <;> rfl, fun _ ↦ Prod.ext rfl (by ext i; rfl)⟩
    rw [e.finrank_eq, Module.finrank_prod, ih, Nat.succ_mul, add_comm]

private lemma finrank_tensor_fdModCat {B : Type v} [Ring B] [Bialgebra k B]
    (V W : FDModCat k B) : Module.finrank k ↑(V ⊗ W) = Module.finrank k V * Module.finrank k W := by
  rw [(FDModCat.tensorRLinearEquiv V W).finrank_eq,
    Module.finrank_eq_card_basis ((Module.finBasis k V).tensorProduct (Module.finBasis k W))]; simp

private noncomputable def homPiObjConstLinearEquiv {B : Type v} [Ring B] [Algebra k B]
    (n : ℕ) (V W : FDModCat k B) :
    (FDModCat.piObj (fun _ : Fin n ↦ V) ⟶ FDModCat.piObj (fun _ : Fin n ↦ W)) ≃ₗ[k]
      (Fin n → Fin n → (V ⟶ W)) where
  toFun f i j := FDModCat.piSingle (fun _ ↦ V) i ≫ f ≫ FDModCat.piProj (fun _ ↦ W) j
  invFun M := ∑ i : Fin n, ∑ j : Fin n,
    FDModCat.piProj (fun _ ↦ V) i ≫ M i j ≫ FDModCat.piSingle (fun _ ↦ W) j
  left_inv f := by
    dsimp only
    have h1 : (∑ i : Fin n, ∑ j : Fin n, FDModCat.piProj (fun _ ↦ V) i ≫
        (FDModCat.piSingle (fun _ ↦ V) i ≫ f ≫ FDModCat.piProj (fun _ ↦ W) j) ≫
          FDModCat.piSingle (fun _ ↦ W) j) =
        (∑ i : Fin n, FDModCat.piProj (fun _ ↦ V) i ≫ FDModCat.piSingle (fun _ ↦ V) i) ≫ f ≫
          (∑ j : Fin n, FDModCat.piProj (fun _ ↦ W) j ≫ FDModCat.piSingle (fun _ ↦ W) j) := by
      rw [Preadditive.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Preadditive.comp_sum, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Category.assoc]
    rw [h1, FDModCat.sum_piProj_comp_piSingle, FDModCat.sum_piProj_comp_piSingle,
      Category.id_comp, Category.comp_id]
  right_inv M := funext fun i₀ ↦ funext fun j₀ ↦ by
    dsimp only
    rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single i₀]
    · rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single j₀]
      · simp only [Category.assoc]
        rw [FDModCat.piSingle_comp_piProj_same, Category.comp_id, ← Category.assoc,
          FDModCat.piSingle_comp_piProj_same, Category.id_comp]
      · intro j _ hjj₀; simp only [Category.assoc]
        rw [FDModCat.piSingle_comp_piProj_of_ne _ hjj₀, Limits.comp_zero, Limits.comp_zero,
          Limits.comp_zero]
      · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
    · intro i _ hii₀
      rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_zero]
      intro j _
      simp only [← Category.assoc, FDModCat.piSingle_comp_piProj_of_ne _ hii₀.symm,
        Limits.zero_comp]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ by
    simp only [Preadditive.add_comp, Preadditive.comp_add]; rfl
  map_smul' _ _ := funext fun _ ↦ funext fun _ ↦ by
    simp only [Linear.smul_comp, Linear.comp_smul]; rfl

private noncomputable def endIsoConjLinearEquiv {B : Type v} [Ring B] [Algebra k B]
    {X Y : FDModCat k B} (i : X ≅ Y) : (X ⟶ X) ≃ₗ[k] (Y ⟶ Y) where
  toFun f := i.inv ≫ f ≫ i.hom
  invFun g := i.hom ≫ g ≫ i.inv
  left_inv f := by simp
  right_inv g := by simp
  map_add' _ _ := by rw [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' _ _ := by rw [Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

/-- Every `k`-linear strong monoidal equivalence `E : FDModCat k A ≌ FDModCat k A'` between module
categories of finite-dimensional `k`-Hopf algebras preserves `Module.finrank k`. -/
theorem finrank_map_eq (E : FDModCat k A ≌ FDModCat k A') [E.functor.Linear k]
    [E.functor.Monoidal] (V : FDModCat k A) :
    Module.finrank k (E.functor.obj V) = Module.finrank k V := by
  have _ : Nontrivial A := nontrivial_of_bialgebra k A
  let R₀ := FDModCat.regular k A; let P := E.functor.obj R₀
  let eEndP : (P ⟶ P) ≃ₗ[k] A := (FDModCat.homLinearEquiv E R₀ R₀).symm.trans
    ((FDModCat.regularHomEquiv R₀).trans (ULift.moduleEquiv : ULift.{u} A ≃ₗ[k] A))
  have hne : eEndP.symm 1 ≠ eEndP.symm 0 := fun h ↦ one_ne_zero (α := A) (eEndP.symm.injective h)
  have _ : Nontrivial P := by
    by_contra hnot
    have _ : Subsingleton P := not_nontrivial_iff_subsingleton.mp hnot
    exact hne (FDModCat.hom_ext' fun _ ↦ Subsingleton.elim _ _)
  have hP_pos : 0 < Module.finrank k P := Module.finrank_pos
  let isoV : (P ⊗ E.functor.obj V : FDModCat k A') ≅ FDModCat.piConst (Module.finrank k V) P :=
    Functor.Monoidal.μIso E.functor R₀ V ≪≫ E.functor.mapIso (regularTensorIsoPiConst V) ≪≫
      FDModCat.mapPiConstIso E.functor (Module.finrank k V) R₀
  have hdim := (FDModCat.rLinearEquivOfIso isoV).finrank_eq
  rw [finrank_tensor_fdModCat] at hdim
  change Module.finrank k P * Module.finrank k (E.functor.obj V) =
    Module.finrank k (Fin (Module.finrank k V) → P) at hdim
  rw [finrank_pi_fin, mul_comm (Module.finrank k V)] at hdim
  exact Nat.eq_of_mul_eq_mul_left hP_pos hdim

private lemma piConst_regular_iso_aux [FiniteDimensional k A'] (E : FDModCat k A ≌ FDModCat k A')
    [E.functor.Linear k] [E.functor.Monoidal] :
    Nonempty (FDModCat.piConst (Module.finrank k A') (E.functor.obj (FDModCat.regular k A)) ≅
      FDModCat.piConst (Module.finrank k A) (FDModCat.regular k A')) := by
  let R₀ := FDModCat.regular k A; let R₀' := FDModCat.regular k A'
  let P := E.functor.obj R₀; let Q := E.inverse.obj R₀'
  have hQ_dim : Module.finrank k Q = Module.finrank k A' := by
    have hc := (FDModCat.rLinearEquivOfIso (E.counitIso.app R₀')).finrank_eq
    change Module.finrank k (E.functor.obj Q) = Module.finrank k R₀' at hc
    rw [← finrank_map_eq E Q, hc, finrank_regular_eq]
  have hP_dim : Module.finrank k P = Module.finrank k A := by
    rw [finrank_map_eq E R₀, finrank_regular_eq]
  let isoLeft : (P ⊗ R₀' : FDModCat k A') ≅ FDModCat.piConst (Module.finrank k A') P :=
    tensorIso (Iso.refl P) (E.counitIso.app R₀').symm ≪≫ Functor.Monoidal.μIso E.functor R₀ Q ≪≫
      E.functor.mapIso (regularTensorIsoPiConst Q) ≪≫
      FDModCat.mapPiConstIso E.functor (Module.finrank k Q) R₀ ≪≫
      eqToIso (congrArg (fun d ↦ FDModCat.piConst d P) hQ_dim)
  let isoRight : (P ⊗ R₀' : FDModCat k A') ≅ FDModCat.piConst (Module.finrank k A) R₀' :=
    tensorRegularIsoPiConst P ≪≫ eqToIso (congrArg (fun d ↦ FDModCat.piConst d R₀') hP_dim)
  exact ⟨isoLeft.symm ≪≫ isoRight⟩

/-- Any `k`-linear strong monoidal equivalence `FDModCat k A ≌ FDModCat k A'` between module
categories of finite-dimensional `k`-Hopf algebras gives `Module.finrank k A = Module.finrank k A'`.
-/
theorem finrank_eq_of_monoidalEquiv [FiniteDimensional k A'] (E : FDModCat k A ≌ FDModCat k A')
    [E.functor.Linear k] [E.functor.Monoidal] : Module.finrank k A = Module.finrank k A' := by
  have _ : Nontrivial A := nontrivial_of_bialgebra k A
  have _ : Nontrivial A' := nontrivial_of_bialgebra k A'
  have hd_pos : 0 < Module.finrank k A := Module.finrank_pos
  have hd'_pos : 0 < Module.finrank k A' := Module.finrank_pos
  obtain ⟨isoReg⟩ := piConst_regular_iso_aux E
  let R₀ := FDModCat.regular k A; let R₀' := FDModCat.regular k A'; let P := E.functor.obj R₀
  let eEndP : (P ⟶ P) ≃ₗ[k] A := (FDModCat.homLinearEquiv E R₀ R₀).symm.trans
    ((FDModCat.regularHomEquiv R₀).trans (ULift.moduleEquiv : ULift.{u} A ≃ₗ[k] A))
  let eEndR' : (R₀' ⟶ R₀') ≃ₗ[k] A' :=
    (FDModCat.regularHomEquiv R₀').trans (ULift.moduleEquiv : ULift.{u} A' ≃ₗ[k] A')
  have _ : FiniteDimensional k (P ⟶ P) :=
    Module.Finite.of_surjective eEndP.symm.toLinearMap eEndP.symm.surjective
  have _ : FiniteDimensional k (R₀' ⟶ R₀') :=
    Module.Finite.of_surjective eEndR'.symm.toLinearMap eEndR'.symm.surjective
  have hend := (endIsoConjLinearEquiv isoReg).finrank_eq
  change Module.finrank k (FDModCat.piObj (fun _ : Fin (Module.finrank k A') ↦ P) ⟶
      FDModCat.piObj (fun _ : Fin (Module.finrank k A') ↦ P)) =
    Module.finrank k (FDModCat.piObj (fun _ : Fin (Module.finrank k A) ↦ R₀') ⟶
      FDModCat.piObj (fun _ : Fin (Module.finrank k A) ↦ R₀')) at hend
  rw [(homPiObjConstLinearEquiv (Module.finrank k A') P P).finrank_eq,
    (homPiObjConstLinearEquiv (Module.finrank k A) R₀' R₀').finrank_eq,
    finrank_pi_fin, finrank_pi_fin, finrank_pi_fin, finrank_pi_fin,
    eEndP.finrank_eq, eEndR'.finrank_eq] at hend
  have h1 : Module.finrank k A' * Module.finrank k A' * Module.finrank k A =
      Module.finrank k A * Module.finrank k A' * Module.finrank k A := by nlinarith
  exact (Nat.eq_of_mul_eq_mul_right hd'_pos (Nat.eq_of_mul_eq_mul_right hd_pos h1)).symm

/-- Every `k`-linear strong monoidal equivalence `E : FDModCat k A ≌ FDModCat k A'` maps the left
regular object `FDModCat.regular k A` to an object isomorphic to `FDModCat.regular k A'`. -/
theorem nonempty_regular_iso_of_monoidalEquiv [FiniteDimensional k A']
    (E : FDModCat k A ≌ FDModCat k A') [E.functor.Linear k] [E.functor.Monoidal] :
    Nonempty (E.functor.obj (FDModCat.regular k A) ≅ FDModCat.regular k A') := by
  have _ : Nontrivial A := nontrivial_of_bialgebra k A
  have hd : 1 ≤ Module.finrank k A := Module.finrank_pos
  obtain ⟨isoReg⟩ := piConst_regular_iso_aux E
  exact FDModCat.nonempty_iso_of_piConst_iso hd
    ⟨eqToIso (congrArg (fun d ↦ FDModCat.piConst d _) (finrank_eq_of_monoidalEquiv E)) ≪≫ isoReg⟩

end DimensionAndRegular

/-! ### 3. Tannakian Twist Reconstruction and Gauge-Equivalence Characterization -/

section TannakianReconstruction

variable {k : Type u} {A A' : Type v} [Field k]
  [Ring A] [HopfAlgebra k A] [FiniteDimensional k A] [Ring A'] [HopfAlgebra k A']

private lemma linearMap_eq_of_tmul {M N P : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]
    {f g : M ⊗[k] N →ₗ[k] P} (h : ∀ m n, f (m ⊗ₜ[k] n) = g (m ⊗ₜ[k] n)) (z : M ⊗[k] N) :
    f z = g z :=
  congrArg (fun φ : M ⊗[k] N →ₗ[k] P ↦ φ z) (TensorProduct.ext' h)

private noncomputable def scaleIso {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear k C] {X Y : C} (c : kˣ) (φ : X ≅ Y) : X ≅ Y where
  hom := (c : k) • φ.hom; inv := ((c⁻¹ : kˣ) : k) • φ.inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, one_smul, φ.hom_inv_id]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.inv_mul, one_smul, φ.inv_hom_id]

private noncomputable def endOpConjPreimageAlgEquiv [FiniteDimensional k A']
    (E : FDModCat k A ≌ FDModCat k A') [E.functor.Linear k]
    (φ : FDModCat.regular k A' ≅ E.functor.obj (FDModCat.regular k A)) :
    (CategoryTheory.End (FDModCat.regular k A'))ᵐᵒᵖ ≃ₐ[k]
      (CategoryTheory.End (FDModCat.regular k A))ᵐᵒᵖ where
  toFun x := MulOpposite.op (CategoryTheory.End.of (E.functor.preimage (φ.inv ≫ x.unop.asHom ≫
    φ.hom)))
  invFun y := MulOpposite.op (CategoryTheory.End.of (φ.hom ≫ E.functor.map y.unop.asHom ≫ φ.inv))
  left_inv _ := MulOpposite.unop_injective <| CategoryTheory.End.ext <| by simp
  right_inv _ := MulOpposite.unop_injective <| CategoryTheory.End.ext <|
    E.functor.map_injective <| by simp
  map_mul' x₁ x₂ := MulOpposite.unop_injective <| CategoryTheory.End.ext <|
    E.functor.map_injective <| by
      change E.functor.map (E.functor.preimage (φ.inv ≫ (x₁.unop.asHom ≫ x₂.unop.asHom) ≫ φ.hom)) =
        E.functor.map (E.functor.preimage (φ.inv ≫ x₁.unop.asHom ≫ φ.hom) ≫
          E.functor.preimage (φ.inv ≫ x₂.unop.asHom ≫ φ.hom)); simp
  map_add' x₁ x₂ := MulOpposite.unop_injective <| CategoryTheory.End.ext <|
    E.functor.map_injective <| by
      change E.functor.map (E.functor.preimage (φ.inv ≫ (x₁.unop.asHom + x₂.unop.asHom) ≫ φ.hom)) =
        E.functor.map (E.functor.preimage (φ.inv ≫ x₁.unop.asHom ≫ φ.hom) +
          E.functor.preimage (φ.inv ≫ x₂.unop.asHom ≫ φ.hom))
      simp [Preadditive.comp_add, Preadditive.add_comp]
  map_smul' c x := MulOpposite.unop_injective <| CategoryTheory.End.ext <|
    E.functor.map_injective <| by
      change E.functor.map (E.functor.preimage (φ.inv ≫ (c • x.unop.asHom) ≫ φ.hom)) =
        E.functor.map (c • E.functor.preimage (φ.inv ≫ x.unop.asHom ≫ φ.hom))
      simp [Linear.comp_smul, Linear.smul_comp]

private noncomputable def sigmaAlgEquivOfIso [FiniteDimensional k A']
    (E : FDModCat k A ≌ FDModCat k A') [E.functor.Linear k]
    (φ : FDModCat.regular k A' ≅ E.functor.obj (FDModCat.regular k A)) : A' ≃ₐ[k] A :=
  (FDModCat.regularEndMulEquiv k A').trans
    ((endOpConjPreimageAlgEquiv E φ).trans (FDModCat.regularEndMulEquiv k A).symm)

private lemma hom_comp_map_rightMulHom_sigma [FiniteDimensional k A']
    (E : FDModCat k A ≌ FDModCat k A') [E.functor.Linear k]
    (φ : FDModCat.regular k A' ≅ E.functor.obj (FDModCat.regular k A)) (a' : A') :
    φ.hom ≫ E.functor.map (FDModCat.rightMulHom (R := k) (sigmaAlgEquivOfIso E φ a')) =
      FDModCat.rightMulHom (R := k) a' ≫ φ.hom := by
  have h1 : FDModCat.regularEndMulEquiv k A (sigmaAlgEquivOfIso E φ a') =
      endOpConjPreimageAlgEquiv E φ (FDModCat.regularEndMulEquiv k A' a') :=
    (FDModCat.regularEndMulEquiv k A).apply_symm_apply _
  have h2 : FDModCat.rightMulHom (R := k) (sigmaAlgEquivOfIso E φ a') =
      E.functor.preimage (φ.inv ≫ FDModCat.rightMulHom (R := k) a' ≫ φ.hom) :=
    congrArg (fun z : (CategoryTheory.End _)ᵐᵒᵖ ↦ z.unop.asHom) h1
  rw [h2, Functor.map_preimage, ← Category.assoc, φ.hom_inv_id, Category.id_comp]

private lemma rightMulHom_comp_regularHomEquiv_symm {B : Type v} [Ring B] [Algebra k B]
    [FiniteDimensional k B] (V : FDModCat k B) (b : B) (v : V) :
    FDModCat.rightMulHom (R := k) b ≫ (FDModCat.regularHomEquiv V).symm v =
      (FDModCat.regularHomEquiv V).symm (b • v) := FDModCat.hom_ext' fun x ↦ mul_smul x.down b v

private lemma regularHomEquiv_rightMulHom_comp {B : Type v} [Ring B] [Algebra k B]
    [FiniteDimensional k B] (W : FDModCat k B) (b : B) (f : FDModCat.regular k B ⟶ W) :
    FDModCat.regularHomEquiv W (FDModCat.rightMulHom (R := k) b ≫ f) =
      b • FDModCat.regularHomEquiv W f := by
  let u₁ : FDModCat.regular k B := ULift.up 1
  exact (congrArg f.hom (ULift.ext ((one_mul b).trans (mul_one b).symm) :
    (ULift.up (1 * b) : FDModCat.regular k B) = b • u₁)).trans (f.hom.map_smul b u₁)

private noncomputable def fiberComponentLinearEquiv [FiniteDimensional k A']
    (E : FDModCat k A ≌ FDModCat k A') [E.functor.Linear k]
    (φ : FDModCat.regular k A' ≅ E.functor.obj (FDModCat.regular k A)) (V : FDModCat k A) :
    ↑((FDModCat.comapAlgHom (sigmaAlgEquivOfIso E φ).toAlgHom).obj V) ≃ₗ[A'] ↑(E.functor.obj V) :=
  let σ := sigmaAlgEquivOfIso E φ
  let preIsoEquiv : (E.functor.obj (FDModCat.regular k A) ⟶ E.functor.obj V) ≃ₗ[k]
      (FDModCat.regular k A' ⟶ E.functor.obj V) :=
    { toFun := fun h ↦ φ.hom ≫ h, invFun := fun q ↦ φ.inv ≫ q,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp,
      map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _,
      map_smul' := fun _ _ ↦ by rw [Linear.comp_smul, RingHom.id_apply] }
  let eK : ↑((FDModCat.comapAlgHom σ.toAlgHom).obj V) ≃ₗ[k] ↑(E.functor.obj V) :=
    (FDModCat.comapObjRLinearEquiv σ.toAlgHom V).trans ((FDModCat.regularHomEquiv V).symm.trans
      ((FDModCat.homLinearEquiv E (FDModCat.regular k A) V).trans
        (preIsoEquiv.trans (FDModCat.regularHomEquiv (E.functor.obj V)))))
  { __ := eK
    map_smul' := fun a' x ↦ by
      change FDModCat.regularHomEquiv (E.functor.obj V)
          (φ.hom ≫ E.functor.map ((FDModCat.regularHomEquiv V).symm (σ a' • x.val))) =
        a' • FDModCat.regularHomEquiv (E.functor.obj V)
          (φ.hom ≫ E.functor.map ((FDModCat.regularHomEquiv V).symm x.val))
      rw [← rightMulHom_comp_regularHomEquiv_symm, E.functor.map_comp, ← Category.assoc,
        hom_comp_map_rightMulHom_sigma, Category.assoc, regularHomEquiv_rightMulHom_comp] }

private noncomputable def fiberNatIsoOfIso [FiniteDimensional k A']
    (E : FDModCat k A ≌ FDModCat k A') [E.functor.Linear k]
    (φ : FDModCat.regular k A' ≅ E.functor.obj (FDModCat.regular k A)) :
    FDModCat.comapAlgHom (sigmaAlgEquivOfIso E φ).toAlgHom ≅ E.functor :=
  NatIso.ofComponents (fun V ↦ FDModCat.isoOfLinearEquiv (fiberComponentLinearEquiv E φ V))
    (fun {V W} f ↦ FDModCat.hom_ext' fun x ↦ by
      change FDModCat.regularHomEquiv (E.functor.obj W)
          (φ.hom ≫ E.functor.map ((FDModCat.regularHomEquiv W).symm (f.hom x.val))) =
        (E.functor.map f).hom (FDModCat.regularHomEquiv (E.functor.obj V)
          (φ.hom ≫ E.functor.map ((FDModCat.regularHomEquiv V).symm x.val)))
      have hf : (FDModCat.regularHomEquiv V).symm x.val ≫ f =
          (FDModCat.regularHomEquiv W).symm (f.hom x.val) :=
        FDModCat.hom_ext' fun u ↦ f.hom.map_smul u.down x.val
      rw [← hf, E.functor.map_comp, ← Category.assoc]; rfl)

private lemma exists_normalized_regular_iso [FiniteDimensional k A']
    (E : FDModCat k A ≌ FDModCat k A') [E.functor.Linear k] [E.functor.Monoidal] :
    ∃ φ : FDModCat.regular k A' ≅ E.functor.obj (FDModCat.regular k A),
      (∀ r : ↑(𝟙_ (FDModCat k A')), ((fiberNatIsoOfIso E φ).hom.app (𝟙_ (FDModCat k A))).hom
          ((FDModCat.comapObjRLinearEquiv (sigmaAlgEquivOfIso E φ).toAlgHom
            (𝟙_ (FDModCat k A))).symm
            (FDModCat.unitRLinearEquiv.symm (FDModCat.unitRLinearEquiv r))) =
          (Functor.LaxMonoidal.ε E.functor).hom r) ∧
      (∀ a' : A', Coalgebra.counit (R := k) (sigmaAlgEquivOfIso E φ a') =
        Coalgebra.counit (R := k) a') := by
  obtain ⟨φ_symm⟩ := nonempty_regular_iso_of_monoidalEquiv E
  let φ₀ := φ_symm.symm
  let u₁ : ↑(𝟙_ (FDModCat k A)) := FDModCat.unitRLinearEquiv.symm 1
  let u₁' : ↑(𝟙_ (FDModCat k A')) := FDModCat.unitRLinearEquiv.symm 1
  let eUnitE : ↑(𝟙_ (FDModCat k A')) ≃ₗ[k] ↑(E.functor.obj (𝟙_ (FDModCat k A))) :=
    FDModCat.rLinearEquivOfIso (Functor.Monoidal.εIso E.functor)
  let ψ : ↑(E.functor.obj (𝟙_ (FDModCat k A))) ≃ₗ[k] k :=
    eUnitE.symm.trans FDModCat.unitRLinearEquiv
  have hψ_e : ψ ((Functor.LaxMonoidal.ε E.functor).hom u₁') = 1 := by
    change FDModCat.unitRLinearEquiv (eUnitE.symm (eUnitE u₁')) = 1
    rw [LinearEquiv.symm_apply_apply]
    exact LinearEquiv.apply_symm_apply FDModCat.unitRLinearEquiv 1
  let cU₀ := FDModCat.comapObjRLinearEquiv (sigmaAlgEquivOfIso E φ₀).toAlgHom (𝟙_ (FDModCat k A))
  let w₀ := ((fiberNatIsoOfIso E φ₀).hom.app (𝟙_ (FDModCat k A))).hom (cU₀.symm u₁)
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ one_ne_zero <| by
    have h1 : FDModCat.unitRLinearEquiv u₁ = 1 :=
      LinearEquiv.apply_symm_apply FDModCat.unitRLinearEquiv 1
    rw [h, map_zero] at h1; exact h1.symm
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ hu₁_ne <| cU₀.symm.injective <|
    (fiberComponentLinearEquiv E φ₀ (𝟙_ (FDModCat k A))).injective (h.trans (map_zero _).symm)
  have hc₀ : ψ w₀ ≠ 0 := fun h ↦ hw₀_ne (ψ.injective (h.trans ψ.map_zero.symm))
  let c : kˣ := (Units.mk0 (ψ w₀) hc₀)⁻¹; let φ := scaleIso c φ₀
  let σ := sigmaAlgEquivOfIso E φ
  let cU := FDModCat.comapObjRLinearEquiv σ.toAlgHom (𝟙_ (FDModCat k A))
  have hφ_u₁ : ((fiberNatIsoOfIso E φ).hom.app (𝟙_ (FDModCat k A))).hom (cU.symm u₁) =
      (Functor.LaxMonoidal.ε E.functor).hom u₁' := by
    apply ψ.injective
    have hscale : ((fiberNatIsoOfIso E φ).hom.app (𝟙_ (FDModCat k A))).hom (cU.symm u₁) =
        (c : k) • w₀ := by
      change FDModCat.regularHomEquiv _
          (((c : k) • φ₀.hom) ≫ E.functor.map ((FDModCat.regularHomEquiv _).symm u₁)) =
        (c : k) • w₀
      rw [Linear.smul_comp, map_smul]; rfl
    rw [hscale, map_smul, smul_eq_mul, hψ_e]; exact inv_mul_cancel₀ hc₀
  have hφ_all : ∀ r : ↑(𝟙_ (FDModCat k A')),
      ((fiberNatIsoOfIso E φ).hom.app (𝟙_ (FDModCat k A))).hom
        (cU.symm (FDModCat.unitRLinearEquiv.symm (FDModCat.unitRLinearEquiv r))) =
        (Functor.LaxMonoidal.ε E.functor).hom r := fun r ↦ by
    let s : k := FDModCat.unitRLinearEquiv r
    have hr : r = s • u₁' := FDModCat.unitRLinearEquiv.injective <| by simp [s, u₁']
    have hs : FDModCat.unitRLinearEquiv.symm s = s • u₁ := by
      calc FDModCat.unitRLinearEquiv.symm s
          = FDModCat.unitRLinearEquiv.symm (s • (1 : k)) := by rw [smul_eq_mul, mul_one]
        _ = s • u₁ := map_smul _ s (1 : k)
    let αR := FDModCat.rLinearEquivOfIso ((fiberNatIsoOfIso E φ).app (𝟙_ (FDModCat k A)))
    change αR (cU.symm (FDModCat.unitRLinearEquiv.symm s)) = eUnitE r
    rw [hs, hr, map_smul, map_smul, map_smul]; exact congrArg (s • ·) hφ_u₁
  refine ⟨φ, hφ_all, fun a' ↦ ?_⟩
  have hsmulA : σ a' • u₁ = Coalgebra.counit (R := k) (σ a') • u₁ :=
    FDModCat.unitRLinearEquiv.injective <| by simp [u₁]
  have hsmulA' : a' • u₁' = Coalgebra.counit (R := k) a' • u₁' :=
    FDModCat.unitRLinearEquiv.injective <| by simp [u₁']
  have hcU_smul : a' • cU.symm u₁ = Coalgebra.counit (R := k) (σ a') • cU.symm u₁ :=
    cU.injective <| by
      rw [FDModCat.comapObjRLinearEquiv_smul, LinearEquiv.apply_symm_apply]
      change σ a' • u₁ = _; rw [hsmulA, map_smul, LinearEquiv.apply_symm_apply]
  let αHom := ((fiberNatIsoOfIso E φ).hom.app (𝟙_ (FDModCat k A))).hom
  let εHom := (Functor.LaxMonoidal.ε E.functor).hom
  have hact : a' • αHom (cU.symm u₁) = a' • εHom u₁' := congrArg (a' • ·) hφ_u₁
  rw [← αHom.map_smul, ← εHom.map_smul, hcU_smul, hsmulA', ← IsScalarTower.algebraMap_smul A',
    αHom.map_smul, IsScalarTower.algebraMap_smul,
    ← IsScalarTower.algebraMap_smul A' (Coalgebra.counit a'), εHom.map_smul,
    IsScalarTower.algebraMap_smul, hφ_u₁] at hact
  have hψ_act := congrArg ψ hact
  rw [map_smul, map_smul, hψ_e, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hψ_act
  exact hψ_act

private noncomputable def regularEquivBase (B : Type v) [Ring B] [Algebra k B]
    [FiniteDimensional k B] : ↑(FDModCat.regular k B) ≃ₗ[k] B := ULift.moduleEquiv

private lemma regular_map_ulift_tmul (V W : FDModCat k A) (v : V) (w : W)
    (t : ↑(FDModCat.regular k A) ⊗[k] ↑(FDModCat.regular k A)) :
    TensorProduct.map (((FDModCat.regularHomEquiv V).symm v).hom.restrictScalars k)
        (((FDModCat.regularHomEquiv W).symm w).hom.restrictScalars k) t =
      TauCeti.BialgebraModule.tensorPairAction k V W
        (TensorProduct.congr (regularEquivBase A) (regularEquivBase A) t) (v ⊗ₜ[k] w) := by
  let e₂ := TensorProduct.congr (regularEquivBase (k := k) A) (regularEquivBase (k := k) A)
  let rhs : ↑(FDModCat.regular k A) ⊗[k] ↑(FDModCat.regular k A) →ₗ[k] ↑V ⊗[k] ↑W :=
    { toFun := fun z ↦ TauCeti.BialgebraModule.tensorPairAction k V W (e₂ z) (v ⊗ₜ[k] w)
      map_add' := fun _ _ ↦ by rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := fun _ _ ↦ by rw [map_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  exact linearMap_eq_of_tmul (g := rhs) (fun _ _ ↦ by
    simp only [TensorProduct.map_tmul, LinearMap.coe_restrictScalars,
      FDModCat.regularHomEquiv_symm_hom_apply, rhs, e₂, LinearMap.coe_mk, AddHom.coe_mk,
      TensorProduct.congr_tmul, TauCeti.BialgebraModule.tensorPairAction_tmul]; rfl) t

private lemma congr_ulift_tensorPairAction_regular (t : A ⊗[k] A)
    (z : ↑(FDModCat.regular k A) ⊗[k] ↑(FDModCat.regular k A)) :
    TensorProduct.congr (regularEquivBase A) (regularEquivBase A)
        (TauCeti.BialgebraModule.tensorPairAction k (FDModCat.regular k A) (FDModCat.regular k A)
          t z) = t * TensorProduct.congr (regularEquivBase A) (regularEquivBase A) z := by
  let e₂ := TensorProduct.congr (regularEquivBase (k := k) A) (regularEquivBase (k := k) A)
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, map_add, add_mul, h₁, h₂]
  | tmul a b =>
    exact linearMap_eq_of_tmul
      (f := e₂.toLinearMap ∘ₗ TauCeti.BialgebraModule.tensorPairAction k (FDModCat.regular k A)
        (FDModCat.regular k A) (a ⊗ₜ[k] b))
      (g := LinearMap.mulLeft k (a ⊗ₜ[k] b) ∘ₗ e₂.toLinearMap) (fun _ _ ↦ by
        simp only [e₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          TauCeti.BialgebraModule.tensorPairAction_tmul, TensorProduct.congr_tmul,
          LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul]; rfl) z

private lemma congr_ulift_tensorTripleAction_regular_one (w : A ⊗[k] (A ⊗[k] A)) :
    TensorProduct.congr (regularEquivBase A)
        (TensorProduct.congr (regularEquivBase A) (regularEquivBase A))
        (tensorTripleAction (FDModCat.regular k A) (FDModCat.regular k A) (FDModCat.regular k A) w
          ((ULift.up 1 : ↑(FDModCat.regular k A)) ⊗ₜ[k] ((ULift.up 1 : ↑(FDModCat.regular k A))
            ⊗ₜ[k] (ULift.up 1 : ↑(FDModCat.regular k A))))) = w := by
  let e₃ := TensorProduct.congr (regularEquivBase (k := k) A)
    (TensorProduct.congr (regularEquivBase (k := k) A) (regularEquivBase (k := k) A))
  let oneR : ↑(FDModCat.regular k A) := ULift.up 1
  let one₃ := oneR ⊗ₜ[k] (oneR ⊗ₜ[k] oneR)
  let lhs : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] (A ⊗[k] A) :=
    { toFun := fun z ↦ e₃ (tensorTripleAction (FDModCat.regular k A) (FDModCat.regular k A)
        (FDModCat.regular k A) z one₃)
      map_add' := fun _ _ ↦ by rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun _ _ ↦ by rw [map_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply] }
  have h : lhs = LinearMap.id := TensorProduct.ext_threefold' fun a b c ↦ by
    simp only [lhs, e₃, one₃, LinearMap.coe_mk, AddHom.coe_mk, tensorTripleAction_tmul,
      TensorProduct.congr_tmul, LinearMap.id_apply]
    change (a * 1) ⊗ₜ[k] ((b * 1) ⊗ₜ[k] (c * 1)) = a ⊗ₜ[k] (b ⊗ₜ[k] c)
    rw [mul_one, mul_one, mul_one]
  exact congrArg (fun φ ↦ φ w) h

private lemma exists_twist_of_coreMonoidal_comapAlgEquiv (σ₀ : A' ≃ₐ[k] A)
    (hcounit : ∀ a' : A', Coalgebra.counit (R := k) (σ₀ a') = Coalgebra.counit (R := k) a')
    (M₀ : (FDModCat.comapAlgHom σ₀.toAlgHom).CoreMonoidal)
    (hM₀_ε : ∀ r : ↑(𝟙_ (FDModCat k A')),
      FDModCat.unitRLinearEquiv (FDModCat.comapObjRLinearEquiv σ₀.toAlgHom (𝟙_ (FDModCat k A))
        (M₀.εIso.hom.hom r)) = FDModCat.unitRLinearEquiv r) :
    ∃ (J : TwistCocycle k A) (σ : A' ≃ₐc[k] TwistDeform J),
      (∀ a' : A', TwistDeform.algEquiv J (σ a') = σ₀ a') ∧
      (∀ (V W : FDModCat k A) (v : V) (w : W),
        FDModCat.comapObjRLinearEquiv σ₀.toAlgHom (V ⊗ W)
          ((M₀.μIso V W).hom.hom (FDModCat.tmul ((FDModCat.comapObjRLinearEquiv σ₀.toAlgHom V).symm
            v) ((FDModCat.comapObjRLinearEquiv σ₀.toAlgHom W).symm w))) =
          (FDModCat.tensorRLinearEquiv V W).symm (TauCeti.BialgebraModule.tensorPairAction k V W
            J.val.val (v ⊗ₜ[k] w))) := by
  let F₀ := FDModCat.comapAlgHom σ₀.toAlgHom
  let cObj := fun X : FDModCat k A ↦ FDModCat.comapObjRLinearEquiv σ₀.toAlgHom X
  let τ : ∀ V W : FDModCat k A, (↑V ⊗[k] ↑W) ≃ₗ[k] (↑V ⊗[k] ↑W) := fun V W ↦
    (TensorProduct.congr (cObj V) (cObj W)).symm.trans
      ((FDModCat.tensorRLinearEquiv (F₀.obj V) (F₀.obj W)).symm.trans
        ((FDModCat.rLinearEquivOfIso (M₀.μIso V W)).trans
          ((cObj (V ⊗ W : FDModCat k A)).trans (FDModCat.tensorRLinearEquiv V W))))
  have hτ_hom : ∀ (V W : FDModCat k A) (z : ↑(F₀.obj V ⊗ F₀.obj W)),
      FDModCat.tensorRLinearEquiv V W (cObj (V ⊗ W) ((M₀.μIso V W).hom.hom z)) =
        τ V W ((TensorProduct.congr (cObj V) (cObj W))
          (FDModCat.tensorRLinearEquiv (F₀.obj V) (F₀.obj W) z)) := fun _ _ _ ↦ by
    dsimp only [τ, LinearEquiv.trans_apply]
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]; rfl
  have hτ_tmul : ∀ (V W : FDModCat k A) (v : V) (w : W),
      FDModCat.tensorRLinearEquiv V W (cObj (V ⊗ W) ((M₀.μIso V W).hom.hom
        (FDModCat.tmul ((cObj V).symm v) ((cObj W).symm w)))) = τ V W (v ⊗ₜ[k] w) := fun _ _ _ _ ↦
    by rw [hτ_hom, FDModCat.tensorRLinearEquiv_tmul, TensorProduct.congr_tmul,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hτ_nat : ∀ {V₁ V₂ W₁ W₂ : FDModCat k A} (f : V₁ ⟶ V₂) (g : W₁ ⟶ W₂) (z : ↑V₁ ⊗[k] ↑W₁),
      τ V₂ W₂ (TensorProduct.map (f.hom.restrictScalars k) (g.hom.restrictScalars k) z) =
        TensorProduct.map (f.hom.restrictScalars k) (g.hom.restrictScalars k) (τ V₁ W₁ z) := by
    intro V₁ V₂ W₁ W₂ f g z
    refine linearMap_eq_of_tmul
      (f := (τ V₂ W₂).toLinearMap ∘ₗ TensorProduct.map (f.hom.restrictScalars k)
        (g.hom.restrictScalars k))
      (g := TensorProduct.map (f.hom.restrictScalars k) (g.hom.restrictScalars k) ∘ₗ
        (τ V₁ W₁).toLinearMap) (fun v w ↦ ?_) z
    have hcomb : (F₀.map f ⊗ₘ F₀.map g) ≫ (M₀.μIso V₂ W₂).hom =
        (M₀.μIso V₁ W₁).hom ≫ F₀.map (f ⊗ₘ g) := by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, M₀.μIso_hom_natural_right V₂ g,
        ← Category.assoc, M₀.μIso_hom_natural_left f W₁, Category.assoc, ← F₀.map_comp,
        ← MonoidalCategory.tensorHom_def]
    have heval := congrArg (fun q : ((F₀.obj V₁ ⊗ F₀.obj W₁ : FDModCat k A') ⟶
        F₀.obj (V₂ ⊗ W₂)) ↦ FDModCat.tensorRLinearEquiv V₂ W₂ (cObj (V₂ ⊗ W₂)
          (q.hom (FDModCat.tmul ((cObj V₁).symm v) ((cObj W₁).symm w))))) hcomb
    simp only [FDModCat.hom_comp, LinearMap.comp_apply, FDModCat.tensorHom_tmul] at heval
    change τ V₂ W₂ (f.hom v ⊗ₜ[k] g.hom w) = _
    rw [← hτ_tmul V₂ W₂ (f.hom v) (g.hom w)]; refine heval.trans ?_
    change FDModCat.tensorRLinearEquiv V₂ W₂ ((f ⊗ₘ g).hom (cObj (V₁ ⊗ W₁)
      ((M₀.μIso V₁ W₁).hom.hom (FDModCat.tmul ((cObj V₁).symm v) ((cObj W₁).symm w))))) = _
    rw [tensorRLinearEquiv_tensorHom, hτ_tmul]; rfl
  let R₀ := FDModCat.regular k A; let uL : ↑R₀ ≃ₗ[k] A := regularEquivBase A
  let e₂ : ↑R₀ ⊗[k] ↑R₀ ≃ₗ[k] A ⊗[k] A := TensorProduct.congr uL uL
  let oneR : ↑R₀ := ULift.up 1; let one₂ : ↑R₀ ⊗[k] ↑R₀ := oneR ⊗ₜ[k] oneR
  let J_val : A ⊗[k] A := e₂ (τ R₀ R₀ one₂); let J_inv : A ⊗[k] A := e₂ ((τ R₀ R₀).symm one₂)
  have hτ_eq : ∀ (V W : FDModCat k A) (z : ↑V ⊗[k] ↑W),
      τ V W z = TauCeti.BialgebraModule.tensorPairAction k V W J_val z := fun V W z ↦
    linearMap_eq_of_tmul (f := (τ V W).toLinearMap)
      (g := TauCeti.BialgebraModule.tensorPairAction k V W J_val) (fun v w ↦ by
        have hvw : v ⊗ₜ[k] w = TensorProduct.map (((FDModCat.regularHomEquiv V).symm v).hom
            |>.restrictScalars k) (((FDModCat.regularHomEquiv W).symm w).hom.restrictScalars k)
            one₂ := by
          rw [TensorProduct.map_tmul]; change v ⊗ₜ[k] w = ((1 : A) • v) ⊗ₜ[k] ((1 : A) • w)
          rw [one_smul, one_smul]
        rw [LinearEquiv.coe_toLinearMap, hvw, hτ_nat]
        simpa only [hvw] using regular_map_ulift_tmul V W v w (τ R₀ R₀ one₂)) z
  have hτ_symm_eq : ∀ (V W : FDModCat k A) (z : ↑V ⊗[k] ↑W),
      (τ V W).symm z = TauCeti.BialgebraModule.tensorPairAction k V W J_inv z := fun V W z ↦
    linearMap_eq_of_tmul (f := (τ V W).symm.toLinearMap)
      (g := TauCeti.BialgebraModule.tensorPairAction k V W J_inv) (fun v w ↦ by
        let fv := (FDModCat.regularHomEquiv V).symm v; let fw := (FDModCat.regularHomEquiv W).symm w
        have hsymm_nat : (τ V W).symm (TensorProduct.map (fv.hom.restrictScalars k)
            (fw.hom.restrictScalars k) one₂) = TensorProduct.map (fv.hom.restrictScalars k)
            (fw.hom.restrictScalars k) ((τ R₀ R₀).symm one₂) := (τ V W).injective <| by
          rw [LinearEquiv.apply_symm_apply]
          exact ((hτ_nat fv fw ((τ R₀ R₀).symm one₂)).trans (congrArg
            (TensorProduct.map (fv.hom.restrictScalars k) (fw.hom.restrictScalars k))
            ((τ R₀ R₀).apply_symm_apply one₂))).symm
        have hvw : v ⊗ₜ[k] w = TensorProduct.map (fv.hom.restrictScalars k)
            (fw.hom.restrictScalars k) one₂ := by
          rw [TensorProduct.map_tmul]; change v ⊗ₜ[k] w = ((1 : A) • v) ⊗ₜ[k] ((1 : A) • w)
          rw [one_smul, one_smul]
        rw [LinearEquiv.coe_toLinearMap, hvw, hsymm_nat]
        simpa only [hvw] using regular_map_ulift_tmul V W v w ((τ R₀ R₀).symm one₂)) z
  have hμ_val : ∀ (V W : FDModCat k A) (v : V) (w : W),
      cObj (V ⊗ W) ((M₀.μIso V W).hom.hom (FDModCat.tmul ((cObj V).symm v) ((cObj W).symm w))) =
        (FDModCat.tensorRLinearEquiv V W).symm (TauCeti.BialgebraModule.tensorPairAction k V W
          J_val (v ⊗ₜ[k] w)) := fun V W _ _ ↦ (FDModCat.tensorRLinearEquiv V W).injective <| by
    rw [hτ_tmul, hτ_eq, LinearEquiv.apply_symm_apply]
  have he₂_one₂ : e₂ one₂ = 1 := Algebra.TensorProduct.one_def.symm
  let J_unit : (A ⊗[k] A)ˣ :=
    ⟨J_val, J_inv,
     by have h := congrArg e₂ ((τ R₀ R₀).apply_symm_apply one₂)
        rwa [hτ_eq, congr_ulift_tensorPairAction_regular, he₂_one₂] at h,
     by have h := congrArg e₂ ((τ R₀ R₀).symm_apply_apply one₂)
        rwa [hτ_symm_eq, congr_ulift_tensorPairAction_regular, he₂_one₂] at h⟩
  let u₁' : ↑(𝟙_ (FDModCat k A')) := FDModCat.unitRLinearEquiv.symm 1
  have hu₁' : FDModCat.unitRLinearEquiv u₁' = 1 :=
    LinearEquiv.apply_symm_apply FDModCat.unitRLinearEquiv 1
  have hr₀ : FDModCat.unitRLinearEquiv (cObj (𝟙_ (FDModCat k A)) (M₀.εIso.hom.hom u₁')) = 1 :=
    (hM₀_ε u₁').trans hu₁'
  let u₀ : ↑(F₀.obj R₀) := (cObj R₀).symm oneR
  have hJ_twist : IsDrinfeldTwist k J_unit :=
    { counit_left := by
        have hlu := congrArg (fun q : ((𝟙_ (FDModCat k A') ⊗ F₀.obj R₀ : FDModCat k A') ⟶
            F₀.obj R₀) ↦ uL (cObj R₀ (q.hom (FDModCat.tmul u₁' u₀)))) (M₀.left_unitality R₀)
        simp only [FDModCat.hom_comp, LinearMap.comp_apply, FDModCat.whiskerRight_tmul,
          FDModCat.leftUnitor_hom_tmul] at hlu
        have hL : uL (cObj R₀ (FDModCat.unitRLinearEquiv u₁' • u₀)) = 1 := by
          rw [hu₁', one_smul, LinearEquiv.apply_symm_apply]; rfl
        have hR : uL (cObj R₀ ((F₀.map (λ_ R₀).hom).hom ((M₀.μIso (𝟙_ (FDModCat k A)) R₀).hom.hom
            (FDModCat.tmul (M₀.εIso.hom.hom u₁') u₀)))) = (TensorProduct.lid k A).toLinearMap
              (TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id J_val) := by
          have heps : M₀.εIso.hom.hom u₁' =
              (cObj (𝟙_ (FDModCat k A))).symm (cObj (𝟙_ (FDModCat k A)) (M₀.εIso.hom.hom u₁')) :=
            (LinearEquiv.symm_apply_apply _ _).symm
          change uL ((λ_ R₀).hom.hom (cObj (𝟙_ (FDModCat k A) ⊗ R₀) ((M₀.μIso (𝟙_ (FDModCat k A))
            R₀).hom.hom (FDModCat.tmul (M₀.εIso.hom.hom u₁') u₀)))) = _
          rw [heps, leftUnitor_hom_eq_lid, hμ_val, LinearEquiv.apply_symm_apply,
            lid_unitRLinearEquiv_tensorPairAction, hr₀, one_smul]; exact mul_one _
        exact hR.symm.trans (hlu.symm.trans hL)
      counit_right := by
        have hru := congrArg (fun q : ((F₀.obj R₀ ⊗ 𝟙_ (FDModCat k A') : FDModCat k A') ⟶
            F₀.obj R₀) ↦ uL (cObj R₀ (q.hom (FDModCat.tmul u₀ u₁')))) (M₀.right_unitality R₀)
        simp only [FDModCat.hom_comp, LinearMap.comp_apply, FDModCat.whiskerLeft_tmul,
          FDModCat.rightUnitor_hom_tmul] at hru
        have hL : uL (cObj R₀ (FDModCat.unitRLinearEquiv u₁' • u₀)) = 1 := by
          rw [hu₁', one_smul, LinearEquiv.apply_symm_apply]; rfl
        have hR : uL (cObj R₀ ((F₀.map (ρ_ R₀).hom).hom ((M₀.μIso R₀ (𝟙_ (FDModCat k A))).hom.hom
            (FDModCat.tmul u₀ (M₀.εIso.hom.hom u₁'))))) = (TensorProduct.rid k A).toLinearMap
              (TensorProduct.map LinearMap.id (Coalgebra.counit (R := k)) J_val) := by
          have heps : M₀.εIso.hom.hom u₁' =
              (cObj (𝟙_ (FDModCat k A))).symm (cObj (𝟙_ (FDModCat k A)) (M₀.εIso.hom.hom u₁')) :=
            (LinearEquiv.symm_apply_apply _ _).symm
          change uL ((ρ_ R₀).hom.hom (cObj (R₀ ⊗ 𝟙_ (FDModCat k A)) ((M₀.μIso R₀
            (𝟙_ (FDModCat k A))).hom.hom (FDModCat.tmul u₀ (M₀.εIso.hom.hom u₁'))))) = _
          rw [heps, rightUnitor_hom_eq_rid, hμ_val, LinearEquiv.apply_symm_apply,
            rid_unitRLinearEquiv_tensorPairAction, hr₀, one_smul]; exact mul_one _
        exact hR.symm.trans (hru.symm.trans hL)
      cocycle := by
        let e₃A := TensorProduct.congr uL e₂
        have hassoc := congrArg (fun q : (((F₀.obj R₀ ⊗ F₀.obj R₀) ⊗ F₀.obj R₀ : FDModCat k A') ⟶
            F₀.obj (R₀ ⊗ (R₀ ⊗ R₀))) ↦ e₃A (tripleRightEquiv R₀ R₀ R₀ (cObj (R₀ ⊗ (R₀ ⊗ R₀))
              (q.hom (FDModCat.tmul (FDModCat.tmul u₀ u₀) u₀))))) (M₀.associativity R₀ R₀ R₀)
        simp only [FDModCat.hom_comp, LinearMap.comp_apply, FDModCat.whiskerRight_tmul,
          FDModCat.associator_hom_tmul, FDModCat.whiskerLeft_tmul] at hassoc
        let zL := (M₀.μIso R₀ R₀).hom.hom (FDModCat.tmul u₀ u₀)
        have hzL_eq : zL = (cObj (R₀ ⊗ R₀)).symm (cObj (R₀ ⊗ R₀) zL) :=
          (LinearEquiv.symm_apply_apply _ _).symm
        have hzL : cObj (R₀ ⊗ R₀) zL = (FDModCat.tensorRLinearEquiv R₀ R₀).symm
            (TauCeti.BialgebraModule.tensorPairAction k R₀ R₀ J_val one₂) := hμ_val R₀ R₀ oneR oneR
        have hL : e₃A (tripleRightEquiv R₀ R₀ R₀ ((α_ R₀ R₀ R₀).hom.hom (cObj ((R₀ ⊗ R₀) ⊗ R₀)
            ((M₀.μIso (R₀ ⊗ R₀) R₀).hom.hom (FDModCat.tmul zL u₀))))) =
            Algebra.TensorProduct.assoc k k k A A A ((Coalgebra.comul (R := k)).rTensor A J_val *
              (J_val ⊗ₜ[k] (1 : A))) := by
          rw [hzL_eq, hμ_val, hzL, tripleRightEquiv_pentagon_lhs]
          exact congr_ulift_tensorTripleAction_regular_one _
        have hR : e₃A (tripleRightEquiv R₀ R₀ R₀ (cObj (R₀ ⊗ (R₀ ⊗ R₀)) ((M₀.μIso R₀
            (R₀ ⊗ R₀)).hom.hom (FDModCat.tmul u₀ zL)))) =
            (Coalgebra.comul (R := k)).lTensor A J_val * ((1 : A) ⊗ₜ[k] J_val) := by
          rw [hzL_eq, hμ_val, hzL, tripleRightEquiv_pentagon_rhs]
          exact congr_ulift_tensorTripleAction_regular_one _
        exact hL.symm.trans (hassoc.trans hR) }
  let J : TwistCocycle k A := ⟨J_unit, hJ_twist⟩
  have hcomul_σ₀ : ∀ a' : A',
      TensorProduct.map σ₀.toLinearMap σ₀.toLinearMap (Coalgebra.comul (R := k) a') =
        J.val.inv * Coalgebra.comul (R := k) (σ₀ a') * J.val.val := fun a' ↦ by
    have hsmul := congrArg (fun z : ↑(F₀.obj (R₀ ⊗ R₀)) ↦
        e₂ (FDModCat.tensorRLinearEquiv R₀ R₀ (cObj (R₀ ⊗ R₀) z)))
      (((M₀.μIso R₀ R₀).hom.hom).map_smul a' (FDModCat.tmul u₀ u₀))
    have hcgr_act : ∀ t : A' ⊗[k] A', (TensorProduct.congr (cObj R₀) (cObj R₀))
        (TauCeti.BialgebraModule.tensorPairAction k (F₀.obj R₀) (F₀.obj R₀) t (u₀ ⊗ₜ[k] u₀)) =
        TauCeti.BialgebraModule.tensorPairAction k R₀ R₀
          (TensorProduct.map σ₀.toLinearMap σ₀.toLinearMap t) one₂ :=
      fun t ↦ TensorProduct.inductionOn t (fun p q ↦ by simp [cObj, u₀, one₂]; rfl)
        fun _ _ h₁ h₂ ↦ by
          rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, map_add, LinearMap.add_apply]
    have hL : e₂ (FDModCat.tensorRLinearEquiv R₀ R₀ (cObj (R₀ ⊗ R₀) ((M₀.μIso R₀ R₀).hom.hom
        (a' • FDModCat.tmul u₀ u₀)))) = J.val.val * TensorProduct.map σ₀.toLinearMap σ₀.toLinearMap
          (Coalgebra.comul (R := k) a') := by
      rw [hτ_hom, FDModCat.tensorRLinearEquiv_smul, FDModCat.tensorRLinearEquiv_tmul,
        TauCeti.BialgebraModule.tensorAction_apply, hcgr_act, hτ_eq,
        congr_ulift_tensorPairAction_regular, congr_ulift_tensorPairAction_regular,
        he₂_one₂, mul_one]
    have hR : e₂ (FDModCat.tensorRLinearEquiv R₀ R₀ (cObj (R₀ ⊗ R₀) (a' • (M₀.μIso R₀ R₀).hom.hom
        (FDModCat.tmul u₀ u₀)))) = Coalgebra.comul (R := k) (σ₀ a') * J.val.val := by
      rw [FDModCat.comapObjRLinearEquiv_smul, FDModCat.tensorRLinearEquiv_smul,
        TauCeti.BialgebraModule.tensorAction_apply, hτ_tmul, hτ_eq,
        congr_ulift_tensorPairAction_regular, congr_ulift_tensorPairAction_regular,
        he₂_one₂, mul_one]; rfl
    have heq := hL.symm.trans (hsmul.trans hR)
    rw [← one_mul (TensorProduct.map σ₀.toLinearMap σ₀.toLinearMap _), ← J.val.inv_val,
      mul_assoc, heq, mul_assoc]
  let σ_alg : A' ≃ₐ[k] TwistDeform J := σ₀.trans (TwistDeform.algEquiv J).symm
  let σ : A' ≃ₐc[k] TwistDeform J := BialgEquiv.ofAlgEquiv σ_alg
    (AlgHom.ext fun a' ↦ by
      change Coalgebra.counit (R := k) (TwistDeform.ofHopf J (σ₀ a')) =
        Coalgebra.counit (R := k) a'
      rw [TwistDeform.counit_ofHopf, hcounit])
    (AlgHom.ext fun a' ↦ by
      have hmap : ∀ z : A' ⊗[k] A', Algebra.TensorProduct.map σ_alg.toAlgHom σ_alg.toAlgHom z =
          TensorProduct.map (TwistDeform.algEquiv J).symm.toLinearMap
            (TwistDeform.algEquiv J).symm.toLinearMap
            (TensorProduct.map σ₀.toLinearMap σ₀.toLinearMap z) := fun z ↦
        TensorProduct.inductionOn z (fun p q ↦ by simp [σ_alg])
          fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      change Algebra.TensorProduct.map σ_alg.toAlgHom σ_alg.toAlgHom (Coalgebra.comul (R := k) a') =
        Coalgebra.comul (R := k) (TwistDeform.ofHopf J (σ₀ a'))
      rw [hmap, hcomul_σ₀, TwistDeform.comul_ofHopf])
  exact ⟨J, σ, fun _ ↦ rfl, hμ_val⟩

private def comapAlgHomEqIso {f g : A' →ₐ[k] A} (h : f = g) :
    FDModCat.comapAlgHom f ≅ FDModCat.comapAlgHom g :=
  NatIso.ofComponents (fun _ ↦ FDModCat.isoOfLinearEquiv
      ⟨⟨⟨fun x ↦ ⟨x.val⟩, fun _ _ ↦ rfl⟩,
        fun a' x ↦ Comap.ext (congrArg (fun φ : A' →ₐ[k] A ↦ φ a' • x.val) h)⟩,
       fun y ↦ ⟨y.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩) (fun _ ↦ FDModCat.hom_ext' fun _ ↦ rfl)

/-- **Ng–Schauenburg Tannakian twist reconstruction**: every `k`-linear strong monoidal equivalence
`E : FDModCat k A ≌ FDModCat k A'` between finite-dimensional `k`-Hopf algebras is monoidally
naturally isomorphic to the twisted equivalence `(J.twistedBialgEquiv σ).functor` for some
normalized Drinfeld twist `J : TwistCocycle k A` and `k`-bialgebra isomorphism
`σ : A' ≃ₐc[k] TwistDeform J`. -/
theorem exists_drinfeldTwist_bialgEquiv_natIso_of_monoidalEquiv [FiniteDimensional k A']
    (E : FDModCat k A ≌ FDModCat k A') [E.functor.Linear k] [E.functor.Monoidal] :
    ∃ (J : TwistCocycle k A) (σ : A' ≃ₐc[k] TwistDeform J)
      (α : (J.twistedBialgEquiv σ).functor ≅ E.functor),
      CategoryTheory.NatTrans.IsMonoidal α.hom := by
  obtain ⟨φ, hφ_unit, hσ_counit⟩ := exists_normalized_regular_iso E
  let σ₀ : A' ≃ₐ[k] A := sigmaAlgEquivOfIso E φ
  let α₀ : FDModCat.comapAlgHom σ₀.toAlgHom ≅ E.functor := fiberNatIsoOfIso E φ
  let M₀ : (FDModCat.comapAlgHom σ₀.toAlgHom).CoreMonoidal :=
    Functor.Monoidal.coreMonoidalTransport α₀.symm
  have hM₀_ε : ∀ r : ↑(𝟙_ (FDModCat k A')),
      FDModCat.unitRLinearEquiv (FDModCat.comapObjRLinearEquiv σ₀.toAlgHom (𝟙_ (FDModCat k A))
        (M₀.εIso.hom.hom r)) = FDModCat.unitRLinearEquiv r := fun r ↦ by
    have hε : M₀.εIso.hom = Functor.LaxMonoidal.ε E.functor ≫ α₀.inv.app (𝟙_ (FDModCat k A)) := rfl
    have hα := congrArg (α₀.inv.app (𝟙_ (FDModCat k A))).hom (hφ_unit r)
    have hcan : (α₀.inv.app (𝟙_ (FDModCat k A))).hom (((α₀.hom.app (𝟙_ (FDModCat k A))).hom)
        ((FDModCat.comapObjRLinearEquiv σ₀.toAlgHom (𝟙_ (FDModCat k A))).symm
          (FDModCat.unitRLinearEquiv.symm (FDModCat.unitRLinearEquiv r)))) =
        (FDModCat.comapObjRLinearEquiv σ₀.toAlgHom (𝟙_ (FDModCat k A))).symm
          (FDModCat.unitRLinearEquiv.symm (FDModCat.unitRLinearEquiv r)) := by
      rw [← LinearMap.comp_apply, ← FDModCat.hom_comp, Iso.hom_inv_id_app, FDModCat.hom_id,
        LinearMap.id_apply]
    rw [hε, FDModCat.hom_comp, LinearMap.comp_apply, ← hα, hcan, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  obtain ⟨J, σ, hσ_eq, hμ_val⟩ :=
    exists_twist_of_coreMonoidal_comapAlgEquiv σ₀ hσ_counit M₀ hM₀_ε
  let eσ : A' ≃ₐ[k] A := σ.toAlgEquiv.trans (TwistDeform.algEquiv J)
  let pre : (J.twistedBialgEquiv σ).functor ≅ FDModCat.comapAlgHom σ₀.toAlgHom :=
    comapAlgHomEqIso (AlgHom.ext hσ_eq : eσ.toAlgHom = σ₀.toAlgHom)
  let α_comp : (J.twistedBialgEquiv σ).functor ≅ E.functor := pre ≪≫ α₀
  have hpre_val : ∀ (X : FDModCat k A) (u : ↑((J.twistedBialgEquiv σ).functor.obj X)),
      FDModCat.comapObjRLinearEquiv σ₀.toAlgHom X ((pre.hom.app X).hom u) =
        FDModCat.comapObjRLinearEquiv eσ.toAlgHom X u := fun _ _ ↦ rfl
  refine ⟨J, σ, α_comp, { unit := ?_, tensor := fun V W ↦ ?_ }⟩
  · refine FDModCat.hom_ext' fun r ↦ ?_
    change (α₀.hom.app (𝟙_ (FDModCat k A))).hom ((pre.hom.app (𝟙_ (FDModCat k A))).hom
        ((Functor.LaxMonoidal.ε (J.twistedBialgEquiv σ).functor).hom r)) =
      (Functor.LaxMonoidal.ε E.functor).hom r
    have hval : (pre.hom.app (𝟙_ (FDModCat k A))).hom
        ((Functor.LaxMonoidal.ε (J.twistedBialgEquiv σ).functor).hom r) =
        (FDModCat.comapObjRLinearEquiv σ₀.toAlgHom (𝟙_ (FDModCat k A))).symm
          (FDModCat.unitRLinearEquiv.symm (FDModCat.unitRLinearEquiv r)) := by
      apply (FDModCat.comapObjRLinearEquiv σ₀.toAlgHom (𝟙_ (FDModCat k A))).injective
      apply FDModCat.unitRLinearEquiv.injective
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hpre_val]
      exact TwistCocycle.unitRLinearEquiv_ε_twistedBialgEquiv J σ r
    rw [hval]; exact hφ_unit r
  · have hμ_goal : Functor.LaxMonoidal.μ (J.twistedBialgEquiv σ).functor V W ≫
        pre.hom.app (V ⊗ W) = (pre.hom.app V ⊗ₘ pre.hom.app W) ≫ (M₀.μIso V W).hom := by
      refine FDModCat.hom_tensor_ext fun x y ↦
        (FDModCat.comapObjRLinearEquiv σ₀.toAlgHom (V ⊗ W)).injective ?_
      have hLHS : FDModCat.comapObjRLinearEquiv σ₀.toAlgHom (V ⊗ W)
          ((Functor.LaxMonoidal.μ (J.twistedBialgEquiv σ).functor V W ≫
            pre.hom.app (V ⊗ W)).hom (FDModCat.tmul x y)) =
          (FDModCat.tensorRLinearEquiv V W).symm (TauCeti.BialgebraModule.tensorPairAction k V W
            J.val.val (FDModCat.comapObjRLinearEquiv eσ.toAlgHom V x ⊗ₜ[k]
              FDModCat.comapObjRLinearEquiv eσ.toAlgHom W y)) := by
        simp only [FDModCat.hom_comp, LinearMap.comp_apply, hpre_val]
        exact TwistCocycle.comapObjRLinearEquiv_μ_twistedBialgEquiv_tmul J σ V W x y
      have hRHS : FDModCat.comapObjRLinearEquiv σ₀.toAlgHom (V ⊗ W)
          (((pre.hom.app V ⊗ₘ pre.hom.app W) ≫ (M₀.μIso V W).hom).hom (FDModCat.tmul x y)) =
          (FDModCat.tensorRLinearEquiv V W).symm (TauCeti.BialgebraModule.tensorPairAction k V W
            J.val.val (FDModCat.comapObjRLinearEquiv eσ.toAlgHom V x ⊗ₜ[k]
              FDModCat.comapObjRLinearEquiv eσ.toAlgHom W y)) := by
        simp only [FDModCat.hom_comp, LinearMap.comp_apply, FDModCat.tensorHom_tmul]
        have hx : (pre.hom.app V).hom x = (FDModCat.comapObjRLinearEquiv σ₀.toAlgHom V).symm
            (FDModCat.comapObjRLinearEquiv eσ.toAlgHom V x) :=
          (FDModCat.comapObjRLinearEquiv σ₀.toAlgHom V).injective <| by
            rw [LinearEquiv.apply_symm_apply, hpre_val]
        have hy : (pre.hom.app W).hom y = (FDModCat.comapObjRLinearEquiv σ₀.toAlgHom W).symm
            (FDModCat.comapObjRLinearEquiv eσ.toAlgHom W y) :=
          (FDModCat.comapObjRLinearEquiv σ₀.toAlgHom W).injective <| by
            rw [LinearEquiv.apply_symm_apply, hpre_val]
        rw [hx, hy, hμ_val]
      exact hLHS.trans hRHS.symm
    have hM₀_μ : (M₀.μIso V W).hom ≫ α₀.hom.app (V ⊗ W) =
        (α₀.hom.app V ⊗ₘ α₀.hom.app W) ≫ Functor.LaxMonoidal.μ E.functor V W := by
      change ((α₀.hom.app V ⊗ₘ α₀.hom.app W) ≫ Functor.LaxMonoidal.μ E.functor V W ≫
          α₀.inv.app (V ⊗ W)) ≫ α₀.hom.app (V ⊗ W) = _
      simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    calc Functor.LaxMonoidal.μ (J.twistedBialgEquiv σ).functor V W ≫ α_comp.hom.app (V ⊗ W)
        = (Functor.LaxMonoidal.μ (J.twistedBialgEquiv σ).functor V W ≫ pre.hom.app (V ⊗ W)) ≫
            α₀.hom.app (V ⊗ W) := by
          simp only [α_comp, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
      _ = (pre.hom.app V ⊗ₘ pre.hom.app W) ≫ (M₀.μIso V W).hom ≫ α₀.hom.app (V ⊗ W) := by
          rw [hμ_goal, Category.assoc]
      _ = (α_comp.hom.app V ⊗ₘ α_comp.hom.app W) ≫ Functor.LaxMonoidal.μ E.functor V W := by
          rw [hM₀_μ, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom (pre.hom.app V)
            (pre.hom.app W) (α₀.hom.app V) (α₀.hom.app W)]; rfl

/-- Flattened scalar-restriction and character-transport corollary of
`exists_drinfeldTwist_bialgEquiv_natIso_of_monoidalEquiv`. -/
theorem exists_drinfeldTwist_bialgEquiv_comapIso_of_monoidalEquiv [FiniteDimensional k A']
    (E : FDModCat k A ≌ FDModCat k A') [E.functor.Linear k] [E.functor.Monoidal] :
    ∃ (J : TwistCocycle k A) (σ : A' ≃ₐc[k] TwistDeform J),
      Nonempty (FDModCat.comapAlgHom
        ((TwistDeform.algEquiv J).toAlgHom.comp σ.toAlgEquiv.toAlgHom) ≅ E.functor) ∧
      ∀ (V : FDModCat k A) (a' : A'),
        FDModCat.character (E.functor.obj V) a' =
          FDModCat.character V (TwistDeform.algEquiv J (σ a')) := by
  obtain ⟨J, σ, α_comp, _⟩ := exists_drinfeldTwist_bialgEquiv_natIso_of_monoidalEquiv E
  let α : FDModCat.comapAlgHom ((TwistDeform.algEquiv J).toAlgHom.comp
      σ.toAlgEquiv.toAlgHom) ≅ E.functor :=
    comapAlgHomEqIso (AlgHom.ext fun _ ↦ rfl) ≪≫ α_comp
  refine ⟨J, σ, ⟨α⟩, fun V a' ↦ ?_⟩
  rw [← FDModCat.character_congr_natIso α V a', FDModCat.character_comapAlgHom]; rfl

/-- **Kashina–Montgomery–Ng gauge-equivalence theorem**: two finite-dimensional `k`-Hopf algebras
`A` and `A'` over a field `k` are gauge equivalent if and only if `A'` is isomorphic as a
`k`-bialgebra to `TwistDeform J` for some normalized Drinfeld twist `J : TwistCocycle k A`.
-/
theorem isGaugeEquivalent_iff_exists_drinfeldTwist_bialgEquiv [FiniteDimensional k A'] :
    IsGaugeEquivalent k A A' ↔
      ∃ J : TwistCocycle k A, Nonempty (A' ≃ₐc[k] TwistDeform J) := by
  refine ⟨fun ⟨E, _, ⟨_⟩⟩ ↦ ?_, fun ⟨J, ⟨σ⟩⟩ ↦ IsGaugeEquivalent.of_drinfeldTwist_bialgEquiv J σ⟩
  obtain ⟨J, σ, _, _⟩ := exists_drinfeldTwist_bialgEquiv_natIso_of_monoidalEquiv E
  exact ⟨J, ⟨σ⟩⟩

/-- Gauge-equivalent finite-dimensional `k`-Hopf algebras have equal `Module.finrank k`. -/
theorem finrank_eq_of_isGaugeEquivalent [FiniteDimensional k A'] (h : IsGaugeEquivalent k A A') :
    Module.finrank k A = Module.finrank k A' := by
  obtain ⟨E, _, ⟨_⟩⟩ := h; exact finrank_eq_of_monoidalEquiv E

/-- Gauge-equivalent finite-dimensional `k`-Hopf algebras over a field `k` are isomorphic as
`k`-algebras (`Nonempty (A' ≃ₐ[k] A)`). -/
theorem nonempty_algEquiv_of_isGaugeEquivalent [FiniteDimensional k A']
    (h : IsGaugeEquivalent k A A') : Nonempty (A' ≃ₐ[k] A) := by
  obtain ⟨J, ⟨σ⟩⟩ := isGaugeEquivalent_iff_exists_drinfeldTwist_bialgEquiv.mp h
  exact ⟨σ.toAlgEquiv.trans (TwistDeform.algEquiv J)⟩

end TannakianReconstruction

/-! ### 4. Concrete Positive and Negative Gauge-Equivalence Witnesses -/

section ConcreteWitnesses

/-- Positive gauge-equivalence witness: the rational Klein four-group Hopf algebra
`MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))` is gauge equivalent over `ℚ` to its
non-trivial involutive twist deformation `TwistDeform kleinFourDrinfeldTwist`, with
`kleinFourDrinfeldTwist ≠ trivial` and `kleinFourDrinfeldTwist.qElem ≠ 1`. -/
theorem kleinFour_isGaugeEquivalent_twistDeform :
    IsGaugeEquivalent ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2)))
      (TwistDeform kleinFourDrinfeldTwist) ∧
    kleinFourDrinfeldTwist ≠
      TwistCocycle.trivial ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))) ∧
    kleinFourDrinfeldTwist.qElem ≠ 1 :=
  ⟨IsGaugeEquivalent.drinfeldTwistDeform kleinFourDrinfeldTwist,
   kleinFourDrinfeldTwist_ne_trivial, qElem_kleinFourDrinfeldTwist_ne_one⟩

/-- Negative sharpness witness: although both have dimension `4` over `ℚ`, the commutative group
Hopf algebra `MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))` and Sweedler's non-commutative
four-dimensional Hopf algebra `SweedlerFour ℚ` are not gauge equivalent over `ℚ`. -/
theorem not_isGaugeEquivalent_kleinFour_sweedlerFour :
    Module.finrank ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))) = 4 ∧
    Module.finrank ℚ (SweedlerFour ℚ) = 4 ∧
    ¬ IsGaugeEquivalent ℚ
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))) (SweedlerFour ℚ) := by
  let V4 := Multiplicative (ZMod 2 × ZMod 2)
  have _ : Module.Finite ℚ (MonoidAlgebra ℚ V4) :=
    Module.Finite.of_basis (MonoidAlgebra.basis V4 ℚ)
  have hdimV4 : Module.finrank ℚ (MonoidAlgebra ℚ V4) = 4 := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis V4 ℚ)]; decide
  refine ⟨hdimV4, SweedlerFour.finrank_eq_four, fun h ↦ ?_⟩
  obtain ⟨ψ⟩ := nonempty_algEquiv_of_isGaugeEquivalent h
  have hcomm : ψ (SweedlerFour.g * SweedlerFour.x) = ψ (SweedlerFour.x * SweedlerFour.g) := by
    rw [map_mul, map_mul, mul_comm]
  have hgx := ψ.injective hcomm
  rw [SweedlerFour.g_mul_x, SweedlerFour.x_mul_g] at hgx
  have hcoord := congrArg SweedlerFour.cgx hgx
  change (1 : ℚ) = -1 at hcoord; norm_num at hcoord

end ConcreteWitnesses

end HopfAlgebra
