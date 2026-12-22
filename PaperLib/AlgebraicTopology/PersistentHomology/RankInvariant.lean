module

public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule

import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Multiparameter Rank Invariant, Erosion Stability, and Incompleteness

This module develops the cardinal rank invariant `PaperLib.CategoryTheory.rankInvariant` of
persistence modules `M : P ⥤ ModuleCat.{u} R`, its diagonal specialization, natural isomorphism
invariance, source-antitone / target-monotone restriction, biproduct additivity, and
interval-module evaluation; proves categorical transition factorization and vector-interleaving
erosion inequalities; and constructs the three-line persistence module
`PaperLib.CategoryTheory.threeLineModule` on `Fin 3 × Fin 3`, showing simultaneously under standard
Lean axioms that `threeLineModule K` is a non-interval indecomposable persistence module
(`End (threeLineModule K) ≃+* Kᵐᵒᵖ`, top-corner rank `2`) and that its rank invariant agrees
identically with the decomposable biproduct
`intervalModule K threeLineInterval₁ ⊞ intervalModule K threeLineInterval₂`.

## Main definitions

- `PaperLib.CategoryTheory.rankInvariant`: cardinal rank invariant `rk_M(p, q)` of a persistence
  module `M : P ⥤ ModuleCat.{u} R` at a comparable pair `p ≤ q`.
- `PaperLib.CategoryTheory.threeLineUpset`, `PaperLib.CategoryTheory.threeLineInterval₁`,
  `PaperLib.CategoryTheory.threeLineInterval₂`: the three-line upset and two poset-connected
  order-convex upsets on `Fin 3 × Fin 3`.
- `PaperLib.CategoryTheory.threeLineSubmodule`, `PaperLib.CategoryTheory.threeLineModule`: the
  three-line persistence module on `Fin 3 × Fin 3` over a ring `K`.
- `PaperLib.CategoryTheory.threeLineModuleEndFromOpposite`,
  `PaperLib.CategoryTheory.threeLineModuleEndScalar`,
  `PaperLib.CategoryTheory.threeLineModuleEndRingEquiv`,
  `PaperLib.CategoryTheory.threeLineModuleEndCommRingEquiv`: explicit unital ring isomorphisms
  `End (threeLineModule K) ≃+* Kᵐᵒᵖ` and `End (threeLineModule K) ≃+* K`.

## Main results

- `PaperLib.CategoryTheory.rankInvariant_self`, `PaperLib.CategoryTheory.rankInvariant_congr_iso`,
  `PaperLib.CategoryTheory.rankInvariant_mono`, `PaperLib.CategoryTheory.rankInvariant_biprod`,
  `PaperLib.CategoryTheory.rankInvariant_intervalModule`: diagonal specialization, isomorphism
  invariance, monotonicity, biproduct additivity, and interval-module evaluation of the rank
  invariant.
- `PaperLib.CategoryTheory.Interleaving.map_eq_comp_of_le`,
  `PaperLib.CategoryTheory.rankInvariant_le_of_interleaving`,
  `PaperLib.CategoryTheory.rankInvariant_add_two_smul_le_of_interleaving`: categorical transition
  factorization and vector-interleaving erosion bounds.
- `PaperLib.CategoryTheory.indecomposable_threeLineModule`,
  `PaperLib.CategoryTheory.rank_threeLineModule_top`,
  `PaperLib.CategoryTheory.not_nonempty_iso_threeLineModule_intervalModule`,
  `PaperLib.CategoryTheory.not_indecomposable_threeLineIntervalBiprod`,
  `PaperLib.CategoryTheory.not_nonempty_iso_threeLineModule_biprod`,
  `PaperLib.CategoryTheory.rankInvariant_threeLineModule_eq_biprod`: non-interval indecomposability
  and biparameter rank-invariant incompleteness on `Fin 3 × Fin 3`.

## References

- Gunnar Carlsson and Afra Zomorodian, *The Theory of Multidimensional Persistence*,
  Discrete & Computational Geometry, 2009, doi:10.1007/s00454-009-9176-0.
- Magnus Bakke Botnan and Michael Lesnick, *An introduction to multiparameter persistence*,
  EMS Series of Congress Reports, 2023, doi:10.4171/ecr/19/4, arXiv:2203.14289.
-/

public section

universe v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.Limits PaperLib.Set

section RankInvariant

variable {P : Type v} [Preorder P]

/-- The cardinal rank invariant `rk_M(p, q)` of a persistence module `M : P ⥤ ModuleCat.{u} R` at a
comparable pair `p ≤ q` in `P`, defined as the `R`-module rank of the image submodule
`LinearMap.range (M.map (homOfLE h)).hom` inside `M.obj q`. -/
@[expose] noncomputable def rankInvariant {R : Type u} [Ring R] (M : P ⥤ ModuleCat.{u} R)
    {p q : P} (h : p ≤ q) : Cardinal :=
  Module.rank R (LinearMap.range (M.map (homOfLE h)).hom)

/-- Definitional unfolding of `PaperLib.CategoryTheory.rankInvariant`. -/
lemma rankInvariant_def {R : Type u} [Ring R] (M : P ⥤ ModuleCat.{u} R) {p q : P} (h : p ≤ q) :
    rankInvariant M h = Module.rank R (LinearMap.range (M.map (homOfLE h)).hom) :=
  rfl

/-- Diagonal specialization: `rankInvariant M (le_refl p) = Module.rank R (M.obj p)`. -/
@[simp]
theorem rankInvariant_self {R : Type u} [Ring R] (M : P ⥤ ModuleCat.{u} R) (p : P) :
    rankInvariant M (le_refl p) = Module.rank R (M.obj p) := by
  rw [rankInvariant_def, Subsingleton.elim (homOfLE (le_refl p)) (𝟙 p), M.map_id,
    ModuleCat.hom_id, LinearMap.range_id, rank_top]

/-- Natural isomorphism invariance of the cardinal rank invariant: if `M ≅ N` in
`P ⥤ ModuleCat.{u} R`, then `rankInvariant M h = rankInvariant N h` for every `h : p ≤ q`. -/
theorem rankInvariant_congr_iso {R : Type u} [Ring R] {M N : P ⥤ ModuleCat.{u} R}
    (e : M ≅ N) {p q : P} (h : p ≤ q) :
    rankInvariant M h = rankInvariant N h := by
  rw [rankInvariant_def, rankInvariant_def]
  have hnat : (e.hom.app q).hom.comp (M.map (homOfLE h)).hom =
      (N.map (homOfLE h)).hom.comp (e.hom.app p).hom := by
    simpa only [ModuleCat.hom_comp] using congrArg ModuleCat.Hom.hom (e.hom.naturality (homOfLE h))
  have hmap : (LinearMap.range (M.map (homOfLE h)).hom).map
      ((e.app q).toLinearEquiv : M.obj q →ₗ[R] N.obj q) =
      LinearMap.range (N.map (homOfLE h)).hom := by
    change (LinearMap.range (M.map (homOfLE h)).hom).map (e.hom.app q).hom = _
    rw [← LinearMap.range_comp, hnat, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.mpr (e.app p).toLinearEquiv.surjective
  rw [← hmap]
  exact ((e.app q).toLinearEquiv.submoduleMap (LinearMap.range (M.map (homOfLE h)).hom)).rank_eq

end RankInvariant

section DivisionRingProperties

variable {P : Type v} [Preorder P] {K : Type u} [DivisionRing K]

private lemma rank_range_factor_le {V₁ V₂ W₁ W₂ : Type u}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    (α : V₁ →ₗ[K] W₁) (g : W₁ →ₗ[K] W₂) (β : W₂ →ₗ[K] V₂) :
    Module.rank K (LinearMap.range (β.comp (g.comp α))) ≤
      Module.rank K (LinearMap.range g) := by
  have hsub : LinearMap.range (g.comp α) ≤ LinearMap.range g := by
    rintro _ ⟨x, rfl⟩; exact ⟨α x, rfl⟩
  calc
    Module.rank K (LinearMap.range (β.comp (g.comp α)))
      = Module.rank K ((LinearMap.range (g.comp α)).map β) := by rw [LinearMap.range_comp]
    _ ≤ Module.rank K (LinearMap.range (g.comp α)) := rank_map_le β _
    _ ≤ Module.rank K (LinearMap.range g) := Submodule.rank_mono hsub

/-- Antitonicity in the source and monotonicity reversal in the target: over a division ring `K`,
if `p' ≤ p ≤ q ≤ q'`, then `rankInvariant M (hp.trans (hpq.trans hq)) ≤ rankInvariant M hpq`. -/
theorem rankInvariant_mono {M : P ⥤ ModuleCat.{u} K} {p' p q q' : P}
    (hp : p' ≤ p) (hpq : p ≤ q) (hq : q ≤ q') :
    rankInvariant M (hp.trans (hpq.trans hq)) ≤ rankInvariant M hpq := by
  rw [rankInvariant_def, rankInvariant_def]
  have hmor : homOfLE (hp.trans (hpq.trans hq)) = homOfLE hp ≫ homOfLE hpq ≫ homOfLE hq :=
    Subsingleton.elim _ _
  have hcomp : (M.map (homOfLE (hp.trans (hpq.trans hq)))).hom =
      (M.map (homOfLE hq)).hom.comp
        ((M.map (homOfLE hpq)).hom.comp (M.map (homOfLE hp)).hom) := by
    rw [hmor, M.map_comp, M.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp]; rfl
  rw [hcomp]
  exact rank_range_factor_le _ _ _

private lemma biprod_nat_apply {F G : P ⥤ ModuleCat.{u} K} (η : F ⟶ G) {p q : P}
    (h : p ≤ q) (x : F.obj p) :
    (η.app q).hom ((F.map (homOfLE h)).hom x) = (G.map (homOfLE h)).hom ((η.app p).hom x) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun m : F.obj p ⟶ G.obj q ↦ m.hom x) (η.naturality (homOfLE h))

private lemma biprod_comp_id_apply {F G : P ⥤ ModuleCat.{u} K} (α : F ⟶ G) (β : G ⟶ F)
    (hid : α ≫ β = 𝟙 F) (q : P) (x : F.obj q) : (β.app q).hom ((α.app q).hom x) = x := by
  simpa only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply] using
    congrArg (fun η : F ⟶ F ↦ (η.app q).hom x) hid

private lemma biprod_comp_zero_apply {F G H : P ⥤ ModuleCat.{u} K} (α : F ⟶ G) (β : G ⟶ H)
    (h0 : α ≫ β = 0) (q : P) (x : F.obj q) : (β.app q).hom ((α.app q).hom x) = 0 := by
  simpa only [NatTrans.comp_app, NatTrans.app_zero, ModuleCat.hom_comp, ModuleCat.hom_zero,
    LinearMap.comp_apply, LinearMap.zero_apply] using
    congrArg (fun η : F ⟶ H ↦ (η.app q).hom x) h0

private noncomputable def biprodRangeLinearEquiv (M N : P ⥤ ModuleCat.{u} K)
    {p q : P} (h : p ≤ q) :
    LinearMap.range (((M ⊞ N).map (homOfLE h)).hom) ≃ₗ[K]
      LinearMap.range (M.map (homOfLE h)).hom × LinearMap.range (N.map (homOfLE h)).hom where
  toFun y :=
    (⟨((biprod.fst : M ⊞ N ⟶ M).app q).hom y.val,
        let ⟨x, hx⟩ := y.property; ⟨((biprod.fst : M ⊞ N ⟶ M).app p).hom x,
          (biprod_nat_apply biprod.fst h x).symm.trans (congrArg _ hx)⟩⟩,
     ⟨((biprod.snd : M ⊞ N ⟶ N).app q).hom y.val,
        let ⟨x, hx⟩ := y.property; ⟨((biprod.snd : M ⊞ N ⟶ N).app p).hom x,
          (biprod_nat_apply biprod.snd h x).symm.trans (congrArg _ hx)⟩⟩)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  invFun z :=
    ⟨((biprod.inl : M ⟶ M ⊞ N).app q).hom z.1.val + ((biprod.inr : N ⟶ M ⊞ N).app q).hom z.2.val, by
      rcases z.1.property with ⟨x₁, hx₁⟩; rcases z.2.property with ⟨x₂, hx₂⟩
      exact ⟨((biprod.inl : M ⟶ M ⊞ N).app p).hom x₁ + ((biprod.inr : N ⟶ M ⊞ N).app p).hom x₂,
        by rw [map_add, ← biprod_nat_apply biprod.inl h x₁, ← biprod_nat_apply biprod.inr h x₂,
          hx₁, hx₂]⟩⟩
  left_inv y := Subtype.ext <| by
    simpa only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_add,
      ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply] using
      congrArg (fun η : M ⊞ N ⟶ M ⊞ N ↦ (η.app q).hom y.val) (biprod.total (X := M) (Y := N))
  right_inv z := by
    ext
    · change ((biprod.fst : M ⊞ N ⟶ M).app q).hom
        (((biprod.inl : M ⟶ M ⊞ N).app q).hom z.1.val +
          ((biprod.inr : N ⟶ M ⊞ N).app q).hom z.2.val) = z.1.val
      rw [map_add, biprod_comp_id_apply biprod.inl biprod.fst biprod.inl_fst q z.1.val,
        biprod_comp_zero_apply biprod.inr biprod.fst biprod.inr_fst q z.2.val, add_zero]
    · change ((biprod.snd : M ⊞ N ⟶ N).app q).hom
        (((biprod.inl : M ⟶ M ⊞ N).app q).hom z.1.val +
          ((biprod.inr : N ⟶ M ⊞ N).app q).hom z.2.val) = z.2.val
      rw [map_add, biprod_comp_zero_apply biprod.inl biprod.snd biprod.inl_snd q z.1.val,
        biprod_comp_id_apply biprod.inr biprod.snd biprod.inr_snd q z.2.val, zero_add]

/-- Direct-sum (biproduct) additivity of the cardinal rank invariant over a division ring `K`. -/
@[simp]
theorem rankInvariant_biprod (M N : P ⥤ ModuleCat.{u} K) {p q : P} (h : p ≤ q) :
    rankInvariant (M ⊞ N) h = rankInvariant M h + rankInvariant N h := by
  rw [rankInvariant_def, rankInvariant_def, rankInvariant_def,
    (biprodRangeLinearEquiv M N h).rank_eq, rank_prod']

end DivisionRingProperties

section IntervalModuleRank

variable {P : Type v} [Preorder P]

/-- On an order-convex interval `I : Set P`, if `p ∈ I` and `q ∈ I` with `p ≤ q`, the rank
invariant of `intervalModule K I` at `h` equals `1`. -/
theorem rankInvariant_intervalModule_eq_one_of_mem (K : Type u) [DivisionRing K]
    {I : Set P} [I.OrdConnected] {p q : P} (h : p ≤ q) (hp : p ∈ I) (hq : q ∈ I) :
    rankInvariant (intervalModule K I) h = 1 := by
  rw [rankInvariant_def]
  have hsurj : Function.Surjective ((intervalModule K I).map (homOfLE h)).hom := by
    have : IsIso ((intervalModule K I).map (homOfLE h)) :=
      isIso_intervalModule_map_of_mem K (homOfLE h) hp hq
    exact (asIso ((intervalModule K I).map (homOfLE h))).toLinearEquiv.surjective
  rw [rank_range_of_surjective _ hsurj, (intervalModuleObjLinearEquiv K hq).rank_eq,
    Module.rank_self]

/-- On an order-convex interval `I : Set P`, if `p ∉ I` with `p ≤ q`, the rank invariant of
`intervalModule K I` at `h` vanishes. -/
theorem rankInvariant_intervalModule_eq_zero_of_notMem_left (K : Type u) [DivisionRing K]
    {I : Set P} [I.OrdConnected] {p q : P} (h : p ≤ q) (hp : p ∉ I) :
    rankInvariant (intervalModule K I) h = 0 := by
  rw [rankInvariant_def, intervalModule_map_eq_zero_of_notMem_left K (homOfLE h) hp,
    ModuleCat.hom_zero, LinearMap.range_zero, rank_subsingleton']

/-- On an order-convex interval `I : Set P`, if `q ∉ I` with `p ≤ q`, the rank invariant of
`intervalModule K I` at `h` vanishes. -/
theorem rankInvariant_intervalModule_eq_zero_of_notMem_right (K : Type u) [DivisionRing K]
    {I : Set P} [I.OrdConnected] {p q : P} (h : p ≤ q) (hq : q ∉ I) :
    rankInvariant (intervalModule K I) h = 0 := by
  rw [rankInvariant_def, intervalModule_map_eq_zero_of_notMem_right K (homOfLE h) hq,
    ModuleCat.hom_zero, LinearMap.range_zero, rank_subsingleton']

/-- On an order-convex interval `I : Set P`, if `¬ (p ∈ I ∧ q ∈ I)` with `p ≤ q`, the rank
invariant of `intervalModule K I` at `h` vanishes. -/
theorem rankInvariant_intervalModule_eq_zero_of_not_and (K : Type u) [DivisionRing K]
    {I : Set P} [I.OrdConnected] {p q : P} (h : p ≤ q) (hnot : ¬ (p ∈ I ∧ q ∈ I)) :
    rankInvariant (intervalModule K I) h = 0 := by
  by_cases hp : p ∈ I
  · exact rankInvariant_intervalModule_eq_zero_of_notMem_right K h fun hq ↦ hnot ⟨hp, hq⟩
  · exact rankInvariant_intervalModule_eq_zero_of_notMem_left K h hp

/-- Complete piecewise formula for the rank invariant of an interval persistence module
`intervalModule K I` over a division ring `K`: `1` when both `p ∈ I` and `q ∈ I`, and `0`
otherwise. -/
theorem rankInvariant_intervalModule (K : Type u) [DivisionRing K]
    (I : Set P) [I.OrdConnected] {p q : P} (h : p ≤ q) :
    rankInvariant (intervalModule K I) h =
      @ite Cardinal (p ∈ I ∧ q ∈ I) (Classical.propDecidable _) 1 0 := by
  by_cases hpq : p ∈ I ∧ q ∈ I
  · simp only [hpq]
    exact rankInvariant_intervalModule_eq_one_of_mem K h hpq.1 hpq.2
  · simp only [hpq, ite_false]
    exact rankInvariant_intervalModule_eq_zero_of_not_and K h hpq

end IntervalModuleRank

section InterleavingErosion

variable {P : Type v} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]

/-- Categorical factorization underlying the interleaving erosion inequality: in any category `C`,
given a `v`-interleaving `I : Interleaving F G hv` (`0 ≤ v`) and elements `p, r, s, q : P` with
`p + v ≤ r`, `r ≤ s`, and `s + v ≤ q`, the transition morphism `F.map (homOfLE _)` from `p` to `q`
factors through `G.map (homOfLE hrs)` via `I.φ p ≫ G.map (homOfLE hpr)` and
`I.ψ s ≫ F.map (homOfLE hsq)`. -/
theorem Interleaving.map_eq_comp_of_le {C : Type*} [Category* C] {F G : P ⥤ C}
    {v : P} {hv : 0 ≤ v} (I : Interleaving F G hv) {p r s q : P}
    (hpr : p + v ≤ r) (hrs : r ≤ s) (hsq : s + v ≤ q) :
    F.map (homOfLE ((le_add_of_nonneg_right hv).trans
      (hpr.trans (hrs.trans ((le_add_of_nonneg_right hv).trans hsq))))) =
      (I.φ p ≫ G.map (homOfLE hpr)) ≫ G.map (homOfLE hrs) ≫
        (I.ψ s ≫ F.map (homOfLE hsq)) := by
  have hpvs : p + v ≤ s := hpr.trans hrs
  have h1 : homOfLE ((le_add_of_nonneg_right hv).trans
      (hpr.trans (hrs.trans ((le_add_of_nonneg_right hv).trans hsq)))) =
      homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)) ≫
        homOfLE (add_le_add_left hpvs v) ≫ homOfLE hsq :=
    Subsingleton.elim _ _
  rw [h1, F.map_comp, F.map_comp, ← I.φ_ψ p, Category.assoc,
    ← Category.assoc (I.ψ (p + v)), ← I.naturality_ψ hpvs,
    ← Subsingleton.elim (homOfLE hpr ≫ homOfLE hrs) (homOfLE hpvs), G.map_comp]
  simp only [Category.assoc]

/-- Interleaving erosion inequality for the multiparameter rank invariant: over a division ring
`K`, if `M` and `N` admit a `v`-interleaving (`0 ≤ v`) and `p + v ≤ r`, `r ≤ s`, `s + v ≤ q`,
then `rankInvariant M (p ≤ q) ≤ rankInvariant N (r ≤ s)`. -/
theorem rankInvariant_le_of_interleaving {K : Type u} [DivisionRing K]
    {M N : P ⥤ ModuleCat.{u} K} {v : P} {hv : 0 ≤ v} (I : Interleaving M N hv)
    {p r s q : P} (hpr : p + v ≤ r) (hrs : r ≤ s) (hsq : s + v ≤ q) :
    rankInvariant M ((le_add_of_nonneg_right hv).trans
      (hpr.trans (hrs.trans ((le_add_of_nonneg_right hv).trans hsq)))) ≤
      rankInvariant N hrs := by
  rw [rankInvariant_def, rankInvariant_def, I.map_eq_comp_of_le hpr hrs hsq,
    ModuleCat.hom_comp, ModuleCat.hom_comp]
  exact rank_range_factor_le
    (I.φ p ≫ N.map (homOfLE hpr)).hom (N.map (homOfLE hrs)).hom
    (I.ψ s ≫ M.map (homOfLE hsq)).hom

/-- Standard two-shift specialization of the interleaving erosion inequality: if `M` and `N` admit
a `v`-interleaving (`0 ≤ v`) and `a ≤ b` in `P`, then
`rankInvariant M (a ≤ b + (v + v)) ≤ rankInvariant N (a + v ≤ b + v)`. -/
theorem rankInvariant_add_two_smul_le_of_interleaving {K : Type u} [DivisionRing K]
    {M N : P ⥤ ModuleCat.{u} K} {v : P} {hv : 0 ≤ v} (I : Interleaving M N hv)
    {a b : P} (hab : a ≤ b) :
    rankInvariant M (hab.trans (le_add_of_nonneg_right (add_nonneg hv hv))) ≤
      rankInvariant N (add_le_add_left hab v) :=
  rankInvariant_le_of_interleaving I (le_refl (a + v)) (add_le_add_left hab v) (add_assoc b v v).le

end InterleavingErosion

section BiparameterIncompleteness

attribute [local instance 2000]
  _root_.Preorder.smallCategory _root_.CategoryTheory.Category.toCategoryStruct

/-- The upset `U := {p ∈ Fin 3 × Fin 3 | 2 ≤ p.1 + p.2}` supporting `threeLineModule`. -/
@[expose] def threeLineUpset : Set (Fin 3 × Fin 3) := {p | 2 ≤ (p.1 : ℕ) + (p.2 : ℕ)}

/-- Definitional unfolding of `PaperLib.CategoryTheory.threeLineUpset`. -/
lemma threeLineUpset_def : threeLineUpset = {p : Fin 3 × Fin 3 | 2 ≤ (p.1 : ℕ) + (p.2 : ℕ)} := rfl

/-- Membership characterization for `PaperLib.CategoryTheory.threeLineUpset`. -/
@[simp, grind =]
lemma mem_threeLineUpset_iff {p : Fin 3 × Fin 3} :
    p ∈ threeLineUpset ↔ 2 ≤ (p.1 : ℕ) + (p.2 : ℕ) := Iff.rfl

/-- `PaperLib.CategoryTheory.threeLineUpset` is upward closed in `Fin 3 × Fin 3`. -/
theorem isUpperSet_threeLineUpset : IsUpperSet threeLineUpset :=
  fun _ _ h hp ↦ hp.trans (Nat.add_le_add h.1 h.2)

/-- `PaperLib.CategoryTheory.threeLineUpset` is order-convex in `Fin 3 × Fin 3`. -/
instance instOrdConnectedThreeLineUpset : threeLineUpset.OrdConnected :=
  isUpperSet_threeLineUpset.ordConnected

/-- First order-convex upset `I₁ := U \ {(0, 2)}` on `Fin 3 × Fin 3`. -/
@[expose] def threeLineInterval₁ : Set (Fin 3 × Fin 3) := {p ∈ threeLineUpset | p ≠ (0, 2)}

/-- Definitional unfolding of `PaperLib.CategoryTheory.threeLineInterval₁`. -/
lemma threeLineInterval₁_def : threeLineInterval₁ = {p ∈ threeLineUpset | p ≠ (0, 2)} := rfl

/-- Membership characterization for `PaperLib.CategoryTheory.threeLineInterval₁`. -/
@[simp, grind =]
lemma mem_threeLineInterval₁_iff {p : Fin 3 × Fin 3} :
    p ∈ threeLineInterval₁ ↔ 2 ≤ (p.1 : ℕ) + (p.2 : ℕ) ∧ p ≠ (0, 2) := Iff.rfl

/-- `PaperLib.CategoryTheory.threeLineInterval₁` is upward closed in `Fin 3 × Fin 3`. -/
theorem isUpperSet_threeLineInterval₁ : IsUpperSet threeLineInterval₁ := by
  rintro p q hpq ⟨hsum, hne⟩
  change 2 ≤ (p.1 : ℕ) + (p.2 : ℕ) at hsum
  refine ⟨hsum.trans (Nat.add_le_add hpq.1 hpq.2), fun hq ↦ ?_⟩
  subst hq
  have hx0 : (p.1 : ℕ) = 0 := Nat.eq_zero_of_le_zero hpq.1
  have hy_le : (p.2 : ℕ) ≤ 2 := hpq.2
  have hy2 : (p.2 : ℕ) = 2 := by omega
  exact hne (Prod.ext (Fin.ext hx0) (Fin.ext hy2))

/-- `PaperLib.CategoryTheory.threeLineInterval₁` is order-convex in `Fin 3 × Fin 3`. -/
instance instOrdConnectedThreeLineInterval₁ : threeLineInterval₁.OrdConnected :=
  isUpperSet_threeLineInterval₁.ordConnected

private lemma isPosetConnected_of_top_mem {I : Set (Fin 3 × Fin 3)} (hw : (2, 2) ∈ I) :
    IsPosetConnected I := by
  rw [PaperLib.Set.isPosetConnected_iff]
  refine ⟨⟨(2, 2), hw⟩, fun x hx y hy ↦ ?_⟩
  have hxw : x ≤ (2, 2) := ⟨Fin.le_last x.1, Fin.le_last x.2⟩
  have hyw : y ≤ (2, 2) := ⟨Fin.le_last y.1, Fin.le_last y.2⟩
  let r : I → I → Prop := fun a b ↦ (a : Fin 3 × Fin 3) ≤ b
  exact Relation.EqvGen.trans (r := r) ⟨x, hx⟩ ⟨(2, 2), hw⟩ ⟨y, hy⟩
    (Relation.EqvGen.rel (r := r) ⟨x, hx⟩ ⟨(2, 2), hw⟩ hxw)
    (Relation.EqvGen.symm (r := r) ⟨y, hy⟩ ⟨(2, 2), hw⟩
      (Relation.EqvGen.rel (r := r) ⟨y, hy⟩ ⟨(2, 2), hw⟩ hyw))

/-- `PaperLib.CategoryTheory.threeLineInterval₁` is poset-connected in `Fin 3 × Fin 3`. -/
theorem isPosetConnected_threeLineInterval₁ : IsPosetConnected threeLineInterval₁ :=
  isPosetConnected_of_top_mem (by simp)

/-- Over any division ring `K`, `intervalModule K threeLineInterval₁` is indecomposable. -/
theorem indecomposable_intervalModule_threeLineInterval₁ (K : Type u) [DivisionRing K] :
    Indecomposable (intervalModule K threeLineInterval₁) :=
  (indecomposable_intervalModule_iff_of_divisionRing K threeLineInterval₁).mpr
    isPosetConnected_threeLineInterval₁

/-- Second order-convex upset `I₂ := U \ {(2, 0), (1, 1)}` on `Fin 3 × Fin 3`. -/
@[expose] def threeLineInterval₂ : Set (Fin 3 × Fin 3) :=
  {p ∈ threeLineUpset | p ≠ (2, 0) ∧ p ≠ (1, 1)}

/-- Definitional unfolding of `PaperLib.CategoryTheory.threeLineInterval₂`. -/
lemma threeLineInterval₂_def :
    threeLineInterval₂ = {p ∈ threeLineUpset | p ≠ (2, 0) ∧ p ≠ (1, 1)} := rfl

/-- Membership characterization for `PaperLib.CategoryTheory.threeLineInterval₂`. -/
@[grind =]
lemma mem_threeLineInterval₂_iff {p : Fin 3 × Fin 3} :
    p ∈ threeLineInterval₂ ↔ 2 ≤ (p.1 : ℕ) + (p.2 : ℕ) ∧ p ≠ (2, 0) ∧ p ≠ (1, 1) := Iff.rfl

/-- `PaperLib.CategoryTheory.threeLineInterval₂` is upward closed in `Fin 3 × Fin 3`. -/
theorem isUpperSet_threeLineInterval₂ : IsUpperSet threeLineInterval₂ := by
  rintro p q hpq ⟨hsum, hne₁, hne₂⟩
  change 2 ≤ (p.1 : ℕ) + (p.2 : ℕ) at hsum
  refine ⟨hsum.trans (Nat.add_le_add hpq.1 hpq.2), ?_, ?_⟩
  · rintro rfl
    have hy0 : (p.2 : ℕ) = 0 := Nat.eq_zero_of_le_zero hpq.2
    have hx_le : (p.1 : ℕ) ≤ 2 := hpq.1
    have hx2 : (p.1 : ℕ) = 2 := by omega
    exact hne₁ (Prod.ext (Fin.ext hx2) (Fin.ext hy0))
  · rintro rfl
    have hxle : (p.1 : ℕ) ≤ 1 := hpq.1; have hyle : (p.2 : ℕ) ≤ 1 := hpq.2
    have hx1 : (p.1 : ℕ) = 1 := by omega
    have hy1 : (p.2 : ℕ) = 1 := by omega
    exact hne₂ (Prod.ext (Fin.ext hx1) (Fin.ext hy1))

/-- `PaperLib.CategoryTheory.threeLineInterval₂` is order-convex in `Fin 3 × Fin 3`. -/
instance instOrdConnectedThreeLineInterval₂ : threeLineInterval₂.OrdConnected :=
  isUpperSet_threeLineInterval₂.ordConnected

/-- `PaperLib.CategoryTheory.threeLineInterval₂` is poset-connected in `Fin 3 × Fin 3`. -/
theorem isPosetConnected_threeLineInterval₂ : IsPosetConnected threeLineInterval₂ :=
  isPosetConnected_of_top_mem (by simp [mem_threeLineInterval₂_iff])

/-- Over any division ring `K`, `intervalModule K threeLineInterval₂` is indecomposable. -/
theorem indecomposable_intervalModule_threeLineInterval₂ (K : Type u) [DivisionRing K] :
    Indecomposable (intervalModule K threeLineInterval₂) :=
  (indecomposable_intervalModule_iff_of_divisionRing K threeLineInterval₂).mpr
    isPosetConnected_threeLineInterval₂

/-- Family of subspaces of `K × K` defining the three-line persistence module on `Fin 3 × Fin 3`:
`⊥` below `U`, `K × {0}` at `(2, 0)`, `{(r, r) | r ∈ K}` at `(1, 1)`, `{0} × K` at `(0, 2)`, and
`⊤` on `{(2, 1), (1, 2), (2, 2)}`. -/
@[expose] def threeLineSubmodule (K : Type u) [Ring K] (p : Fin 3 × Fin 3) : Submodule K (K × K) :=
  if (p.1 : ℕ) + (p.2 : ℕ) < 2 then ⊥
  else if p = (2, 0) then LinearMap.range (LinearMap.inl K K K)
  else if p = (1, 1) then LinearMap.range ((LinearMap.id (R := K) (M := K)).prod LinearMap.id)
  else if p = (0, 2) then LinearMap.range (LinearMap.inr K K K)
  else ⊤

/-- Definitional unfolding of `PaperLib.CategoryTheory.threeLineSubmodule`. -/
lemma threeLineSubmodule_def (K : Type u) [Ring K] (p : Fin 3 × Fin 3) :
    threeLineSubmodule K p =
      if (p.1 : ℕ) + (p.2 : ℕ) < 2 then ⊥
      else if p = (2, 0) then LinearMap.range (LinearMap.inl K K K)
      else if p = (1, 1) then LinearMap.range ((LinearMap.id (R := K) (M := K)).prod LinearMap.id)
      else if p = (0, 2) then LinearMap.range (LinearMap.inr K K K) else ⊤ := rfl

/-- Outside `PaperLib.CategoryTheory.threeLineUpset`, `threeLineSubmodule K p` is `⊥`. -/
lemma threeLineSubmodule_eq_bot_of_notMem (K : Type u) [Ring K] {p : Fin 3 × Fin 3}
    (hp : p ∉ threeLineUpset) : threeLineSubmodule K p = ⊥ := by
  rw [mem_threeLineUpset_iff, not_le] at hp; simp [threeLineSubmodule_def, hp]

/-- At `(2, 0)`, `threeLineSubmodule K` is the first coordinate axis `K × {0}`. -/
@[simp]
lemma threeLineSubmodule_two_zero (K : Type u) [Ring K] :
    threeLineSubmodule K (2, 0) = LinearMap.range (LinearMap.inl K K K) := rfl

/-- At `(1, 1)`, `threeLineSubmodule K` is the diagonal submodule `{(r, r) | r ∈ K}`. -/
@[simp]
lemma threeLineSubmodule_one_one (K : Type u) [Ring K] :
    threeLineSubmodule K (1, 1) =
      LinearMap.range ((LinearMap.id (R := K) (M := K)).prod LinearMap.id) := rfl

/-- At `(0, 2)`, `threeLineSubmodule K` is the second coordinate axis `{0} × K`. -/
@[simp]
lemma threeLineSubmodule_zero_two (K : Type u) [Ring K] :
    threeLineSubmodule K (0, 2) = LinearMap.range (LinearMap.inr K K K) := rfl

/-- At grid points with `3 ≤ p.1 + p.2`, `threeLineSubmodule K p` is `⊤`. -/
lemma threeLineSubmodule_eq_top_of_three_le (K : Type u) [Ring K] {p : Fin 3 × Fin 3}
    (hp : 3 ≤ (p.1 : ℕ) + (p.2 : ℕ)) : threeLineSubmodule K p = ⊤ := by
  have hp2 : ¬ (p.1 : ℕ) + (p.2 : ℕ) < 2 := by omega
  have hne1 : p ≠ (2, 0) := by rintro rfl; exact absurd hp (by decide)
  have hne2 : p ≠ (1, 1) := by rintro rfl; exact absurd hp (by decide)
  have hne3 : p ≠ (0, 2) := by rintro rfl; exact absurd hp (by decide)
  simp [threeLineSubmodule_def, hp2, hne1, hne2, hne3]

/-- At `(2, 1)`, `threeLineSubmodule K` is `⊤`. -/
@[simp] lemma threeLineSubmodule_two_one (K : Type u) [Ring K] : threeLineSubmodule K (2, 1) = ⊤ :=
  threeLineSubmodule_eq_top_of_three_le K (by decide)

/-- At `(1, 2)`, `threeLineSubmodule K` is `⊤`. -/
@[simp] lemma threeLineSubmodule_one_two (K : Type u) [Ring K] : threeLineSubmodule K (1, 2) = ⊤ :=
  threeLineSubmodule_eq_top_of_three_le K (by decide)

/-- At `(2, 2)`, `threeLineSubmodule K` is `⊤`. -/
@[simp] lemma threeLineSubmodule_two_two (K : Type u) [Ring K] : threeLineSubmodule K (2, 2) = ⊤ :=
  threeLineSubmodule_eq_top_of_three_le K (by decide)

/-- Monotonicity of `PaperLib.CategoryTheory.threeLineSubmodule` with respect to the product
partial order on `Fin 3 × Fin 3`. -/
theorem threeLineSubmodule_mono (K : Type u) [Ring K] {p q : Fin 3 × Fin 3} (h : p ≤ q) :
    threeLineSubmodule K p ≤ threeLineSubmodule K q := by
  by_cases hpU : p ∈ threeLineUpset
  · by_cases hq3 : 3 ≤ (q.1 : ℕ) + (q.2 : ℕ)
    · rw [threeLineSubmodule_eq_top_of_three_le K hq3]; exact le_top
    · rw [mem_threeLineUpset_iff] at hpU
      have hp1 : (p.1 : ℕ) ≤ (q.1 : ℕ) := h.1
      have hp2 : (p.2 : ℕ) ≤ (q.2 : ℕ) := h.2
      have hpq : p = q := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      subst hpq; exact le_rfl
  · rw [threeLineSubmodule_eq_bot_of_notMem K hpU]; exact bot_le

/-- The three-line persistence module on `Fin 3 × Fin 3` over a ring `K`, assigning
`threeLineSubmodule K p` to each grid point `p` and canonical subspace inclusions to comparable
pairs `p ≤ q`. -/
@[expose] def threeLineModule (K : Type u) [Ring K] :
    Preorder.Diagram (Fin 3 × Fin 3) (ModuleCat.{u} K) where
  obj p := ModuleCat.of K (threeLineSubmodule K p)
  map h := ModuleCat.ofHom (Submodule.inclusion (threeLineSubmodule_mono K h.le))

/-- Definitional unfolding of `PaperLib.CategoryTheory.threeLineModule`. -/
lemma threeLineModule_def (K : Type u) [Ring K] :
    threeLineModule K =
      { obj := fun p ↦ ModuleCat.of K (threeLineSubmodule K p)
        map := fun h ↦ ModuleCat.ofHom (Submodule.inclusion (threeLineSubmodule_mono K h.le)) } :=
  rfl

/-- Object evaluation of `PaperLib.CategoryTheory.threeLineModule` at `p : Fin 3 × Fin 3`. -/
lemma threeLineModule_obj (K : Type u) [Ring K] (p : Fin 3 × Fin 3) :
    (threeLineModule K).obj p = ModuleCat.of K (threeLineSubmodule K p) := rfl

/-- Morphism evaluation of `PaperLib.CategoryTheory.threeLineModule` along `h : p ⟶ q`. -/
@[simp]
lemma threeLineModule_map (K : Type u) [Ring K] {p q : Fin 3 × Fin 3} (h : p ⟶ q) :
    (threeLineModule K).map h =
      ModuleCat.ofHom (Submodule.inclusion (threeLineSubmodule_mono K h.le)) := rfl

/-- Canonical `K`-linear equivalence `((threeLineModule K).obj (2, 0)) ≃ₗ[K] K` (`(r, 0) ↦ r`). -/
@[expose] def threeLineModuleObjTwoZeroLinearEquiv (K : Type u) [Ring K] :
    ((threeLineModule K).obj (2, 0)) ≃ₗ[K] K where
  toFun v := v.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨(r, 0), ⟨r, rfl⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, hr⟩⟩ ↦ Subtype.ext <| Prod.ext rfl (Prod.mk.inj hr).2
  right_inv _ := rfl

/-- Forward evaluation of `PaperLib.CategoryTheory.threeLineModuleObjTwoZeroLinearEquiv`. -/
@[simp]
lemma threeLineModuleObjTwoZeroLinearEquiv_apply (K : Type u) [Ring K]
    (v : (threeLineModule K).obj (2, 0)) :
    threeLineModuleObjTwoZeroLinearEquiv K v = v.val.1 := rfl

/-- Inverse evaluation of `PaperLib.CategoryTheory.threeLineModuleObjTwoZeroLinearEquiv`. -/
@[simp]
lemma threeLineModuleObjTwoZeroLinearEquiv_symm_apply (K : Type u) [Ring K] (r : K) :
    ((threeLineModuleObjTwoZeroLinearEquiv K).symm r).val = (r, 0) := rfl

/-- Canonical `K`-linear equivalence `((threeLineModule K).obj (1, 1)) ≃ₗ[K] K` (`(r, r) ↦ r`). -/
@[expose] def threeLineModuleObjOneOneLinearEquiv (K : Type u) [Ring K] :
    ((threeLineModule K).obj (1, 1)) ≃ₗ[K] K where
  toFun v := v.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨(r, r), ⟨r, rfl⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, hr⟩⟩ ↦
    Subtype.ext <| Prod.ext rfl ((Prod.mk.inj hr).1.symm.trans (Prod.mk.inj hr).2)
  right_inv _ := rfl

/-- Forward evaluation of `PaperLib.CategoryTheory.threeLineModuleObjOneOneLinearEquiv`. -/
@[simp]
lemma threeLineModuleObjOneOneLinearEquiv_apply (K : Type u) [Ring K]
    (v : (threeLineModule K).obj (1, 1)) :
    threeLineModuleObjOneOneLinearEquiv K v = v.val.1 := rfl

/-- Inverse evaluation of `PaperLib.CategoryTheory.threeLineModuleObjOneOneLinearEquiv`. -/
@[simp]
lemma threeLineModuleObjOneOneLinearEquiv_symm_apply (K : Type u) [Ring K] (r : K) :
    ((threeLineModuleObjOneOneLinearEquiv K).symm r).val = (r, r) := rfl

/-- Canonical `K`-linear equivalence `((threeLineModule K).obj (0, 2)) ≃ₗ[K] K` (`(0, r) ↦ r`). -/
@[expose] def threeLineModuleObjZeroTwoLinearEquiv (K : Type u) [Ring K] :
    ((threeLineModule K).obj (0, 2)) ≃ₗ[K] K where
  toFun v := v.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨(0, r), ⟨r, rfl⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, hr⟩⟩ ↦ Subtype.ext <| Prod.ext (Prod.mk.inj hr).1 rfl
  right_inv _ := rfl

/-- Forward evaluation of `PaperLib.CategoryTheory.threeLineModuleObjZeroTwoLinearEquiv`. -/
@[simp]
lemma threeLineModuleObjZeroTwoLinearEquiv_apply (K : Type u) [Ring K]
    (v : (threeLineModule K).obj (0, 2)) :
    threeLineModuleObjZeroTwoLinearEquiv K v = v.val.2 := rfl

/-- Inverse evaluation of `PaperLib.CategoryTheory.threeLineModuleObjZeroTwoLinearEquiv`. -/
@[simp]
lemma threeLineModuleObjZeroTwoLinearEquiv_symm_apply (K : Type u) [Ring K] (r : K) :
    ((threeLineModuleObjZeroTwoLinearEquiv K).symm r).val = (0, r) := rfl

/-- Canonical `K`-linear equivalence `((threeLineModule K).obj p) ≃ₗ[K] K × K` at upper grid
points `3 ≤ p.1 + p.2` (`(2, 1)`, `(1, 2)`, `(2, 2)`). -/
@[expose] def threeLineModuleObjUpperLinearEquiv (K : Type u) [Ring K] {p : Fin 3 × Fin 3}
    (hp : 3 ≤ (p.1 : ℕ) + (p.2 : ℕ)) :
    ((threeLineModule K).obj p) ≃ₗ[K] K × K :=
  LinearEquiv.ofTop (threeLineSubmodule K p) (threeLineSubmodule_eq_top_of_three_le K hp)

/-- Forward evaluation of `PaperLib.CategoryTheory.threeLineModuleObjUpperLinearEquiv`. -/
@[simp] lemma threeLineModuleObjUpperLinearEquiv_apply (K : Type u) [Ring K] {p : Fin 3 × Fin 3}
    (hp : 3 ≤ (p.1 : ℕ) + (p.2 : ℕ)) (v : (threeLineModule K).obj p) :
    threeLineModuleObjUpperLinearEquiv K hp v = v.val := rfl

/-- Inverse evaluation of `PaperLib.CategoryTheory.threeLineModuleObjUpperLinearEquiv`. -/
@[simp] lemma threeLineModuleObjUpperLinearEquiv_symm_apply (K : Type u) [Ring K]
    {p : Fin 3 × Fin 3} (hp : 3 ≤ (p.1 : ℕ) + (p.2 : ℕ)) (x : K × K) :
    ((threeLineModuleObjUpperLinearEquiv K hp).symm x).val = x := rfl

/-- Canonical `K`-linear equivalence `((threeLineModule K).obj (2, 2)) ≃ₗ[K] K × K`. -/
@[expose] def threeLineModuleObjTopLinearEquiv (K : Type u) [Ring K] :
    ((threeLineModule K).obj (2, 2)) ≃ₗ[K] K × K :=
  threeLineModuleObjUpperLinearEquiv K (by decide)

/-- Forward evaluation of `PaperLib.CategoryTheory.threeLineModuleObjTopLinearEquiv`. -/
@[simp] lemma threeLineModuleObjTopLinearEquiv_apply (K : Type u) [Ring K]
    (v : (threeLineModule K).obj (2, 2)) :
    threeLineModuleObjTopLinearEquiv K v = v.val := rfl

/-- Inverse evaluation of `PaperLib.CategoryTheory.threeLineModuleObjTopLinearEquiv`. -/
@[simp] lemma threeLineModuleObjTopLinearEquiv_symm_apply (K : Type u) [Ring K] (x : K × K) :
    ((threeLineModuleObjTopLinearEquiv K).symm x).val = x := rfl

private lemma mul_right_mem_threeLineSubmodule (K : Type u) [Ring K] (c : K)
    {p : Fin 3 × Fin 3} {x y : K} (hv : (x, y) ∈ threeLineSubmodule K p) :
    (x * c, y * c) ∈ threeLineSubmodule K p := by
  rw [threeLineSubmodule_def] at hv ⊢
  split_ifs at hv ⊢ with hlt h20 h11 h02
  · have hxy : (x, y) = (0, 0) := (Submodule.mem_bot K).mp hv
    rw [(Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2, zero_mul]
    exact Submodule.zero_mem ⊥
  · rcases hv with ⟨_, hr⟩
    have hy : y = 0 := (Prod.mk.inj hr).2.symm
    exact ⟨x * c, Prod.ext rfl (by change 0 = y * c; rw [hy, zero_mul])⟩
  · rcases hv with ⟨r, hr⟩
    have hx : r = x := (Prod.mk.inj hr).1; have hy : r = y := (Prod.mk.inj hr).2
    exact ⟨r * c, Prod.ext (by change r * c = x * c; rw [hx]) (by change r * c = y * c; rw [hy])⟩
  · rcases hv with ⟨_, hr⟩
    have hx : x = 0 := (Prod.mk.inj hr).1.symm
    exact ⟨y * c, Prod.ext (by change 0 = x * c; rw [hx, zero_mul]) rfl⟩
  · trivial

/-- Canonical unital ring homomorphism `Kᵐᵒᵖ →+* End (threeLineModule K)` sending `op c` to
coordinatewise right multiplication `(x, y) ↦ (x * c, y * c)` on every subspace stalk. -/
def threeLineModuleEndFromOpposite (K : Type u) [Ring K] :
    Kᵐᵒᵖ →+* End (threeLineModule K) where
  toFun c := End.of
    { app := fun _ ↦ ModuleCat.ofHom
        { toFun := fun v ↦
            ⟨(v.val.1 * c.unop, v.val.2 * c.unop),
              mul_right_mem_threeLineSubmodule K c.unop v.property⟩
          map_add' := fun _ _ ↦ Subtype.ext <| Prod.ext (add_mul _ _ _) (add_mul _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext <| Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _) }
      naturality := fun {_ _} _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }
  map_one' := End.ext <| NatTrans.ext <| funext fun _ ↦
    ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext <| Prod.ext (mul_one _) (mul_one _)
  map_mul' c d := End.ext <| NatTrans.ext <| funext fun _ ↦
    ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext <|
      Prod.ext (mul_assoc _ d.unop c.unop).symm (mul_assoc _ d.unop c.unop).symm
  map_zero' := End.ext <| NatTrans.ext <| funext fun _ ↦
    ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext <| Prod.ext (mul_zero _) (mul_zero _)
  map_add' _ _ := End.ext <| NatTrans.ext <| funext fun _ ↦
    ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
      Subtype.ext <| Prod.ext (mul_add _ _ _) (mul_add _ _ _)

/-- Coordinatewise action of `threeLineModuleEndFromOpposite K c` on a stalk element `v`. -/
@[simp]
lemma threeLineModuleEndFromOpposite_apply_val (K : Type u) [Ring K] (c : Kᵐᵒᵖ)
    (p : Fin 3 × Fin 3) (v : (threeLineModule K).obj p) :
    (((threeLineModuleEndFromOpposite K c).asHom.app p).hom v).val =
      (v.val.1 * c.unop, v.val.2 * c.unop) := by rfl

/-- The scalar in `K` extracted from a natural endomorphism `η : End (threeLineModule K)` by
evaluating its `(2, 0)`-component on `(1, 0)`. -/
@[expose] def threeLineModuleEndScalar (K : Type u) [Ring K] (η : End (threeLineModule K)) : K :=
  ((η.asHom.app (2, 0)).hom ⟨(1, 0), ⟨1, rfl⟩⟩).val.1

/-- Definitional unfolding of `PaperLib.CategoryTheory.threeLineModuleEndScalar`. -/
lemma threeLineModuleEndScalar_def (K : Type u) [Ring K] (η : End (threeLineModule K)) :
    threeLineModuleEndScalar K η = ((η.asHom.app (2, 0)).hom ⟨(1, 0), ⟨1, rfl⟩⟩).val.1 := rfl

/-- Extracting the scalar of `1 : End (threeLineModule K)` yields `1`. -/
@[simp] lemma threeLineModuleEndScalar_one (K : Type u) [Ring K] :
    threeLineModuleEndScalar K (1 : End (threeLineModule K)) = 1 := rfl

/-- Extracting the scalar of `0 : End (threeLineModule K)` yields `0`. -/
@[simp] lemma threeLineModuleEndScalar_zero (K : Type u) [Ring K] :
    threeLineModuleEndScalar K (0 : End (threeLineModule K)) = 0 := rfl

/-- Extracting the scalar of `threeLineModuleEndFromOpposite K c` yields `c.unop`. -/
@[simp] lemma threeLineModuleEndScalar_fromOpposite (K : Type u) [Ring K] (c : Kᵐᵒᵖ) :
    threeLineModuleEndScalar K (threeLineModuleEndFromOpposite K c) = c.unop := one_mul c.unop

private lemma threeLineModule_end_incl_val (K : Type u) [Ring K]
    (η : End (threeLineModule K)) {p : Fin 3 × Fin 3} (hpw : p ≤ (2, 2))
    (x : (threeLineModule K).obj p) :
    ((η.asHom.app p).hom x).val = ((η.asHom.app (2, 2)).hom ⟨x.val, trivial⟩).val :=
  (congrArg (fun m : (threeLineModule K).obj p ⟶ (threeLineModule K).obj (2, 2) ↦ (m.hom x).val)
    (η.asHom.naturality (homOfLE hpw))).symm

private lemma threeLineModule_end_app_val (K : Type u) [Ring K]
    (η : End (threeLineModule K)) (p : Fin 3 × Fin 3) (v : (threeLineModule K).obj p) :
    ((η.asHom.app p).hom v).val =
      (v.val.1 * threeLineModuleEndScalar K η, v.val.2 * threeLineModuleEndScalar K η) := by
  have hpw : p ≤ (2, 2) := ⟨Fin.le_last p.1, Fin.le_last p.2⟩
  let e1 : (threeLineModule K).obj (2, 2) := ⟨(1, 0), trivial⟩
  let e2 : (threeLineModule K).obj (2, 2) := ⟨(0, 1), trivial⟩
  let u1 : (threeLineModule K).obj (2, 0) := ⟨(1, 0), ⟨1, rfl⟩⟩
  let u2 : (threeLineModule K).obj (1, 1) := ⟨(1, 1), ⟨1, rfl⟩⟩
  let u3 : (threeLineModule K).obj (0, 2) := ⟨(0, 1), ⟨1, rfl⟩⟩
  have hu1 : ((η.asHom.app (2, 2)).hom e1).val = (threeLineModuleEndScalar K η, 0) := by
    have h1 := threeLineModule_end_incl_val K η (by decide) u1
    rcases ((η.asHom.app (2, 0)).hom u1).property with ⟨_, hc1⟩
    rw [← h1]; exact Prod.ext rfl (Prod.mk.inj hc1).2.symm
  obtain ⟨c3, hc3⟩ : ∃ c3 : K, ((η.asHom.app (2, 2)).hom e2).val = (0, c3) := by
    have h3 := threeLineModule_end_incl_val K η (by decide) u3
    rcases ((η.asHom.app (0, 2)).hom u3).property with ⟨c3, hc3⟩
    exact ⟨c3, h3.symm.trans hc3.symm⟩
  have he12 : e1 + e2 = ⟨(1, 1), trivial⟩ := Subtype.ext <| Prod.ext (add_zero _) (zero_add _)
  have hc13 : threeLineModuleEndScalar K η = c3 := by
    have h2 := threeLineModule_end_incl_val K η (by decide) u2
    have hsum : ((η.asHom.app (2, 2)).hom ⟨(1, 1), trivial⟩).val =
        (threeLineModuleEndScalar K η, c3) := by
      rw [← he12, map_add]
      change ((η.asHom.app (2, 2)).hom e1).val + ((η.asHom.app (2, 2)).hom e2).val = _
      rw [hu1, hc3]; exact Prod.ext (add_zero _) (zero_add _)
    rcases ((η.asHom.app (1, 1)).hom u2).property with ⟨c2, hc2⟩
    have hpair : (c2, c2) = (threeLineModuleEndScalar K η, c3) := hc2.trans (h2.trans hsum)
    exact (Prod.mk.inj hpair).1.symm.trans (Prod.mk.inj hpair).2
  subst hc13
  have hv_decomp : (⟨v.val, trivial⟩ : (threeLineModule K).obj (2, 2)) =
      v.val.1 • e1 + v.val.2 • e2 := by
    apply Subtype.ext; change v.val = (v.val.1 * 1 + v.val.2 * 0, v.val.1 * 0 + v.val.2 * 1); simp
  rw [threeLineModule_end_incl_val K η hpw v, hv_decomp, map_add, map_smul, map_smul]
  change v.val.1 • ((η.asHom.app (2, 2)).hom e1).val +
      v.val.2 • ((η.asHom.app (2, 2)).hom e2).val = _
  rw [hu1, hc3]; exact Prod.ext (by simp) (by simp)

/-- Explicit unital ring isomorphism `End (threeLineModule K) ≃+* Kᵐᵒᵖ` over any ring `K`: every
natural endomorphism of `threeLineModule K` acts by a single right scalar across all three lines. -/
def threeLineModuleEndRingEquiv (K : Type u) [Ring K] :
    End (threeLineModule K) ≃+* Kᵐᵒᵖ :=
  RingEquiv.symm
    { threeLineModuleEndFromOpposite K with
      invFun := fun η ↦ MulOpposite.op (threeLineModuleEndScalar K η)
      left_inv := fun c ↦ MulOpposite.unop_injective (threeLineModuleEndScalar_fromOpposite K c)
      right_inv := fun η ↦
        End.ext <| NatTrans.ext <| funext fun p ↦
          ModuleCat.hom_ext <| LinearMap.ext fun v ↦ Subtype.ext <| by
            change (v.val.1 * threeLineModuleEndScalar K η,
              v.val.2 * threeLineModuleEndScalar K η) = ((η.asHom.app p).hom v).val
            exact (threeLineModule_end_app_val K η p v).symm }

/-- Definitional characterization of `PaperLib.CategoryTheory.threeLineModuleEndRingEquiv` on
forward and inverse evaluations. -/
lemma threeLineModuleEndRingEquiv_def (K : Type u) [Ring K] :
    (∀ η : End (threeLineModule K),
      threeLineModuleEndRingEquiv K η = MulOpposite.op (threeLineModuleEndScalar K η)) ∧
    (∀ c : Kᵐᵒᵖ,
      (threeLineModuleEndRingEquiv K).symm c = threeLineModuleEndFromOpposite K c) := by
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `PaperLib.CategoryTheory.threeLineModuleEndRingEquiv`. -/
@[simp] lemma threeLineModuleEndRingEquiv_apply (K : Type u) [Ring K]
    (η : End (threeLineModule K)) :
    threeLineModuleEndRingEquiv K η = MulOpposite.op (threeLineModuleEndScalar K η) := by rfl

/-- Inverse evaluation of `PaperLib.CategoryTheory.threeLineModuleEndRingEquiv`. -/
@[simp] lemma threeLineModuleEndRingEquiv_symm_apply (K : Type u) [Ring K] (c : Kᵐᵒᵖ) :
    (threeLineModuleEndRingEquiv K).symm c = threeLineModuleEndFromOpposite K c := by rfl

/-- Over a commutative ring `K`, `End (threeLineModule K)` is canonically isomorphic to `K`. -/
def threeLineModuleEndCommRingEquiv (K : Type u) [CommRing K] : End (threeLineModule K) ≃+* K :=
  (threeLineModuleEndRingEquiv K).trans (RingEquiv.toOpposite K).symm

/-- Definitional unfolding of `PaperLib.CategoryTheory.threeLineModuleEndCommRingEquiv`. -/
lemma threeLineModuleEndCommRingEquiv_def (K : Type u) [CommRing K] :
    threeLineModuleEndCommRingEquiv K =
      (threeLineModuleEndRingEquiv K).trans (RingEquiv.toOpposite K).symm := by rfl

/-- Forward evaluation of `PaperLib.CategoryTheory.threeLineModuleEndCommRingEquiv`. -/
@[simp] lemma threeLineModuleEndCommRingEquiv_apply (K : Type u) [CommRing K]
    (η : End (threeLineModule K)) :
    threeLineModuleEndCommRingEquiv K η = threeLineModuleEndScalar K η := by rfl

/-- Inverse evaluation of `PaperLib.CategoryTheory.threeLineModuleEndCommRingEquiv`. -/
@[simp] lemma threeLineModuleEndCommRingEquiv_symm_apply (K : Type u) [CommRing K] (r : K) :
    (threeLineModuleEndCommRingEquiv K).symm r =
      threeLineModuleEndFromOpposite K (MulOpposite.op r) := by rfl

/-- Over any local ring `K`, the endomorphism ring `End (threeLineModule K)` is local. -/
theorem isLocalRing_end_threeLineModule (K : Type u) [Ring K] [IsLocalRing K] :
    IsLocalRing (End (threeLineModule K)) :=
  (threeLineModuleEndRingEquiv K).symm.isLocalRing

/-- Over any division ring `K`, `threeLineModule K` is indecomposable in
`(Fin 3 × Fin 3) ⥤ ModuleCat.{u} K`. -/
theorem indecomposable_threeLineModule (K : Type u) [DivisionRing K] :
    Indecomposable (threeLineModule K) := by
  have : IsLocalRing K := by
    classical
    exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
      if ha : a = 0 then Or.inr (by rw [ha, sub_zero]; exact isUnit_one)
      else Or.inl (IsUnit.mk0 a ha)
  have : IsLocalRing (End (threeLineModule K)) := isLocalRing_end_threeLineModule K
  exact TauCeti.indecomposable_of_isLocalRing_end

/-- At the top corner `(2, 2)`, the stalk `(threeLineModule K).obj (2, 2)` over a division ring `K`
has dimension `2`. -/
theorem rank_threeLineModule_top (K : Type u) [DivisionRing K] :
    Module.rank K ((threeLineModule K).obj (2, 2)) = 2 := by
  rw [(threeLineModuleObjTopLinearEquiv K).rank_eq, rank_prod', Module.rank_self]
  norm_num

/-- Every stalk of any interval persistence module `intervalModule K I` over a division ring `K`
has rank at most `1`. -/
theorem rank_intervalModule_obj_le_one {P : Type v} [Preorder P] (K : Type u) [DivisionRing K]
    (I : Set P) [I.OrdConnected] (p : P) :
    Module.rank K ((intervalModule K I).obj p) ≤ 1 := by
  by_cases hp : p ∈ I
  · rw [(intervalModuleObjLinearEquiv K hp).rank_eq, Module.rank_self]
  · have : Subsingleton ((intervalModule K I).obj p) :=
      subsingleton_intervalModule_obj_of_notMem K hp
    rw [rank_subsingleton']; exact zero_le_one

/-- Over any division ring `K`, the indecomposable persistence module `threeLineModule K` on
`Fin 3 × Fin 3` is not naturally isomorphic to any interval module `intervalModule K I`. -/
theorem not_nonempty_iso_threeLineModule_intervalModule (K : Type u) [DivisionRing K]
    (I : Set (Fin 3 × Fin 3)) [I.OrdConnected] :
    ¬ Nonempty (threeLineModule K ≅ intervalModule K I) := by
  rintro ⟨e⟩
  have heq : Module.rank K ((threeLineModule K).obj (2, 2)) =
      Module.rank K ((intervalModule K I).obj (2, 2)) :=
    (e.app (2, 2)).toLinearEquiv.rank_eq
  have hle : (2 : Cardinal.{u}) ≤ 1 := by
    rw [← rank_threeLineModule_top K, heq]
    exact rank_intervalModule_obj_le_one K I (2, 2)
  exact not_lt_of_ge hle (by norm_num)

/-- The biproduct `intervalModule K threeLineInterval₁ ⊞ intervalModule K threeLineInterval₂` of
the two poset-connected upset interval modules on `Fin 3 × Fin 3` is decomposable (not
indecomposable) over any division ring `K`. -/
theorem not_indecomposable_threeLineIntervalBiprod (K : Type u) [DivisionRing K] :
    ¬ Indecomposable
      (intervalModule K threeLineInterval₁ ⊞ intervalModule K threeLineInterval₂) := by
  intro hind
  rcases hind.2 (intervalModule K threeLineInterval₁) (intervalModule K threeLineInterval₂)
    (Iso.refl _) with h₁ | h₂
  · exact isPosetConnected_threeLineInterval₁.nonempty.ne_empty
      ((isZero_intervalModule_iff K threeLineInterval₁).mp h₁)
  · exact isPosetConnected_threeLineInterval₂.nonempty.ne_empty
      ((isZero_intervalModule_iff K threeLineInterval₂).mp h₂)

/-- `threeLineModule K` and
`intervalModule K threeLineInterval₁ ⊞ intervalModule K threeLineInterval₂` are non-isomorphic
persistence modules on `Fin 3 × Fin 3`. -/
theorem not_nonempty_iso_threeLineModule_biprod (K : Type u) [DivisionRing K] :
    ¬ Nonempty (threeLineModule K ≅
      intervalModule K threeLineInterval₁ ⊞ intervalModule K threeLineInterval₂) := by
  rintro ⟨e⟩
  exact not_indecomposable_threeLineIntervalBiprod K
    ((indecomposable_threeLineModule K).of_iso e)

/-- Because every transition morphism of `threeLineModule K` is a subspace inclusion (hence
injective), its rank invariant at `h : p ≤ q` equals the source stalk rank
`Module.rank K ((threeLineModule K).obj p)`. -/
theorem rankInvariant_threeLineModule_eq_rank_obj (K : Type u) [Ring K]
    {p q : Fin 3 × Fin 3} (h : p ≤ q) :
    rankInvariant (threeLineModule K) h = Module.rank K ((threeLineModule K).obj p) := by
  rw [rankInvariant_def]
  exact rank_range_of_injective _ (Submodule.inclusion_injective (threeLineSubmodule_mono K h))

/-- Biparameter rank-invariant incompleteness on `Fin 3 × Fin 3`: the non-isomorphic persistence
modules `threeLineModule K` (indecomposable) and
`intervalModule K threeLineInterval₁ ⊞ intervalModule K threeLineInterval₂` (decomposable) have
identical cardinal rank invariants at every comparable pair `p ≤ q` in `Fin 3 × Fin 3`. -/
theorem rankInvariant_threeLineModule_eq_biprod (K : Type u) [DivisionRing K]
    {p q : Fin 3 × Fin 3} (h : p ≤ q) :
    rankInvariant (threeLineModule K) h =
      rankInvariant
        (intervalModule K threeLineInterval₁ ⊞ intervalModule K threeLineInterval₂) h := by
  rw [rankInvariant_threeLineModule_eq_rank_obj K h, rankInvariant_biprod]
  by_cases hpU : p ∈ threeLineUpset
  · by_cases hp3 : 3 ≤ (p.1 : ℕ) + (p.2 : ℕ)
    · have hpI₁ : p ∈ threeLineInterval₁ :=
        ⟨hpU, by rintro rfl; exact absurd hp3 (by decide)⟩
      have hpI₂ : p ∈ threeLineInterval₂ :=
        ⟨hpU, by rintro rfl; exact absurd hp3 (by decide),
          by rintro rfl; exact absurd hp3 (by decide)⟩
      rw [rankInvariant_intervalModule_eq_one_of_mem K h hpI₁
          (isUpperSet_threeLineInterval₁ h hpI₁),
        rankInvariant_intervalModule_eq_one_of_mem K h hpI₂
          (isUpperSet_threeLineInterval₂ h hpI₂),
        (threeLineModuleObjUpperLinearEquiv K hp3).rank_eq, rank_prod', Module.rank_self]
    · have hsum2 : (p.1 : ℕ) + (p.2 : ℕ) = 2 := by rw [mem_threeLineUpset_iff] at hpU; omega
      have hp_cases : p = (2, 0) ∨ p = (1, 1) ∨ p = (0, 2) := by
        rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; change x + y = 2 at hsum2
        rcases (by omega : (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 2)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      rcases hp_cases with rfl | rfl | rfl
      · have hpI₁ : ((2, 0) : Fin 3 × Fin 3) ∈ threeLineInterval₁ := by simp
        rw [rankInvariant_intervalModule_eq_one_of_mem K h hpI₁
            (isUpperSet_threeLineInterval₁ h hpI₁),
          rankInvariant_intervalModule_eq_zero_of_notMem_left K h
            (by simp [mem_threeLineInterval₂_iff]),
          add_zero, (threeLineModuleObjTwoZeroLinearEquiv K).rank_eq, Module.rank_self]
      · have hpI₁ : ((1, 1) : Fin 3 × Fin 3) ∈ threeLineInterval₁ := by simp
        rw [rankInvariant_intervalModule_eq_one_of_mem K h hpI₁
            (isUpperSet_threeLineInterval₁ h hpI₁),
          rankInvariant_intervalModule_eq_zero_of_notMem_left K h
            (by simp [mem_threeLineInterval₂_iff]),
          add_zero, (threeLineModuleObjOneOneLinearEquiv K).rank_eq, Module.rank_self]
      · have hpI₂ : ((0, 2) : Fin 3 × Fin 3) ∈ threeLineInterval₂ := by
          simp [mem_threeLineInterval₂_iff]
        rw [rankInvariant_intervalModule_eq_zero_of_notMem_left K h (by simp),
          rankInvariant_intervalModule_eq_one_of_mem K h hpI₂
            (isUpperSet_threeLineInterval₂ h hpI₂), zero_add,
          (threeLineModuleObjZeroTwoLinearEquiv K).rank_eq, Module.rank_self]
  · have hsub : Subsingleton ((threeLineModule K).obj p) := by
      change Subsingleton (threeLineSubmodule K p)
      rw [threeLineSubmodule_eq_bot_of_notMem K hpU]; infer_instance
    rw [rankInvariant_intervalModule_eq_zero_of_notMem_left K h
        (fun hp₁ : p ∈ threeLineInterval₁ ↦ hpU hp₁.1),
      rankInvariant_intervalModule_eq_zero_of_notMem_left K h
        (fun hp₂ : p ∈ threeLineInterval₂ ↦ hpU hp₂.1),
      add_zero, rank_subsingleton']

end BiparameterIncompleteness

end PaperLib.CategoryTheory
