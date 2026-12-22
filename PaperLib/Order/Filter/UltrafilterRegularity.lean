/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.HausdorffUltrafilter
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.Order.Filter.Bases.Basic

import Mathlib.Analysis.Real.Cardinality
import PaperLib.Topology.SelectionPrinciples.GammaSets

/-!
# Booth's Lemma, Regular Ultrafilters, and the Di Nasso–Forti Non-Regularity Theorem

This module develops Booth's pseudointersection lemma under Martin's Axiom, constructs
continuum-avoiding selective ultrafilters and infinite pairwise non-Rudin–Keisler-equivalent
families of selective and Hausdorff ultrafilters under `MA` and `CH`, develops regular and
$\kappa$-regular filters (`Filter.IsRegularOn`, `Filter.IsRegular`, `Filter.IsKappaRegular`),
constructs free regular ultrafilters on every infinite type, and proves the Di Nasso–Forti
theorem showing that no Hausdorff ultrafilter can be $I$-regular whenever $I$ has cardinality at
least that of a filter basis for some free ultrafilter on $\mathbb{N}$ (and hence no Hausdorff
ultrafilter on $\mathbb{R}$ is regular).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Filter.IsRegularOn`: $I$-regularity of a filter `F : Filter α`, asserting a point-finite family
  `E : I → Set α` of members of `F`.
* `Filter.IsRegular`: regularity of a filter `F : Filter α` (`F.IsRegularOn α`).
* `Filter.IsKappaRegular`: $\kappa$-regularity of a filter `F : Filter α`
  (`F.IsRegularOn κ.ord.ToType`).

## Main results

* `Ultrafilter.exists_infinite_pseudointersection_of_martinsAxiom`: Booth's lemma under
  `Cardinal.MartinsAxiomFull.{0}` for any family of fewer than $\mathfrak{c}$ subsets of
  $\mathbb{N}$ with infinite finite intersections.
* `Ultrafilter.exists_isSelective_not_rudinKeislerLe_of_martinsAxiomFull`,
  `Ultrafilter.exists_nat_pairwise_non_rudinKeislerEquiv_isSelective_of_martinsAxiomFull`,
  `Ultrafilter.exists_nat_pairwise_non_rudinKeislerEquiv_isSelective_of_continuumHypothesis`,
  `Ultrafilter.exists_nat_pairwise_non_rudinKeislerEquiv_isFree_isHausdorff_of_martinsAxiomFull`,
  `Ultrafilter.exists_nat_pairwise_non_rudinKeislerEquiv_isFree_isHausdorff_of_continuumHypothesis`:
  infinite families of pairwise non-Rudin–Keisler-equivalent selective and free Hausdorff
  ultrafilters under Martin's Axiom and the Continuum Hypothesis.
* `Filter.IsRegularOn.mono_filter`, `Filter.IsRegularOn.of_injective`,
  `Filter.IsRegularOn.of_card_le`, `Filter.isRegular_map_equiv_iff`,
  `Filter.isKappaRegular_iff_isRegularOn_of_card_eq`, `Filter.not_isRegular_pure`: monotonicity,
  index pullback, bijection invariance, and non-regularity of principal filters on infinite types.
* `Ultrafilter.IsFree.isRegular_nat`, `Ultrafilter.exists_isFree_isRegular`: regularity of free
  ultrafilters on $\mathbb{N}$ and existence of free regular ultrafilters on every infinite type.
* `Ultrafilter.IsHausdorff.not_isRegularOn_of_hasBasis_card_le`,
  `Ultrafilter.IsHausdorff.not_isRegular_of_hasBasis_card_le`,
  `Ultrafilter.IsHausdorff.not_isRegular_real`: Di Nasso–Forti's non-regularity theorem for
  Hausdorff ultrafilters on index types of cardinality at least that of any basis of a free
  ultrafilter on $\mathbb{N}$ (and $\mathbb{R}$).
* `Filter.exists_isRegular_nontrivial`, `Filter.exists_not_isRegular_nontrivial`: positive and
  negative regularity witnesses on $\mathbb{N}$.

## References

* D. Booth, *Ultrafilters on a countable set*, Ann. Math. Logic **2** (1970), 1–24,
  `doi:10.1016/0003-4843(70)90005-7`.
* W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Springer, 1974,
  `ISBN 3-540-06604-7`, `doi:10.1007/978-3-642-65780-1`.
* K. Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, 1980,
  `ISBN 978-0-444-85401-8`.
* T. Jech, *Set Theory*, Springer, 2003, `ISBN 978-3-540-44085-7`,
  `doi:10.1007/3-540-44761-x`.
* M. Di Nasso and M. Forti, *Hausdorff ultrafilters*, Proc. Amer. Math. Soc. **134** (2006),
  1809–1818, `doi:10.1090/s0002-9939-06-08433-4`.
* A. Blass, *Combinatorial Cardinal Characteristics of the Continuum*, in *Handbook of Set Theory*,
  Springer, 2010, `doi:10.1007/978-1-4020-5764-9_7`.
* Marco Forti, *A topological interpretation of three Leibnizian principles within the
  functional extensions*, arXiv:1712.06901 (2018) (source licensed under CC BY 4.0).

## Tags

ultrafilter, regular ultrafilter, Martin's axiom, Booth's lemma, selective ultrafilter,
Hausdorff ultrafilter
-/

public section

open Cardinal Set

namespace Ultrafilter

section BoothLemma

/-- **Booth's Lemma under Martin's Axiom**: if a family `A : ι → Set ℕ` of fewer than
$\mathfrak{c}$ subsets of $\mathbb{N}$ has infinite finite intersections, then under
`Cardinal.MartinsAxiomFull.{0}` it admits an infinite pseudointersection `X ⊆ ℕ` (with `X \ A i`
finite for every `i : ι`). -/
theorem exists_infinite_pseudointersection_of_martinsAxiom.{u} {ι : Type u} {A : ι → Set ℕ}
    (hinf : ∀ F : Finset ι, (⋂ i ∈ F, A i).Infinite)
    (hMA : Cardinal.MartinsAxiomFull.{0}) (hcard : #ι < (𝔠 : Cardinal.{u})) :
    ∃ X : Set ℕ, X.Infinite ∧ ∀ i : ι, (X \ A i).Finite := by
  classical
  have hle_set : Cardinal.lift.{0, u} #ι ≤ Cardinal.lift.{u, 0} #(Set ℕ) := by
    have hset : #(Set ℕ) = (𝔠 : Cardinal.{0}) := by simp
    rw [hset, Cardinal.lift_continuum, Cardinal.lift_id']
    exact hcard.le
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp hle_set
  have : Small.{0} ι := small_of_injective f.injective
  let ι₀ : Type := Shrink.{0} ι
  let e : ι ≃ ι₀ := equivShrink ι
  have hcard₀ : #ι₀ < (𝔠 : Cardinal.{0}) := by
    rw [← Cardinal.lift_lt.{0, u}, Cardinal.lift_continuum]
    have heq : Cardinal.lift.{u, 0} #ι₀ = #ι := by
      simpa using (Cardinal.lift_mk_eq'.mpr ⟨e⟩).symm
    rwa [heq]
  have hsfip : Forcing.HasStrongFinInter (A ∘ e.symm) := fun F ↦ by
    have hEq : (⋂ i ∈ F, (A ∘ e.symm) i) = ⋂ j ∈ F.image e.symm, A j := by
      ext x
      simp
    rw [hEq]
    exact hinf (F.image e.symm)
  obtain ⟨X, hX_inf, hX_fin⟩ :=
    Forcing.exists_pseudoIntersection_of_martinsAxiom
      (Cardinal.martinsAxiomFull_iff.mp hMA #ι₀ hcard₀) le_rfl hsfip
  exact ⟨X, hX_inf, fun i ↦ by simpa using hX_fin (e i)⟩

end BoothLemma

section SelectiveFamilies

private lemma card_sub_lt_of_ord_toType.{u} {κ : Cardinal.{u}} (b : κ.ord.ToType) :
    #{s : κ.ord.ToType // s < b} < κ := by
  let o : Ordinal.{u} := (Ordinal.ToType.mk.symm b).val
  have ho : o < κ.ord := (Ordinal.ToType.mk.symm b).property
  have hcard : o.card < κ := Cardinal.lt_ord.mp ho
  have heq : #{s : κ.ord.ToType // s < b} = #o.ToType := Cardinal.mk_congr
    { toFun := fun x ↦ Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x.val).val,
        (Ordinal.ToType.mk.symm.lt_iff_lt).mpr x.property⟩
      invFun := fun y ↦ ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).val,
        (Ordinal.ToType.mk.symm y).property.trans ho⟩, by
        rw [← Ordinal.ToType.mk.apply_symm_apply b, Ordinal.ToType.mk.lt_iff_lt]
        exact (Ordinal.ToType.mk.symm y).property⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by simp }
  simpa [Cardinal.mk_toType, heq] using hcard

private lemma exists_infinite_subset_notMem_ultrafilter {Y : Set ℕ} (hY : Y.Infinite)
    (V : Ultrafilter ℕ) :
    ∃ Z ⊆ Y, Z.Infinite ∧ Z ∉ V := by
  let e : ℕ → ℕ := Nat.nth (· ∈ Y)
  have he_inj : Function.Injective e := Nat.nth_injective hY
  let Y₀ : Set ℕ := Set.range (fun k : ℕ ↦ e (2 * k))
  let Y₁ : Set ℕ := Set.range (fun k : ℕ ↦ e (2 * k + 1))
  have hY₀_sub : Y₀ ⊆ Y := by
    rintro _ ⟨k, rfl⟩
    exact Nat.nth_mem_of_infinite hY _
  have hY₁_sub : Y₁ ⊆ Y := by
    rintro _ ⟨k, rfl⟩
    exact Nat.nth_mem_of_infinite hY _
  have hY₀_inf : Y₀.Infinite := Set.infinite_range_of_injective fun i j hij ↦ by
    have hinj := he_inj hij
    omega
  have hY₁_inf : Y₁.Infinite := Set.infinite_range_of_injective fun i j hij ↦ by
    have hinj := he_inj hij
    omega
  have hdisj : Disjoint Y₀ Y₁ := by
    rw [Set.disjoint_iff_forall_ne]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hEq
    have hinj := he_inj hEq
    omega
  by_cases hmem : Y₀ ∈ V
  · refine ⟨Y₁, hY₁_sub, hY₁_inf, fun hmem₁ ↦ V.empty_notMem ?_⟩
    have hbot : Y₀ ∩ Y₁ ∈ V := Filter.inter_mem hmem hmem₁
    rwa [hdisj.inter_eq] at hbot
  · exact ⟨Y₀, hY₀_sub, hY₀_inf, hmem⟩

private lemma exists_infinite_subset_const_or_injOn {X : Set ℕ} (hX : X.Infinite) (g : ℕ → ℕ) :
    ∃ Y ⊆ X, Y.Infinite ∧ ((∃ c : ℕ, ∀ y ∈ Y, g y = c) ∨ Set.InjOn g Y) := by
  classical
  by_cases hc : ∃ c : ℕ, (X ∩ g ⁻¹' {c}).Infinite
  · rcases hc with ⟨c, hinf⟩
    exact ⟨X ∩ g ⁻¹' {c}, Set.inter_subset_left, hinf, Or.inl ⟨c, fun _ hy ↦ hy.2⟩⟩
  · have hfin_fib : ∀ c : ℕ, (X ∩ g ⁻¹' {c}).Finite := fun c ↦
      Set.not_infinite.mp fun hinf ↦ hc ⟨c, hinf⟩
    have hinf_img : (g '' X).Infinite := fun hfin ↦ hX ((hfin.biUnion fun c _ ↦ hfin_fib c).subset
      fun x hx ↦ Set.mem_biUnion ⟨x, hx, rfl⟩ ⟨hx, rfl⟩)
    choose pick hpickX hpick_eq using fun k : ℕ ↦
      (Set.mem_image g X _).mp (Nat.nth_mem_of_infinite hinf_img k)
    have hpick_inj : Function.Injective pick := fun i j hij ↦
      Nat.nth_injective hinf_img ((hpick_eq i).symm.trans ((congrArg g hij).trans (hpick_eq j)))
    refine ⟨Set.range pick, ?_, Set.infinite_range_of_injective hpick_inj, Or.inr ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact hpickX k
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hEq
      exact congrArg pick (Nat.nth_injective hinf_img
        ((hpick_eq i).symm.trans (hEq.trans (hpick_eq j))))

private lemma exists_selective_step_set.{u, v} {ι : Type u} {T : Type v} [LinearOrder T]
    (hMA : Cardinal.MartinsAxiomFull.{0}) (W : ι → Ultrafilter ℕ)
    (b : T) (hcard_b : #{a : T // a < b} < (𝔠 : Cardinal.{v}))
    (fam : Set.Iio b → Set ℕ)
    (hinf_fam : ∀ a : Set.Iio b, (fam a).Infinite)
    (hdiff_fam : ∀ a₁ a₂ : Set.Iio b, a₁ ≤ a₂ → (fam a₂ \ fam a₁).Finite)
    (g : ℕ → ℕ) (opt : Option (ι × (ℕ → ℕ))) :
    ∃ Y : Set ℕ,
      Y.Infinite ∧
      (∀ a : Set.Iio b, (Y \ fam a).Finite) ∧
      ((∃ c : ℕ, ∀ y ∈ Y, g y = c) ∨ Set.InjOn g Y) ∧
      (∀ i π, opt = some (i, π) → Y ∉ Ultrafilter.map π (W i)) := by
  classical
  have hfin_inter : ∀ F : Finset (Set.Iio b), (⋂ a ∈ F, fam a).Infinite := fun F ↦ by
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simpa using Set.infinite_univ
    · let m : Set.Iio b := F.max' hFne
      have hdiff_fin : (fam m \ ⋂ a ∈ F, fam a).Finite := by
        have hEq : fam m \ ⋂ a ∈ F, fam a = ⋃ a ∈ F, (fam m \ fam a) := by
          ext x
          simp
        exact hEq ▸ F.finite_toSet.biUnion fun a ha ↦ hdiff_fam a m (F.le_max' a ha)
      exact fun hfin ↦ hinf_fam m ((hdiff_fin.union hfin).subset fun x hx ↦
        (em (x ∈ ⋂ a ∈ F, fam a)).symm.imp (fun hnot ↦ ⟨hx, hnot⟩) id)
  obtain ⟨P, hP_inf, hP_pseudo⟩ :=
    exists_infinite_pseudointersection_of_martinsAxiom hfin_inter hMA hcard_b
  have hZ : ∃ Z ⊆ P, Z.Infinite ∧
      ∀ i π, opt = some (i, π) → Z ∉ Ultrafilter.map π (W i) := by
    cases opt with
    | none => exact ⟨P, Subset.rfl, hP_inf, fun _ _ h ↦ by cases h⟩
    | some pair =>
      obtain ⟨Z, hZP, hZinf, hZnot⟩ :=
        exists_infinite_subset_notMem_ultrafilter hP_inf (Ultrafilter.map pair.2 (W pair.1))
      refine ⟨Z, hZP, hZinf, fun i π hEq ↦ ?_⟩
      cases hEq
      exact hZnot
  obtain ⟨Z, hZP, hZinf, hZnot⟩ := hZ
  obtain ⟨Y, hYZ, hYinf, hYg⟩ := exists_infinite_subset_const_or_injOn hZinf g
  refine ⟨Y, hYinf, fun a ↦ (hP_pseudo a).subset (Set.sdiff_subset_sdiff_left (hYZ.trans hZP)),
    hYg, fun i π hEq hmem ↦ hZnot i π hEq (Filter.mem_of_superset hmem hYZ)⟩

/-- Under full Martin's Axiom `Cardinal.MartinsAxiomFull.{0}`, for any family
`W : ι → Ultrafilter ℕ` indexed by a type `ι` of cardinality `#ι ≤ 𝔠`, there exists a selective
ultrafilter `U : Ultrafilter ℕ` that is not Rudin–Keisler reducible to any `W i`. -/
theorem exists_isSelective_not_rudinKeislerLe_of_martinsAxiomFull.{u} {ι : Type u}
    (hι : #ι ≤ (𝔠 : Cardinal.{u})) (W : ι → Ultrafilter ℕ)
    (hMA : Cardinal.MartinsAxiomFull.{0}) :
    ∃ U : Ultrafilter ℕ, U.IsSelective ∧ ∀ i : ι, ¬ U.RudinKeislerLe (W i) := by
  classical
  -- Step 1: Enumerate all selectivity and Rudin–Keisler avoidance tasks in order type `𝔠.ord`.
  let T : Type u := (𝔠 : Cardinal.{u}).ord.ToType
  let Task : Type u := ULift.{u} (ℕ → ℕ) × Option (ι × ULift.{u} (ℕ → ℕ))
  have hT_card : #T = (𝔠 : Cardinal.{u}) := Cardinal.mk_ord_toType _
  have hTask_card : #Task = (𝔠 : Cardinal.{u}) := by
    have hnat : #(ULift.{u} (ℕ → ℕ)) = (𝔠 : Cardinal.{u}) := by
      rw [Cardinal.mk_uLift]
      have h0 : #(ℕ → ℕ) = (𝔠 : Cardinal.{0}) := by simp
      rw [h0, Cardinal.lift_continuum]
    have hprod : #(ι × ULift.{u} (ℕ → ℕ)) ≤ (𝔠 : Cardinal.{u}) := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hnat]
      calc
        #ι * (𝔠 : Cardinal.{u}) ≤ (𝔠 : Cardinal.{u}) * (𝔠 : Cardinal.{u}) :=
          mul_le_mul' hι le_rfl
        _ = (𝔠 : Cardinal.{u}) := Cardinal.mul_eq_self Cardinal.aleph0_le_continuum
    have hopt_le : #(Option (ι × ULift.{u} (ℕ → ℕ))) ≤ (𝔠 : Cardinal.{u}) := by
      rw [Cardinal.mk_option]
      calc
        #(ι × ULift.{u} (ℕ → ℕ)) + 1 ≤ (𝔠 : Cardinal.{u}) + 1 := add_le_add hprod le_rfl
        _ ≤ (𝔠 : Cardinal.{u}) + (𝔠 : Cardinal.{u}) :=
          add_le_add le_rfl (one_le_aleph0.trans Cardinal.aleph0_le_continuum)
        _ = (𝔠 : Cardinal.{u}) := Cardinal.add_eq_self Cardinal.aleph0_le_continuum
    have hopt_ge : (1 : Cardinal.{u}) ≤ #(Option (ι × ULift.{u} (ℕ → ℕ))) := by
      simp
    dsimp only [Task]
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hnat]
    refine le_antisymm ?_ ?_
    · calc
        (𝔠 : Cardinal.{u}) * #(Option (ι × ULift.{u} (ℕ → ℕ))) ≤
            (𝔠 : Cardinal.{u}) * (𝔠 : Cardinal.{u}) := mul_le_mul' le_rfl hopt_le
        _ = (𝔠 : Cardinal.{u}) := Cardinal.mul_eq_self Cardinal.aleph0_le_continuum
    · calc
        (𝔠 : Cardinal.{u}) = (𝔠 : Cardinal.{u}) * 1 := (mul_one _).symm
        _ ≤ (𝔠 : Cardinal.{u}) * #(Option (ι × ULift.{u} (ℕ → ℕ))) := mul_le_mul' le_rfl hopt_ge
  obtain ⟨e⟩ := Cardinal.eq.mp (hT_card.trans hTask_card.symm)
  let taskFun : T → (ℕ → ℕ) := fun b ↦ (e b).1.down
  let taskOpt : T → Option (ι × (ℕ → ℕ)) := fun b ↦ (e b).2.map fun p ↦ (p.1, p.2.down)
  -- Step 2: Build a `⊆*`-decreasing chain of infinite sets handling each task by recursion.
  let GoodChainBelow (b : T) (fam : Set.Iio b → Set ℕ) : Prop :=
    (∀ a : Set.Iio b, (fam a).Infinite) ∧
      ∀ a₁ a₂ : Set.Iio b, a₁ ≤ a₂ → (fam a₂ \ fam a₁).Finite
  let step : ∀ b : T, (∀ a < b, Set ℕ) → Set ℕ := fun b rec ↦
    let fam : Set.Iio b → Set ℕ := fun a ↦ rec a.val a.property
    if hgood : GoodChainBelow b fam then
      (exists_selective_step_set hMA W b (card_sub_lt_of_ord_toType b) fam hgood.1 hgood.2
        (taskFun b) (taskOpt b)).choose
    else Set.univ
  let wfT : WellFounded (· < · : T → T → Prop) := IsWellOrder.wf
  let X : T → Set ℕ := WellFounded.fix wfT step
  have hchain : ∀ b : T, (X b).Infinite ∧ (∀ a < b, (X b \ X a).Finite) ∧
      ((∃ c : ℕ, ∀ y ∈ X b, taskFun b y = c) ∨ Set.InjOn (taskFun b) (X b)) ∧
      (∀ i π, taskOpt b = some (i, π) → X b ∉ Ultrafilter.map π (W i)) := fun b ↦
    wfT.induction (C := fun b ↦ (X b).Infinite ∧ (∀ a < b, (X b \ X a).Finite) ∧
      ((∃ c : ℕ, ∀ y ∈ X b, taskFun b y = c) ∨ Set.InjOn (taskFun b) (X b)) ∧
      (∀ i π, taskOpt b = some (i, π) → X b ∉ Ultrafilter.map π (W i))) b fun b ih ↦ by
      let fam : Set.Iio b → Set ℕ := fun a ↦ X a.val
      have hgood : GoodChainBelow b fam := ⟨fun a ↦ (ih a.val a.property).1, fun a₁ a₂ hle ↦ by
        rcases lt_or_eq_of_le (Subtype.coe_le_coe.mpr hle) with hlt | hEq
        · exact (ih a₂.val a₂.property).2.1 a₁.val hlt
        · simp [fam, hEq]⟩
      have hstep_b : X b = step b (fun a _ ↦ X a) := WellFounded.fix_eq wfT step b
      dsimp only [step] at hstep_b
      rw [dite_eq_left hgood] at hstep_b
      have hspec := (exists_selective_step_set hMA W b (card_sub_lt_of_ord_toType b)
        fam hgood.1 hgood.2 (taskFun b) (taskOpt b)).choose_spec
      rw [hstep_b]
      exact ⟨hspec.1, fun a hab ↦ hspec.2.1 ⟨a, hab⟩, hspec.2.2.1, hspec.2.2.2⟩
  -- Step 3: Extend the generated proper filter to an ultrafilter and verify all tasks.
  have hle_diff : ∀ {a b : T}, a ≤ b → (X b \ X a).Finite := fun hab ↦
    (lt_or_eq_of_le hab).elim (fun hlt ↦ (hchain _).2.1 _ hlt) fun hEq ↦ by simp [hEq]
  let F : Filter ℕ := Filter.cofinite ⊓ ⨅ b : T, Filter.principal (X b)
  have hF_neBot : F.NeBot := by
    have : Nonempty T := ⟨e.symm (ULift.up (fun _ ↦ 0), none)⟩
    have hd : Directed (· ≥ ·) (fun b : T ↦ Filter.cofinite ⊓ Filter.principal (X b)) :=
      fun a b ↦ by
        have hsub : ∀ {c : T}, c ≤ max a b →
            Filter.cofinite ⊓ Filter.principal (X (max a b)) ≤
              Filter.cofinite ⊓ Filter.principal (X c) := fun hc S hS ↦ by
          rw [Filter.mem_inf_principal] at hS ⊢
          have hcof : (X (max a b) \ X _)ᶜ ∈ Filter.cofinite :=
            Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hle_diff hc)
          filter_upwards [hS, hcof] with x hxS hnot hxmax
          exact hxS (Classical.byContradiction fun hnotX ↦ hnot ⟨hxmax, hnotX⟩)
        exact ⟨max a b, hsub (le_max_left a b), hsub (le_max_right a b)⟩
    rw [show F = ⨅ b : T, (Filter.cofinite ⊓ Filter.principal (X b)) from inf_iInf]
    refine Filter.iInf_neBot_of_directed hd fun b ↦ Filter.inf_principal_neBot_iff.mpr fun S hS ↦ ?_
    by_contra hnot
    exact (hchain b).1 ((Filter.mem_cofinite.mp hS).subset fun x hx hxS ↦ hnot ⟨x, hxS, hx⟩)
  obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
  refine ⟨U, isSelective_iff.mpr ⟨hUF.trans inf_le_left, fun g ↦ ?_⟩, fun i hRK ↦ ?_⟩
  · let b : T := e.symm (ULift.up g, none)
    have hXbU : X b ∈ U := hUF (inf_le_right.trans
      (iInf_le (fun a : T ↦ Filter.principal (X a)) b) (Filter.mem_principal_self (X b)))
    have heb : taskFun b = g :=
      congrArg (ULift.down ∘ Prod.fst) (e.apply_symm_apply (ULift.up g, none))
    rcases (hchain b).2.2.1 with ⟨c, hc⟩ | hinj
    · exact Or.inl (Filter.isBoundedMod_iff.mpr ⟨c, Filter.mem_of_superset hXbU fun y hy ↦
        le_of_eq (heb ▸ hc y hy)⟩)
    · exact Or.inr (Filter.isInjMod_iff.mpr ⟨X b, hXbU, heb ▸ hinj⟩)
  · rcases rudinKeislerLe_iff.mp hRK with ⟨π, hmap⟩
    let b : T := e.symm (ULift.up id, some (i, ULift.up π))
    have hXbU : X b ∈ U := hUF (inf_le_right.trans
      (iInf_le (fun a : T ↦ Filter.principal (X a)) b) (Filter.mem_principal_self (X b)))
    have hXb_not : X b ∉ Ultrafilter.map π (W i) :=
      (hchain b).2.2.2 i π (by simp [taskOpt, b])
    exact hXb_not (hmap ▸ hXbU)

private noncomputable def selectiveSeqAux (hMA : Cardinal.MartinsAxiomFull.{0}) :
    ∀ n : ℕ, Fin n → Ultrafilter ℕ
  | 0 => Fin.elim0
  | n + 1 =>
    let prev := selectiveSeqAux hMA n
    have hfin_le : #(Fin n) ≤ (𝔠 : Cardinal.{0}) :=
      (Cardinal.mk_lt_aleph0_iff.mpr inferInstance).le.trans Cardinal.aleph0_le_continuum
    let next := (exists_isSelective_not_rudinKeislerLe_of_martinsAxiomFull hfin_le prev hMA).choose
    Fin.snoc prev next

private lemma selectiveSeqAux_spec (hMA : Cardinal.MartinsAxiomFull.{0}) (n : ℕ) :
    let next := selectiveSeqAux hMA (n + 1) (Fin.last n)
    next.IsSelective ∧ ∀ k : Fin n, ¬ next.RudinKeislerLe (selectiveSeqAux hMA n k) := by
  have hfin_le : #(Fin n) ≤ (𝔠 : Cardinal.{0}) :=
    (Cardinal.mk_lt_aleph0_iff.mpr inferInstance).le.trans Cardinal.aleph0_le_continuum
  have hspec :=
    (exists_isSelective_not_rudinKeislerLe_of_martinsAxiomFull hfin_le
      (selectiveSeqAux hMA n) hMA).choose_spec
  simpa [selectiveSeqAux, Fin.snoc_last] using hspec

private lemma selectiveSeqAux_castSucc (hMA : Cardinal.MartinsAxiomFull.{0}) (n : ℕ)
    (k : Fin n) :
    selectiveSeqAux hMA (n + 1) k.castSucc = selectiveSeqAux hMA n k := by
  simp [selectiveSeqAux, Fin.snoc_castSucc]

private lemma selectiveSeqAux_eq_of_lt (hMA : Cardinal.MartinsAxiomFull.{0}) :
    ∀ (m : ℕ) (k : ℕ) (hk : k < m),
      selectiveSeqAux hMA m ⟨k, hk⟩ = selectiveSeqAux hMA (k + 1) (Fin.last k)
  | 0, _, hk => (Nat.not_lt_zero _ hk).elim
  | m + 1, k, hk => by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · have hcast : (⟨k, hk⟩ : Fin (m + 1)) = (⟨k, hlt⟩ : Fin m).castSucc := rfl
      rw [hcast, selectiveSeqAux_castSucc]
      exact selectiveSeqAux_eq_of_lt hMA m k hlt
    · rfl

/-- Under full Martin's Axiom `Cardinal.MartinsAxiomFull.{0}`, there exists a sequence of selective
ultrafilters on $\mathbb{N}$ that are pairwise non-Rudin–Keisler-equivalent. -/
theorem exists_nat_pairwise_non_rudinKeislerEquiv_isSelective_of_martinsAxiomFull
    (hMA : Cardinal.MartinsAxiomFull.{0}) :
    ∃ U : ℕ → Ultrafilter ℕ,
      (∀ n : ℕ, (U n).IsSelective) ∧ Pairwise (fun m n ↦ ¬ (U m).RudinKeislerEquiv (U n)) := by
  let U : ℕ → Ultrafilter ℕ := fun n ↦ selectiveSeqAux hMA (n + 1) (Fin.last n)
  refine ⟨U, fun n ↦ (selectiveSeqAux_spec hMA n).1, fun m n hne ↦ ?_⟩
  have hnot_lt : ∀ {a b : ℕ}, a < b → ¬ (U a).RudinKeislerEquiv (U b) := fun {a b} hab hEq ↦ by
    have hnot : ¬ (U b).RudinKeislerLe (selectiveSeqAux hMA b ⟨a, hab⟩) :=
      (selectiveSeqAux_spec hMA b).2 ⟨a, hab⟩
    have ha_eq : selectiveSeqAux hMA b ⟨a, hab⟩ = U a :=
      selectiveSeqAux_eq_of_lt hMA b a hab
    exact hnot (ha_eq ▸ hEq.symm.rudinKeislerLe)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hnot_lt hlt
  · exact fun hEq ↦ hnot_lt hgt hEq.symm

/-- Under the Continuum Hypothesis `Cardinal.ContinuumHypothesis`, there exists a sequence of
selective ultrafilters on $\mathbb{N}$ that are pairwise non-Rudin–Keisler-equivalent. -/
theorem exists_nat_pairwise_non_rudinKeislerEquiv_isSelective_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ U : ℕ → Ultrafilter ℕ,
      (∀ n : ℕ, (U n).IsSelective) ∧ Pairwise (fun m n ↦ ¬ (U m).RudinKeislerEquiv (U n)) :=
  exists_nat_pairwise_non_rudinKeislerEquiv_isSelective_of_martinsAxiomFull hCH.martinsAxiomFull

private lemma nonempty_equiv_nat_of_countable_infinite (α : Type*) [Countable α] [Infinite α] :
    Nonempty (ℕ ≃ α) :=
  Cardinal.lift_mk_eq'.mp (by simp [Cardinal.mk_eq_aleph0])

/-- Under full Martin's Axiom `Cardinal.MartinsAxiomFull.{0}`, every countably infinite type
$\alpha$ admits a sequence of free Hausdorff ultrafilters that are pairwise
non-Rudin–Keisler-equivalent. -/
theorem exists_nat_pairwise_non_rudinKeislerEquiv_isFree_isHausdorff_of_martinsAxiomFull
    {α : Type*} [Countable α] [Infinite α] (hMA : Cardinal.MartinsAxiomFull.{0}) :
    ∃ U : ℕ → Ultrafilter α,
      (∀ n : ℕ, (U n).IsFree ∧ (U n).IsHausdorff) ∧
        Pairwise (fun m n ↦ ¬ (U m).RudinKeislerEquiv (U n)) := by
  obtain ⟨e⟩ := nonempty_equiv_nat_of_countable_infinite α
  obtain ⟨V, hV_sel, hV_pair⟩ :=
    exists_nat_pairwise_non_rudinKeislerEquiv_isSelective_of_martinsAxiomFull hMA
  let U : ℕ → Ultrafilter α := fun n ↦ Ultrafilter.map e (V n)
  refine ⟨U, fun n ↦ ?_, fun m n hmn hEq ↦ ?_⟩
  · have heq : (U n).RudinKeislerEquiv (V n) := RudinKeislerEquiv.of_equiv e (V n)
    refine ⟨(isFree_iff (U n)).mpr (heq.rudinKeislerLe_symm.le_cofinite (hV_sel n).le_cofinite),
      (isHausdorff_map_equiv_iff e).mpr (hV_sel n).isHausdorff⟩
  · have hVm : (V m).RudinKeislerEquiv (U m) := (RudinKeislerEquiv.of_equiv e (V m)).symm
    have hUn : (U n).RudinKeislerEquiv (V n) := RudinKeislerEquiv.of_equiv e (V n)
    exact hV_pair hmn ((hVm.trans hEq).trans hUn)

/-- Under the Continuum Hypothesis `Cardinal.ContinuumHypothesis`, every countably infinite type
$\alpha$ admits a sequence of free Hausdorff ultrafilters that are pairwise
non-Rudin–Keisler-equivalent. -/
theorem exists_nat_pairwise_non_rudinKeislerEquiv_isFree_isHausdorff_of_continuumHypothesis
    {α : Type*} [Countable α] [Infinite α] (hCH : Cardinal.ContinuumHypothesis) :
    ∃ U : ℕ → Ultrafilter α,
      (∀ n : ℕ, (U n).IsFree ∧ (U n).IsHausdorff) ∧
        Pairwise (fun m n ↦ ¬ (U m).RudinKeislerEquiv (U n)) :=
  exists_nat_pairwise_non_rudinKeislerEquiv_isFree_isHausdorff_of_martinsAxiomFull
    hCH.martinsAxiomFull

end SelectiveFamilies

end Ultrafilter

namespace Filter

section RegularFilters

/-- A filter `F` on `α` is **$I$-regular** (`Filter.IsRegularOn F I`) if there exists a family
`E : I → Set α` of members of `F` such that every element `a : α` belongs to only finitely many
`E i`. -/
@[expose]
def IsRegularOn {α : Type*} (F : Filter α) (I : Type*) : Prop :=
  ∃ E : I → Set α, (∀ i : I, E i ∈ F) ∧ ∀ a : α, {i : I | a ∈ E i}.Finite

/-- Definitional equality characterizing `Filter.IsRegularOn`. -/
theorem isRegularOn_def {α I : Type*} (F : Filter α) :
    F.IsRegularOn I = ∃ E : I → Set α, (∀ i : I, E i ∈ F) ∧ ∀ a : α, {i : I | a ∈ E i}.Finite :=
  rfl

/-- Logical equivalence unfolding `Filter.IsRegularOn`. -/
theorem isRegularOn_iff {α I : Type*} {F : Filter α} :
    F.IsRegularOn I ↔
      ∃ E : I → Set α, (∀ i : I, E i ∈ F) ∧ ∀ a : α, {i : I | a ∈ E i}.Finite :=
  Iff.rfl

/-- A filter `F` on `α` is **regular** (`Filter.IsRegular F`) if it is `α`-regular
(`F.IsRegularOn α`). -/
@[expose]
def IsRegular {α : Type*} (F : Filter α) : Prop :=
  F.IsRegularOn α

/-- Definitional equality characterizing `Filter.IsRegular`. -/
theorem isRegular_def {α : Type*} (F : Filter α) :
    F.IsRegular = F.IsRegularOn α :=
  rfl

/-- Logical equivalence unfolding `Filter.IsRegular`. -/
@[simp, grind =]
theorem isRegular_iff {α : Type*} {F : Filter α} :
    F.IsRegular ↔ F.IsRegularOn α :=
  Iff.rfl

/-- A filter `F` on `α` is **$\kappa$-regular** (`Filter.IsKappaRegular F κ`) if it is
`κ.ord.ToType`-regular. -/
@[expose]
def IsKappaRegular {α : Type*} (F : Filter α) (κ : Cardinal) : Prop :=
  F.IsRegularOn κ.ord.ToType

/-- Definitional equality characterizing `Filter.IsKappaRegular`. -/
theorem isKappaRegular_def {α : Type*} (F : Filter α) (κ : Cardinal) :
    F.IsKappaRegular κ = F.IsRegularOn κ.ord.ToType :=
  rfl

/-- Logical equivalence unfolding `Filter.IsKappaRegular`. -/
@[simp, grind =]
theorem isKappaRegular_iff {α : Type*} {F : Filter α} {κ : Cardinal} :
    F.IsKappaRegular κ ↔ F.IsRegularOn κ.ord.ToType :=
  Iff.rfl

/-- Downward filter monotonicity of `Filter.IsRegularOn`: if `F ≤ G` and `G.IsRegularOn I`, then
`F.IsRegularOn I`. -/
theorem IsRegularOn.mono_filter {α I : Type*} {F G : Filter α} (hFG : F ≤ G)
    (hG : G.IsRegularOn I) : F.IsRegularOn I := by
  rcases isRegularOn_iff.mp hG with ⟨E, hEG, hfin⟩
  exact isRegularOn_iff.mpr ⟨E, fun i ↦ hFG (hEG i), hfin⟩

/-- Downward filter monotonicity of `Filter.IsRegular`: if `F ≤ G` and `G.IsRegular`, then
`F.IsRegular`. -/
theorem IsRegular.mono_filter {α : Type*} {F G : Filter α} (hFG : F ≤ G)
    (hG : G.IsRegular) : F.IsRegular :=
  isRegular_iff.mpr ((isRegular_iff.mp hG).mono_filter hFG)

/-- Downward filter monotonicity of `Filter.IsKappaRegular`: if `F ≤ G` and `G.IsKappaRegular κ`,
then `F.IsKappaRegular κ`. -/
theorem IsKappaRegular.mono_filter {α : Type*} {F G : Filter α} {κ : Cardinal} (hFG : F ≤ G)
    (hG : G.IsKappaRegular κ) : F.IsKappaRegular κ :=
  isKappaRegular_iff.mpr ((isKappaRegular_iff.mp hG).mono_filter hFG)

/-- Pullback of `Filter.IsRegularOn` along an injective map `e : J → I`: if `F.IsRegularOn I`
and `e : J → I` is injective, then `F.IsRegularOn J`. -/
theorem IsRegularOn.of_injective {α I J : Type*} {F : Filter α} {e : J → I}
    (he : Function.Injective e) (hF : F.IsRegularOn I) : F.IsRegularOn J := by
  rcases isRegularOn_iff.mp hF with ⟨E, hEF, hfin⟩
  exact isRegularOn_iff.mpr ⟨fun j ↦ E (e j), fun j ↦ hEF (e j),
    fun a ↦ (hfin a).preimage he.injOn⟩

/-- Cardinality monotonicity of `Filter.IsRegularOn`: if `Cardinal.lift #J ≤ Cardinal.lift #I`
and `F.IsRegularOn I`, then `F.IsRegularOn J`. -/
theorem IsRegularOn.of_card_le.{u, v} {α : Type*} {I : Type u} {J : Type v} {F : Filter α}
    (hcard : Cardinal.lift.{u, v} #J ≤ Cardinal.lift.{v, u} #I) (hF : F.IsRegularOn I) :
    F.IsRegularOn J := by
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hcard
  exact hF.of_injective e.injective

/-- Index equivalence invariance of `Filter.IsRegularOn`. -/
theorem isRegularOn_iff_of_equiv {α I J : Type*} (e : I ≃ J) {F : Filter α} :
    F.IsRegularOn I ↔ F.IsRegularOn J :=
  ⟨fun hI ↦ hI.of_injective e.symm.injective, fun hJ ↦ hJ.of_injective e.injective⟩

/-- Equivalence pushforward invariance of `Filter.IsRegularOn`. -/
theorem isRegularOn_map_equiv_iff {α β I : Type*} (e : α ≃ β) {F : Filter α} :
    (Filter.map e F).IsRegularOn I ↔ F.IsRegularOn I := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases isRegularOn_iff.mp h with ⟨E, hEF, hfin⟩
    refine isRegularOn_iff.mpr ⟨fun i ↦ e ⁻¹' E i, fun i ↦ Filter.mem_map.mp (hEF i), fun a ↦ ?_⟩
    exact hfin (e a)
  · rcases isRegularOn_iff.mp h with ⟨E, hEF, hfin⟩
    refine isRegularOn_iff.mpr ⟨fun i ↦ e '' E i, fun i ↦ ?_, fun b ↦ ?_⟩
    · rw [Filter.mem_map, e.preimage_image]
      exact hEF i
    · have hEq : {i : I | b ∈ e '' E i} = {i : I | e.symm b ∈ E i} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        refine ⟨?_, fun hb ↦ ⟨e.symm b, hb, e.apply_symm_apply b⟩⟩
        rintro ⟨a, ha, rfl⟩
        rwa [e.symm_apply_apply]
      rw [hEq]
      exact hfin (e.symm b)

/-- Bijection pushforward invariance of `Filter.IsRegular`. -/
theorem isRegular_map_equiv_iff {α β : Type*} (e : α ≃ β) {F : Filter α} :
    (Filter.map e F).IsRegular ↔ F.IsRegular := by
  rw [isRegular_iff, isRegular_iff]
  exact (isRegularOn_map_equiv_iff e).trans (isRegularOn_iff_of_equiv e.symm)

/-- Equivalence between `Filter.IsKappaRegular` and `Filter.IsRegularOn I` for any index type `I`
of cardinality `κ`. -/
theorem isKappaRegular_iff_isRegularOn_of_card_eq {α : Type*} {I : Type*} {κ : Cardinal}
    (hI : #I = κ) {F : Filter α} :
    F.IsKappaRegular κ ↔ F.IsRegularOn I := by
  rw [isKappaRegular_iff]
  obtain ⟨e⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans hI.symm)
  exact isRegularOn_iff_of_equiv e

/-- Downward cardinal monotonicity of `Filter.IsKappaRegular`. -/
theorem IsKappaRegular.mono_card {α : Type*} {F : Filter α} {μ κ : Cardinal} (hμκ : μ ≤ κ)
    (hF : F.IsKappaRegular κ) : F.IsKappaRegular μ := by
  rw [isKappaRegular_iff] at hF ⊢
  have hcard : #μ.ord.ToType ≤ #κ.ord.ToType := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]
    exact hμκ
  exact hF.of_card_le (by simpa using hcard)

/-- On an infinite type `α`, no principal filter `pure a` is regular. -/
theorem not_isRegular_pure {α : Type*} [Infinite α] (a : α) :
    ¬ (pure a : Filter α).IsRegular := by
  rw [isRegular_iff, isRegularOn_iff]
  rintro ⟨E, hE, hfin⟩
  have huniv : (Set.univ : Set α).Finite := by
    have hEq : {i : α | a ∈ E i} = Set.univ := Set.eq_univ_of_forall fun i ↦ hE i
    exact hEq ▸ hfin a
  exact Set.infinite_univ huniv

end RegularFilters

end Filter

namespace Ultrafilter

section RegularUltrafilters

/-- Every free ultrafilter on $\mathbb{N}$ is regular. -/
theorem IsFree.isRegular_nat {U : Ultrafilter ℕ} (hU : U.IsFree) :
    (U : Filter ℕ).IsRegular := by
  rw [Filter.isRegular_iff, Filter.isRegularOn_iff]
  refine ⟨fun n : ℕ ↦ Set.Ici n, fun n ↦ ?_, fun a ↦ ?_⟩
  · refine ((isFree_iff U).mp hU) (Filter.mem_cofinite.mpr ?_)
    rw [Set.compl_Ici]
    exact Set.finite_lt_nat n
  · have hEq : {n : ℕ | a ∈ Set.Ici n} = Set.Iic a := by
      ext n
      rfl
    rw [hEq]
    exact Set.finite_le_nat a

/-- Under standard Lean axioms, every infinite type $\alpha$ admits a free regular ultrafilter. -/
theorem exists_isFree_isRegular {α : Type*} [Infinite α] :
    ∃ U : Ultrafilter α, U.IsFree ∧ (U : Filter α).IsRegular := by
  classical
  -- Step 1: Form the directed family of filters on `Finset α` containing `{s | a ∈ s}`.
  let E : α → Set (Finset α) := fun a ↦ {s : Finset α | a ∈ s}
  let g : Finset α → Filter (Finset α) :=
    fun A ↦ Filter.cofinite ⊓ Filter.principal (⋂ a ∈ A, E a)
  have hd : Directed (· ≥ ·) g := fun A₁ A₂ ↦ by
    refine ⟨A₁ ∪ A₂, ?_, ?_⟩
    · refine inf_le_inf_left _ (Filter.principal_mono.mpr ?_)
      exact Set.biInter_mono Finset.subset_union_left fun _ _ ↦ Subset.rfl
    · refine inf_le_inf_left _ (Filter.principal_mono.mpr ?_)
      exact Set.biInter_mono Finset.subset_union_right fun _ _ ↦ Subset.rfl
  have hne : ∀ A : Finset α, (g A).NeBot := fun A ↦ by
    refine Filter.inf_principal_neBot_iff.mpr fun B hB ↦ ?_
    have hBc_fin : (Bᶜ : Set (Finset α)).Finite := Filter.mem_cofinite.mp hB
    have hUnion_fin : (⋃ s ∈ Bᶜ, (s : Set α)).Finite :=
      hBc_fin.biUnion fun s _ ↦ s.finite_toSet
    obtain ⟨b, hb⟩ := (Set.infinite_univ.sdiff hUnion_fin).nonempty
    refine ⟨insert b A, ?_, ?_⟩
    · by_contra hnotB
      exact hb.2 (Set.mem_biUnion hnotB (Finset.mem_insert_self b A))
    · refine Set.mem_iInter₂.mpr fun a ha ↦ ?_
      exact Finset.mem_insert_of_mem ha
  -- Step 2: Extend the infimum to a free `α`-regular ultrafilter on `Finset α` and transport.
  have hbase_neBot : (⨅ A : Finset α, g A).NeBot := Filter.iInf_neBot_of_directed hd hne
  obtain ⟨V, hVF⟩ := Ultrafilter.exists_le (⨅ A : Finset α, g A)
  have hV_free : V.IsFree := by
    rw [isFree_iff]
    refine hVF.trans (le_trans (iInf_le g ∅) inf_le_left)
  have hV_reg_α : (V : Filter (Finset α)).IsRegularOn α := by
    rw [Filter.isRegularOn_iff]
    refine ⟨E, fun a ↦ hVF (le_trans (iInf_le g {a}) inf_le_right ?_), fun s ↦ ?_⟩
    · simp [Filter.mem_principal, E]
    · have hEq : {a : α | s ∈ E a} = (s : Set α) := rfl
      rw [hEq]
      exact s.finite_toSet
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_finset_of_infinite α)
  let U : Ultrafilter α := Ultrafilter.map e V
  refine ⟨U, ?_, ?_⟩
  · exact (isFree_iff U).mpr
      ((RudinKeislerEquiv.of_equiv e V).rudinKeislerLe_symm.le_cofinite ((isFree_iff V).mp hV_free))
  · have hV_reg : (V : Filter (Finset α)).IsRegular :=
      Filter.isRegular_iff.mpr (hV_reg_α.of_injective e.injective)
    rw [← Filter.isRegular_map_equiv_iff e] at hV_reg
    exact hV_reg

end RegularUltrafilters

section DiNassoFortiNonRegularity

/-- **Di Nasso–Forti Non-Regularity Theorem** (Di Nasso–Forti, 2006): if `U : Ultrafilter α` is
Hausdorff and `V : Ultrafilter ℕ` is a free ultrafilter admitting a filter basis `ℬ` with
`Cardinal.lift.{v, 0} #ℬ ≤ Cardinal.lift.{0, v} #I`, then `(U : Filter α)` is not `I`-regular. -/
theorem IsHausdorff.not_isRegularOn_of_hasBasis_card_le.{u, v} {α : Type u} {I : Type v}
    {U : Ultrafilter α} (hU : U.IsHausdorff) {V : Ultrafilter ℕ} {ℬ : Set (Set ℕ)}
    (hV_free : V.IsFree) (hbasis : (V : Filter ℕ).HasBasis (· ∈ ℬ) id)
    (hcard : Cardinal.lift.{v, 0} #ℬ ≤ Cardinal.lift.{0, v} #I) :
    ¬ (U : Filter α).IsRegularOn I := by
  classical
  -- Step 1: Pull back a putative `I`-regular family to `ℬ` and pick two selectors `f ≠ g`.
  intro hreg
  have hreg_ℬ : (U : Filter α).IsRegularOn ℬ := hreg.of_card_le hcard
  rcases Filter.isRegularOn_iff.mp hreg_ℬ with ⟨E, hEU, hfin⟩
  have hpair : ∀ a : α, ∃ x y : ℕ,
      x ∈ (⋂ b ∈ {b : ℬ | a ∈ E b}, (b : Set ℕ)) ∧
      y ∈ (⋂ b ∈ {b : ℬ | a ∈ E b}, (b : Set ℕ)) ∧ x ≠ y := fun a ↦ by
    have hV_mem : (⋂ b ∈ {b : ℬ | a ∈ E b}, (b : Set ℕ)) ∈ V := by
      refine (Filter.biInter_mem (hfin a)).mpr fun b _ ↦ ?_
      exact hbasis.mem_iff.mpr ⟨b.val, b.property, Subset.rfl⟩
    have hV_inf : (⋂ b ∈ {b : ℬ | a ∈ E b}, (b : Set ℕ)).Infinite := fun hfin_S ↦
      (isFree_iff_notMem_of_finite V).mp hV_free _ hfin_S hV_mem
    obtain ⟨x, hx, y, hy, hxy⟩ := hV_inf.nontrivial
    exact ⟨x, y, hx, hy, hxy⟩
  choose f g hf_mem hg_mem hne using hpair
  -- Step 2: Both pushforwards equal `V`, contradicting Hausdorffness of `U`.
  have hmap_eq_V : ∀ φ : α → ℕ,
      (∀ a : α, φ a ∈ ⋂ b ∈ {b : ℬ | a ∈ E b}, (b : Set ℕ)) →
      Ultrafilter.map φ U = V := fun φ hφ ↦ by
    ext S
    have hV_le : ∀ T : Set ℕ, T ∈ V → T ∈ Ultrafilter.map φ U := fun T hTV ↦ by
      obtain ⟨b₀, hb₀, hb₀T⟩ := hbasis.mem_iff.mp hTV
      rw [Ultrafilter.mem_map]
      refine Filter.mem_of_superset (hEU ⟨b₀, hb₀⟩) fun a ha ↦ ?_
      exact hb₀T (Set.mem_iInter₂.mp (hφ a) ⟨b₀, hb₀⟩ ha)
    refine ⟨fun hSU ↦ ?_, hV_le S⟩
    by_contra hSnV
    have hSc_map : Sᶜ ∈ Ultrafilter.map φ U := hV_le Sᶜ (V.compl_mem_iff_notMem.mpr hSnV)
    exact (Ultrafilter.map φ U).empty_notMem
      (Set.inter_compl_self S ▸ Filter.inter_mem hSU hSc_map)
  have hmap_fg : Ultrafilter.map f U = Ultrafilter.map g U :=
    (hmap_eq_V f hf_mem).trans (hmap_eq_V g hg_mem).symm
  have heq : {a : α | f a = g a} ∈ U := hU.eqOn_mem_of_map_eq hmap_fg
  obtain ⟨a, ha⟩ := Filter.nonempty_of_mem heq
  exact hne a ha

/-- **Di Nasso–Forti Non-Regularity Theorem** (self-indexed form, Di Nasso–Forti, 2006): if
`U : Ultrafilter α` is Hausdorff and `V : Ultrafilter ℕ` is a free ultrafilter admitting a filter
basis `ℬ` with `Cardinal.lift.{u, 0} #ℬ ≤ Cardinal.lift.{0, u} #α`, then `(U : Filter α)` is not
regular. -/
theorem IsHausdorff.not_isRegular_of_hasBasis_card_le.{u} {α : Type u} {U : Ultrafilter α}
    (hU : U.IsHausdorff) {V : Ultrafilter ℕ} {ℬ : Set (Set ℕ)}
    (hV_free : V.IsFree) (hbasis : (V : Filter ℕ).HasBasis (· ∈ ℬ) id)
    (hcard : Cardinal.lift.{u, 0} #ℬ ≤ Cardinal.lift.{0, u} #α) :
    ¬ (U : Filter α).IsRegular := by
  rw [Filter.isRegular_iff]
  exact hU.not_isRegularOn_of_hasBasis_card_le hV_free hbasis hcard

/-- No Hausdorff ultrafilter on $\mathbb{R}$ is regular. -/
theorem IsHausdorff.not_isRegular_real {U : Ultrafilter ℝ} (hU : U.IsHausdorff) :
    ¬ (U : Filter ℝ).IsRegular := by
  let V : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let ℬ : Set (Set ℕ) := (V : Filter ℕ).sets
  have hbasis : (V : Filter ℕ).HasBasis (· ∈ ℬ) id :=
    Filter.hasBasis_iff.mpr fun t ↦
      ⟨fun ht ↦ ⟨t, ht, Subset.rfl⟩, fun ⟨_, hs, hst⟩ ↦ Filter.mem_of_superset hs hst⟩
  refine hU.not_isRegular_of_hasBasis_card_le (Ultrafilter.isFree_hyperfilter ℕ) hbasis ?_
  rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real]
  calc
    #ℬ ≤ #(Set ℕ) := Cardinal.mk_set_le ℬ
    _ = (𝔠 : Cardinal.{0}) := by simp

end DiNassoFortiNonRegularity

end Ultrafilter

namespace Filter

section Witnesses

/-- There exists a nontrivial type carrying a proper regular filter (namely $\mathbb{N}$). -/
theorem exists_isRegular_nontrivial :
    ∃ (α : Type) (F : Filter α), Nontrivial α ∧ F.NeBot ∧ F.IsRegular :=
  let ⟨U, _, hreg⟩ := Ultrafilter.exists_isFree_isRegular (α := ℕ)
  ⟨ℕ, (U : Filter ℕ), inferInstance, U.neBot, hreg⟩

/-- There exists a nontrivial type carrying a proper non-regular filter (namely $\mathbb{N}$). -/
theorem exists_not_isRegular_nontrivial :
    ∃ (α : Type) (F : Filter α), Nontrivial α ∧ F.NeBot ∧ ¬ F.IsRegular :=
  ⟨ℕ, (pure 0 : Filter ℕ), inferInstance, Filter.pure_neBot, not_isRegular_pure 0⟩

end Witnesses

end Filter
