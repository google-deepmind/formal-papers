/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Dimension.MichaelSelection
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.InductiveDimension.Classes

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import PaperLib.Topology.Dimension.RetractSpectrum
import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.Instances.BrouwerCantor
import PaperLib.Topology.Metrizable.CardinalInvariants
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Shchepin's Characterization of Cantor Cubes

This module proves Shchepin's internal topological characterization of Cantor cubes
(E. V. Shchepin, *Functors and uncountable powers of compacta*, Uspekhi Mat. Nauk 36 (1981),
3–62, Theorem 1): every compact Hausdorff zero-dimensional space $X$ of infinite topological weight
$\aleph_0 \le w(X)$ that is an absolute extensor for zero-dimensional compacta and satisfies
$\chi(x, X) = w(X)$ for every $x \in X$ is homeomorphic to a Cantor cube $I \to \mathrm{Bool}$ with
$\#I = w(X)$.

We also provide the specialization to absolute extensors for all spaces of Lebesgue covering
dimension at most $0$.

## Main declarations

- `TopologicalSpace.exists_homeomorph_cantorCube_of_isAbsoluteExtensorForCompactZeroDim`:
  Shchepin's characterization of Cantor cubes for `IsAbsoluteExtensorForCompactZeroDim`.
- `TopologicalSpace.exists_homeomorph_cantorCube_of_isAbsoluteExtensorForZeroDim`:
  corollary for `IsAbsoluteExtensorForZeroDim`.

## References

* E. Shchepin, V. Valov, *On homogeneity of Cantor cubes*, arXiv:2109.07214 (2021) (source
  licensed under CC0 1.0).
-/

public section

open Cardinal Filter Function Ordinal Set Topology

namespace TopologicalSpace

universe u

section OrdinalAndTowerHelpers

private noncomputable def towerZeroIdx {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ) :
    τ.ord.ToType :=
  Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans hunc)⟩

private lemma ord_succ_lt {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ) (α : τ.ord.ToType) :
    α < Order.succ α := by
  have hsucc_lt : Order.succ (Ordinal.ToType.mk.symm α).val < τ.ord :=
    (Cardinal.isSuccLimit_ord hunc.le).succ_lt (Ordinal.ToType.mk.symm α).property
  let β : τ.ord.ToType :=
    Ordinal.ToType.mk ⟨Order.succ (Ordinal.ToType.mk.symm α).val, hsucc_lt⟩
  have hαβ : α < β := by
    rw [← Ordinal.ToType.mk.apply_symm_apply α]
    exact Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (Order.lt_succ _))
  exact Order.lt_succ_of_not_isMax (not_isMax_of_lt hαβ)

private lemma ord_zero_le {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ) (α : τ.ord.ToType) :
    towerZeroIdx hunc ≤ α := by
  rw [← Ordinal.ToType.mk.apply_symm_apply α]
  exact Ordinal.ToType.mk.le_iff_le.mpr (Subtype.mk_le_mk.mpr bot_le)

private lemma ord_succ_eq_of_eq {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ)
    {γ β : τ.ord.ToType} (h : Order.succ γ = Order.succ β) : γ = β := by
  have hlt := ord_succ_lt hunc
  rcases lt_trichotomy γ β with hlt' | heq | hgt
  · exfalso
    exact not_lt_of_ge ((le_of_eq h.symm).trans (Order.succ_le_of_lt hlt')) (hlt β)
  · exact heq
  · exfalso
    exact not_lt_of_ge ((le_of_eq h).trans (Order.succ_le_of_lt hgt)) (hlt γ)

private lemma mk_Iio_ord_toType_lt {A : Type u} (α : (#A).ord.ToType) :
    #(Set.Iio α) < #A := by
  let e := (Ordinal.ToType.mk (o := (#A).ord)).symm
  have hinj : Function.Injective (fun p : ULift.{u + 1} (Set.Iio α) ↦
      (⟨(e p.down.val).val, e.strictMono p.down.property⟩ : Set.Iio (e α).val)) := fun _ _ h ↦
    ULift.ext (Subtype.ext (e.injective (Subtype.ext
      (congrArg (fun q : Set.Iio (e α).val ↦ q.val) h))))
  have hlt : Ordinal.card (e α).val < #A := Cardinal.lt_ord.mp (e α).property
  exact Cardinal.lift_lt.mp <| (Cardinal.mk_le_of_injective hinj).trans_lt <|
    (Ordinal.cardinalMk_Iio (e α).val).trans_lt <| Cardinal.lift_lt.mpr hlt

private lemma card_Iic_ord_mul_aleph0_lt {A : Type u} (hunc : Cardinal.aleph0 < #A)
    (α : (#A).ord.ToType) : (#(Set.Iio α) + 1) * Cardinal.aleph0 < #A :=
  Cardinal.mul_lt_of_lt hunc.le
    (Cardinal.add_lt_of_lt hunc.le (mk_Iio_ord_toType_lt α) (Cardinal.one_lt_aleph0.trans hunc))
    hunc

private lemma card_Iio_succ_eq_add_one {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ)
    {β α : τ.ord.ToType} (hβ : Order.succ β = α) :
    #(Set.Iio α) = #(Set.Iio β) + 1 := by
  have hlt : β < α := hβ ▸ ord_succ_lt hunc β
  have heq : Set.Iio α = insert β (Set.Iio β) := by
    ext γ
    simp only [Set.mem_Iio, Set.mem_insert_iff]
    refine ⟨fun hγ ↦ eq_or_lt_of_le (Order.le_of_lt_succ (hβ.symm ▸ hγ)), fun hγ ↦ ?_⟩
    rcases hγ with rfl | hγβ
    · exact hlt
    · exact hγβ.trans hlt
  rw [heq, Cardinal.mk_insert (lt_irrefl β)]

private lemma aleph0_le_card_Iio_limit {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ)
    {α : τ.ord.ToType} (hlim : α ≠ towerZeroIdx hunc ∧ ∀ β, Order.succ β ≠ α) :
    Cardinal.aleph0 ≤ #(Set.Iio α) := by
  let seq : ℕ → Set.Iio α := Nat.rec
    ⟨towerZeroIdx hunc, lt_of_le_of_ne (ord_zero_le hunc α) hlim.1.symm⟩
    fun _ prev ↦ ⟨Order.succ prev.val,
      lt_of_le_of_ne (Order.succ_le_of_lt prev.property) (hlim.2 prev.val)⟩
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦
    Subtype.mk_lt_mk.mpr (ord_succ_lt hunc (seq n).val)
  have hinj : Function.Injective (fun n : ULift.{u} ℕ ↦ seq n.down) :=
    fun _ _ h ↦ ULift.ext (hmono.injective h)
  simpa using Cardinal.mk_le_of_injective hinj

private lemma exists_transfinite_retract_filtration_bool {A : Type u}
    {P : Set (A → Bool)} (hP : IsClosed P) (r : C(A → Bool, P))
    (hr : ∀ x : P, r x.val = x) (hunc : Cardinal.aleph0 < #A)
    (hcharP : ∀ x : P, pointCharacter x = #A) :
    ∃ A_seq : (#A).ord.ToType → Set A,
      (⋃ α, A_seq α) = Set.univ ∧
      Monotone A_seq ∧
      A_seq (towerZeroIdx hunc) = ∅ ∧
      (∀ α, IsRetractAdmissible r (A_seq α)) ∧
      (∀ α, (A_seq (Order.succ α) \ A_seq α).Countable ∧
        (A_seq (Order.succ α) \ A_seq α).Infinite ∧
        ∀ (x : A → Bool), x ∈ P → ∀ (I_fin : Finset ↥(A_seq (Order.succ α) \ A_seq α)),
          ∃ y ∈ P, (A_seq α).domRestrict y = (A_seq α).domRestrict x ∧
            (∀ d ∈ I_fin, y d.val = x d.val) ∧
            ∃ d : ↥(A_seq (Order.succ α) \ A_seq α), y d.val ≠ x d.val) ∧
      (∀ α, (α ≠ towerZeroIdx hunc ∧ ∀ β, Order.succ β ≠ α) →
        A_seq α = ⋃ γ : Set.Iio α, A_seq γ.val) := by
  classical
  let τ : Cardinal.{u} := #A
  let I : Type u := τ.ord.ToType
  have hI : #I = #A := Cardinal.mk_ord_toType τ
  obtain ⟨eAI⟩ := Cardinal.eq.mp hI.symm
  let α₀ : I := towerZeroIdx hunc
  let Inv (α : I) (S : Set A) : Prop :=
    #S ≤ (#(Set.Iio α) + 1) * Cardinal.aleph0 ∧ IsRetractAdmissible r S
  have hInv_lt : ∀ {α : I} {S : Set A}, Inv α S → #S < #A := fun h ↦
    h.1.trans_lt (card_Iic_ord_mul_aleph0_lt hunc _)
  let Node (α : I) := {S : Set A // Inv α S}
  have hempty_card : #(∅ : Set A) ≤ (#(Set.Iio α₀) + 1) * Cardinal.aleph0 := by simp
  let succInv (β α : I) (hβ : Order.succ β = α) (prev : Node β) : Node α :=
    let ex := exists_countable_no_isolated_retract_step hP r hr hunc hcharP
      (eAI.symm β) (hInv_lt prev.property) prev.property.2
    let C_set : Set A := ex.choose
    ⟨C_set, by
      have hCB_cnt : (C_set \ prev.val).Countable := ex.choose_spec.2.2.1
      have hCun : C_set ⊆ prev.val ∪ (C_set \ prev.val) := fun a ha ↦
        by_cases (fun h : a ∈ prev.val ↦ Or.inl h) (fun h ↦ Or.inr ⟨ha, h⟩)
      have hdiff_le : #(C_set \ prev.val : Set A) ≤ Cardinal.aleph0 :=
        Cardinal.le_aleph0_iff_set_countable.mpr hCB_cnt
      calc #C_set ≤ #(prev.val ∪ (C_set \ prev.val) : Set A) := Cardinal.mk_le_mk_of_subset hCun
        _ ≤ #(prev.val : Set A) + #(C_set \ prev.val : Set A) := Cardinal.mk_union_le _ _
        _ ≤ (#(Set.Iio β) + 1) * Cardinal.aleph0 + Cardinal.aleph0 :=
            add_le_add prev.property.1 hdiff_le
        _ = ((#(Set.Iio β) + 1) + 1) * Cardinal.aleph0 := by simp [add_mul]
        _ ≤ (#(Set.Iio α) + 1) * Cardinal.aleph0 :=
            mul_le_mul_of_nonneg_right
              (add_le_add (card_Iio_succ_eq_add_one hunc hβ).ge le_rfl) zero_le,
      ex.choose_spec.2.2.2.2.2.1⟩
  let limInv (α : I) (hlim : α ≠ α₀ ∧ ∀ β, Order.succ β ≠ α)
      (rec : ∀ γ : I, γ < α → Node γ) : Node α :=
    let U : Set A := ⋃ γ : Set.Iio α, (rec γ.val γ.property).val
    have hU_card : #U ≤ (#(Set.Iio α) + 1) * Cardinal.aleph0 := by
      have hinf : Cardinal.aleph0 ≤ #(Set.Iio α) := aleph0_le_card_Iio_limit hunc hlim
      have hadd1 : #(Set.Iio α) + 1 = #(Set.Iio α) :=
        Cardinal.add_eq_left hinf (Cardinal.one_le_aleph0.trans hinf)
      calc #U ≤ Cardinal.sum fun γ : Set.Iio α ↦ #(rec γ.val γ.property).val :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum fun _ : Set.Iio α ↦ (#(Set.Iio α) + 1) * Cardinal.aleph0 := by
            refine Cardinal.sum_le_sum _ _ fun γ ↦ ?_
            refine (rec γ.val γ.property).property.1.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
            refine add_le_add (Cardinal.mk_le_mk_of_subset fun δ hδ ↦ ?_) le_rfl
            exact Set.mem_Iio.mpr ((Set.mem_Iio.mp hδ).trans (Set.mem_Iio.mp γ.property))
        _ = #(Set.Iio α) * ((#(Set.Iio α) + 1) * Cardinal.aleph0) := Cardinal.sum_const' _ _
        _ = (#(Set.Iio α) * #(Set.Iio α)) * Cardinal.aleph0 := by rw [hadd1, mul_assoc]
        _ = #(Set.Iio α) * Cardinal.aleph0 := by rw [Cardinal.mul_eq_self hinf]
        _ ≤ (#(Set.Iio α) + 1) * Cardinal.aleph0 :=
            mul_le_mul_of_nonneg_right le_self_add zero_le
    have hU_adm : IsRetractAdmissible r U :=
      isRetractAdmissible_iUnion r fun γ ↦ (rec γ.val γ.property).property.2
    ⟨U, hU_card, hU_adm⟩
  let step : ∀ α : I, (∀ γ : I, γ < α → Node γ) → Node α := fun α rec ↦
    if h0 : α = α₀ then
      ⟨∅, h0 ▸ hempty_card, isRetractAdmissible_empty r⟩
    else if hsucc : ∃ β : I, Order.succ β = α then
      have hlt : hsucc.choose < α := by
        have h1 := ord_succ_lt hunc hsucc.choose
        rwa [hsucc.choose_spec] at h1
      succInv hsucc.choose α hsucc.choose_spec (rec hsucc.choose hlt)
    else
      limInv α ⟨h0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩ rec
  let nodes : ∀ α : I, Node α := wellFounded_lt.fix step
  let A_seq : I → Set A := fun α ↦ (nodes α).val
  have hnodes_zero : A_seq α₀ = ∅ := by
    have hfix : nodes α₀ = step α₀ fun γ _ ↦ nodes γ :=
      WellFounded.fix_eq wellFounded_lt step α₀
    exact congrArg Subtype.val (hfix.trans (dite_eq_left rfl))
  have hnodes_succ (β : I) :
      A_seq (Order.succ β) =
        (exists_countable_no_isolated_retract_step hP r hr hunc hcharP
          (eAI.symm β) (hInv_lt (nodes β).property) (nodes β).property.2).choose := by
    have hne0 : Order.succ β ≠ α₀ := fun h ↦ by
      have hlt' : β < α₀ := h ▸ ord_succ_lt hunc β
      exact not_lt_of_ge (ord_zero_le hunc β) hlt'
    have hsucc : ∃ γ : I, Order.succ γ = Order.succ β := ⟨β, rfl⟩
    have hfix : nodes (Order.succ β) = step (Order.succ β) fun γ _ ↦ nodes γ :=
      WellFounded.fix_eq wellFounded_lt step (Order.succ β)
    have hstep : step (Order.succ β) (fun γ _ ↦ nodes γ) =
        succInv hsucc.choose (Order.succ β) hsucc.choose_spec (nodes hsucc.choose) := by
      dsimp only [step]
      rw [dite_eq_right hne0, dite_eq_left hsucc]
    have hγβ : hsucc.choose = β := ord_succ_eq_of_eq hunc hsucc.choose_spec
    have hsuc_eq : A_seq (Order.succ β) =
        (succInv hsucc.choose (Order.succ β) hsucc.choose_spec (nodes hsucc.choose)).val :=
      congrArg Subtype.val (hfix.trans hstep)
    rw [hsuc_eq]
    dsimp only [succInv]
    congr 1
    rw [hγβ]
  have hnodes_lim (α : I) (hlim : α ≠ α₀ ∧ ∀ β, Order.succ β ≠ α) :
      A_seq α = ⋃ γ : Set.Iio α, A_seq γ.val := by
    have hnot : ¬ ∃ β : I, Order.succ β = α := fun ⟨β, hβ⟩ ↦ hlim.2 β hβ
    have hfix : nodes α = step α fun γ _ ↦ nodes γ := WellFounded.fix_eq wellFounded_lt step α
    have hstep : step α (fun γ _ ↦ nodes γ) =
        limInv α ⟨hlim.1, fun β hβ ↦ hnot ⟨β, hβ⟩⟩ (fun γ _ ↦ nodes γ) := by
      dsimp only [step]
      rw [dite_eq_right hlim.1, dite_eq_right hnot]
    exact congrArg Subtype.val (hfix.trans hstep)
  have hsucc_props (β : I) :
      A_seq β ⊆ A_seq (Order.succ β) ∧
      eAI.symm β ∈ A_seq (Order.succ β) ∧
      (A_seq (Order.succ β) \ A_seq β).Countable ∧
      (A_seq (Order.succ β) \ A_seq β).Infinite ∧
      (∀ (x : A → Bool), x ∈ P → ∀ (I_fin : Finset ↥(A_seq (Order.succ β) \ A_seq β)),
        ∃ y ∈ P, (A_seq β).domRestrict y = (A_seq β).domRestrict x ∧
          (∀ d ∈ I_fin, y d.val = x d.val) ∧
          ∃ d : ↥(A_seq (Order.succ β) \ A_seq β), y d.val ≠ x d.val) := by
    have heq := hnodes_succ β
    let ex := exists_countable_no_isolated_retract_step hP r hr hunc hcharP
      (eAI.symm β) (hInv_lt (nodes β).property) (nodes β).property.2
    have hspec := ex.choose_spec
    have h1 : A_seq β ⊆ A_seq (Order.succ β) := heq ▸ hspec.1
    have h2 : eAI.symm β ∈ A_seq (Order.succ β) := heq ▸ hspec.2.1
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · rw [heq]; exact hspec.2.2.1
    · rw [heq]; exact hspec.2.2.2.1
    · rw [heq]; exact hspec.2.2.2.2.2.2
  have hmono : Monotone A_seq := by
    suffices h : ∀ α γ : I, γ ≤ α → A_seq γ ⊆ A_seq α from fun γ α hγα ↦ h α γ hγα
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro γ hγα
      rcases eq_or_lt_of_le hγα with rfl | hlt
      · exact Subset.rfl
      · by_cases h0 : α = α₀
        · have hlt' : γ < α₀ := h0 ▸ hlt
          exact False.elim (not_lt_of_ge (ord_zero_le hunc γ) hlt')
        · by_cases hsucc : ∃ β : I, Order.succ β = α
          · obtain ⟨β, rfl⟩ := hsucc
            exact (ih β (ord_succ_lt hunc β) γ (Order.le_of_lt_succ hlt)).trans
              (hsucc_props β).1
          · have hlim : α ≠ α₀ ∧ ∀ β, Order.succ β ≠ α := ⟨h0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩
            rw [hnodes_lim α hlim]
            exact Set.subset_iUnion (fun δ : Set.Iio α ↦ A_seq δ.val) ⟨γ, hlt⟩
  have hcov : (⋃ α, A_seq α) = Set.univ := Set.eq_univ_of_forall fun a ↦
    Set.mem_iUnion.mpr ⟨Order.succ (eAI a), by simpa using (hsucc_props (eAI a)).2.1⟩
  exact ⟨A_seq, hcov, hmono, hnodes_zero, fun α ↦ (nodes α).property.2,
    fun β ↦ ⟨(hsucc_props β).2.2.1, (hsucc_props β).2.2.2.1, (hsucc_props β).2.2.2.2⟩,
    hnodes_lim⟩

private noncomputable def retractProj {A : Type u} (P : Set (A → Bool)) (S : Set A)
    (x : ↥P) : S.domRestrict '' P :=
  ⟨S.domRestrict x.val, ⟨x.val, x.property, rfl⟩⟩

private lemma continuous_retractProj {A : Type u} (P : Set (A → Bool)) (S : Set A) :
    Continuous (retractProj P S) :=
  ((Pi.continuous_domRestrict S).comp continuous_subtypeVal).subtype_mk _

private noncomputable def retractProj₂ {A : Type u} {P : Set (A → Bool)}
    {S₁ S₂ : Set A} (hsub : S₁ ⊆ S₂) (z : S₂.domRestrict '' P) : S₁.domRestrict '' P :=
  ⟨Set.domRestrict₂ (π := fun _ : A ↦ Bool) hsub z.val, by
    obtain ⟨x, hxP, hzx⟩ := z.property
    exact ⟨x, hxP, funext fun ⟨b, hb⟩ ↦ congr_fun hzx ⟨b, hsub hb⟩⟩⟩

private lemma retractProj₂_retractProj {A : Type u} {P : Set (A → Bool)}
    {S₁ S₂ : Set A} (hsub : S₁ ⊆ S₂) (x : ↥P) :
    retractProj₂ hsub (retractProj P S₂ x) = retractProj P S₁ x :=
  Subtype.ext rfl

private lemma retractProj₂_comp {A : Type u} {P : Set (A → Bool)}
    {S₁ S₂ S₃ : Set A} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) (z : S₃.domRestrict '' P) :
    retractProj₂ h₁₂ (retractProj₂ h₂₃ z) = retractProj₂ (h₁₂.trans h₂₃) z :=
  Subtype.ext rfl

private noncomputable def retractFwd {A : Type u} {P : Set (A → Bool)} {I : Type u}
    (A_seq : I → Set A) (succOp : I → I) (Block : I → Type u)
    (stepH : ∀ β : I, ((A_seq (succOp β)).domRestrict '' P) ≃ₜ
      (((A_seq β).domRestrict '' P) × (Block β → Bool)))
    (x : ↥P) (p : Σ β : I, Block β) : Bool :=
  (stepH p.1 (retractProj P (A_seq (succOp p.1)) x)).2 p.2

private lemma continuous_retractFwd {A : Type u} {P : Set (A → Bool)} {I : Type u}
    (A_seq : I → Set A) (succOp : I → I) (Block : I → Type u)
    (stepH : ∀ β : I, ((A_seq (succOp β)).domRestrict '' P) ≃ₜ
      (((A_seq β).domRestrict '' P) × (Block β → Bool))) :
    Continuous (retractFwd A_seq succOp Block stepH) :=
  continuous_pi fun p ↦ (continuous_apply p.2).comp
    (continuous_snd.comp ((stepH p.1).continuous.comp
      (continuous_retractProj P (A_seq (succOp p.1)))))

private theorem exists_homeomorph_retract_uncountable {A : Type u}
    {P : Set (A → Bool)} (hP : IsClosed P) (r : C(A → Bool, P))
    (hr : ∀ x : P, r x.val = x) (hunc : Cardinal.aleph0 < #A)
    (hcharP : ∀ x : P, pointCharacter x = #A) :
    ∃ (IdxTop : Type u), #IdxTop = #A ∧ Nonempty (↥P ≃ₜ (IdxTop → Bool)) := by
  classical
  have hPne : P.Nonempty := ⟨(r (fun _ ↦ false)).val, (r (fun _ ↦ false)).property⟩
  obtain ⟨A_seq, hcov, hmono, hzero_empty, hadm, hsucc, hlim⟩ :=
    exists_transfinite_retract_filtration_bool hP r hr hunc hcharP
  let I : Type u := (#A).ord.ToType
  let Block : I → Type u := fun β ↦ ↥(A_seq (Order.succ β) \ A_seq β)
  let IdxTop : Type u := Σ β : I, Block β
  have hIdxTop_card : #IdxTop = #A := by
    have hBlock_card (β : I) : #(Block β) = Cardinal.aleph0 :=
      le_antisymm (Cardinal.le_aleph0_iff_set_countable.mpr (hsucc β).1)
        (Cardinal.aleph0_le_mk_iff.mpr (Set.infinite_coe_iff.mpr (hsucc β).2.1))
    calc #IdxTop = Cardinal.sum (fun β : I ↦ #(Block β)) := Cardinal.mk_sigma Block
      _ = Cardinal.sum (fun _ : I ↦ Cardinal.aleph0) := by
          congr 1; funext β; exact hBlock_card β
      _ = #I * Cardinal.aleph0 := Cardinal.sum_const' _ _
      _ = #A * Cardinal.aleph0 := by rw [Cardinal.mk_ord_toType (#A)]
      _ = #A := Cardinal.mul_eq_left hunc.le hunc.le Cardinal.aleph0_pos.ne'
  have hstep_ex (β : I) :
      ∃ H : ((A_seq (Order.succ β)).domRestrict '' P) ≃ₜ
          (((A_seq β).domRestrict '' P) × (Block β → Bool)),
        ∀ w : (A_seq (Order.succ β)).domRestrict '' P,
          (H w).1 = retractProj₂ (hmono (ord_succ_lt hunc β).le) w := by
    obtain ⟨H, hH⟩ := exists_succ_retract_homeomorph hP r hr
      (hmono (ord_succ_lt hunc β).le) (hsucc β).1 (hsucc β).2.1
      (hadm β) (hadm (Order.succ β)) (hsucc β).2.2
    exact ⟨H, fun w ↦ Subtype.ext (hH w)⟩
  choose stepH hstepH_fst using hstep_ex
  have _ : CompactSpace ↥P := isCompact_iff_compactSpace.mp hP.isCompact
  have hfwd_cont : Continuous (retractFwd A_seq Order.succ Block stepH) :=
    continuous_retractFwd A_seq Order.succ Block stepH
  have hfwd_inj : Function.Injective (retractFwd A_seq Order.succ Block stepH) := by
    intro x₁ x₂ h12
    have hall : ∀ α : I, retractProj P (A_seq α) x₁ = retractProj P (A_seq α) x₂ := by
      intro α
      induction α using WellFoundedLT.induction with
      | ind α ih =>
        by_cases h0 : α = towerZeroIdx hunc
        · subst h0
          apply Subtype.ext
          funext ⟨a, ha⟩
          rw [hzero_empty] at ha
          exact ha.elim
        · by_cases hsucc' : ∃ β : I, Order.succ β = α
          · obtain ⟨β, rfl⟩ := hsucc'
            apply (stepH β).injective
            refine Prod.ext ?_ ?_
            · rw [hstepH_fst β, hstepH_fst β,
                retractProj₂_retractProj, retractProj₂_retractProj]
              exact ih β (ord_succ_lt hunc β)
            · funext d
              exact congr_fun h12 ⟨β, d⟩
          · have hlim' : α ≠ towerZeroIdx hunc ∧ ∀ β, Order.succ β ≠ α :=
              ⟨h0, fun β hβ ↦ hsucc' ⟨β, hβ⟩⟩
            apply Subtype.ext
            funext ⟨a, ha⟩
            obtain ⟨γ, haγ⟩ := Set.mem_iUnion.mp ((hlim α hlim').subset ha)
            exact congr_fun (congrArg Subtype.val (ih γ.val γ.property)) ⟨a, haγ⟩
    apply Subtype.ext
    funext a
    obtain ⟨α, haα⟩ := Set.mem_iUnion.mp (hcov.symm.subset (Set.mem_univ a))
    exact congr_fun (congrArg Subtype.val (hall α)) ⟨a, haα⟩
  have hfwd_surj : Function.Surjective (retractFwd A_seq Order.succ Block stepH) := by
    intro s
    have hex_stage : ∀ α : I, ∃ z : (A_seq α).domRestrict '' P,
        ∀ (β : I) (hβ : β < α) (d : Block β),
          (stepH β (retractProj₂ (hmono (Order.succ_le_of_lt hβ)) z)).2 d = s ⟨β, d⟩ := by
      intro α
      induction α using WellFoundedLT.induction with
      | ind α ih =>
        by_cases h0 : α = towerZeroIdx hunc
        · subst h0
          obtain ⟨x₀, hx₀P⟩ := hPne
          refine ⟨retractProj P (A_seq (towerZeroIdx hunc)) ⟨x₀, hx₀P⟩, fun β hβ ↦ ?_⟩
          exact False.elim (not_lt_of_ge (ord_zero_le hunc β) hβ)
        · by_cases hsucc' : ∃ β : I, Order.succ β = α
          · obtain ⟨β, rfl⟩ := hsucc'
            obtain ⟨z_β, hz_β⟩ := ih β (ord_succ_lt hunc β)
            let w_succ : (A_seq (Order.succ β)).domRestrict '' P :=
              (stepH β).symm (z_β, fun d ↦ s ⟨β, d⟩)
            have hw_res :
                retractProj₂ (hmono (ord_succ_lt hunc β).le) w_succ = z_β := by
              rw [← hstepH_fst β w_succ]
              change ((stepH β ((stepH β).symm (z_β, fun d ↦ s ⟨β, d⟩))).1) = z_β
              rw [(stepH β).apply_symm_apply]
            refine ⟨w_succ, fun γ hγ d ↦ ?_⟩
            rcases eq_or_lt_of_le (Order.le_of_lt_succ hγ) with rfl | hγβ
            · have harg_eq :
                  retractProj₂ (hmono (Order.succ_le_of_lt hγ)) w_succ = w_succ :=
                Subtype.ext rfl
              rw [harg_eq]
              change ((stepH γ ((stepH γ).symm (z_β, fun d' ↦ s ⟨γ, d'⟩))).2) d = s ⟨γ, d⟩
              rw [(stepH γ).apply_symm_apply]
            · have hcomp := retractProj₂_comp
                (hmono (Order.succ_le_of_lt hγβ))
                (hmono (ord_succ_lt hunc β).le) w_succ
              rw [← hcomp, hw_res]
              exact hz_β γ hγβ d
          · have hlim' : α ≠ towerZeroIdx hunc ∧ ∀ β, Order.succ β ≠ α :=
              ⟨h0, fun β hβ ↦ hsucc' ⟨β, hβ⟩⟩
            let F_lim (β : Set.Iio α) : Set ↥P :=
              {x : ↥P | ∀ (γ : I) (_ : γ ≤ β.val) (d : Block γ),
                retractFwd A_seq Order.succ Block stepH x ⟨γ, d⟩ = s ⟨γ, d⟩}
            have hF_closed (β : Set.Iio α) : IsClosed (F_lim β) := by
              have heq : F_lim β =
                  ⋂ (γ : I) (_ : γ ≤ β.val) (d : Block γ),
                    (fun x : ↥P ↦ retractFwd A_seq Order.succ Block stepH x ⟨γ, d⟩) ⁻¹'
                      {s ⟨γ, d⟩} := by
                ext x
                simp only [F_lim, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
                  Set.mem_singleton_iff]
              rw [heq]
              exact isClosed_iInter fun γ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun d ↦
                (isClosed_discrete ({s ⟨γ, d⟩} : Set Bool)).preimage
                  ((continuous_apply (⟨γ, d⟩ : IdxTop)).comp hfwd_cont)
            have hF_anti : Antitone F_lim := fun _ _ hle _ hx γ hγ d ↦
              hx γ (hγ.trans hle) d
            have hF_ne (β : Set.Iio α) : (F_lim β).Nonempty := by
              have hsucc_lt : Order.succ β.val < α :=
                lt_of_le_of_ne (Order.succ_le_of_lt β.property) (hlim'.2 β.val)
              obtain ⟨z, hz⟩ := ih (Order.succ β.val) hsucc_lt
              obtain ⟨x, hxP, hzx⟩ := z.property
              refine ⟨⟨x, hxP⟩, fun γ hγ d ↦ ?_⟩
              have hγ_lt : γ < Order.succ β.val :=
                lt_of_le_of_lt hγ (ord_succ_lt hunc β.val)
              have harg : retractProj P (A_seq (Order.succ γ)) ⟨x, hxP⟩ =
                  retractProj₂ (hmono (Order.succ_le_of_lt hγ_lt)) z := by
                apply Subtype.ext
                ext ⟨b, hb⟩
                exact congr_fun hzx ⟨b, hmono (Order.succ_le_of_lt hγ_lt) hb⟩
              change (stepH γ (retractProj P (A_seq (Order.succ γ)) ⟨x, hxP⟩)).2 d = s ⟨γ, d⟩
              rw [harg]
              exact hz γ hγ_lt d
            have hfin_ne (u : Finset (Set.Iio α)) : (⋂ β ∈ u, F_lim β).Nonempty := by
              rcases u.eq_empty_or_nonempty with rfl | hune
              · obtain ⟨x₀, hx₀P⟩ := hPne
                exact ⟨⟨x₀, hx₀P⟩, by simp⟩
              · obtain ⟨x, hx⟩ := hF_ne (u.max' hune)
                exact ⟨x, Set.mem_iInter₂.mpr fun β hβ ↦ hF_anti (Finset.le_max' u β hβ) hx⟩
            obtain ⟨x, hx_all⟩ :=
              IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
                (t := fun u : Finset (Set.Iio α) ↦ ⋂ β ∈ u, F_lim β)
                (fun u₁ u₂ ↦ ⟨u₁ ∪ u₂,
                  Set.biInter_subset_biInter_left Finset.subset_union_left,
                  Set.biInter_subset_biInter_left Finset.subset_union_right⟩)
                hfin_ne
                (fun u ↦ (isClosed_biInter fun β _ ↦ hF_closed β).isCompact)
                (fun u ↦ isClosed_biInter fun β _ ↦ hF_closed β)
            refine ⟨retractProj P (A_seq α) x, fun β hβ d ↦ ?_⟩
            have hx_β : x ∈ F_lim ⟨β, hβ⟩ := by
              have hm := Set.mem_iInter.mp hx_all {⟨β, hβ⟩}
              simpa using hm
            rw [retractProj₂_retractProj]
            exact hx_β β le_rfl d
    let F_top (β : I) : Set ↥P :=
      {x : ↥P | ∀ (γ : I) (_ : γ ≤ β) (d : Block γ),
        retractFwd A_seq Order.succ Block stepH x ⟨γ, d⟩ = s ⟨γ, d⟩}
    have hF_top_closed (β : I) : IsClosed (F_top β) := by
      have heq : F_top β =
          ⋂ (γ : I) (_ : γ ≤ β) (d : Block γ),
            (fun x : ↥P ↦ retractFwd A_seq Order.succ Block stepH x ⟨γ, d⟩) ⁻¹'
              {s ⟨γ, d⟩} := by
        ext x
        simp only [F_top, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
          Set.mem_singleton_iff]
      rw [heq]
      exact isClosed_iInter fun γ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun d ↦
        (isClosed_discrete ({s ⟨γ, d⟩} : Set Bool)).preimage
          ((continuous_apply (⟨γ, d⟩ : IdxTop)).comp hfwd_cont)
    have hF_top_anti : Antitone F_top := fun _ _ hle _ hx γ hγ d ↦
      hx γ (hγ.trans hle) d
    have hF_top_ne (β : I) : (F_top β).Nonempty := by
      obtain ⟨z, hz⟩ := hex_stage (Order.succ β)
      obtain ⟨x, hxP, hzx⟩ := z.property
      refine ⟨⟨x, hxP⟩, fun γ hγ d ↦ ?_⟩
      have hγ_lt : γ < Order.succ β :=
        lt_of_le_of_lt hγ (ord_succ_lt hunc β)
      have harg : retractProj P (A_seq (Order.succ γ)) ⟨x, hxP⟩ =
          retractProj₂ (hmono (Order.succ_le_of_lt hγ_lt)) z := by
        apply Subtype.ext
        ext ⟨b, hb⟩
        exact congr_fun hzx ⟨b, hmono (Order.succ_le_of_lt hγ_lt) hb⟩
      change (stepH γ (retractProj P (A_seq (Order.succ γ)) ⟨x, hxP⟩)).2 d = s ⟨γ, d⟩
      rw [harg]
      exact hz γ hγ_lt d
    have hfin_ne (u : Finset I) : (⋂ β ∈ u, F_top β).Nonempty := by
      rcases u.eq_empty_or_nonempty with rfl | hune
      · obtain ⟨x₀, hx₀P⟩ := hPne
        exact ⟨⟨x₀, hx₀P⟩, by simp⟩
      · obtain ⟨x, hx⟩ := hF_top_ne (u.max' hune)
        exact ⟨x, Set.mem_iInter₂.mpr fun β hβ ↦ hF_top_anti (Finset.le_max' u β hβ) hx⟩
    obtain ⟨x, hx_all⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (t := fun u : Finset I ↦ ⋂ β ∈ u, F_top β)
        (fun u₁ u₂ ↦ ⟨u₁ ∪ u₂,
          Set.biInter_subset_biInter_left Finset.subset_union_left,
          Set.biInter_subset_biInter_left Finset.subset_union_right⟩)
        hfin_ne
        (fun u ↦ (isClosed_biInter fun β _ ↦ hF_top_closed β).isCompact)
        (fun u ↦ isClosed_biInter fun β _ ↦ hF_top_closed β)
    refine ⟨x, funext fun ⟨β, d⟩ ↦ ?_⟩
    have hx_β : x ∈ F_top β := by
      have hm := Set.mem_iInter.mp hx_all {β}
      simpa using hm
    exact hx_β β le_rfl d
  exact ⟨IdxTop, hIdxTop_card,
    ⟨Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (retractFwd A_seq Order.succ Block stepH) ⟨hfwd_inj, hfwd_surj⟩)
      hfwd_cont⟩⟩

private lemma pointCharacter_homeomorph_eq {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : pointCharacter (e x) = pointCharacter x := by
  let e_open : openNhds x ≃ openNhds (e x) :=
    { toFun := fun U ↦ ⟨e '' U.val, e.isOpen_image.mpr U.property.1, ⟨x, U.property.2, rfl⟩⟩
      invFun := fun V ↦ ⟨e ⁻¹' V.val, V.property.1.preimage e.continuous, V.property.2⟩
      left_inv := fun U ↦ Subtype.ext (e.preimage_image U.val)
      right_inv := fun V ↦ Subtype.ext (e.image_preimage V.val) }
  refine le_antisymm ?_ ?_
  · obtain ⟨ℬ, ⟨hℬ_sub, hℬ_base⟩, hℬ_c⟩ := exists_eq_pointCharacter x
    let ℬ' : Set (Set Y) := (fun U ↦ e '' U) '' ℬ
    have hsub' : ℬ' ⊆ openNhds (e x) := by
      rintro _ ⟨U, hU, rfl⟩
      exact (e_open ⟨U, hℬ_sub hU⟩).property
    have hbase' : ∀ W ∈ openNhds (e x), ∃ B ∈ ℬ', B ⊆ W := by
      intro W hW
      obtain ⟨U, hUℬ, hUW⟩ := hℬ_base (e ⁻¹' W) (e_open.symm ⟨W, hW⟩).property
      refine ⟨e '' U, ⟨U, hUℬ, rfl⟩, ?_⟩
      rintro _ ⟨y, hyU, rfl⟩
      exact hUW hyU
    exact (pointCharacter_le_of_isBase hsub' hbase').trans (Cardinal.mk_image_le.trans_eq hℬ_c)
  · obtain ⟨ℬ, ⟨hℬ_sub, hℬ_base⟩, hℬ_c⟩ := exists_eq_pointCharacter (e x)
    let ℬ' : Set (Set X) := (fun V ↦ e ⁻¹' V) '' ℬ
    have hsub' : ℬ' ⊆ openNhds x := by
      rintro _ ⟨V, hV, rfl⟩
      exact (e_open.symm ⟨V, hℬ_sub hV⟩).property
    have hbase' : ∀ W ∈ openNhds x, ∃ B ∈ ℬ', B ⊆ W := by
      intro W hW
      obtain ⟨V, hVℬ, hVW⟩ := hℬ_base (e '' W) (e_open ⟨W, hW⟩).property
      refine ⟨e ⁻¹' V, ⟨V, hVℬ, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨y', hy'W, hy'eq⟩ := hVW hy
      rwa [← e.injective hy'eq]
    exact (pointCharacter_le_of_isBase hsub' hbase').trans (Cardinal.mk_image_le.trans_eq hℬ_c)

end OrdinalAndTowerHelpers

section ShchepinCharacterization

/-- **Shchepin's Characterization of Cantor Cubes** (E. V. Shchepin, *Functors and uncountable
powers of compacta*, Uspekhi Mat. Nauk 36 (1981), 3–62, Theorem 1): every compact Hausdorff
zero-dimensional absolute extensor for zero-dimensional compacta $X$ of infinite weight
$\aleph_0 \le w(X)$ whose points all have character $\chi(x, X) = w(X)$ is homeomorphic to a
Cantor cube $I \to \mathrm{Bool}$ with $\#I = w(X)$. -/
theorem exists_homeomorph_cantorCube_of_isAbsoluteExtensorForCompactZeroDim
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    (hAE : IsAbsoluteExtensorForCompactZeroDim.{u, u} X)
    (hw : Cardinal.aleph0 ≤ topologicalWeight X)
    (hchar : ∀ x : X, pointCharacter x = topologicalWeight X) :
    ∃ (I : Type u), #I = topologicalWeight X ∧ Nonempty (X ≃ₜ (I → Bool)) := by
  have _ : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hw0 : topologicalWeight X = 0 := topologicalWeight_of_isEmpty X
    exact not_lt_of_ge hw (hw0 ▸ Cardinal.aleph0_pos)
  have _ : TotallyDisconnectedSpace X :=
    zeroDimensionalSpace_iff_totallyDisconnectedSpace.mp inferInstance
  rcases eq_or_lt_of_le hw with hAleph | hunc
  · obtain ⟨ℬ, hℬ, hℬ_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
    have hℬ_cnt : ℬ.Countable :=
      Cardinal.le_aleph0_iff_set_countable.mp (hℬ_card ▸ hAleph.symm.le)
    have _ : SecondCountableTopology X := hℬ.secondCountableTopology hℬ_cnt
    have hno_iso : ∀ x : X, ¬ IsOpen ({x} : Set X) := by
      intro x hx_open
      have hle1 : pointCharacter x ≤ 1 := by
        simpa using pointCharacter_le_of_isBase (ℬ := {({x} : Set X)})
          (fun _ hU ↦ (Set.mem_singleton_iff.mp hU) ▸ ⟨hx_open, rfl⟩)
          fun W hW ↦ ⟨{x}, rfl, Set.singleton_subset_iff.mpr hW.2⟩
      rw [hchar x, ← hAleph] at hle1
      exact not_lt_of_ge hle1 Cardinal.one_lt_aleph0
    obtain ⟨e_nat⟩ := nonempty_homeomorph_nat_bool_of_no_isolated X hno_iso
    refine ⟨ULift.{u} ℕ, ?_,
      ⟨e_nat.trans (Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) Equiv.ulift.symm)⟩⟩
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0, hAleph]
  · obtain ⟨A, emb, hA_card, hemb⟩ :=
      exists_closedEmbedding_cantorCube_of_compact_zeroDimensional X hw
    let P : Set (A → Bool) := Set.range emb
    have hP_closed : IsClosed P := hemb.isClosed_range
    let eXP : X ≃ₜ ↥P := hemb.isEmbedding.toHomeomorph
    let inv_emb : C(↥P, X) := ⟨eXP.symm, eXP.symm.continuous⟩
    obtain ⟨r_X, hr_X⟩ :=
      (isAbsoluteExtensorForCompactZeroDim_iff X).mp hAE (A → Bool) P hP_closed inv_emb
    let r : C(A → Bool, ↥P) := (⟨eXP, eXP.continuous⟩ : C(X, ↥P)).comp r_X
    have hr : ∀ z : ↥P, r z.val = z := by
      intro z
      have h1 : r_X z.val = inv_emb z := by
        simpa [ContinuousMap.restrict_apply] using DFunLike.congr_fun hr_X z
      change eXP (r_X z.val) = z
      rw [h1]
      exact eXP.apply_symm_apply z
    have hcharP (z : ↥P) : pointCharacter z = #A := by
      have h1 := pointCharacter_homeomorph_eq eXP (eXP.symm z)
      rw [eXP.apply_symm_apply] at h1
      exact h1.trans ((hchar (eXP.symm z)).trans hA_card.symm)
    obtain ⟨IdxTop, hIdx_card, ⟨eP⟩⟩ :=
      exists_homeomorph_retract_uncountable hP_closed r hr (hA_card ▸ hunc) hcharP
    exact ⟨IdxTop, hIdx_card.trans hA_card, ⟨eXP.trans eP⟩⟩

/-- **Shchepin's Characterization of Cantor Cubes ($\mathrm{AE}(0)$ form)**: every compact
Hausdorff zero-dimensional absolute extensor for spaces of covering dimension at most $0$ of
infinite weight $\aleph_0 \le w(X)$ whose points all have character $\chi(x, X) = w(X)$ is
homeomorphic to a Cantor cube $I \to \mathrm{Bool}$ with $\#I = w(X)$. -/
theorem exists_homeomorph_cantorCube_of_isAbsoluteExtensorForZeroDim
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    (hAE : IsAbsoluteExtensorForZeroDim.{u, u} X)
    (hw : Cardinal.aleph0 ≤ topologicalWeight X)
    (hchar : ∀ x : X, pointCharacter x = topologicalWeight X) :
    ∃ (I : Type u), #I = topologicalWeight X ∧ Nonempty (X ≃ₜ (I → Bool)) :=
  exists_homeomorph_cantorCube_of_isAbsoluteExtensorForCompactZeroDim X hAE.to_compact hw hchar

end ShchepinCharacterization

end TopologicalSpace
