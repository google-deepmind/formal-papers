module

public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic
public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.MostowskiCollapse
public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Regularity
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Defs

import PaperLib.SetTheory.InnerModel.DefinablePowerset

/-!
# Measurable Cardinals, Elementary Embeddings, Extenders, and Woodin Cardinals

Foundations (under standard Lean axioms) for large cardinals and elementary inner-model
embeddings:
1. **Measurable cardinals**: `Filter.IsKappaComplete`, `Filter.IsNonprincipal`,
   `Cardinal.IsMeasurable`, regularity, strong inaccessibility, lower bounds exceeding
   $\aleph_n$ and $\aleph_\omega$ (refuting measurability of $0, \aleph_0, \aleph_1, \aleph_\omega$,
   and successor cardinals), `ciSup_lt_iff_of_isMeasurable`, and
   `Set.Infinite.exists_strictMono_of_wellFoundedLT`.
2. **Elementary embeddings & critical points**: `ZFClass.IsElementaryEmbedding`,
   `ZFClass.HasCriticalPoint`, $\Delta_0$-transfer, preservation lemmas, and measurability.
3. **$(\kappa, \lambda)$-extenders**: `Ordinal.extenderProj`, `Ordinal.ExtenderUltMem`,
   `Ordinal.ExtenderPressesDownAt`, and `Cardinal.IsExtender`.
4. **Woodin cardinals**: `ZFSet.ordinalFuncGraph`, `Ordinal.IsWoodin`, `Cardinal.IsWoodin`,
   strong inaccessibility, lower bounds exceeding $\aleph_\omega$ (refuting Woodinness of
   $0, \aleph_0, \aleph_\omega$, and successor cardinals), and
   $\delta = \sup\{\kappa < \delta \mid \kappa\text{ measurable}\}$.
5. **Relativized model properties**: `ZFClass.IsModelCompleteUltrafilter`,
   `ZFClass.IsModelMeasurable`, `ZFClass.isModelMeasurable_univ_iff`, and internal
   `ZFClass.IsWoodinInModel` (reusing `ZFSet.IsZFBijection` and `ZFClass.IsInnerModelCardinal`
   from `InnerModelCardinals`).

## Main declarations
* `Filter.IsKappaComplete`, `Filter.IsNonprincipal`, `Cardinal.IsMeasurable`,
  `Cardinal.IsMeasurable.isRegular`, `Cardinal.IsMeasurable.isStrongLimit`,
  `Cardinal.IsMeasurable.isInaccessible`, `Cardinal.aleph_nat_lt_of_isMeasurable`,
  `Cardinal.aleph_omega0_lt_of_isMeasurable`, `Cardinal.not_isMeasurable_aleph_omega0`,
  `Cardinal.ciSup_lt_iff_of_isMeasurable`, `Set.Infinite.exists_strictMono_of_wellFoundedLT`.
* `ZFClass.IsElementaryEmbedding`, `ZFClass.HasCriticalPoint`,
  `ZFClass.HasCriticalPoint.isMeasurable_card`.
* `Ordinal.extenderProj`, `Ordinal.ExtenderUltMem`, `Ordinal.ExtenderPressesDownAt`,
  `Cardinal.IsExtender`.
* `ZFSet.ordinalFuncGraph`, `Ordinal.IsWoodin`, `Cardinal.IsWoodin`,
  `Cardinal.IsWoodin.exists_isMeasurable`, `Cardinal.IsWoodin.isRegular`,
  `Cardinal.IsWoodin.isStrongLimit`, `Cardinal.IsWoodin.isInaccessible`,
  `Cardinal.IsWoodin.sSup_measurable_lt_eq`, `Cardinal.aleph_omega0_lt_of_isWoodin`,
  `Cardinal.not_isWoodin_aleph_omega0`.
* `ZFClass.IsModelCompleteUltrafilter`, `ZFClass.IsModelMeasurable`,
  `ZFClass.isModelMeasurable_univ_iff`, `ZFClass.IsWoodinInModel`.
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u

private noncomputable def toOrd {o : Ordinal.{u}} (x : o.ToType) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := o)).symm x).val

private noncomputable abbrev mkOrd {o : Ordinal.{u}} (a : Ordinal.{u}) (ha : a < o) : o.ToType :=
  Ordinal.ToType.mk ⟨a, ha⟩

private lemma toOrd_lt {o : Ordinal.{u}} (x : o.ToType) : toOrd x < o :=
  ((Ordinal.ToType.mk (o := o)).symm x).property

@[simp] private lemma toOrd_mk {o a : Ordinal.{u}} (ha : a < o) :
    toOrd (mkOrd a ha) = a := by simp [toOrd]

private lemma toOrd_injective {o : Ordinal.{u}} : Function.Injective (toOrd (o := o)) :=
  fun _ _ h ↦ (Ordinal.ToType.mk (o := o)).symm.injective (Subtype.ext h)

/-! ### $\kappa$-complete filters, nonprincipality, and measurable cardinals -/

namespace Filter
variable {κ : Cardinal.{u}} {α : Type u} {F : Filter α}

/-- A filter `F` on `α` is *$\kappa$-complete* if every `< κ`-indexed intersection of sets in `F`
belongs to `F`. -/
def IsKappaComplete (κ : Cardinal.{u}) {α : Type u} (F : Filter α) : Prop :=
  ∀ {ι : Type u}, #ι < κ → ∀ f : ι → Set α, (∀ i, f i ∈ F) → (⋂ i, f i) ∈ F

@[grind =] theorem isKappaComplete_iff :
    F.IsKappaComplete κ ↔
      ∀ {ι : Type u}, #ι < κ → ∀ f : ι → Set α,
        (∀ i, f i ∈ F) → (⋂ i, f i) ∈ F := Iff.rfl

/-- If a $\kappa$-complete ultrafilter `U` covers `Set.univ` by `< κ` sets, one piece is in `U`. -/
theorem IsKappaComplete.exists_mem_of_iUnion_eq_univ {U : Ultrafilter α}
    (hU : (U : Filter α).IsKappaComplete κ) {ι : Type u} (hι : #ι < κ)
    {f : ι → Set α} (hcov : (⋃ i, f i) = Set.univ) : ∃ i, f i ∈ U := by
  by_contra! hnot
  have hinter : (⋂ i, (f i)ᶜ) ∈ (U : Filter α) := hU hι (fun i ↦ (f i)ᶜ) fun i ↦
    Ultrafilter.mem_coe.mpr (Ultrafilter.compl_mem_iff_notMem.mpr (hnot i))
  rw [← Set.compl_iUnion, hcov, Set.compl_univ] at hinter; exact U.empty_notMem hinter

/-- Positive witness: `⊤` is $\kappa$-complete for every $\kappa$. -/
theorem isKappaComplete_top (κ : Cardinal.{u}) {α : Type u} :
    (⊤ : Filter α).IsKappaComplete κ := fun _ _ hf ↦ Filter.mem_top.mpr <|
  Set.eq_univ_iff_forall.mpr fun _ ↦
    Set.mem_iInter.mpr fun i ↦ (Filter.mem_top.mp (hf i)).symm ▸ trivial

/-- Negative witness: `Filter.cofinite` on `ULift.{u} ℕ` is not $\aleph_1$-complete. -/
theorem not_isKappaComplete_cofinite_aleph_one :
    ¬ (Filter.cofinite : Filter (ULift.{u} ℕ)).IsKappaComplete (Cardinal.aleph 1) := fun h ↦ by
  have hlt : #(ULift.{u} ℕ) < Cardinal.aleph 1 := by simp
  have hinter := h hlt (fun n : ULift.{u} ℕ ↦ ({n}ᶜ : Set (ULift.{u} ℕ))) fun n ↦ by
    simp [Filter.mem_cofinite]
  rw [show (⋂ n : ULift.{u} ℕ, ({n}ᶜ : Set (ULift.{u} ℕ))) = ∅ by ext; simp,
    Filter.mem_cofinite, Set.compl_empty] at hinter
  exact Set.infinite_univ.not_finite (by simpa using hinter)

/-- A filter `F` on `α` is *nonprincipal* if the complement of every singleton belongs to `F`. -/
def IsNonprincipal {α : Type*} (F : Filter α) : Prop := ∀ x : α, ({x} : Set α)ᶜ ∈ F

@[simp, grind =] theorem isNonprincipal_iff {α : Type*} {F : Filter α} :
    F.IsNonprincipal ↔ ∀ x : α, ({x} : Set α)ᶜ ∈ F := Iff.rfl

/-- No singleton belongs to a proper nonprincipal filter. -/
theorem IsNonprincipal.not_singleton_mem {α : Type*} {F : Filter α} [F.NeBot]
    (hF : F.IsNonprincipal) (x : α) : ({x} : Set α) ∉ F := fun hx ↦
  Filter.empty_notMem F ((Set.inter_compl_self {x}) ▸ Filter.inter_mem hx (hF x))

/-- Pushing forward a nonprincipal filter along an injective map preserves nonprincipality. -/
theorem IsNonprincipal.map_of_injective {α β : Type*} {F : Filter α}
    (hF : F.IsNonprincipal) {g : α → β} (hg : Function.Injective g) :
    (F.map g).IsNonprincipal := fun y ↦ by
  rw [Filter.mem_map]; by_cases hy : ∃ x, g x = y
  · obtain ⟨x, rfl⟩ := hy; exact Filter.mem_of_superset (hF x) fun _ hz hgz ↦ hz (hg hgz)
  · exact Filter.mem_of_superset Filter.univ_mem fun z _ hgz ↦ hy ⟨z, hgz⟩

/-- In a $\kappa$-complete nonprincipal filter, every `< κ` subset has its complement in `F`. -/
theorem IsKappaComplete.compl_mem_of_card_lt (hcomp : F.IsKappaComplete κ) (hnp : F.IsNonprincipal)
    {S : Set α} (hS : #S < κ) : Sᶜ ∈ F := by
  rw [show Sᶜ = ⋂ x : S, ({x.val} : Set α)ᶜ by
    ext z; simp only [Set.mem_compl_iff, Set.iInter_coe_set, Set.mem_iInter, Set.mem_singleton_iff]
    exact ⟨fun hz y hy hzy ↦ hz (hzy ▸ hy), fun h hz ↦ h z hz rfl⟩]
  exact hcomp hS (fun x : S ↦ {x.val}ᶜ) fun x ↦ hnp x.val

/-- Positive witness: `Filter.cofinite` is nonprincipal on any type. -/
theorem isNonprincipal_cofinite {α : Type*} : (Filter.cofinite : Filter α).IsNonprincipal :=
  fun x ↦ by simp [Filter.mem_cofinite]

/-- Negative witness: `pure x` is never nonprincipal. -/
theorem not_isNonprincipal_pure {α : Type*} (x : α) : ¬ (pure x : Filter α).IsNonprincipal :=
  fun h ↦ h x rfl
end Filter

namespace Set
/-- Every infinite subset of a well-founded linear order admits a strictly increasing
$\omega$-sequence of elements. -/
theorem Infinite.exists_strictMono_of_wellFoundedLT {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {s : Set α} (hs : s.Infinite) : ∃ f : ℕ → α, StrictMono f ∧ ∀ n, f n ∈ s := by
  let step (l : List α) : α :=
    WellFounded.min wellFounded_lt (s \ {x | x ∈ l}) (hs.sdiff (List.finite_toSet l)).nonempty
  have hmem (l : List α) : step l ∈ s \ {x | x ∈ l} := WellFounded.min_mem wellFounded_lt _ _
  let acc : ℕ → List α := Nat.rec [] fun _ l ↦ step l :: l
  have hsub : ∀ {i j : ℕ}, i < j → step (acc i) ∈ acc j := by
    intro i j hij; induction j with
    | zero => omega
    | succ j ih =>
      exact (Nat.lt_succ_iff_lt_or_eq.mp hij).elim
        (fun h ↦ List.mem_cons_of_mem _ (ih h)) (· ▸ List.mem_cons_self)
  have hacc : ∀ {i j : ℕ}, i ≤ j → ∀ x ∈ acc i, x ∈ acc j := fun hij x hx ↦ by
    induction hij with | refl => exact hx | step _ ih => exact List.mem_cons_of_mem _ ih
  refine ⟨fun n ↦ step (acc n), fun i j hij ↦ by_contra fun hle ↦ ?_,
    fun n ↦ (hmem (acc n)).1⟩
  rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
  · dsimp only at heq; exact (hmem (acc j)).2 (heq ▸ hsub hij)
  · exact WellFounded.not_lt_min wellFounded_lt (s \ {x | x ∈ acc i})
      ⟨(hmem (acc j)).1, fun hxi ↦ (hmem (acc j)).2 (hacc hij.le _ hxi)⟩ hlt
end Set

namespace Cardinal
/-- A cardinal $\kappa$ is *measurable* if $\aleph_0 < \kappa$ and `κ.ord.ToType` carries a
$\kappa$-complete nonprincipal ultrafilter. -/
def IsMeasurable (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∃ U : Ultrafilter κ.ord.ToType,
    (U : Filter κ.ord.ToType).IsKappaComplete κ ∧ (U : Filter κ.ord.ToType).IsNonprincipal

@[grind =] theorem isMeasurable_iff {κ : Cardinal.{u}} :
    κ.IsMeasurable ↔ ℵ₀ < κ ∧ ∃ U : Ultrafilter κ.ord.ToType,
      (U : Filter κ.ord.ToType).IsKappaComplete κ ∧ (U : Filter κ.ord.ToType).IsNonprincipal :=
  Iff.rfl

/-- Every measurable cardinal is uncountable ($\aleph_0 < \kappa$). -/
theorem IsMeasurable.aleph0_lt {κ : Cardinal.{u}} (hκ : κ.IsMeasurable) : ℵ₀ < κ := hκ.1

/-- Every measurable cardinal is regular. -/
theorem IsMeasurable.isRegular {κ : Cardinal.{u}} (hκ : κ.IsMeasurable) : κ.IsRegular := by
  obtain ⟨hω, U, hcomp, hnp⟩ := hκ; refine ⟨hω.le, le_of_not_gt fun hcof ↦ ?_⟩
  obtain ⟨C, hC_cof, hC_card⟩ := Order.exists_cof_eq κ.ord.ToType
  have hC_lt : #C < κ := by rwa [hC_card, ← Ordinal.cof_type, Ordinal.type_toType]
  have hIic_lt (a : κ.ord.ToType) : #(Set.Iic a) < κ := by
    rw [show Set.Iic a = insert a (Set.Iio a) by ext x; simp [le_iff_eq_or_lt]]
    exact mk_insert_le.trans_lt (add_lt_of_lt hω.le
      ((mk_Iio_lt a (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq (mk_ord_toType κ))
      (one_lt_aleph0.trans hω))
  have hcov : (⋃ c : C, Set.Iic c.val) = Set.univ := Set.ext fun x ↦ by
    simpa [Subtype.exists] using hC_cof x
  obtain ⟨c, hcU⟩ := hcomp.exists_mem_of_iUnion_eq_univ hC_lt hcov
  exact U.empty_notMem ((Set.inter_compl_self (Set.Iic c.val)) ▸
    Filter.inter_mem hcU (hcomp.compl_mem_of_card_lt hnp (hIic_lt c.val)))

/-- Every measurable cardinal is a strong limit cardinal ($2^\mu < \kappa$ for $\mu < \kappa$). -/
theorem IsMeasurable.isStrongLimit {κ : Cardinal.{u}} (hκ : κ.IsMeasurable) :
    κ.IsStrongLimit := by
  obtain ⟨hω, U, hcomp, hnp⟩ := hκ
  refine ⟨(aleph0_pos.trans hω).ne', fun μ hμ ↦ lt_of_not_ge fun hle ↦ ?_⟩
  obtain ⟨e⟩ := (le_def _ _).mp (show #κ.ord.ToType ≤ #(μ.ord.ToType → Bool) by
    simpa [mk_ord_toType, mk_arrow, lift_id] using hle)
  classical
  let b (i : μ.ord.ToType) : Bool := decide ({x : κ.ord.ToType | e x i = true} ∈ U)
  have hb (i : μ.ord.ToType) : {x : κ.ord.ToType | e x i = b i} ∈ (U : Filter _) := by
    dsimp only [b]; by_cases ht : {x : κ.ord.ToType | e x i = true} ∈ U
    · simp [ht]
    · simpa [ht, show {x : κ.ord.ToType | e x i = true}ᶜ = {x | e x i = false} by
        ext x; cases e x i <;> simp] using Ultrafilter.compl_mem_iff_notMem.mpr ht
  have hinter : (⋂ i : μ.ord.ToType, {x : κ.ord.ToType | e x i = b i}) ∈ (U : Filter _) :=
    hcomp (by simpa [mk_ord_toType] using hμ) _ hb
  have hsub : (⋂ i : μ.ord.ToType, {x : κ.ord.ToType | e x i = b i}).Subsingleton :=
    fun _ hx _ hy ↦ e.injective <| funext fun i ↦
      (Set.mem_iInter.mp hx i).trans (Set.mem_iInter.mp hy i).symm
  exact hsub.eq_empty_or_singleton.elim (fun h ↦ U.empty_notMem (h ▸ hinter))
    fun ⟨x₀, hx₀⟩ ↦ hnp.not_singleton_mem x₀ (hx₀ ▸ hinter)

/-- Every measurable cardinal is strongly inaccessible (`Cardinal.IsInaccessible`). -/
theorem IsMeasurable.isInaccessible {κ : Cardinal.{u}} (hκ : κ.IsMeasurable) :
    κ.IsInaccessible :=
  ⟨hκ.aleph0_lt, hκ.isRegular.le_cof_ord, hκ.isStrongLimit.isStrongPrelimit⟩

/-- Negative witness: `0` is not measurable. -/
theorem not_isMeasurable_zero : ¬ IsMeasurable (0 : Cardinal.{u}) :=
  fun h ↦ (aleph0_pos.trans h.aleph0_lt).false

/-- Negative witness: `ℵ₀` is not measurable. -/
theorem not_isMeasurable_aleph0 : ¬ IsMeasurable (ℵ₀ : Cardinal.{u}) :=
  fun h ↦ h.aleph0_lt.false

/-- Negative witness: no successor cardinal `Order.succ μ` is measurable. -/
theorem not_isMeasurable_succ (μ : Cardinal.{u}) : ¬ IsMeasurable (Order.succ μ) :=
  fun h ↦ Order.not_isSuccLimit_succ μ h.isStrongLimit.isSuccLimit

/-- Negative witness: `ℵ₁` is not measurable. -/
theorem not_isMeasurable_aleph_one : ¬ IsMeasurable (aleph 1 : Cardinal.{u}) :=
  succ_aleph0 ▸ not_isMeasurable_succ ℵ₀

private lemma aleph_nat_lt_of_isStrongLimit_of_aleph0_lt {κ : Cardinal.{u}}
    (hω : ℵ₀ < κ) (hlim : κ.IsStrongLimit) (n : ℕ) :
    aleph (n : Ordinal.{u}) < κ := by
  induction n with
  | zero => simpa using hω
  | succ k ih =>
    rw [Nat.cast_add_one, ← succ_aleph]
    exact (Order.succ_le_of_lt (cantor _)).trans_lt (hlim.isStrongPrelimit ih)

private lemma aleph_omega0_lt_of_isRegular_isStrongLimit {κ : Cardinal.{u}}
    (hω : ℵ₀ < κ) (hreg : κ.IsRegular) (hlim : κ.IsStrongLimit) :
    aleph Ordinal.omega0 < κ := by
  have hsup : (⨆ n : ℕ, aleph (n : Ordinal.{u})) < κ :=
    lift_iSup_lt_of_lt_cof_ord (by
      rw [mk_nat, lift_aleph0, lift_uzero, hreg.cof_ord]; exact hω)
      (aleph_nat_lt_of_isStrongLimit_of_aleph0_lt hω hlim)
  have hωle : aleph Ordinal.omega0 ≤ ⨆ n : ℕ, aleph (n : Ordinal.{u}) := by
    rw [aleph_limit Ordinal.isSuccLimit_omega0]
    refine ciSup_le' fun ⟨o, ho⟩ ↦ ?_
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
    exact le_ciSup bddAbove_of_small n
  exact hωle.trans_lt hsup

/-- Every measurable cardinal strictly exceeds $\aleph_n$ for all $n \in \mathbb{N}$. -/
theorem aleph_nat_lt_of_isMeasurable {κ : Cardinal.{u}} (hκ : κ.IsMeasurable) (n : ℕ) :
    aleph (n : Ordinal.{u}) < κ :=
  aleph_nat_lt_of_isStrongLimit_of_aleph0_lt hκ.aleph0_lt hκ.isStrongLimit n

/-- Every measurable cardinal strictly exceeds $\aleph_\omega$. -/
theorem aleph_omega0_lt_of_isMeasurable {κ : Cardinal.{u}} (hκ : κ.IsMeasurable) :
    aleph Ordinal.omega0 < κ :=
  aleph_omega0_lt_of_isRegular_isStrongLimit hκ.aleph0_lt hκ.isRegular hκ.isStrongLimit

/-- Negative witness: $\aleph_\omega$ is not measurable. -/
theorem not_isMeasurable_aleph_omega0 : ¬ IsMeasurable (aleph Ordinal.omega0 : Cardinal.{u}) :=
  fun h ↦ (aleph_omega0_lt_of_isMeasurable h).false

/-- Countable suprema below a measurable cardinal $\kappa$ lie strictly below $\kappa$ iff every
term lies strictly below $\kappa$. -/
theorem ciSup_lt_iff_of_isMeasurable {δ : ℕ → Cardinal.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsMeasurable) : (⨆ n : ℕ, δ n) < κ ↔ ∀ n : ℕ, δ n < κ :=
  ⟨fun h n ↦ (le_ciSup bddAbove_of_small n).trans_lt h, fun h ↦
    lift_iSup_lt_of_lt_cof_ord (by
      rw [mk_nat, lift_aleph0, lift_uzero, hκ.isRegular.cof_ord]; exact hκ.aleph0_lt) h⟩
end Cardinal

/-! ### Ordinal subset encodings and elementary inner-model embeddings -/

namespace ZFSet
/-- Canonical set-theoretic encoding $\{\xi \in \kappa \mid \xi \in X\} \subseteq
\kappa.\mathrm{toZFSet}$ of a subset `X : Set κ.ToType`. -/
noncomputable def ofOrdinalSub (κ : Ordinal.{u}) (X : Set κ.ToType) : ZFSet.{u} :=
  iUnion fun ξ : X ↦ {((Ordinal.ToType.mk (o := κ)).symm ξ.val).val.toZFSet}

theorem ofOrdinalSub_def (κ : Ordinal.{u}) (X : Set κ.ToType) :
    ofOrdinalSub κ X =
      iUnion fun ξ : X ↦ {((Ordinal.ToType.mk (o := κ)).symm ξ.val).val.toZFSet} := rfl

@[simp, grind =] theorem mem_ofOrdinalSub_iff {κ : Ordinal.{u}} {X : Set κ.ToType}
    {z : ZFSet.{u}} : z ∈ ofOrdinalSub κ X ↔
      ∃ ξ ∈ X, z = ((Ordinal.ToType.mk (o := κ)).symm ξ).val.toZFSet := by simp [ofOrdinalSub]

@[simp] theorem ofOrdinalSub_univ (κ : Ordinal.{u}) : ofOrdinalSub κ Set.univ = κ.toZFSet := by
  ext z; rw [mem_ofOrdinalSub_iff, Ordinal.mem_toZFSet_iff]
  exact ⟨fun ⟨ξ, _, hEq⟩ ↦ ⟨_, toOrd_lt ξ, hEq.symm⟩,
    fun ⟨a, ha, hEq⟩ ↦ ⟨mkOrd a ha, trivial, by simpa using hEq.symm⟩⟩

@[simp] theorem ofOrdinalSub_empty (κ : Ordinal.{u}) : ofOrdinalSub κ ∅ = ∅ := by ext z; simp

@[simp] theorem ofOrdinalSub_singleton (κ : Ordinal.{u}) (x : κ.ToType) :
    ofOrdinalSub κ {x} = {((Ordinal.ToType.mk (o := κ)).symm x).val.toZFSet} := by ext z; simp

/-- `ZFSet.ofOrdinalSub κ` is monotone with respect to subset inclusion. -/
theorem ofOrdinalSub_mono {κ : Ordinal.{u}} {X Y : Set κ.ToType} (hXY : X ⊆ Y) :
    ofOrdinalSub κ X ⊆ ofOrdinalSub κ Y := fun _ hz ↦
  let ⟨ξ, hξ, hEq⟩ := mem_ofOrdinalSub_iff.mp hz
  mem_ofOrdinalSub_iff.mpr ⟨ξ, hXY hξ, hEq⟩

/-- `ZFSet.ofOrdinalSub κ` preserves binary intersections. -/
theorem ofOrdinalSub_inter (κ : Ordinal.{u}) (X Y : Set κ.ToType) :
    ofOrdinalSub κ (X ∩ Y) = ofOrdinalSub κ X ∩ ofOrdinalSub κ Y := by
  ext z; simp only [mem_inter, mem_ofOrdinalSub_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨ξ, h, hEq⟩ ↦ ⟨⟨ξ, h.1, hEq⟩, ⟨ξ, h.2, hEq⟩⟩,
    fun ⟨⟨ξ₁, hx, hEq₁⟩, ⟨_, hy, hEq₂⟩⟩ ↦ ⟨ξ₁,
      ⟨hx, toOrd_injective (Ordinal.toZFSet_injective
        (hEq₁.symm.trans hEq₂)) ▸ hy⟩, hEq₁⟩⟩

/-- `ZFSet.ofOrdinalSub κ` preserves binary unions. -/
theorem ofOrdinalSub_union (κ : Ordinal.{u}) (X Y : Set κ.ToType) :
    ofOrdinalSub κ (X ∪ Y) = ofOrdinalSub κ X ∪ ofOrdinalSub κ Y := by
  ext z; simp only [mem_union, mem_ofOrdinalSub_iff, Set.mem_union]
  exact ⟨fun ⟨ξ, h, hEq⟩ ↦
      h.imp (fun hx ↦ ⟨ξ, hx, hEq⟩) (fun hy ↦ ⟨ξ, hy, hEq⟩),
    fun h ↦ h.elim (fun ⟨ξ, hx, hEq⟩ ↦ ⟨ξ, .inl hx, hEq⟩)
      (fun ⟨ξ, hy, hEq⟩ ↦ ⟨ξ, .inr hy, hEq⟩)⟩

/-- Every `ZFSet.ofOrdinalSub κ X` is a subset of `κ.toZFSet`. -/
theorem ofOrdinalSub_subset (κ : Ordinal.{u}) (X : Set κ.ToType) :
    ofOrdinalSub κ X ⊆ κ.toZFSet :=
  ofOrdinalSub_univ κ ▸ ofOrdinalSub_mono (Set.subset_univ X)
end ZFSet

namespace ZFClass

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open ZFSet (ofOrdinalSub)

private abbrev bv {n : ℕ} (i : Fin n) : Language.set.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

private def bdIsSingleton {n : ℕ} (u x : Fin n) : Language.set.BoundedFormula Empty n :=
  ((bv x).bdMem (bv u)) ⊓ bdAll (bv u) ((bv (Fin.last n)).bdEqual (bv x.castSucc))

private lemma isDelta0_bdIsSingleton {n : ℕ} (u x : Fin n) : (bdIsSingleton u x).IsDelta0 :=
  (IsDelta0.mem _ _).inf (IsDelta0.bdAll _ (IsDelta0.equal _ _))

private lemma realize_bdIsSingleton {n : ℕ} (u x : Fin n) (xs : Fin n → ZFSet.{u}) :
    (bdIsSingleton u x).Realize Empty.elim xs ↔ xs u = {xs x} := by
  simp only [bdIsSingleton, bv, realize_inf, Term.realize_bdMem, realize_bdAll, realize_bdEqual,
    ZFSet.relMap_memSymb, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨hxu, hall⟩ ↦ ZFSet.ext fun z ↦
      ⟨fun hz ↦ ZFSet.mem_singleton.mpr (hall z hz),
       fun hz ↦ ZFSet.mem_singleton.mp hz ▸ hxu⟩,
    fun hEq ↦ hEq ▸ ⟨ZFSet.mem_singleton.mpr rfl, fun _ ↦ ZFSet.mem_singleton.mp⟩⟩

private def bdIsUpair {n : ℕ} (u x y : Fin n) : Language.set.BoundedFormula Empty n :=
  ((bv x).bdMem (bv u)) ⊓ (((bv y).bdMem (bv u)) ⊓
    bdAll (bv u) (((bv (Fin.last n)).bdEqual (bv x.castSucc)) ⊔
      ((bv (Fin.last n)).bdEqual (bv y.castSucc))))

private lemma realize_bdIsUpair {n : ℕ} (u x y : Fin n) (xs : Fin n → ZFSet.{u}) :
    (bdIsUpair u x y).Realize Empty.elim xs ↔ xs u = ({xs x, xs y} : ZFSet.{u}) := by
  simp only [bdIsUpair, bv, realize_inf, Term.realize_bdMem, realize_bdAll, realize_sup,
    realize_bdEqual, ZFSet.relMap_memSymb, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨hxu, hyu, hall⟩ ↦ ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
      exact ⟨hall z, fun hz ↦ hz.elim (· ▸ hxu) (· ▸ hyu)⟩,
    fun hEq ↦ hEq ▸ ⟨ZFSet.mem_insert_iff.mpr (.inl rfl),
      ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)),
      fun _ hz ↦ by simpa [ZFSet.mem_insert_iff, ZFSet.mem_singleton] using hz⟩⟩

private def bdIsPair {n : ℕ} (p x y : Fin n) : Language.set.BoundedFormula Empty n :=
  (bdEx (bv p) (bdIsSingleton (Fin.last n) x.castSucc)) ⊓
    ((bdEx (bv p) (bdIsUpair (Fin.last n) x.castSucc y.castSucc)) ⊓
      bdAll (bv p) ((bdIsSingleton (Fin.last n) x.castSucc) ⊔
        (bdIsUpair (Fin.last n) x.castSucc y.castSucc)))

private lemma isDelta0_bdIsPair {n : ℕ} (p x y : Fin n) : (bdIsPair p x y).IsDelta0 :=
  have hu (u v w : Fin (n + 1)) : (bdIsUpair u v w).IsDelta0 :=
    (IsDelta0.mem _ _).inf ((IsDelta0.mem _ _).inf
      (IsDelta0.bdAll _ ((IsDelta0.equal _ _).sup (IsDelta0.equal _ _))))
  (IsDelta0.bdEx _ (isDelta0_bdIsSingleton _ _)).inf ((IsDelta0.bdEx _ (hu _ _ _)).inf
    (IsDelta0.bdAll _ ((isDelta0_bdIsSingleton _ _).sup (hu _ _ _))))

private lemma realize_bdIsPair {n : ℕ} (p x y : Fin n) (xs : Fin n → ZFSet.{u}) :
    (bdIsPair p x y).Realize Empty.elim xs ↔ xs p = ZFSet.pair (xs x) (xs y) := by
  simp only [bdIsPair, bv, realize_inf, realize_bdEx, realize_bdAll, realize_sup,
    realize_bdIsSingleton, realize_bdIsUpair, ZFSet.relMap_memSymb, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨⟨u, hup, hu⟩, ⟨v, hvp, hv⟩, hall⟩ ↦ ZFSet.ext fun w ↦ by
      rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
      exact ⟨hall w, fun hw ↦ hw.elim (· ▸ hu ▸ hup) (· ▸ hv ▸ hvp)⟩,
    fun hEq ↦ hEq ▸ ⟨⟨{xs x}, ZFSet.mem_insert_iff.mpr (.inl rfl), rfl⟩,
      ⟨{xs x, xs y}, ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)), rfl⟩,
      fun _ hw ↦ by simpa [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] using hw⟩⟩

section ElementaryEmbedding
variable {M N : ZFClass.{u}} {j : ZFSet.{u} → ZFSet.{u}}

/-- A function `j : ZFSet.{u} → ZFSet.{u}` is an *elementary $\mathcal{L}_{\in}$-embedding* from
`(M, ∈)` into `(N, ∈)` if `j` maps `M` into `N` and preserves realization of all bounded
$\mathcal{L}_{\in}$-formulas over `ZFClass.instSetStructure`. -/
def IsElementaryEmbedding (M N : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}) : Prop :=
  ∃ hj : ∀ x ∈ M, j x ∈ N,
    ∀ ⦃n : ℕ⦄ (φ : Language.set.BoundedFormula Empty n) (xs : Fin n → M),
      φ.Realize Empty.elim xs ↔
        φ.Realize Empty.elim (fun i ↦ (⟨j (xs i).val, hj (xs i).val (xs i).property⟩ : N))

@[grind =] theorem isElementaryEmbedding_iff :
    IsElementaryEmbedding M N j ↔
      ∃ hj : ∀ x ∈ M, j x ∈ N,
        ∀ ⦃n : ℕ⦄ (φ : Language.set.BoundedFormula Empty n) (xs : Fin n → M),
          φ.Realize Empty.elim xs ↔
            φ.Realize Empty.elim (fun i ↦ (⟨j (xs i).val, hj (xs i).val (xs i).property⟩ : N)) :=
  Iff.rfl

/-- Positive witness: the identity map is an elementary embedding on every class `M`. -/
@[simp] theorem isElementaryEmbedding_id (M : ZFClass.{u}) : IsElementaryEmbedding M M id :=
  ⟨fun _ hx ↦ hx, fun _ _ _ ↦ Iff.rfl⟩

/-- Every elementary embedding is injective on its domain `M`. -/
theorem IsElementaryEmbedding.map_eq_iff (hj : IsElementaryEmbedding M N j) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : j x = j y ↔ x = y := by
  have h := hj.2 ((bv (0 : Fin 2)).bdEqual (bv 1)) (![⟨x, hx⟩, ⟨y, hy⟩] : Fin 2 → M)
  simp only [bv, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.mk.injEq] at h; exact h.symm

/-- Every elementary embedding preserves and reflects membership on its domain `M`. -/
theorem IsElementaryEmbedding.map_mem_iff (hj : IsElementaryEmbedding M N j) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : j x ∈ j y ↔ x ∈ y := by
  have h := hj.2 ((bv (0 : Fin 2)).bdMem (bv 1)) (![⟨x, hx⟩, ⟨y, hy⟩] : Fin 2 → M)
  simp only [bv, Term.realize_bdMem, relMap_memSymb, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h; exact h.symm

/-- Negative witness: the constant empty map is not an elementary embedding on `Set.univ`. -/
theorem not_isElementaryEmbedding_univ_const_empty :
    ¬ IsElementaryEmbedding (Set.univ : ZFClass.{u}) Set.univ (fun _ ↦ ∅) := fun h ↦
  ZFSet.notMem_empty ∅ (Eq.subst (motive := fun s ↦ (∅ : ZFSet.{u}) ∈ s)
    ((h.map_eq_iff trivial trivial).mp rfl).symm (ZFSet.mem_singleton.mpr rfl))

/-- **$\Delta_0$ transfer**: if `M` is transitive and `j : Set.univ → M` is elementary, then every
$\Delta_0$ formula holds in `ZFSet` at `xs` iff it holds in `ZFSet` at `j ∘ xs`. -/
theorem IsElementaryEmbedding.realize_zfSet_iff_of_isDelta0 (hM : M.IsTransitiveClass)
    (hj : IsElementaryEmbedding Set.univ M j) {n : ℕ} (φ : Language.set.BoundedFormula Empty n)
    (hφ : φ.IsDelta0) (xs : Fin n → ZFSet.{u}) :
    φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (j ∘ xs) := by
  have he (S : ZFClass.{u}) : Subtype.val ∘ (Empty.elim : Empty → S) = Empty.elim :=
    funext fun e ↦ e.elim
  have h1 := ZFClass.realize_boundedFormula_univ_iff φ Empty.elim
    (fun i ↦ (⟨xs i, trivial⟩ : (Set.univ : ZFClass.{u})))
  have h3 := hφ.realize_subtype_iff hM Empty.elim (fun i ↦ (⟨j (xs i), hj.1 _ trivial⟩ : M))
  rw [he] at h1 h3; exact h1.trans ((hj.2 φ _).trans h3.symm)

/-- An elementary embedding into a transitive class preserves and reflects subset inclusion. -/
theorem IsElementaryEmbedding.map_subset_iff (hM : M.IsTransitiveClass)
    (hj : IsElementaryEmbedding Set.univ M j) (a b : ZFSet.{u}) : j a ⊆ j b ↔ a ⊆ b := by
  have h := hj.realize_zfSet_iff_of_isDelta0 hM (bdAll (bv 0) ((bv 2).bdMem (bv 1)))
    (IsDelta0.bdAll _ (IsDelta0.mem _ _)) ![a, b]
  simp only [bv, realize_bdAll, Term.realize_bdMem, ZFSet.relMap_memSymb, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply] at h; exact h.symm

/-- An elementary embedding into a transitive class preserves `∅`. -/
theorem IsElementaryEmbedding.map_empty (hM : M.IsTransitiveClass)
    (hj : IsElementaryEmbedding Set.univ M j) : j ∅ = ∅ := by
  have h := (hj.realize_zfSet_iff_of_isDelta0 hM (bdAll (bv 0) ⊥)
    (IsDelta0.bdAll _ IsDelta0.falsum) ![∅]).mp
  simp only [bv, realize_bdAll, realize_bot, ZFSet.relMap_memSymb, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Function.comp_apply] at h
  ext z; exact ⟨fun hz ↦ (h (fun _ hz0 ↦ ZFSet.notMem_empty _ hz0) z hz).elim,
    fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩

/-- An elementary embedding into a transitive class preserves singletons `{a}`. -/
theorem IsElementaryEmbedding.map_singleton (hM : M.IsTransitiveClass)
    (hj : IsElementaryEmbedding Set.univ M j) (a : ZFSet.{u}) : j {a} = {j a} := by
  have h := (hj.realize_zfSet_iff_of_isDelta0 hM (bdIsSingleton (0 : Fin 2) 1)
    (isDelta0_bdIsSingleton _ _) ![{a}, a]).mp ((realize_bdIsSingleton _ _ _).mpr rfl)
  simpa only [realize_bdIsSingleton, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

/-- An elementary embedding into a transitive class preserves binary unions `a ∪ b`. -/
theorem IsElementaryEmbedding.map_union (hM : M.IsTransitiveClass)
    (hj : IsElementaryEmbedding Set.univ M j) (a b : ZFSet.{u}) : j (a ∪ b) = j a ∪ j b := by
  have h := (hj.realize_zfSet_iff_of_isDelta0 hM
    ((bdAll (bv 1) ((bv 3).bdMem (bv 0))) ⊓ ((bdAll (bv 2) ((bv 3).bdMem (bv 0))) ⊓
      (bdAll (bv 0) (((bv 3).bdMem (bv 1)) ⊔ ((bv 3).bdMem (bv 2))))))
    ((IsDelta0.bdAll _ (IsDelta0.mem _ _)).inf ((IsDelta0.bdAll _ (IsDelta0.mem _ _)).inf
      (IsDelta0.bdAll _ ((IsDelta0.mem _ _).sup (IsDelta0.mem _ _))))) ![a ∪ b, a, b]).mp
  simp only [bv, realize_inf, realize_sup, realize_bdAll, Term.realize_bdMem, ZFSet.relMap_memSymb,
    Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Function.comp_apply] at h
  have hv := h ⟨fun _ hz ↦ ZFSet.mem_union.mpr (.inl hz),
    fun _ hz ↦ ZFSet.mem_union.mpr (.inr hz), fun _ hz ↦ ZFSet.mem_union.mp hz⟩
  ext z; simp only [ZFSet.mem_union]; exact ⟨hv.2.2 z, fun hz ↦ hz.elim (hv.1 z) (hv.2.1 z)⟩

/-- An elementary embedding into a transitive class preserves `insert`. -/
theorem IsElementaryEmbedding.map_insert (hM : M.IsTransitiveClass)
    (hj : IsElementaryEmbedding Set.univ M j) (a b : ZFSet.{u}) :
    j (insert a b) = insert (j a) (j b) := by
  rw [show insert a b = {a} ∪ b by ext; simp, hj.map_union hM, hj.map_singleton hM]; ext; simp

/-- An elementary embedding into a transitive class preserves binary intersections `a ∩ b`. -/
theorem IsElementaryEmbedding.map_inter (hM : M.IsTransitiveClass)
    (hj : IsElementaryEmbedding Set.univ M j) (a b : ZFSet.{u}) : j (a ∩ b) = j a ∩ j b := by
  have h := (hj.realize_zfSet_iff_of_isDelta0 hM
    ((bdAll (bv 0) (((bv 3).bdMem (bv 1)) ⊓ ((bv 3).bdMem (bv 2)))) ⊓
      (bdAll (bv 1) (((bv 3).bdMem (bv 2)).imp ((bv 3).bdMem (bv 0)))))
    ((IsDelta0.bdAll _ ((IsDelta0.mem _ _).inf (IsDelta0.mem _ _))).inf
      (IsDelta0.bdAll _ ((IsDelta0.mem _ _).imp (IsDelta0.mem _ _)))) ![a ∩ b, a, b]).mp
  simp only [bv, realize_inf, realize_imp, realize_bdAll, Term.realize_bdMem, ZFSet.relMap_memSymb,
    Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply] at h
  have hv := h ⟨fun _ hz ↦ ZFSet.mem_inter.mp hz,
    fun _ hza hzb ↦ ZFSet.mem_inter.mpr ⟨hza, hzb⟩⟩
  ext z; simp only [ZFSet.mem_inter]; exact ⟨hv.1 z, fun ⟨hza, hzb⟩ ↦ hv.2 z hza hzb⟩

/-- An elementary embedding into a transitive class preserves Kuratowski ordered pairs. -/
theorem IsElementaryEmbedding.map_pair (hM : M.IsTransitiveClass)
    (hj : IsElementaryEmbedding Set.univ M j) (a b : ZFSet.{u}) :
    j (ZFSet.pair a b) = ZFSet.pair (j a) (j b) := by
  rw [ZFSet.pair, ZFSet.pair, hj.map_insert hM, hj.map_singleton hM, hj.map_singleton hM,
    hj.map_insert hM, hj.map_singleton hM]

/-- An elementary embedding into a transitive class maps von Neumann ordinals to ordinals. -/
theorem IsElementaryEmbedding.isOrdinal_map (hM : M.IsTransitiveClass)
    (hj : IsElementaryEmbedding Set.univ M j) {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    (j x).IsOrdinal := by
  have h := (hj.realize_zfSet_iff_of_isDelta0 hM ZFSet.thetaOrd ZFSet.isDelta0_thetaOrd ![x]).mp
    ((ZFSet.realize_thetaOrd_zfSet_iff x).mpr hx)
  rwa [show (j ∘ ![x]) = ![j x] from funext (Fin.forall_fin_one.mpr rfl),
    ZFSet.realize_thetaOrd_zfSet_iff] at h

/-- An elementary embedding into a transitive class fixes every finite von Neumann ordinal. -/
theorem IsElementaryEmbedding.map_natCast_toZFSet (hM : M.IsTransitiveClass)
    (hj : IsElementaryEmbedding Set.univ M j) :
    ∀ n : ℕ, j (n : Ordinal.{u}).toZFSet = (n : Ordinal.{u}).toZFSet
  | 0 => by simp [Ordinal.toZFSet_zero, hj.map_empty hM]
  | n + 1 => by
    rw [Nat.cast_add_one, Ordinal.toZFSet_add_one, hj.map_insert hM,
      hj.map_natCast_toZFSet hM n, ← Ordinal.toZFSet_add_one]

/-- An elementary embedding into a transitive class fixes the von Neumann ordinal $\omega$. -/
theorem IsElementaryEmbedding.map_omega0_toZFSet (hM : M.IsTransitiveClass)
    (hj : IsElementaryEmbedding Set.univ M j) :
    j Ordinal.omega0.toZFSet = Ordinal.omega0.toZFSet := by
  set α := (j Ordinal.omega0.toZFSet).rank
  have hα : α.toZFSet = j Ordinal.omega0.toZFSet :=
    (hj.isOrdinal_map hM (ZFSet.isOrdinal_toZFSet Ordinal.omega0)).toZFSet_rank_eq
  have hle : Ordinal.omega0 ≤ α := by
    rw [← Ordinal.toZFSet_subset_toZFSet_iff, hα, ZFSet.subset_def]; intro x hx
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hb
    rw [← hj.map_natCast_toZFSet hM n, hj.map_mem_iff trivial trivial]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
  rcases hle.eq_or_lt with hEq | hlt
  · rw [← hα, ← hEq]
  · have h := (hj.realize_zfSet_iff_of_isDelta0 hM
      (bdAll (bv 0) ((bdAll (bv 1) ⊥) ⊔ (bdEx (bv 1) (bdAll (bv 1)
        (((bv 3).bdEqual (bv 2)) ⊔ ((bv 3).bdMem (bv 2)))))))
      (IsDelta0.bdAll _ ((IsDelta0.bdAll _ IsDelta0.falsum).sup
        (IsDelta0.bdEx _ (IsDelta0.bdAll _ ((IsDelta0.equal _ _).sup (IsDelta0.mem _ _))))))
      ![Ordinal.omega0.toZFSet]).mp
    simp only [bv, realize_bdAll, realize_bdEx, realize_sup, realize_bot, realize_bdEqual,
      Term.realize_bdMem, ZFSet.relMap_memSymb, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, Function.comp_apply] at h
    rcases h (fun _ hy ↦ by
        obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hb; cases n with
        | zero => exact .inl fun _ hz ↦ by simp [Ordinal.toZFSet_zero] at hz
        | succ k => exact .inr ⟨(k : Ordinal.{u}).toZFSet,
            by rw [Nat.cast_add_one, Ordinal.toZFSet_add_one]; simp,
            fun _ hw ↦ by rw [Nat.cast_add_one, Ordinal.toZFSet_add_one] at hw; simpa using hw⟩)
      Ordinal.omega0.toZFSet (hα ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) with
        hemp | ⟨_, hz, hsucc⟩
    · exact (hemp _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos)).elim
    · obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      exact (hsucc _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (Ordinal.isSuccLimit_omega0.add_one_lt hb))).elim
        (fun hEq ↦ ((lt_add_one b).ne (Ordinal.toZFSet_injective hEq).symm).elim)
        (fun hm ↦ (not_lt_of_gt (lt_add_one b) (Ordinal.toZFSet_mem_toZFSet_iff.mp hm)).elim)
end ElementaryEmbedding

section CriticalPoint
variable {M : ZFClass.{u}} {j : ZFSet.{u} → ZFSet.{u}} {κ : Ordinal.{u}}

/-- Predicate asserting that `j : Set.univ → M` is an elementary embedding into a transitive class
`M` with critical point $\mathrm{crit}(j) = \kappa$. -/
def HasCriticalPoint (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  M.IsTransitiveClass ∧ IsElementaryEmbedding Set.univ M j ∧
    (∀ ξ < κ, j ξ.toZFSet = ξ.toZFSet) ∧ κ.toZFSet ∈ j κ.toZFSet

@[simp, grind =] theorem hasCriticalPoint_iff :
    HasCriticalPoint M j κ ↔
      M.IsTransitiveClass ∧ IsElementaryEmbedding Set.univ M j ∧
        (∀ ξ < κ, j ξ.toZFSet = ξ.toZFSet) ∧ κ.toZFSet ∈ j κ.toZFSet := Iff.rfl

/-- Negative witness: the identity map has no critical point. -/
theorem not_hasCriticalPoint_id (M : ZFClass.{u}) (κ : Ordinal.{u}) :
    ¬ HasCriticalPoint M id κ := fun ⟨_, _, _, hmem⟩ ↦ ZFSet.mem_irrefl _ hmem

/-- Every critical point $\kappa$ of an elementary inner-model embedding satisfies $\omega <
\kappa$. -/
theorem HasCriticalPoint.omega0_lt (hc : HasCriticalPoint M j κ) : Ordinal.omega0 < κ := by
  by_contra! hle; rcases hle.eq_or_lt with rfl | hlt
  · exact ZFSet.mem_irrefl _ (hc.2.1.map_omega0_toZFSet hc.1 ▸ hc.2.2.2)
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
    exact ZFSet.mem_irrefl _ (hc.2.1.map_natCast_toZFSet hc.1 n ▸ hc.2.2.2)

private lemma HasCriticalPoint.map_pair_mem_of_mem (hc : HasCriticalPoint M j κ) {a : Ordinal.{u}}
    (ha : a < κ) {S R : ZFSet.{u}} (hsub : ∀ z ∈ S, ZFSet.pair a.toZFSet z ∈ R)
    (hS : κ.toZFSet ∈ j S) : ∃ p ∈ j R, p = ZFSet.pair a.toZFSet κ.toZFSet := by
  have h := (hc.2.1.realize_zfSet_iff_of_isDelta0 hc.1
    (bdAll (bv (0 : Fin 3)) (bdEx (bv (1 : Fin 3).castSucc)
      (bdIsPair (Fin.last 4) (2 : Fin 3).castSucc.castSucc (Fin.last 3).castSucc)))
    (IsDelta0.bdAll _ (IsDelta0.bdEx _ (isDelta0_bdIsPair _ _ _))) ![S, R, a.toZFSet]).mp
  simp only [bv, realize_bdAll, realize_bdEx, realize_bdIsPair, ZFSet.relMap_memSymb,
    Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] at h
  have hp := (h fun z hz ↦ ⟨ZFSet.pair a.toZFSet z, hsub z hz, rfl⟩) κ.toZFSet hS
  rwa [hc.2.2.1 a ha] at hp

private lemma HasCriticalPoint.iInter_ofOrdinalSub_mem (hc : HasCriticalPoint M j κ)
    {γ : Ordinal.{u}} (hγ : γ < κ) (g : γ.ToType → Set κ.ToType)
    (hg : ∀ i, κ.toZFSet ∈ j (ofOrdinalSub κ (g i))) :
    κ.toZFSet ∈ j (ofOrdinalSub κ (⋂ i, g i)) := by
  let R : ZFSet.{u} := ZFSet.iUnion fun i : γ.ToType ↦ ZFSet.iUnion fun x : g i ↦
    {ZFSet.pair (toOrd i).toZFSet (toOrd x.val).toZFSet}
  have h := (hc.2.1.realize_zfSet_iff_of_isDelta0 hc.1
    (bdAll (bv (0 : Fin 4))
      ((bdAll (bv (1 : Fin 4).castSucc) (bdEx (bv (2 : Fin 4).castSucc.castSucc)
        (bdIsPair (Fin.last 6) (Fin.last 5).castSucc (Fin.last 4).castSucc.castSucc))).imp
        ((bv (Fin.last 4)).bdMem (bv (3 : Fin 4).castSucc))))
    (IsDelta0.bdAll _ ((IsDelta0.bdAll _ (IsDelta0.bdEx _ (isDelta0_bdIsPair _ _ _))).imp
      (IsDelta0.mem _ _))) ![κ.toZFSet, γ.toZFSet, R, ofOrdinalSub κ (⋂ i, g i)]).mp
  simp only [bv, realize_bdAll, realize_imp, realize_bdEx, realize_bdIsPair, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Fin.snoc_last, Fin.snoc_castSucc,
    Function.comp_apply] at h
  refine h (fun x hx hall ↦ ?_) κ.toZFSet hc.2.2.2 fun y hy ↦ ?_
  · obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    refine ZFSet.mem_ofOrdinalSub_iff.mpr ⟨mkOrd b hb, Set.mem_iInter.mpr fun i ↦ ?_, by simp⟩
    obtain ⟨p, hpR, hpEq⟩ :=
      hall (toOrd i).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt i))
    obtain ⟨i', hp'⟩ := ZFSet.mem_iUnion.mp hpR
    obtain ⟨x', hp''⟩ := ZFSet.mem_iUnion.mp hp'
    have hinj := ZFSet.pair_injective (hpEq.symm.trans (ZFSet.mem_singleton.mp hp''))
    have hi' : i = i' := toOrd_injective (Ordinal.toZFSet_injective hinj.1)
    have hx' : mkOrd b hb = x'.val :=
      toOrd_injective (by simpa [toOrd] using Ordinal.toZFSet_injective hinj.2)
    exact hi' ▸ hx' ▸ x'.property
  · rw [hc.2.2.1 γ hγ] at hy; obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    let i : γ.ToType := mkOrd a ha
    refine hc.map_pair_mem_of_mem (ha.trans hγ) (fun z hz ↦ ?_) (hg i)
    obtain ⟨ξ, hξ, rfl⟩ := ZFSet.mem_ofOrdinalSub_iff.mp hz
    exact ZFSet.mem_iUnion.mpr ⟨i, ZFSet.mem_iUnion.mpr ⟨⟨ξ, hξ⟩,
      ZFSet.mem_singleton.mpr (by simp [i, toOrd])⟩⟩

/-- The canonical ultrafilter $\{X \subseteq \kappa.\mathrm{ToType} \mid \kappa \in j(X)\}$
induced at a critical point $\kappa$ of an elementary embedding $j : V \to M$. -/
noncomputable def HasCriticalPoint.ultrafilter (hc : HasCriticalPoint M j κ) :
    Ultrafilter κ.ToType :=
  let F : Filter κ.ToType :=
    { sets := {X | κ.toZFSet ∈ j (ofOrdinalSub κ X)}
      univ_sets := by simp only [Set.mem_ofPred_eq, ZFSet.ofOrdinalSub_univ]; exact hc.2.2.2
      sets_of_superset := fun {_ _} hX hXY ↦
        ((hc.2.1.map_subset_iff hc.1 _ _).mpr (ZFSet.ofOrdinalSub_mono hXY))
          (Set.mem_ofPred_eq.mp hX)
      inter_sets := fun {_ _} hX hY ↦ by
        simp only [Set.mem_ofPred_eq, ZFSet.ofOrdinalSub_inter,
          hc.2.1.map_inter hc.1, ZFSet.mem_inter]; exact ⟨hX, hY⟩ }
  Ultrafilter.ofComplNotMemIff F fun s ↦ by
    change κ.toZFSet ∉ j (ofOrdinalSub κ sᶜ) ↔ κ.toZFSet ∈ j (ofOrdinalSub κ s)
    refine ⟨fun hnot ↦ (ZFSet.mem_union.mp ?_).resolve_right hnot, fun hs hc_mem ↦
      ZFSet.notMem_empty _ ((by
        rw [← hc.2.1.map_inter hc.1, ← ZFSet.ofOrdinalSub_inter, Set.inter_compl_self,
          ZFSet.ofOrdinalSub_empty, hc.2.1.map_empty hc.1] :
        j (ofOrdinalSub κ s) ∩ j (ofOrdinalSub κ sᶜ) = ∅) ▸
        ZFSet.mem_inter.mpr ⟨hs, hc_mem⟩)⟩
    rw [← hc.2.1.map_union hc.1, ← ZFSet.ofOrdinalSub_union, Set.union_compl_self,
      ZFSet.ofOrdinalSub_univ]; exact hc.2.2.2

@[simp] theorem HasCriticalPoint.mem_ultrafilter_iff (hc : HasCriticalPoint M j κ)
    {X : Set κ.ToType} : X ∈ hc.ultrafilter ↔ κ.toZFSet ∈ j (ofOrdinalSub κ X) := Iff.rfl

/-- The ultrafilter induced by a critical point is nonprincipal. -/
theorem HasCriticalPoint.isNonprincipal_ultrafilter (hc : HasCriticalPoint M j κ) :
    (hc.ultrafilter : Filter κ.ToType).IsNonprincipal := fun x ↦ by
  have hlt := ((Ordinal.ToType.mk (o := κ)).symm x).property
  rw [Ultrafilter.mem_coe, Ultrafilter.compl_mem_iff_notMem, hc.mem_ultrafilter_iff,
    ZFSet.ofOrdinalSub_singleton, hc.2.1.map_singleton hc.1, hc.2.2.1 _ hlt, ZFSet.mem_singleton]
  exact fun hEq ↦ hlt.ne' (Ordinal.toZFSet_injective hEq)

private lemma HasCriticalPoint.card_lt_of_lt (hc : HasCriticalPoint M j κ) {γ : Ordinal.{u}}
    (hγ : γ < κ) : γ.card < κ.card := by
  by_contra! hle
  have : Nonempty κ.ToType := ⟨mkOrd 0 (pos_of_gt hc.omega0_lt)⟩
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp
    (by simpa only [Cardinal.mk_toType] using hle : #κ.ToType ≤ #γ.ToType)
  let s : γ.ToType → κ.ToType := Function.invFun f
  have hinter : κ.toZFSet ∈ j (ofOrdinalSub κ (⋂ i, {s i}ᶜ)) :=
    hc.iInter_ofOrdinalSub_mem hγ (fun i ↦ {s i}ᶜ)
      fun i ↦ hc.isNonprincipal_ultrafilter (s i)
  rw [show (⋂ i : γ.ToType, ({s i}ᶜ : Set κ.ToType)) = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          let ⟨i, hi⟩ := Function.invFun_surjective f.injective x
          Set.mem_iInter.mp hx i hi.symm,
      ZFSet.ofOrdinalSub_empty, hc.2.1.map_empty hc.1] at hinter
  exact ZFSet.notMem_empty _ hinter

/-- The critical point $\kappa$ of an elementary inner-model embedding is an initial ordinal. -/
theorem HasCriticalPoint.ord_card_eq (hc : HasCriticalPoint M j κ) : κ.card.ord = κ :=
  le_antisymm (Cardinal.ord_card_le κ) (le_of_not_gt fun hlt ↦
    (hc.card_lt_of_lt hlt).ne (Cardinal.card_ord κ.card))

/-- Every critical point $\kappa$ of an elementary inner-model embedding has measurable
cardinality (`Cardinal.IsMeasurable κ.card`). -/
theorem HasCriticalPoint.isMeasurable_card (hc : HasCriticalPoint M j κ) :
    Cardinal.IsMeasurable κ.card := by
  have hω : ℵ₀ < κ.card := by
    rw [← Cardinal.ord_lt_ord, hc.ord_card_eq, Cardinal.ord_aleph0]; exact hc.omega0_lt
  let eqv : κ.ToType ≃ κ.card.ord.ToType :=
    Equiv.cast (congrArg Ordinal.ToType hc.ord_card_eq.symm)
  refine ⟨hω, hc.ultrafilter.map eqv, ?_, (Ultrafilter.coe_map eqv hc.ultrafilter).symm ▸
    hc.isNonprincipal_ultrafilter.map_of_injective eqv.injective⟩
  rw [Ultrafilter.coe_map]; intro ι hι f hf
  rw [Filter.mem_map, Set.preimage_iInter]; rw [← Cardinal.ord_lt_ord, hc.ord_card_eq] at hι
  obtain ⟨eι⟩ : Nonempty (ι ≃ (#ι).ord.ToType) :=
    Cardinal.eq.mp (by rw [Cardinal.mk_toType, Cardinal.card_ord])
  rw [Ultrafilter.mem_coe, hc.mem_ultrafilter_iff,
    ← eι.symm.surjective.iInter_comp fun i ↦ eqv ⁻¹' f i]
  exact hc.iInter_ofOrdinalSub_mem hι _ fun a ↦ hf (eι.symm a)
end CriticalPoint
end ZFClass

/-! ### $(\kappa, \lambda)$-extenders -/

namespace Ordinal
variable {κ : Cardinal.{u}} {lam : Ordinal.{u}}
  {E : (a : Finset lam.ToType) → Filter {v : a → κ.ord.ToType // StrictMono v}}

/-- Restriction projection $\pi_{b,a}(u) = u \upharpoonright a$ on strictly increasing finite
tuples into `κ.ord.ToType`. -/
def extenderProj {a b : Finset lam.ToType} (hab : a ⊆ b)
    (u : {v : b → κ.ord.ToType // StrictMono v}) : {v : a → κ.ord.ToType // StrictMono v} :=
  ⟨fun x ↦ u.val ⟨x.val, hab x.property⟩, fun _ _ hxy ↦ u.property hxy⟩

theorem extenderProj_def {a b : Finset lam.ToType} (hab : a ⊆ b)
    (u : {v : b → κ.ord.ToType // StrictMono v}) :
    extenderProj hab u =
        ⟨fun x ↦ u.val ⟨x.val, hab x.property⟩, fun _ _ hxy ↦ u.property hxy⟩ := rfl

@[simp] theorem extenderProj_val_apply {a b : Finset lam.ToType} (hab : a ⊆ b)
    (u : {v : b → κ.ord.ToType // StrictMono v}) (x : a) :
    (extenderProj hab u).val x = u.val ⟨x.val, hab x.property⟩ := rfl

@[simp] theorem extenderProj_extenderProj {a b c : Finset lam.ToType} (hab : a ⊆ b)
    (hbc : b ⊆ c) (u : {v : c → κ.ord.ToType // StrictMono v}) :
    extenderProj hab (extenderProj hbc u) = extenderProj (hab.trans hbc) u := rfl

@[simp] theorem extenderProj_refl {a : Finset lam.ToType}
    (u : {v : a → κ.ord.ToType // StrictMono v}) :
    extenderProj (Finset.Subset.refl a) u = u := rfl

/-- Direct-limit membership relation on representatives $(a, f)$ of $\mathrm{Ult}(V, E)$. -/
def ExtenderUltMem
    (E : (a : Finset lam.ToType) → Filter {v : a → κ.ord.ToType // StrictMono v})
    (x y : Σ a : Finset lam.ToType, ({v : a → κ.ord.ToType // StrictMono v} → ZFSet.{u})) :
    Prop :=
  {u : {v : (x.1 ∪ y.1 : Finset lam.ToType) → κ.ord.ToType // StrictMono v} |
    x.2 (extenderProj Finset.subset_union_left u) ∈
      y.2 (extenderProj Finset.subset_union_right u)} ∈ E (x.1 ∪ y.1)

@[simp, grind =] theorem extenderUltMem_iff
    {x y : Σ a : Finset lam.ToType, ({v : a → κ.ord.ToType // StrictMono v} → ZFSet.{u})} :
    ExtenderUltMem E x y ↔
      {u : {v : (x.1 ∪ y.1 : Finset lam.ToType) → κ.ord.ToType // StrictMono v} |
        x.2 (extenderProj Finset.subset_union_left u) ∈
          y.2 (extenderProj Finset.subset_union_right u)} ∈ E (x.1 ∪ y.1) := Iff.rfl

/-- Pressing-down witness predicate for an extender filter family `E` at $a \cup \{\gamma\}$. -/
def ExtenderPressesDownAt
    (E : (a : Finset lam.ToType) → Filter {v : a → κ.ord.ToType // StrictMono v})
    (a : Finset lam.ToType) (f : {v : a → κ.ord.ToType // StrictMono v} → κ.ord.ToType)
    (γ : lam.ToType) : Prop :=
  {u : {v : (a ∪ {γ} : Finset lam.ToType) → κ.ord.ToType // StrictMono v} |
    f (extenderProj Finset.subset_union_left u) =
      u.val ⟨γ, Finset.subset_union_right (Finset.mem_singleton_self γ)⟩} ∈ E (a ∪ {γ})

@[simp, grind =] theorem extenderPressesDownAt_iff {a : Finset lam.ToType}
    {f : {v : a → κ.ord.ToType // StrictMono v} → κ.ord.ToType} {γ : lam.ToType} :
    ExtenderPressesDownAt E a f γ ↔
      {u : {v : (a ∪ {γ} : Finset lam.ToType) → κ.ord.ToType // StrictMono v} |
        f (extenderProj Finset.subset_union_left u) =
          u.val ⟨γ, Finset.subset_union_right (Finset.mem_singleton_self γ)⟩}
        ∈ E (a ∪ {γ}) := Iff.rfl

/-- Positive witness: evaluation at $\gamma_0$ presses down at $\gamma_0$ on `⊤` ($\kappa = 2$,
$\lambda = 1$). -/
theorem extenderPressesDownAt_top_eval :
    let γ₀ : (1 : Ordinal.{u}).ToType := ToType.mk ⟨0, Set.mem_Iio.mpr zero_lt_one⟩
    ExtenderPressesDownAt (κ := (2 : Cardinal.{u})) (lam := (1 : Ordinal.{u}))
      (fun _ ↦ ⊤) {γ₀}
      (fun u ↦ u.val ⟨γ₀, Finset.mem_singleton_self γ₀⟩) γ₀ := by
  intro γ₀; rw [extenderPressesDownAt_iff, Filter.mem_top, Set.eq_univ_iff_forall]
  exact fun _ ↦ Set.mem_ofPred_eq.mpr rfl

/-- Negative witness: constant `0` does not press down at $\gamma_0$ on `⊤` ($\kappa = 2$,
$\lambda = 1$). -/
theorem not_extenderPressesDownAt_top_zero :
    ¬ ExtenderPressesDownAt (κ := (2 : Cardinal.{u})) (lam := (1 : Ordinal.{u}))
      (fun _ ↦ ⊤) ∅ (fun _ ↦ ToType.mk ⟨0, by simp [Set.mem_Iio]⟩)
      (ToType.mk ⟨0, Set.mem_Iio.mpr zero_lt_one⟩) := by
  rw [extenderPressesDownAt_iff, Filter.mem_top, Set.eq_univ_iff_forall]; intro hall
  have h := Set.mem_ofPred_eq.mp (hall ⟨fun _ ↦ ToType.mk ⟨1, by simp [Set.mem_Iio]⟩,
    fun x y hxy ↦ (lt_irrefl _ (Subsingleton.elim x y ▸ hxy)).elim⟩)
  exact (zero_ne_one : (0 : Ordinal.{u}) ≠ 1) (by simpa [toOrd] using congrArg toOrd h)
end Ordinal

namespace Cardinal
open Ordinal (extenderProj ExtenderPressesDownAt ExtenderUltMem)
/-- A filter family `E` on finite strictly increasing tuples into `κ.ord.ToType` is a
*$(\kappa, \lambda)$-extender* over $V$ (ultrafilters, $\kappa$-completeness, nonprincipality at
$\{\kappa\}$, projection coherence, pressing-down, well-founded ultrapower, and collapse embedding
$j_E : V \to M$ with $\mathrm{crit}(j_E) = \kappa$ and $\lambda \subseteq j_E(\kappa)$). -/
def IsExtender (κ : Cardinal.{u}) (lam : Ordinal.{u})
    (E : (a : Finset lam.ToType) → Filter {v : a → κ.ord.ToType // StrictMono v}) : Prop :=
  ℵ₀ < κ ∧ κ.IsRegular ∧ ∃ hlt : κ.ord < lam,
    let kPt : lam.ToType := Ordinal.ToType.mk ⟨κ.ord, hlt⟩
    (∀ a : Finset lam.ToType,
      (∃ U : Ultrafilter {v : a → κ.ord.ToType // StrictMono v}, (U : Filter _) = E a) ∧
      (E a).IsKappaComplete κ) ∧
    (E {kPt}).IsNonprincipal ∧
    (∀ ⦃a b : Finset lam.ToType⦄ (hab : a ⊆ b)
      (X : Set {v : a → κ.ord.ToType // StrictMono v}),
      X ∈ E a ↔ extenderProj hab ⁻¹' X ∈ E b) ∧
    (∀ (a : Finset lam.ToType) (β₀ : a)
      (f : {v : a → κ.ord.ToType // StrictMono v} → κ.ord.ToType),
      {u | f u < u.val β₀} ∈ E a → ∃ γ < β₀.val, ExtenderPressesDownAt E a f γ) ∧
    WellFounded (ExtenderUltMem E) ∧
    ∃ (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}),
      ZFClass.HasCriticalPoint M j κ.ord ∧ lam.toZFSet ⊆ j κ.ord.toZFSet ∧
      ∀ X : Set κ.ord.ToType,
        (fun u : {v : ({kPt} : Finset lam.ToType) → κ.ord.ToType // StrictMono v} ↦
          u.val ⟨kPt, Finset.mem_singleton_self _⟩) ⁻¹' X ∈ E {kPt} ↔
        κ.ord.toZFSet ∈ j (ZFSet.ofOrdinalSub κ.ord X)

@[grind =] theorem isExtender_iff {κ : Cardinal.{u}} {lam : Ordinal.{u}}
    {E : (a : Finset lam.ToType) → Filter {v : a → κ.ord.ToType // StrictMono v}} :
    IsExtender κ lam E ↔
      ℵ₀ < κ ∧ κ.IsRegular ∧ ∃ hlt : κ.ord < lam,
        let kPt : lam.ToType := Ordinal.ToType.mk ⟨κ.ord, hlt⟩
        (∀ a : Finset lam.ToType,
          (∃ U : Ultrafilter {v : a → κ.ord.ToType // StrictMono v}, (U : Filter _) = E a) ∧
          (E a).IsKappaComplete κ) ∧
        (E {kPt}).IsNonprincipal ∧
        (∀ ⦃a b : Finset lam.ToType⦄ (hab : a ⊆ b)
          (X : Set {v : a → κ.ord.ToType // StrictMono v}),
          X ∈ E a ↔ extenderProj hab ⁻¹' X ∈ E b) ∧
        (∀ (a : Finset lam.ToType) (β₀ : a)
          (f : {v : a → κ.ord.ToType // StrictMono v} → κ.ord.ToType),
          {u | f u < u.val β₀} ∈ E a → ∃ γ < β₀.val, ExtenderPressesDownAt E a f γ) ∧
        WellFounded (ExtenderUltMem E) ∧
        ∃ (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}),
          ZFClass.HasCriticalPoint M j κ.ord ∧ lam.toZFSet ⊆ j κ.ord.toZFSet ∧
          ∀ X : Set κ.ord.ToType,
            (fun u : {v : ({kPt} : Finset lam.ToType) → κ.ord.ToType // StrictMono v} ↦
              u.val ⟨kPt, Finset.mem_singleton_self _⟩) ⁻¹' X ∈ E {kPt} ↔
            κ.ord.toZFSet ∈ j (ZFSet.ofOrdinalSub κ.ord X) := Iff.rfl

/-- Negative witness: the constant bottom filter family is never an extender. -/
theorem not_isExtender_bot {κ : Cardinal.{u}} {lam : Ordinal.{u}} :
    ¬ IsExtender κ lam (fun _ ↦ ⊥) := by
  rintro ⟨-, -, _, hU, -⟩; obtain ⟨U, hEq⟩ := (hU ∅).1; exact U.neBot.ne' hEq
end Cardinal

/-! ### Woodin cardinals and strong inaccessibility -/

namespace ZFSet
/-- Set-theoretic Kuratowski-pair graph $\{\langle \xi, f(\xi) \rangle \mid \xi < \delta\}$ of an
ordinal function $f$ on $\delta$. -/
noncomputable def ordinalFuncGraph (δ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) :
    ZFSet.{u} :=
  iUnion fun ξ : Set.Iio δ ↦ {pair ξ.val.toZFSet (f ξ.val).toZFSet}

theorem ordinalFuncGraph_def (δ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) :
    ordinalFuncGraph δ f =
      iUnion fun ξ : Set.Iio δ ↦ {pair ξ.val.toZFSet (f ξ.val).toZFSet} := rfl

@[simp, grind =] theorem mem_ordinalFuncGraph_iff {δ : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}} {z : ZFSet.{u}} :
    z ∈ ordinalFuncGraph δ f ↔ ∃ ξ < δ, z = pair ξ.toZFSet (f ξ).toZFSet := by
  simp [ordinalFuncGraph]

/-- If `f` maps ordinals `< δ` into `< γ`, then `ordinalFuncGraph δ f` is a set-theoretic
function `δ → γ` whose ordered-pair membership characterizes `f`. -/
theorem isFunc_ordinalFuncGraph {δ γ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    (hf : ∀ ξ < δ, f ξ < γ) :
    IsFunc δ.toZFSet γ.toZFSet (ordinalFuncGraph δ f) ∧
      ∀ ξ < δ, ∀ ζ < γ,
        pair ξ.toZFSet ζ.toZFSet ∈ ordinalFuncGraph δ f ↔ ζ = f ξ := by
  have hmem {ξ ζ : Ordinal.{u}} (hξ : ξ < δ) :
      pair ξ.toZFSet ζ.toZFSet ∈ ordinalFuncGraph δ f ↔ ζ = f ξ :=
    mem_ordinalFuncGraph_iff.trans
      ⟨fun ⟨_, _, hEq⟩ ↦ let ⟨h1, h2⟩ := pair_injective hEq
        Ordinal.toZFSet_injective h2 ▸ Ordinal.toZFSet_injective h1 ▸ rfl,
       fun hEq ↦ ⟨ξ, hξ, hEq ▸ rfl⟩⟩
  refine ⟨⟨fun _ hp ↦ ?_, fun _ hu ↦ ?_⟩, fun _ hξ _ _ ↦ hmem hξ⟩
  · rcases mem_ordinalFuncGraph_iff.mp hp with ⟨ξ, hξ, rfl⟩
    exact pair_mem_prod.mpr
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hf ξ hξ)⟩
  · obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
    exact ⟨(f ξ).toZFSet, (hmem hξ).mpr rfl, fun _ hw ↦
      let ⟨_, _, hEq⟩ := mem_ordinalFuncGraph_iff.mp hw
      let ⟨h1, h2⟩ := pair_injective hEq; Ordinal.toZFSet_injective h1 ▸ h2⟩
end ZFSet

namespace Ordinal
/-- An ordinal $\delta$ is *Woodin* if for every $f : \delta \to \delta$ there exist an
$f$-closed ordinal $\kappa < \delta$ and an elementary inner-model embedding $j : V \to M$ with
$\mathrm{crit}(j) = \kappa$ and $V_{j(f)(\kappa)} \subseteq M$. -/
def IsWoodin (δ : Ordinal.{u}) : Prop :=
  ∀ f : Ordinal.{u} → Ordinal.{u}, (∀ ξ < δ, f ξ < δ) →
    ∃ κ < δ, (∀ ξ < κ, f ξ < κ) ∧
      ∃ (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}) (η : Ordinal.{u}),
        ZFClass.HasCriticalPoint M j κ ∧
        ZFSet.pair κ.toZFSet η.toZFSet ∈ j (ZFSet.ordinalFuncGraph δ f) ∧
        ∀ x ∈ ZFSet.vonNeumann η, x ∈ M

@[grind =] theorem isWoodin_iff {δ : Ordinal.{u}} :
    δ.IsWoodin ↔
      ∀ f : Ordinal.{u} → Ordinal.{u}, (∀ ξ < δ, f ξ < δ) →
        ∃ κ < δ, (∀ ξ < κ, f ξ < κ) ∧
          ∃ (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}) (η : Ordinal.{u}),
            ZFClass.HasCriticalPoint M j κ ∧
            ZFSet.pair κ.toZFSet η.toZFSet ∈ j (ZFSet.ordinalFuncGraph δ f) ∧
            ∀ x ∈ ZFSet.vonNeumann η, x ∈ M := Iff.rfl

/-- Negative witness: `0` is not a Woodin ordinal. -/
theorem not_isWoodin_zero : ¬ IsWoodin (0 : Ordinal.{u}) := fun h ↦
  let ⟨κ, hκ, _⟩ := h id fun _ hξ ↦ hξ; (zero_le : (0 : Ordinal.{u}) ≤ κ).not_gt hκ

/-- Every Woodin ordinal $\delta$ is strictly greater than $\omega$. -/
theorem IsWoodin.omega0_lt {δ : Ordinal.{u}} (hδ : δ.IsWoodin) : omega0 < δ :=
  let ⟨_, hκ, _, _, _, _, hc, _⟩ := hδ id fun _ hξ ↦ hξ; hc.omega0_lt.trans hκ

/-- Every Woodin ordinal $\delta$ is a limit ordinal. -/
theorem IsWoodin.isSuccLimit {δ : Ordinal.{u}} (hδ : δ.IsWoodin) : Order.IsSuccLimit δ := by
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_iff.mpr ⟨0, pos_of_gt hδ.omega0_lt⟩,
    Order.isSuccPrelimit_of_succ_lt fun a ha ↦ by_contra fun hle ↦ ?_⟩
  obtain rfl : δ = Order.succ a := le_antisymm (not_lt.mp hle) (Order.succ_le_of_lt ha)
  obtain ⟨κ, hκ, hcl, _, _, _, hc, -⟩ := hδ (fun _ ↦ a) fun _ _ ↦ Order.lt_succ a
  exact not_lt_of_ge (Order.lt_succ_iff.mp hκ) (hcl 0 (pos_of_gt hc.omega0_lt))

/-- Below any Woodin ordinal $\delta$ and above any $\alpha < \delta$, there exists a critical
point $\kappa \in (\alpha, \delta)$ of an elementary inner-model embedding. -/
theorem IsWoodin.exists_gt_lt_and_hasCriticalPoint {δ : Ordinal.{u}} (hδ : δ.IsWoodin)
    {α : Ordinal.{u}} (hα : α < δ) :
    ∃ κ, α < κ ∧ κ < δ ∧ ∃ (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}),
      ZFClass.HasCriticalPoint M j κ := by
  classical
  let f (ξ : Ordinal.{u}) : Ordinal.{u} := if ξ = 0 then α + 1 else 0
  obtain ⟨κ, hκ, hcl, M, j, _, hc, -⟩ := hδ f fun _ _ ↦ by
    dsimp only [f]; split_ifs
    · exact hδ.isSuccLimit.add_one_lt hα
    · exact pos_of_gt hδ.omega0_lt
  exact ⟨κ, (lt_add_one α).trans (by simpa [f] using hcl 0 (pos_of_gt hc.omega0_lt)),
    hκ, M, j, hc⟩

/-- Every Woodin ordinal $\delta$ is an initial ordinal. -/
theorem IsWoodin.ord_card_eq {δ : Ordinal.{u}} (hδ : δ.IsWoodin) : δ.card.ord = δ :=
  le_antisymm (Cardinal.ord_card_le δ) (le_of_not_gt fun hlt ↦
    let ⟨_, hκ1, hκ2, _, _, hc⟩ := hδ.exists_gt_lt_and_hasCriticalPoint hlt
    not_lt_of_ge (card_le_card hκ2.le)
      (Cardinal.ord_lt_ord.mp (hc.ord_card_eq.symm ▸ hκ1)))

/-- Every Woodin ordinal $\delta$ is regular ($\mathrm{cof}(\delta) = \delta.\mathrm{card}$). -/
theorem IsWoodin.cof_eq_card {δ : Ordinal.{u}} (hδ : δ.IsWoodin) : δ.cof = δ.card := by
  refine le_antisymm (cof_le_card δ) (le_of_not_gt fun hcof ↦ ?_); classical
  obtain ⟨s, hs_cof, hs_card⟩ := Order.exists_cof_eq δ.ToType
  let γ : Ordinal.{u} := δ.cof.ord
  have hγ : γ < δ := hδ.ord_card_eq ▸ Cardinal.ord_lt_ord.mpr hcof
  obtain ⟨eqv⟩ : Nonempty (γ.ToType ≃ s) := Cardinal.eq.mp (by
    rw [Cardinal.mk_toType, Cardinal.card_ord, hs_card, ← cof_type, type_toType])
  let g (ξ : Ordinal.{u}) : Ordinal.{u} :=
    if hξ : ξ < γ then toOrd (eqv (mkOrd ξ hξ)).val else 0
  let h (η : Ordinal.{u}) : Ordinal.{u} :=
    if η = 0 then γ + 1 else if hex : ∃ ξ < γ, η = 1 + ξ then g hex.choose + 1 else 0
  obtain ⟨κ, hκ, hcl, _, _, _, hc, -⟩ := hδ h fun _ _ ↦ by
    dsimp only [h]; split_ifs with _ hex
    · exact hδ.isSuccLimit.add_one_lt hγ
    · exact hδ.isSuccLimit.add_one_lt (by
        simp only [g, hex.choose_spec.1, ↓reduceDIte]; exact toOrd_lt _)
    · exact pos_of_gt hδ.omega0_lt
  have hγκ : γ < κ := (lt_add_one γ).trans (by simpa [h] using hcl 0 (pos_of_gt hc.omega0_lt))
  obtain ⟨y, hy_s, hκy⟩ := hs_cof (mkOrd κ hκ)
  let ξ := toOrd (eqv.symm ⟨y, hy_s⟩); have hξγ : ξ < γ := toOrd_lt _
  have hex : ∃ ζ < γ, 1 + ξ = 1 + ζ := ⟨ξ, hξγ, rfl⟩
  have h1ξ_lt : 1 + ξ < κ := (lt_or_ge ξ omega0).elim
    (fun hfin ↦ let ⟨n, hn⟩ := lt_omega0.mp hfin
      hn ▸ ((by exact_mod_cast natCast_lt_omega0 (1 + n) :
        (1 : Ordinal.{u}) + n < omega0)).trans hc.omega0_lt)
    (fun hinf ↦ (one_add_of_omega0_le hinf).symm ▸ hξγ.trans hγκ)
  have hgξ : g ξ + 1 < κ := by
    simpa only [h, (pos_of_gt (zero_lt_one.trans_le le_self_add)).ne', ↓reduceIte, hex,
      ↓reduceDIte, add_left_cancel hex.choose_spec.2.symm] using hcl (1 + ξ) h1ξ_lt
  have hgy : g ξ = toOrd y := by
    simp only [g, hξγ, ↓reduceDIte,
      show mkOrd ξ hξγ = eqv.symm ⟨y, hy_s⟩ from toOrd_injective (by simp [ξ]),
      Equiv.apply_symm_apply]
  have hle_y : κ ≤ g ξ := by
    simpa only [hgy, toOrd, OrderIso.symm_apply_apply] using
      Subtype.coe_le_coe.mpr ((ToType.mk (o := δ)).symm.monotone hκy)
  exact not_lt_of_ge hle_y ((lt_add_one _).trans hgξ)
end Ordinal

namespace Cardinal
/-- A cardinal $\delta$ is *Woodin* if its initial ordinal `δ.ord` satisfies `Ordinal.IsWoodin`. -/
def IsWoodin (δ : Cardinal.{u}) : Prop := Ordinal.IsWoodin δ.ord

@[simp, grind =] theorem isWoodin_iff {δ : Cardinal.{u}} :
    δ.IsWoodin ↔ Ordinal.IsWoodin δ.ord := Iff.rfl

/-- Every Woodin cardinal $\delta$ is uncountable ($\aleph_0 < \delta$). -/
theorem IsWoodin.aleph0_lt {δ : Cardinal.{u}} (hδ : δ.IsWoodin) : ℵ₀ < δ := by
  rw [← ord_lt_ord, ord_aleph0]; exact hδ.omega0_lt

/-- Below any Woodin cardinal $\delta$ and above any $\mu < \delta$, there exists a measurable
cardinal $\kappa \in (\mu, \delta)$. -/
theorem IsWoodin.exists_isMeasurable {δ : Cardinal.{u}} (hδ : δ.IsWoodin)
    {μ : Cardinal.{u}} (hμ : μ < δ) : ∃ κ, μ < κ ∧ κ < δ ∧ κ.IsMeasurable := by
  obtain ⟨κ₀, h1, h2, _, _, hc⟩ :=
    Ordinal.IsWoodin.exists_gt_lt_and_hasCriticalPoint hδ (ord_lt_ord.mpr hμ)
  refine ⟨κ₀.card, ?_, ?_, hc.isMeasurable_card⟩ <;> rwa [← ord_lt_ord, hc.ord_card_eq]

/-- Every Woodin cardinal $\delta$ is a strong limit cardinal. -/
theorem IsWoodin.isStrongLimit {δ : Cardinal.{u}} (hδ : δ.IsWoodin) : δ.IsStrongLimit :=
  ⟨(aleph0_pos.trans hδ.aleph0_lt).ne', fun _ hμ ↦
    let ⟨_, hμκ, hκδ, hm⟩ := hδ.exists_isMeasurable hμ
    (hm.isStrongLimit.isStrongPrelimit hμκ).trans hκδ⟩

/-- Every Woodin cardinal $\delta$ is regular. -/
theorem IsWoodin.isRegular {δ : Cardinal.{u}} (hδ : δ.IsWoodin) : δ.IsRegular :=
  ⟨hδ.aleph0_lt.le, by rw [Ordinal.IsWoodin.cof_eq_card hδ, card_ord]⟩

/-- Every Woodin cardinal $\delta$ is strongly inaccessible (`Cardinal.IsInaccessible`). -/
theorem IsWoodin.isInaccessible {δ : Cardinal.{u}} (hδ : δ.IsWoodin) : δ.IsInaccessible :=
  ⟨hδ.aleph0_lt, hδ.isRegular.le_cof_ord, hδ.isStrongLimit.isStrongPrelimit⟩

/-- Every Woodin cardinal $\delta$ equals the supremum of the measurable cardinals below
$\delta$. -/
theorem IsWoodin.sSup_measurable_lt_eq {δ : Cardinal.{u}} (hδ : δ.IsWoodin) :
    sSup {κ : Cardinal.{u} | κ < δ ∧ κ.IsMeasurable} = δ := by
  have hbdd : BddAbove {κ | κ < δ ∧ κ.IsMeasurable} := ⟨δ, fun _ hκ ↦ hκ.1.le⟩
  obtain ⟨κ₀, _, h2, hm0⟩ := hδ.exists_isMeasurable (aleph0_pos.trans hδ.aleph0_lt)
  refine le_antisymm (csSup_le ⟨κ₀, h2, hm0⟩ fun _ hκ ↦ hκ.1.le)
    (le_of_forall_lt fun _ hμ ↦ ?_)
  obtain ⟨_, hμκ, hκδ, hm⟩ := hδ.exists_isMeasurable hμ
  exact hμκ.trans_le (le_csSup hbdd ⟨hκδ, hm⟩)

/-- Negative witness: `0` is not a Woodin cardinal. -/
theorem not_isWoodin_zero : ¬ IsWoodin (0 : Cardinal.{u}) := by
  rw [isWoodin_iff, ord_zero]; exact Ordinal.not_isWoodin_zero

/-- Negative witness: `ℵ₀` is not a Woodin cardinal. -/
theorem not_isWoodin_aleph0 : ¬ IsWoodin (ℵ₀ : Cardinal.{u}) := fun h ↦ h.aleph0_lt.false

/-- Negative witness: no successor cardinal `Order.succ μ` is a Woodin cardinal. -/
theorem not_isWoodin_succ (μ : Cardinal.{u}) : ¬ IsWoodin (Order.succ μ) :=
  fun h ↦ Order.not_isSuccLimit_succ μ h.isStrongLimit.isSuccLimit

/-- Every Woodin cardinal strictly exceeds $\aleph_\omega$. -/
theorem aleph_omega0_lt_of_isWoodin {δ : Cardinal.{u}} (hδ : δ.IsWoodin) :
    aleph Ordinal.omega0 < δ :=
  aleph_omega0_lt_of_isRegular_isStrongLimit hδ.aleph0_lt hδ.isRegular hδ.isStrongLimit

/-- Negative witness: $\aleph_\omega$ is not a Woodin cardinal. -/
theorem not_isWoodin_aleph_omega0 : ¬ IsWoodin (aleph Ordinal.omega0 : Cardinal.{u}) :=
  fun h ↦ (aleph_omega0_lt_of_isWoodin h).false
end Cardinal

/-! ### Relativized model measurability and internal Woodinness -/

namespace ZFClass
open ZFSet (ofOrdinalSub pair IsFunc ordinalFuncGraph)
variable {M W : ZFClass.{u}}

/-- Relativized $\Omega$-complete nonprincipal ultrafilter `uSet ∈ M` on `Ω` inside `M`. -/
def IsModelCompleteUltrafilter (M : ZFClass.{u}) (Ω : Ordinal.{u}) (uSet : ZFSet.{u}) : Prop :=
  uSet ∈ M ∧ uSet ⊆ Ω.toZFSet.powerset.sep (· ∈ M) ∧ (∅ : ZFSet.{u}) ∉ uSet ∧
  Ω.toZFSet ∈ uSet ∧ (∀ A ∈ uSet, ∀ B ∈ uSet, A ∩ B ∈ uSet) ∧
  (∀ A ∈ uSet, ∀ B ∈ M, B ⊆ Ω.toZFSet → A ⊆ B → B ∈ uSet) ∧
  (∀ X ∈ M, X ⊆ Ω.toZFSet → X ∈ uSet ∨ Ω.toZFSet.sep (· ∉ X) ∈ uSet) ∧
  (∀ ξ < Ω, Ω.toZFSet.sep (· ≠ ξ.toZFSet) ∈ uSet) ∧
  ∀ γ < Ω, ∀ f ∈ M, IsFunc Ω.toZFSet γ.toZFSet f →
    ∃ η < γ, Ω.toZFSet.sep (fun α ↦ pair α η.toZFSet ∈ f) ∈ uSet

theorem isModelCompleteUltrafilter_def (M : ZFClass.{u}) (Ω : Ordinal.{u}) (uSet : ZFSet.{u}) :
    M.IsModelCompleteUltrafilter Ω uSet =
      (uSet ∈ M ∧ uSet ⊆ Ω.toZFSet.powerset.sep (· ∈ M) ∧ (∅ : ZFSet.{u}) ∉ uSet ∧
      Ω.toZFSet ∈ uSet ∧ (∀ A ∈ uSet, ∀ B ∈ uSet, A ∩ B ∈ uSet) ∧
      (∀ A ∈ uSet, ∀ B ∈ M, B ⊆ Ω.toZFSet → A ⊆ B → B ∈ uSet) ∧
      (∀ X ∈ M, X ⊆ Ω.toZFSet → X ∈ uSet ∨ Ω.toZFSet.sep (· ∉ X) ∈ uSet) ∧
      (∀ ξ < Ω, Ω.toZFSet.sep (· ≠ ξ.toZFSet) ∈ uSet) ∧
      ∀ γ < Ω, ∀ f ∈ M, IsFunc Ω.toZFSet γ.toZFSet f →
        ∃ η < γ, Ω.toZFSet.sep (fun α ↦ pair α η.toZFSet ∈ f) ∈ uSet) := rfl

@[grind =] theorem isModelCompleteUltrafilter_iff {Ω : Ordinal.{u}} {uSet : ZFSet.{u}} :
    M.IsModelCompleteUltrafilter Ω uSet ↔
      uSet ∈ M ∧ uSet ⊆ Ω.toZFSet.powerset.sep (· ∈ M) ∧ (∅ : ZFSet.{u}) ∉ uSet ∧
      Ω.toZFSet ∈ uSet ∧ (∀ A ∈ uSet, ∀ B ∈ uSet, A ∩ B ∈ uSet) ∧
      (∀ A ∈ uSet, ∀ B ∈ M, B ⊆ Ω.toZFSet → A ⊆ B → B ∈ uSet) ∧
      (∀ X ∈ M, X ⊆ Ω.toZFSet → X ∈ uSet ∨ Ω.toZFSet.sep (· ∉ X) ∈ uSet) ∧
      (∀ ξ < Ω, Ω.toZFSet.sep (· ≠ ξ.toZFSet) ∈ uSet) ∧
      ∀ γ < Ω, ∀ f ∈ M, IsFunc Ω.toZFSet γ.toZFSet f →
        ∃ η < γ, Ω.toZFSet.sep (fun α ↦ pair α η.toZFSet ∈ f) ∈ uSet := Iff.rfl

/-- Negative witness: `∅` is never a relativized $\Omega$-complete ultrafilter. -/
@[simp] theorem not_isModelCompleteUltrafilter_empty (M : ZFClass.{u}) (Ω : Ordinal.{u}) :
    ¬ M.IsModelCompleteUltrafilter Ω ∅ := fun h ↦ ZFSet.notMem_empty _ h.2.2.2.1

/-- An ordinal `Ω` is *measurable inside `M`* if $\omega < \Omega$, `Ω` is an `M`-cardinal,
and there exists an $\Omega$-complete nonprincipal ultrafilter `uSet ∈ M` on `Ω`. -/
def IsModelMeasurable (M : ZFClass.{u}) (Ω : Ordinal.{u}) : Prop :=
  Ordinal.omega0 < Ω ∧ M.IsInnerModelCardinal Ω ∧
    ∃ uSet : ZFSet.{u}, M.IsModelCompleteUltrafilter Ω uSet

theorem isModelMeasurable_def (M : ZFClass.{u}) (Ω : Ordinal.{u}) :
    M.IsModelMeasurable Ω =
      (Ordinal.omega0 < Ω ∧ M.IsInnerModelCardinal Ω ∧
        ∃ uSet : ZFSet.{u}, M.IsModelCompleteUltrafilter Ω uSet) := rfl

@[grind =] theorem isModelMeasurable_iff {Ω : Ordinal.{u}} :
    M.IsModelMeasurable Ω ↔
      Ordinal.omega0 < Ω ∧ M.IsInnerModelCardinal Ω ∧
        ∃ uSet : ZFSet.{u}, M.IsModelCompleteUltrafilter Ω uSet := Iff.rfl

/-- Negative witness: $\omega$ is never measurable inside `M`. -/
@[simp] theorem not_isModelMeasurable_omega0 (M : ZFClass.{u}) :
    ¬ M.IsModelMeasurable Ordinal.omega0 := fun h ↦ lt_irrefl _ h.1

private noncomputable def ultrafilterToZFSet {Ω : Cardinal.{u}} (U : Ultrafilter Ω.ord.ToType) :
    ZFSet.{u} :=
  Ω.ord.toZFSet.powerset.sep fun A ↦ {ξ : Ω.ord.ToType | (toOrd ξ).toZFSet ∈ A} ∈ U

private lemma mem_ultrafilterToZFSet_iff {Ω : Cardinal.{u}} {U : Ultrafilter Ω.ord.ToType}
    {A : ZFSet.{u}} : A ∈ ultrafilterToZFSet U ↔
      A ⊆ Ω.ord.toZFSet ∧ {ξ : Ω.ord.ToType | (toOrd ξ).toZFSet ∈ A} ∈ U := by
  simp [ultrafilterToZFSet, ZFSet.mem_sep, ZFSet.mem_powerset]

private lemma mem_ultrafilterToZFSet_of_mem {Ω : Cardinal.{u}} {U : Ultrafilter Ω.ord.ToType}
    {A : ZFSet.{u}} (hA : A ⊆ Ω.ord.toZFSet) {S : Set Ω.ord.ToType} (hS : S ∈ (U : Filter _))
    (h : ∀ ξ ∈ S, (toOrd ξ).toZFSet ∈ A) : A ∈ ultrafilterToZFSet U :=
  mem_ultrafilterToZFSet_iff.mpr ⟨hA, Filter.mem_of_superset hS fun ξ hξ ↦
    Set.mem_ofPred_eq.mpr (h ξ hξ)⟩

private lemma mem_sep_ord {o : Ordinal.{u}} {P : ZFSet.{u} → Prop} {z : ZFSet.{u}}
    (h : z ∈ o.toZFSet.sep P) : ∃ ξ < o, z = ξ.toZFSet ∧ P ξ.toZFSet :=
  let ⟨hz, hP⟩ := ZFSet.mem_sep.mp h
  let ⟨ξ, hξ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hz; ⟨ξ, hξ, hEq.symm, hEq ▸ hP⟩

private noncomputable def ultrafilterOfModelUltrafilter {Ω : Cardinal.{u}} {uSet : ZFSet.{u}}
    (hu : IsModelCompleteUltrafilter Set.univ Ω.ord uSet) : Ultrafilter Ω.ord.ToType :=
  let F : Filter Ω.ord.ToType :=
    { sets := {S | ofOrdinalSub Ω.ord S ∈ uSet}
      univ_sets := by rw [Set.mem_ofPred_eq, ZFSet.ofOrdinalSub_univ]; exact hu.2.2.2.1
      sets_of_superset := fun {_ T} hS hST ↦ hu.2.2.2.2.2.1 _ (Set.mem_ofPred_eq.mp hS) _ trivial
        (ZFSet.ofOrdinalSub_subset Ω.ord T) (ZFSet.ofOrdinalSub_mono hST)
      inter_sets := fun {_ _} hS hT ↦ by
        rw [Set.mem_ofPred_eq, ZFSet.ofOrdinalSub_inter]; exact hu.2.2.2.2.1 _ hS _ hT }
  Ultrafilter.ofComplNotMemIff F fun S ↦ by
    change ofOrdinalSub Ω.ord Sᶜ ∉ uSet ↔ ofOrdinalSub Ω.ord S ∈ uSet
    refine ⟨fun hnot ↦ (hu.2.2.2.2.2.2.1 _ trivial
        (ZFSet.ofOrdinalSub_subset Ω.ord S)).resolve_right fun h2 ↦ hnot (hu.2.2.2.2.2.1 _ h2 _
        trivial (ZFSet.ofOrdinalSub_subset Ω.ord Sᶜ) fun _ hz ↦ ?_),
      fun hS hSc ↦ hu.2.2.1 ((by rw [← ZFSet.ofOrdinalSub_inter, Set.inter_compl_self,
        ZFSet.ofOrdinalSub_empty] : ofOrdinalSub Ω.ord S ∩ ofOrdinalSub Ω.ord Sᶜ = ∅) ▸
          hu.2.2.2.2.1 _ hS _ hSc)⟩
    obtain ⟨ζ, hζ, rfl, hnotS⟩ := mem_sep_ord hz
    exact ZFSet.mem_ofOrdinalSub_iff.mpr ⟨mkOrd ζ hζ, fun hm ↦ hnotS
      (ZFSet.mem_ofOrdinalSub_iff.mpr ⟨mkOrd ζ hζ, hm, by simp⟩), by simp⟩

/-- Over the ambient universe `Set.univ`, `ZFClass.IsModelMeasurable Set.univ Ω.ord` is equivalent
to `Cardinal.IsMeasurable Ω`. -/
@[simp] theorem isModelMeasurable_univ_iff {Ω : Cardinal.{u}} :
    ZFClass.IsModelMeasurable Set.univ Ω.ord ↔ Cardinal.IsMeasurable Ω := by
  refine ⟨fun ⟨hω, _, uSet, hu⟩ ↦ ?_, fun ⟨hω, U, hU, hnp⟩ ↦ ?_⟩
  · classical
    have hω' : ℵ₀ < Ω := Cardinal.ord_lt_ord.mp (Cardinal.ord_aleph0.symm ▸ hω)
    refine ⟨hω', ultrafilterOfModelUltrafilter hu, fun {ι} hι f hf ↦ ?_, fun ξ ↦ ?_⟩
    · obtain ⟨eι⟩ : Nonempty (ι ≃ (#ι).ord.ToType) :=
        Cardinal.eq.mp (by rw [Cardinal.mk_toType, Cardinal.card_ord])
      have hγ : (1 : Ordinal.{u}) + (#ι).ord < Ω.ord := Cardinal.lt_ord.mpr (by
        rw [Ordinal.card_add, Ordinal.card_one, Cardinal.card_ord]
        exact Cardinal.add_lt_of_lt hω'.le (Cardinal.one_lt_aleph0.trans hω') hι)
      let g (ζ : Ordinal.{u}) : Ordinal.{u} :=
        if hζ : ζ < Ω.ord then
          if hs : ∃ i : ι, mkOrd ζ hζ ∉ f i then 1 + toOrd (eι (Classical.choose hs)) else 0
        else 0
      obtain ⟨hfunc, hpair⟩ := ZFSet.isFunc_ordinalFuncGraph (δ := Ω.ord) (f := g)
        (γ := 1 + (#ι).ord) fun ζ hζ ↦ by
          simp only [g, hζ, ↓reduceDIte]; split_ifs
          · exact (add_lt_add_iff_left 1).mpr (toOrd_lt _)
          · exact (zero_lt_one : (0 : Ordinal.{u}) < 1).trans_le le_self_add
      obtain ⟨η, hη, hηU⟩ := hu.2.2.2.2.2.2.2.2 (1 + (#ι).ord) hγ _ trivial hfunc
      by_cases hη0 : η = 0
      · subst hη0
        refine hu.2.2.2.2.2.1 _ hηU _ trivial (ZFSet.ofOrdinalSub_subset Ω.ord _) fun _ hz ↦ ?_
        obtain ⟨ζ, hζ, rfl, hp⟩ := mem_sep_ord hz
        refine ZFSet.mem_ofOrdinalSub_iff.mpr ⟨mkOrd ζ hζ,
          Set.mem_iInter.mpr fun i ↦ by_contra fun hni ↦ ?_, by simp⟩
        have hg0 : g ζ = 0 := ((hpair ζ hζ 0 hη).mp hp).symm
        have hex : ∃ i : ι, mkOrd ζ hζ ∉ f i := ⟨i, hni⟩
        simp only [g, hζ, hex, ↓reduceDIte] at hg0
        exact ((zero_lt_one : (0 : Ordinal.{u}) < 1).trans_le le_self_add).ne' hg0
      · have h1η : (1 : Ordinal.{u}) ≤ η := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hη0)
        let i₀ : ι := eι.symm (mkOrd (η - 1)
          ((add_lt_add_iff_left 1).mp ((Ordinal.add_sub_cancel_of_le h1η).symm ▸ hη)))
        have hemp :
            Ω.ord.toZFSet.sep (fun α ↦ pair α η.toZFSet ∈ ordinalFuncGraph Ω.ord g) ∩
              ofOrdinalSub Ω.ord (f i₀) = ∅ := by
          ext z; simp only [ZFSet.notMem_empty, iff_false]; intro hz
          obtain ⟨⟨ζ, hζ, rfl, hp⟩, ξ, hξi, hEq⟩ :=
            ((ZFSet.mem_inter.mp hz).imp_left mem_sep_ord).imp_right ZFSet.mem_ofOrdinalSub_iff.mp
          have hgEq : η = g ζ := (hpair ζ hζ η hη).mp hp
          simp only [g, hζ, ↓reduceDIte] at hgEq
          split_ifs at hgEq with hs
          · have hch : Classical.choose hs = i₀ := eι.injective (toOrd_injective (by
              simpa [i₀] using
                (add_left_cancel ((Ordinal.add_sub_cancel_of_le h1η).trans hgEq)).symm))
            have hξEq : mkOrd ζ hζ = ξ :=
              toOrd_injective (by simpa [toOrd] using Ordinal.toZFSet_injective hEq)
            exact (hch ▸ Classical.choose_spec hs) (hξEq ▸ hξi)
          · exact hη0 hgEq
        exact (hu.2.2.1 (hemp ▸ hu.2.2.2.2.1 _ hηU _
          (show ofOrdinalSub Ω.ord (f i₀) ∈ uSet from hf i₀))).elim
    · refine hu.2.2.2.2.2.1 _ (hu.2.2.2.2.2.2.2.1 (toOrd ξ) (toOrd_lt ξ)) _ trivial
        (ZFSet.ofOrdinalSub_subset Ω.ord _) fun _ hz ↦ ?_
      obtain ⟨α, hα, rfl, hne⟩ := mem_sep_ord hz
      exact ZFSet.mem_ofOrdinalSub_iff.mpr ⟨mkOrd α hα, fun hEq ↦ hne (by
        rw [Set.mem_singleton_iff] at hEq; subst hEq; simp [toOrd]), by simp⟩
  · have hlt (ξ : Ω.ord.ToType) : (toOrd ξ).toZFSet ∈ Ω.ord.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt ξ)
    refine ⟨Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr hω, isInnerModelCardinal_ord Ω trivial,
      ultrafilterToZFSet U, trivial,
      fun _ hz ↦ ZFSet.mem_sep.mpr ⟨(ZFSet.mem_sep.mp hz).1, trivial⟩,
      fun h ↦ U.empty_notMem ((show {ξ : Ω.ord.ToType |
          (toOrd ξ).toZFSet ∈ (∅ : ZFSet.{u})} = ∅ by ext; simp) ▸
        (mem_ultrafilterToZFSet_iff.mp h).2),
      mem_ultrafilterToZFSet_of_mem (fun _ hz ↦ hz) Filter.univ_mem fun ξ _ ↦ hlt ξ,
      fun _ hA _ hB ↦ mem_ultrafilterToZFSet_of_mem
        (fun _ hz ↦ (mem_ultrafilterToZFSet_iff.mp hA).1 (ZFSet.mem_inter.mp hz).1)
        (Filter.inter_mem (mem_ultrafilterToZFSet_iff.mp hA).2 (mem_ultrafilterToZFSet_iff.mp hB).2)
        fun _ hξ ↦ ZFSet.mem_inter.mpr
          ⟨Set.mem_ofPred_eq.mp hξ.1, Set.mem_ofPred_eq.mp hξ.2⟩,
      fun _ hA _ _ hB hAB ↦ mem_ultrafilterToZFSet_of_mem hB (mem_ultrafilterToZFSet_iff.mp hA).2
        fun _ hξ ↦ hAB (Set.mem_ofPred_eq.mp hξ),
      fun X _ hX ↦ (U.mem_or_compl_mem {ξ : Ω.ord.ToType | (toOrd ξ).toZFSet ∈ X}).imp
        (fun h1 ↦ mem_ultrafilterToZFSet_iff.mpr ⟨hX, h1⟩)
        (fun h2 ↦ mem_ultrafilterToZFSet_of_mem ZFSet.sep_subset h2
          fun ξ hξ ↦ ZFSet.mem_sep.mpr ⟨hlt ξ, hξ⟩),
      fun ζ hζ ↦ mem_ultrafilterToZFSet_of_mem ZFSet.sep_subset (hnp (mkOrd ζ hζ))
        fun ξ hξ ↦ ZFSet.mem_sep.mpr ⟨hlt ξ, fun hEq ↦ hξ (toOrd_injective
          (by simpa [toOrd] using Ordinal.toZFSet_injective hEq))⟩,
      fun γ hγ f _ hf ↦ ?_⟩
    obtain ⟨η, hηU⟩ := hU.exists_mem_of_iUnion_eq_univ
      (f := fun η : γ.ToType ↦
        {ξ : Ω.ord.ToType | pair (toOrd ξ).toZFSet (toOrd η).toZFSet ∈ f})
      ((Cardinal.mk_toType γ).symm ▸ Cardinal.lt_ord.mp hγ) (Set.ext fun ξ ↦
        ⟨fun _ ↦ trivial, fun _ ↦ by
          obtain ⟨_, hp, _⟩ := hf.2 (toOrd ξ).toZFSet (hlt ξ)
          obtain ⟨η, hη, rfl⟩ :=
            Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hf.1 hp)).2
          exact Set.mem_iUnion.mpr ⟨mkOrd η hη, by simpa using hp⟩⟩)
    exact ⟨toOrd η, toOrd_lt η, mem_ultrafilterToZFSet_of_mem ZFSet.sep_subset hηU
      fun ξ hξ ↦ ZFSet.mem_sep.mpr ⟨hlt ξ, Set.mem_ofPred_eq.mp hξ⟩⟩

/-- Intrinsic relativized Woodin cardinal inside a transitive class `W : ZFClass.{u}`:
$\omega < \delta$, $\delta$ is a $W$-cardinal, and for every $f \in W$ mapping $\delta \to \delta$
there exist $\kappa < \theta < \delta$ both closed under $f$, a transitive set $M \in W$, and an
**internal** set-function elementary embedding $j \in W$ from $V_{\theta + 4}^W$ into $M$ with
critical point $\kappa$ such that $V_{j(f \upharpoonright \theta)(\kappa)}^W \subseteq M$.
Because $j \in W$ is an internal set of $W$, external embeddings (such as $0^\#$ on $L$) cannot
witness Woodinness inside $W$. -/
def IsWoodinInModel (W : ZFClass.{u}) (δ : Ordinal.{u}) : Prop :=
  Ordinal.omega0 < δ ∧ W.IsInnerModelCardinal δ ∧
  ∀ f ∈ W, IsFunc δ.toZFSet δ.toZFSet f →
    ∃ κ < δ, (∀ ξ < κ, ∀ ζ < δ, pair ξ.toZFSet ζ.toZFSet ∈ f → ζ < κ) ∧
      ∃ θ < δ, κ < θ ∧ (∀ ξ < θ, ∀ ζ < δ, pair ξ.toZFSet ζ.toZFSet ∈ f → ζ < θ) ∧
        ∃ (M jSet : ZFSet.{u}) (η : Ordinal.{u}),
          M ∈ W ∧ M.IsTransitive ∧ jSet ∈ W ∧
          IsFunc ((ZFSet.vonNeumann (θ + 4)).sep (· ∈ W)) M jSet ∧
          ∃ j : ZFSet.{u} → ZFSet.{u},
            (∀ x ∈ (ZFSet.vonNeumann (θ + 4)).sep (· ∈ W), pair x (j x) ∈ jSet) ∧
            IsElementaryEmbedding ((ZFSet.vonNeumann (θ + 4)).sep (· ∈ W) : ZFClass.{u})
              (M : ZFClass.{u}) j ∧
            (∀ ξ < κ, j ξ.toZFSet = ξ.toZFSet) ∧ κ.toZFSet ∈ j κ.toZFSet ∧
            pair κ.toZFSet η.toZFSet ∈ j (f ∩ θ.toZFSet.prod θ.toZFSet) ∧
            ∀ x ∈ W, x ∈ ZFSet.vonNeumann η → x ∈ M

theorem isWoodinInModel_def (W : ZFClass.{u}) (δ : Ordinal.{u}) :
    W.IsWoodinInModel δ =
      (Ordinal.omega0 < δ ∧ W.IsInnerModelCardinal δ ∧
      ∀ f ∈ W, IsFunc δ.toZFSet δ.toZFSet f →
        ∃ κ < δ, (∀ ξ < κ, ∀ ζ < δ, pair ξ.toZFSet ζ.toZFSet ∈ f → ζ < κ) ∧
          ∃ θ < δ, κ < θ ∧ (∀ ξ < θ, ∀ ζ < δ, pair ξ.toZFSet ζ.toZFSet ∈ f → ζ < θ) ∧
            ∃ (M jSet : ZFSet.{u}) (η : Ordinal.{u}),
              M ∈ W ∧ M.IsTransitive ∧ jSet ∈ W ∧
              IsFunc ((ZFSet.vonNeumann (θ + 4)).sep (· ∈ W)) M jSet ∧
              ∃ j : ZFSet.{u} → ZFSet.{u},
                (∀ x ∈ (ZFSet.vonNeumann (θ + 4)).sep (· ∈ W), pair x (j x) ∈ jSet) ∧
                IsElementaryEmbedding ((ZFSet.vonNeumann (θ + 4)).sep (· ∈ W) : ZFClass.{u})
                  (M : ZFClass.{u}) j ∧
                (∀ ξ < κ, j ξ.toZFSet = ξ.toZFSet) ∧ κ.toZFSet ∈ j κ.toZFSet ∧
                pair κ.toZFSet η.toZFSet ∈ j (f ∩ θ.toZFSet.prod θ.toZFSet) ∧
                ∀ x ∈ W, x ∈ ZFSet.vonNeumann η → x ∈ M) := rfl

@[grind =] theorem isWoodinInModel_iff {δ : Ordinal.{u}} :
    W.IsWoodinInModel δ ↔
      Ordinal.omega0 < δ ∧ W.IsInnerModelCardinal δ ∧
      ∀ f ∈ W, IsFunc δ.toZFSet δ.toZFSet f →
        ∃ κ < δ, (∀ ξ < κ, ∀ ζ < δ, pair ξ.toZFSet ζ.toZFSet ∈ f → ζ < κ) ∧
          ∃ θ < δ, κ < θ ∧ (∀ ξ < θ, ∀ ζ < δ, pair ξ.toZFSet ζ.toZFSet ∈ f → ζ < θ) ∧
            ∃ (M jSet : ZFSet.{u}) (η : Ordinal.{u}),
              M ∈ W ∧ M.IsTransitive ∧ jSet ∈ W ∧
              IsFunc ((ZFSet.vonNeumann (θ + 4)).sep (· ∈ W)) M jSet ∧
              ∃ j : ZFSet.{u} → ZFSet.{u},
                (∀ x ∈ (ZFSet.vonNeumann (θ + 4)).sep (· ∈ W), pair x (j x) ∈ jSet) ∧
                IsElementaryEmbedding ((ZFSet.vonNeumann (θ + 4)).sep (· ∈ W) : ZFClass.{u})
                  (M : ZFClass.{u}) j ∧
                (∀ ξ < κ, j ξ.toZFSet = ξ.toZFSet) ∧ κ.toZFSet ∈ j κ.toZFSet ∧
                pair κ.toZFSet η.toZFSet ∈ j (f ∩ θ.toZFSet.prod θ.toZFSet) ∧
                ∀ x ∈ W, x ∈ ZFSet.vonNeumann η → x ∈ M := Iff.rfl

/-- Negative witness: no ordinal is Woodin inside the empty class. -/
@[simp] theorem not_isWoodinInModel_empty (δ : Ordinal.{u}) :
    ¬ IsWoodinInModel (∅ : ZFClass.{u}) δ := fun h ↦ h.2.1.1

/-- Negative witness: `0` is never Woodin inside any class `W`. -/
@[simp] theorem not_isWoodinInModel_zero (W : ZFClass.{u}) :
    ¬ W.IsWoodinInModel 0 := fun h ↦ not_lt_of_ge (zero_le (a := Ordinal.omega0)) h.1

/-- Negative witness: $\omega$ is never Woodin inside any class `W`. -/
@[simp] theorem not_isWoodinInModel_omega0 (W : ZFClass.{u}) :
    ¬ W.IsWoodinInModel Ordinal.omega0 := fun h ↦ lt_irrefl _ h.1
end ZFClass
