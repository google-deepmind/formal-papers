module

public import PaperLib.SetTheory.Cardinal.ClubFilter
public import PaperLib.SetTheory.FineStructureDeterminacy.JensenHierarchy
public import PaperLib.SetTheory.FineStructureDeterminacy.LargeCardinals

import PaperLib.SetTheory.Cardinal.WeakPower

/-!
# Equality of Constructible Hierarchies, $0^\#$, Diamond, and Square

Fine-structural foundations (under standard Lean axioms) connecting Gödel's constructible
hierarchy $L$, Jensen's $J$-hierarchy, ambient cardinal bridges, elementary self-embeddings
($0^\#$), stationary diamond $\Diamond_\kappa(S)$, Jensen's square $\Box_\kappa$, and relativized
model combinatorics.

## Main declarations
* `ZFSet.exists_isZFBijection_of_card_eq`, `ZFClass.isZFCModel_univ`,
  `ZFClass.isInnerModelZFC_univ`, `ZFClass.isInnerModelCardinal_univ_iff`,
  `ZFClass.isInnerModelRegularCardinal_univ_iff`, `ZFClass.innerModelOrdSucc_univ_eq`,
  `ZFClass.innerModelOrdSucc_le_of_subset`, `ZFClass.innerModelCardSucc_univ_eq`,
  `ZFClass.SatisfiesGCH`, `ZFClass.satisfiesGCH_univ_iff`.
* `ZFClass.IsElementarySelfEmbedding`, `ZFClass.HasSelfCriticalPoint`,
  `ZFClass.HasSelfCriticalPoint.omega0_lt`, `ZFClass.HasSelfCriticalPoint.isInnerModelCardinal`,
  `ZFSet.ZeroSharpExists`, `ZFSet.zeroSharpExists_iff_exists_hasSelfCriticalPoint`,
  `ZFSet.zeroSharpExists_iff_exists_hasSelfCriticalPoint_and_le`.
* `Cardinal.HasDiamondOn`, `Cardinal.hasDiamondOn_univ_iff`, `Cardinal.HasDiamondOn.two_powerlt_eq`,
  `Cardinal.HasDiamondOn.continuum_eq_aleph_one`, `Cardinal.not_hasDiamondOn_empty`,
  `Cardinal.not_hasDiamondOn_aleph0`, `Ordinal.IsLimitPoint`, `Cardinal.HasSquare`,
  `Cardinal.hasSquare_natCast`, `ZFClass.IsModelStationary`, `ZFClass.SatisfiesDiamond`,
  `ZFClass.SatisfiesSquare`, `ZFClass.SatisfiesSquare.hasSquare_of_innerModelCardSucc_eq`,
  `ZFClass.satisfiesSquare_univ_iff`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

/-! ### 2. Ambient-Universe Bridges and Relativized $\mathrm{GCH}$ -/

namespace ZFSet

/-- Any two ZFC sets of equal cardinality admit a set-theoretic bijection between them. -/
theorem exists_isZFBijection_of_card_eq {x y : ZFSet.{u}} (h : x.card = y.card) :
    ∃ f : ZFSet.{u}, IsZFBijection x y f := by
  have hmk : #(Shrink.{u} x) = #(Shrink.{u} y) := by
    rw [← Cardinal.lift_inj.{u, u + 1}, Cardinal.lift_mk_shrink'', Cardinal.lift_mk_shrink'',
      cardinalMk_coe_sort, cardinalMk_coe_sort, h]
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  let e' : x ≃ y := (equivShrink.{u} x).trans (e.trans (equivShrink.{u} y).symm)
  let f : ZFSet.{u} := iUnion fun a : x ↦ {pair a.val (e' a).val}
  refine ⟨f, isZFBijection_iff.mpr ⟨⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩,
    fun a₁ ha₁ a₂ ha₂ b hp₁ hp₂ ↦ ?_, fun b hb ↦ ?_⟩⟩
  · obtain ⟨a, rfl⟩ := by simpa only [f, mem_iUnion, mem_singleton] using hp
    exact pair_mem_prod.mpr ⟨a.property, (e' a).property⟩
  · refine ⟨(e' ⟨a, ha⟩).val, by simpa only [f, mem_iUnion, mem_singleton] using ⟨⟨a, ha⟩, rfl⟩,
      fun c hc ↦ ?_⟩
    obtain ⟨a', hEq⟩ := by simpa only [f, mem_iUnion, mem_singleton] using hc
    obtain ⟨h1, h2⟩ := pair_injective hEq
    exact h2.trans (congrArg (fun z : x ↦ (e' z).val) (Subtype.ext h1.symm))
  · obtain ⟨a₁', hEq₁⟩ := by simpa only [f, mem_iUnion, mem_singleton] using hp₁
    obtain ⟨a₂', hEq₂⟩ := by simpa only [f, mem_iUnion, mem_singleton] using hp₂
    obtain ⟨h1, h1'⟩ := pair_injective hEq₁; obtain ⟨h2, h2'⟩ := pair_injective hEq₂
    exact h1.trans ((congrArg Subtype.val (e'.injective (Subtype.ext (h1'.symm.trans h2')))).trans
      h2.symm)
  · refine ⟨(e'.symm ⟨b, hb⟩).val, (e'.symm ⟨b, hb⟩).property, ?_⟩
    simpa only [f, mem_iUnion, mem_singleton] using
      ⟨e'.symm ⟨b, hb⟩, by simp only [Equiv.apply_symm_apply]⟩

end ZFSet

namespace ZFClass

/-- The universal class `Set.univ` satisfies the Axiom of Choice. -/
@[simp] theorem satisfiesChoice_univ : SatisfiesChoice (Set.univ : ZFClass.{u}) := by
  classical
  refine satisfiesChoice_iff.mpr fun x _ hne ↦ ?_
  have hex : ∀ a : x, ∃ y, y ∈ a.val := fun a ↦ by
    by_contra! h
    have ha0 : a.val = ∅ := ZFSet.ext fun y ↦ ⟨fun hy ↦ (h y hy).elim,
      fun hy ↦ (ZFSet.notMem_empty y hy).elim⟩
    exact hne (ha0 ▸ a.property)
  let c : ZFSet.{u} := ZFSet.iUnion fun a : x ↦ {ZFSet.pair a.val (Classical.choose (hex a))}
  refine ⟨c, trivial, ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a ha y hp ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := by simpa only [c, ZFSet.mem_iUnion, ZFSet.mem_singleton] using hp
    exact ZFSet.pair_mem_prod.mpr
      ⟨a.property, ZFSet.mem_sUnion.mpr ⟨a.val, a.property, Classical.choose_spec (hex a)⟩⟩
  · refine ⟨Classical.choose (hex ⟨a, ha⟩),
      by simpa only [c, ZFSet.mem_iUnion, ZFSet.mem_singleton] using ⟨⟨a, ha⟩, rfl⟩,
      fun b hb ↦ ?_⟩
    obtain ⟨a', hEq⟩ := by simpa only [c, ZFSet.mem_iUnion, ZFSet.mem_singleton] using hb
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
    exact h2.trans (congrArg (fun z : x ↦ Classical.choose (hex z)) (Subtype.ext h1.symm))
  · obtain ⟨a', hEq⟩ := by simpa only [c, ZFSet.mem_iUnion, ZFSet.mem_singleton] using hp
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
    exact h2 ▸ h1 ▸ Classical.choose_spec (hex a')

/-- The universal class `Set.univ` is a transitive $\mathrm{ZFC}$-model class. -/
@[simp] theorem isZFCModel_univ : IsZFCModel (Set.univ : ZFClass.{u}) :=
  isZFCModel_iff.mpr ⟨isZFModel_univ, satisfiesChoice_univ⟩

/-- The empty class `∅` is not a $\mathrm{ZFC}$-model class. -/
@[simp] theorem not_isZFCModel_empty : ¬ IsZFCModel (∅ : ZFClass.{u}) :=
  fun h ↦ h.isZFModel.isRudimentaryClosed.empty_mem

/-- The universal class `Set.univ` is an inner model of $\mathrm{ZFC}$. -/
@[simp] theorem isInnerModelZFC_univ : IsInnerModelZFC (Set.univ : ZFClass.{u}) :=
  isInnerModelZFC_iff.mpr ⟨isInnerModel_univ, satisfiesChoice_univ⟩

/-- In the ambient universe `Set.univ`, `IsInnerModelCardinal Set.univ α` holds iff
`α = α.card.ord`. -/
theorem isInnerModelCardinal_univ_iff {α : Ordinal.{u}} :
    IsInnerModelCardinal (Set.univ : ZFClass.{u}) α ↔ α = α.card.ord := by
  rw [isInnerModelCardinal_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ le_antisymm (le_of_not_gt fun hlt ↦ ?_) (Cardinal.ord_card_le α),
    fun h ↦ h ▸ isInnerModelCardinal_ord α.card trivial⟩
  have hcard : α.card.ord.toZFSet.card = α.toZFSet.card := by
    simp only [Ordinal.card_toZFSet, Cardinal.card_ord]
  obtain ⟨f, hf⟩ := ZFSet.exists_isZFBijection_of_card_eq hcard
  exact hmin α.card.ord hlt ⟨f, trivial, hf⟩

/-- In the ambient universe `Set.univ`, `IsInnerModelRegularCardinal Set.univ α` holds iff
`α = α.card.ord` and `α.card.IsRegular`. -/
theorem isInnerModelRegularCardinal_univ_iff {α : Ordinal.{u}} :
    IsInnerModelRegularCardinal (Set.univ : ZFClass.{u}) α ↔
      α = α.card.ord ∧ α.card.IsRegular := by
  rw [isInnerModelRegularCardinal_iff, isInnerModelCardinal_univ_iff]
  refine ⟨fun ⟨hω, hinit, hcof⟩ ↦ ⟨hinit, Ordinal.aleph0_le_card.mpr hω, ?_⟩,
    fun ⟨hinit, hreg⟩ ↦ ⟨Ordinal.aleph0_le_card.mp hreg.aleph0_le, hinit,
      fun γ hγα ⟨f, _, hf, hb⟩ ↦ ?_⟩⟩
  · rw [← hinit]; refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq α.ToType
    rw [Ordinal.cof_toType] at hScard
    have hγlt : α.cof.ord < α :=
      (Cardinal.ord_lt_ord.mpr hlt).trans_eq hinit.symm
    have hmk : #(Shrink.{u} α.cof.ord.toZFSet) = #S := by
      rw [← Cardinal.lift_inj.{u, u + 1}, Cardinal.lift_mk_shrink'', ZFSet.cardinalMk_coe_sort,
        Ordinal.card_toZFSet, Cardinal.card_ord, ← hScard]
    obtain ⟨e⟩ := Cardinal.eq.mp hmk
    let e' : α.cof.ord.toZFSet ≃ S := (equivShrink.{u} _).trans e
    let g : ZFSet.{u} := ZFSet.iUnion fun a : α.cof.ord.toZFSet ↦
      {ZFSet.pair a.val ((Ordinal.ToType.mk (o := α)).symm (e' a).val).val.toZFSet}
    refine hcof α.cof.ord hγlt ⟨g, trivial, ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun b hb ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := by simpa only [g, ZFSet.mem_iUnion, ZFSet.mem_singleton] using hp
      exact ZFSet.pair_mem_prod.mpr
        ⟨a.property, Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.ToType.mk (o :=
            α)).symm (e' a).val).property⟩
    · refine ⟨((Ordinal.ToType.mk (o := α)).symm (e' ⟨a, ha⟩).val).val.toZFSet,
        by simpa only [g, ZFSet.mem_iUnion, ZFSet.mem_singleton] using ⟨⟨a, ha⟩, rfl⟩,
        fun c hc ↦ ?_⟩
      obtain ⟨a', hEq⟩ := by simpa only [g, ZFSet.mem_iUnion, ZFSet.mem_singleton] using hc
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
      exact h2.trans (congrArg
        (fun z : α.cof.ord.toZFSet ↦ ((Ordinal.ToType.mk (o := α)).symm (e' z).val).val.toZFSet)
        (Subtype.ext h1.symm))
    · obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
      obtain ⟨c, hcS, hβc⟩ := hScof (Ordinal.ToType.mk ⟨β, hβα⟩)
      let a := e'.symm ⟨c, hcS⟩
      let δ := ((Ordinal.ToType.mk (o := α)).symm c).val
      have hδα : δ < α := ((Ordinal.ToType.mk (o := α)).symm c).property
      have hβδ : β ≤ δ := by
        have hm := (Ordinal.ToType.mk (o := α)).symm.monotone hβc
        rw [OrderIso.symm_apply_apply] at hm
        exact hm
      refine ⟨a.val, a.property, δ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hδα, ?_, ?_⟩
      · simpa only [g, ZFSet.mem_iUnion, ZFSet.mem_singleton] using
          ⟨a, by simp only [a, δ, Equiv.apply_symm_apply]⟩
      · exact (eq_or_lt_of_le hβδ).imp (congrArg Ordinal.toZFSet)
          Ordinal.toZFSet_mem_toZFSet_iff.mpr
  · classical
    have hval : ∀ a : γ.toZFSet, ∃ c : Ordinal.{u}, c < α ∧ ZFSet.pair a.val c.toZFSet ∈ f :=
      fun a ↦
        let ⟨c, hac, _⟩ := hf.2 a.val a.property
        let ⟨ξ, hξ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hf.1 hac)).2
        ⟨ξ, hξ, hEq ▸ hac⟩
    let val : Shrink.{u} γ.toZFSet → α.ToType := fun s ↦
      let a := (equivShrink.{u} γ.toZFSet).symm s
      Ordinal.ToType.mk ⟨Classical.choose (hval a), (Classical.choose_spec (hval a)).1⟩
    have hcofR : IsCofinal (Set.range val) := fun x ↦ by
      let β := ((Ordinal.ToType.mk (o := α)).symm x).val
      have hβα : β < α := ((Ordinal.ToType.mk (o := α)).symm x).property
      obtain ⟨a, ha, c, hcα, hac, hβc⟩ := hb β.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα)
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hcα
      have hEq : ξ = Classical.choose (hval ⟨a, ha⟩) :=
        Ordinal.toZFSet_injective ((hf.2 a ha).unique hac (Classical.choose_spec (hval ⟨a, ha⟩)).2)
      let s := equivShrink.{u} γ.toZFSet ⟨a, ha⟩
      refine ⟨val s, ⟨s, rfl⟩, ?_⟩
      rw [← (Ordinal.ToType.mk (o := α)).apply_symm_apply x]
      refine (Ordinal.ToType.mk (o := α)).monotone (Subtype.mk_le_mk.mpr ?_)
      simp only [s, Equiv.symm_apply_apply]
      rw [← hEq]; exact hβc.elim (fun e ↦ (Ordinal.toZFSet_injective e).le)
        fun h ↦ (Ordinal.toZFSet_mem_toZFSet_iff.mp h).le
    have hle : α.cof ≤ #(Set.range val) := by
      rw [← Ordinal.cof_toType]; exact Order.cof_le hcofR
    have hcardR : #(Set.range val) ≤ γ.card := by
      refine Cardinal.mk_range_le.trans ?_
      rw [← Cardinal.lift_le.{u + 1}, Cardinal.lift_mk_shrink'', ZFSet.cardinalMk_coe_sort,
        Ordinal.card_toZFSet]
    have hγlt : γ.card < α.card := by
      rw [← Cardinal.ord_lt_ord, ← hinit]; exact (Cardinal.ord_card_le γ).trans_lt hγα
    exact (hle.trans hcardR).not_gt (hinit ▸ hreg.cof_ord.symm ▸ hγlt)

/-- In `Set.univ`, `innerModelOrdSucc Set.univ α = (Order.succ α.card).ord`. -/
@[simp] theorem innerModelOrdSucc_univ_eq (α : Ordinal.{u}) :
    innerModelOrdSucc (Set.univ : ZFClass.{u}) α = (Order.succ α.card).ord := by
  have hordU : ∀ β : Ordinal.{u}, β.toZFSet ∈ (Set.univ : ZFClass.{u}) := fun _ ↦ trivial
  refine le_antisymm (innerModelOrdSucc_ord_le_ord_succ hordU α) ?_
  have hcard := isInnerModelCardinal_univ_iff.mp
    (isInnerModelCardinal_innerModelOrdSucc_of_forall_ord hordU α)
  have hlt := lt_innerModelOrdSucc_of_forall_ord hordU α
  rw [hcard]; refine Cardinal.ord_le_ord.mpr (Order.succ_le_of_lt ?_)
  exact lt_of_not_ge fun hle ↦ by
    rw [hcard] at hlt
    exact hlt.not_ge ((Cardinal.ord_le_ord.mpr hle).trans (Cardinal.ord_card_le α))

/-- Monotonicity of inner-model cardinal successors under class inclusion:
if `M ⊆ N` and `M` contains all ordinals, then `(α^+)^M ≤ (α^+)^N`. -/
theorem innerModelOrdSucc_le_of_subset {M N : ZFClass.{u}} (hMN : M ⊆ N)
    (hordM : ∀ α : Ordinal.{u}, α.toZFSet ∈ M) (α : Ordinal.{u}) :
    M.innerModelOrdSucc α ≤ N.innerModelOrdSucc α := by
  have hordN : ∀ β : Ordinal.{u}, β.toZFSet ∈ N := fun β ↦ hMN (hordM β)
  have hNcard := isInnerModelCardinal_innerModelOrdSucc_of_forall_ord hordN α
  refine innerModelOrdSucc_le_of_isInnerModelCardinal hordM
    (lt_innerModelOrdSucc_of_forall_ord hordN α) ?_
  exact isInnerModelCardinal_iff.mpr ⟨hordM _, fun β hβ ⟨f, hfM, hf⟩ ↦
    (isInnerModelCardinal_iff.mp hNcard).2 β hβ ⟨f, hMN hfM, hf⟩⟩

/-- In `Set.univ`, `innerModelCardSucc Set.univ μ = (Order.succ μ).ord`. -/
@[simp] theorem innerModelCardSucc_univ_eq (μ : Cardinal.{u}) :
    innerModelCardSucc (Set.univ : ZFClass.{u}) μ = (Order.succ μ).ord := by
  rw [innerModelCardSucc_def, innerModelOrdSucc_univ_eq, Cardinal.card_ord]

/-- For every class `M` containing all ordinals, `(μ^+)^M ≤ (μ^+)^V`. -/
theorem innerModelCardSucc_le_ord_succ {M : ZFClass.{u}}
    (hord : ∀ α : Ordinal.{u}, α.toZFSet ∈ M) (μ : Cardinal.{u}) :
    M.innerModelCardSucc μ ≤ (Order.succ μ).ord := by
  rw [innerModelCardSucc_def]
  simpa only [Cardinal.card_ord] using innerModelOrdSucc_ord_le_ord_succ hord μ.ord

/-- Relativized Generalized Continuum Hypothesis (`M ⊨ GCH`): for every infinite `M`-cardinal `α`,
`M` contains a bijection between `𝒫(α) ∩ M` and `(α^+)^M`. -/
def SatisfiesGCH (M : ZFClass.{u}) : Prop :=
  ∀ α : Ordinal.{u}, Ordinal.omega0 ≤ α → M.IsInnerModelCardinal α →
    ∃ f ∈ M, ZFSet.IsZFBijection (α.toZFSet.powerset.sep (· ∈ M)) (M.innerModelOrdSucc α).toZFSet f

theorem satisfiesGCH_def (M : ZFClass.{u}) :
    M.SatisfiesGCH = (∀ α : Ordinal.{u}, Ordinal.omega0 ≤ α → M.IsInnerModelCardinal α →
      ∃ f ∈ M, ZFSet.IsZFBijection (α.toZFSet.powerset.sep (· ∈ M))
        (M.innerModelOrdSucc α).toZFSet f) := rfl

@[simp, grind =] theorem satisfiesGCH_iff {M : ZFClass.{u}} :
    M.SatisfiesGCH ↔ ∀ α : Ordinal.{u}, Ordinal.omega0 ≤ α → M.IsInnerModelCardinal α →
      ∃ f ∈ M, ZFSet.IsZFBijection (α.toZFSet.powerset.sep (· ∈ M))
        (M.innerModelOrdSucc α).toZFSet f := Iff.rfl

/-- In `Set.univ`, `SatisfiesGCH Set.univ` is equivalent to the classical GCH
`∀ κ ≥ ℵ₀, 2^κ = κ⁺`. -/
theorem satisfiesGCH_univ_iff :
    SatisfiesGCH (Set.univ : ZFClass.{u}) ↔
      ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → (2 : Cardinal.{u}) ^ κ = Order.succ κ := by
  rw [satisfiesGCH_iff]
  refine ⟨fun h κ hκ ↦ ?_, fun h α hα _ ↦ ?_⟩
  · obtain ⟨f, _, hf⟩ := h κ.ord (Ordinal.aleph0_le_card.mp (by simpa using hκ))
      (isInnerModelCardinal_ord κ trivial)
    have hsep : κ.ord.toZFSet.powerset.sep (· ∈ (Set.univ : ZFClass.{u})) =
        κ.ord.toZFSet.powerset := by ext z; simp
    have hEq := ZFSet.card_eq_of_isZFBijection hf
    rw [hsep, ZFSet.card_powerset, innerModelOrdSucc_univ_eq, Ordinal.card_toZFSet,
      Ordinal.card_toZFSet, Cardinal.card_ord, Cardinal.card_ord] at hEq
    exact hEq
  · have hsep : α.toZFSet.powerset.sep (· ∈ (Set.univ : ZFClass.{u})) = α.toZFSet.powerset := by
      ext z; simp
    have hcardEq : (α.toZFSet.powerset.sep (· ∈ (Set.univ : ZFClass.{u}))).card =
        (innerModelOrdSucc (Set.univ : ZFClass.{u}) α).toZFSet.card := by
      rw [hsep, ZFSet.card_powerset, innerModelOrdSucc_univ_eq, Ordinal.card_toZFSet,
        Ordinal.card_toZFSet, Cardinal.card_ord]
      exact h α.card (Ordinal.aleph0_le_card.mpr hα)
    obtain ⟨f, hf⟩ := ZFSet.exists_isZFBijection_of_card_eq hcardEq
    exact ⟨f, trivial, hf⟩

/-! ### 3. Elementary Self-Embeddings and $0^\#$ -/

/-- `IsElementarySelfEmbedding M j` is an elementary embedding `(M, ∈) → (M, ∈)` (reusing
`ZFClass.IsElementaryEmbedding`). -/
abbrev IsElementarySelfEmbedding (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}) : Prop :=
  M.IsElementaryEmbedding M j

theorem isElementarySelfEmbedding_def (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}) :
    M.IsElementarySelfEmbedding j = M.IsElementaryEmbedding M j := rfl

@[grind =] theorem isElementarySelfEmbedding_iff {M : ZFClass.{u}} {j : ZFSet.{u} → ZFSet.{u}} :
    M.IsElementarySelfEmbedding j ↔ M.IsElementaryEmbedding M j := Iff.rfl

/-- `HasSelfCriticalPoint M j κ` asserts that `j` is an elementary self-embedding of `M` fixing
all ordinals `< κ` and moving `κ` upward (`κ.toZFSet ∈ j κ.toZFSet`). -/
def HasSelfCriticalPoint (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  M.IsElementarySelfEmbedding j ∧ (∀ ξ < κ, j ξ.toZFSet = ξ.toZFSet) ∧ κ.toZFSet ∈ j κ.toZFSet

theorem hasSelfCriticalPoint_def (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}) (κ : Ordinal.{u}) :
    M.HasSelfCriticalPoint j κ =
      (M.IsElementarySelfEmbedding j ∧ (∀ ξ < κ, j ξ.toZFSet = ξ.toZFSet) ∧
        κ.toZFSet ∈ j κ.toZFSet) := rfl

@[simp, grind =] theorem hasSelfCriticalPoint_iff {M : ZFClass.{u}} {j : ZFSet.{u} → ZFSet.{u}}
    {κ : Ordinal.{u}} :
    M.HasSelfCriticalPoint j κ ↔
      M.IsElementarySelfEmbedding j ∧ (∀ ξ < κ, j ξ.toZFSet = ξ.toZFSet) ∧
        κ.toZFSet ∈ j κ.toZFSet := Iff.rfl

/-- The identity map has no critical point on any class `M`. -/
theorem not_hasSelfCriticalPoint_id (M : ZFClass.{u}) (κ : Ordinal.{u}) :
    ¬ M.HasSelfCriticalPoint id κ :=
  fun ⟨_, _, hmem⟩ ↦ ZFSet.mem_irrefl _ hmem

private lemma IsElementarySelfEmbedding.realize_delta0_iff {M : ZFClass.{u}}
    (hM : M.IsTransitiveClass) {j : ZFSet.{u} → ZFSet.{u}} (hj : M.IsElementarySelfEmbedding j)
    {n : ℕ} {φ : Language.set.BoundedFormula Empty n} (hφ : φ.IsDelta0)
    {xs : Fin n → ZFSet.{u}} (hxs : ∀ i, xs i ∈ M) :
    φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (j ∘ xs) := by
  obtain ⟨hmap, helem⟩ := hj
  let ys : Fin n → M := fun i ↦ ⟨xs i, hxs i⟩
  have h1 := hφ.realize_subtype_iff hM Empty.elim ys
  have h2 := hφ.realize_subtype_iff hM Empty.elim (fun i ↦ (⟨j (ys i).val, hmap _
      (ys i).property⟩ : M))
  have he1 : Subtype.val ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun e ↦ e.elim
  rw [he1] at h1 h2
  exact h1.trans ((helem φ ys).trans h2.symm)

private lemma IsElementarySelfEmbedding.injective_on {M : ZFClass.{u}}
    {j : ZFSet.{u} → ZFSet.{u}} (hj : M.IsElementarySelfEmbedding j)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) (hEq : j x = j y) : x = y := by
  obtain ⟨_, helem⟩ := hj
  let φ : Language.set.BoundedFormula Empty 2 :=
    (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1))
  have h := helem φ ![⟨x, hx⟩, ⟨y, hy⟩]
  simp only [φ, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.mk.injEq] at h
  exact h.mpr hEq

private lemma IsElementarySelfEmbedding.isOrdinal_map {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {j : ZFSet.{u} → ZFSet.{u}} (hj : M.IsElementarySelfEmbedding j)
    {x : ZFSet.{u}} (hx : x ∈ M) (hord : x.IsOrdinal) : (j x).IsOrdinal := by
  have h :=
    hj.realize_delta0_iff hM ZFSet.isDelta0_thetaOrd (xs := ![x]) (Fin.forall_fin_one.mpr hx)
  rw [ZFSet.realize_thetaOrd_zfSet_iff] at h
  have hcomp : j ∘ ![x] = ![j x] := funext (Fin.forall_fin_one.mpr rfl)
  rw [hcomp, ZFSet.realize_thetaOrd_zfSet_iff] at h
  exact h.mp hord

private abbrev bdTerm {n : ℕ} (i : Fin n) : Language.set.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Every critical point `κ` of an elementary self-embedding of a transitive class `M` (with
`κ.toZFSet ∈ M`) is strictly uncountable over `ω`: `Ordinal.omega0 < κ`. -/
theorem HasSelfCriticalPoint.omega0_lt {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {j : ZFSet.{u} → ZFSet.{u}} {κ : Ordinal.{u}} (hκM : κ.toZFSet ∈ M)
    (hc : M.HasSelfCriticalPoint j κ) : Ordinal.omega0 < κ := by
  by_contra! hle
  rcases hle.eq_or_lt with rfl | hlt
  · let isLim1 : Language.set.BoundedFormula Empty 1 :=
      (BoundedFormula.bdEx (bdTerm 0) ⊤) ⊓
      (BoundedFormula.bdAll (bdTerm 0) (BoundedFormula.bdEx (bdTerm 0)
        ((bdTerm 1).bdMem (bdTerm 2))))
    let isLim2 : Language.set.BoundedFormula Empty 2 :=
      (BoundedFormula.bdEx (bdTerm 1) ⊤) ⊓
      (BoundedFormula.bdAll (bdTerm 1) (BoundedFormula.bdEx (bdTerm 1)
        ((bdTerm 2).bdMem (bdTerm 3))))
    let ψ : Language.set.BoundedFormula Empty 1 :=
      isLim1 ⊓ BoundedFormula.bdAll (bdTerm 0) isLim2.not
    have hψ_d0 : ψ.IsDelta0 :=
      .inf (.inf (.bdEx _ BoundedFormula.isDelta0_top)
        (.bdAll _ (.bdEx _ (BoundedFormula.IsAtomic.rel _ _).isDelta0)))
        (.bdAll _ (.not (.inf (.bdEx _ BoundedFormula.isDelta0_top)
          (.bdAll _ (.bdEx _ (BoundedFormula.IsAtomic.rel _ _).isDelta0)))))
    have h := (hc.1.realize_delta0_iff hM hψ_d0 (xs := ![Ordinal.omega0.toZFSet])
      (Fin.forall_fin_one.mpr hκM)).mp
    have hcomp : j ∘ ![Ordinal.omega0.toZFSet] = ![j Ordinal.omega0.toZFSet] :=
      funext (Fin.forall_fin_one.mpr rfl)
    rw [hcomp] at h
    have hωLim : (∃ x ∈ Ordinal.omega0.toZFSet, True) ∧
        ∀ x ∈ Ordinal.omega0.toZFSet, ∃ y ∈ Ordinal.omega0.toZFSet, x ∈ y :=
      ⟨⟨(0 : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos, trivial⟩,
        fun z hz ↦ let ⟨n, hn, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hz
          ⟨(n + 1).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr
            (Ordinal.isSuccLimit_omega0.add_one_lt hn),
            hEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one n)⟩⟩
    have hv : ψ.Realize Empty.elim ![Ordinal.omega0.toZFSet] := by
      simp only [ψ, isLim1, isLim2, BoundedFormula.realize_inf, BoundedFormula.realize_bdEx,
        BoundedFormula.realize_bdAll, BoundedFormula.realize_top, BoundedFormula.realize_not,
        Term.realize_bdMem, bdTerm, Term.realize_var, Sum.elim_inr, ZFSet.relMap_memSymb,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨hωLim, fun y hy ⟨⟨_, hw, _⟩, hlim⟩ ↦ ?_⟩
      obtain ⟨m, hm, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hm
      cases k with
      | zero => simp at hw
      | succ k =>
        obtain ⟨s, hs, hks⟩ := hlim (k : Ordinal.{u}).toZFSet
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k)))
        obtain ⟨r, hr, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hs
        have hrk : r < (k : Ordinal.{u}) + 1 := by simpa using hr
        exact (Order.lt_add_one_iff.mp hrk).not_gt (Ordinal.toZFSet_mem_toZFSet_iff.mp hks)
    have hvj := h hv
    simp only [ψ, isLim1, isLim2, BoundedFormula.realize_inf, BoundedFormula.realize_bdEx,
      BoundedFormula.realize_bdAll, BoundedFormula.realize_top, BoundedFormula.realize_not,
      Term.realize_bdMem, bdTerm, Term.realize_var, Sum.elim_inr, ZFSet.relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hvj
    exact hvj.2 Ordinal.omega0.toZFSet hc.2.2 hωLim
  · obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hlt
    cases k with
    | zero =>
      let φ : Language.set.BoundedFormula Empty 1 := BoundedFormula.bdAll (bdTerm 0) ⊥
      have hφ : φ.IsDelta0 := .bdAll _ .falsum
      have h := (hc.1.realize_delta0_iff hM hφ (xs := ![(0 : Ordinal.{u}).toZFSet])
        (Fin.forall_fin_one.mpr hκM)).mp
      have hcomp : j ∘ ![(0 : Ordinal.{u}).toZFSet] = ![j (0 : Ordinal.{u}).toZFSet] :=
        funext (Fin.forall_fin_one.mpr rfl)
      rw [hcomp] at h
      simp only [φ, BoundedFormula.realize_bdAll, BoundedFormula.realize_bot, bdTerm,
        Term.realize_var, Sum.elim_inr, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h
      exact h (fun _ hz ↦ by simp at hz) _ hc.2.2
    | succ k =>
      have hk : (k : Ordinal.{u}) < ((k + 1 : ℕ) : Ordinal.{u}) :=
        Nat.cast_lt.mpr (Nat.lt_succ_self k)
      have hkM : (k : Ordinal.{u}).toZFSet ∈ M :=
        hM.mem_of_mem hκM (Ordinal.toZFSet_mem_toZFSet_iff.mpr hk)
      let φ : Language.set.BoundedFormula Empty 2 := BoundedFormula.bdAll (bdTerm 0)
        (((bdTerm 2).bdEqual (bdTerm 1)).not.imp ((bdTerm 2).bdMem (bdTerm 1)))
      have hφ : φ.IsDelta0 := .bdAll _ (.imp (.not (BoundedFormula.IsAtomic.equal _ _).isDelta0)
        (BoundedFormula.IsAtomic.rel _ _).isDelta0)
      have h := (hc.1.realize_delta0_iff hM hφ
        (xs := ![((k + 1 : ℕ) : Ordinal.{u}).toZFSet, (k : Ordinal.{u}).toZFSet])
        (Fin.forall_fin_two.mpr ⟨hκM, hkM⟩)).mp
      have hcomp : j ∘ ![((k + 1 : ℕ) : Ordinal.{u}).toZFSet, (k : Ordinal.{u}).toZFSet] =
          ![j ((k + 1 : ℕ) : Ordinal.{u}).toZFSet, j (k : Ordinal.{u}).toZFSet] :=
        funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      rw [hcomp, hc.2.1 (k : Ordinal.{u}) hk] at h
      simp only [φ, BoundedFormula.realize_bdAll, BoundedFormula.realize_imp,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_bdMem, bdTerm,
        Term.realize_var, Sum.elim_inr, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h
      have hv := h fun z hz hne ↦ by
        obtain ⟨m, hm, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        have hmk : m < (k : Ordinal.{u}) + 1 := by simpa using hm
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Order.lt_add_one_iff.mp hmk).lt_of_ne
          fun heq ↦ hne (congrArg Ordinal.toZFSet heq))
      have hmem := hv ((k + 1 : ℕ) : Ordinal.{u}).toZFSet hc.2.2
        (fun hEq ↦ hk.ne' (Ordinal.toZFSet_injective hEq))
      exact hk.not_ge (Ordinal.toZFSet_mem_toZFSet_iff.mp hmem).le

private lemma isDelta0_pairMemF {n : ℕ} (ia ib ifun : Fin n) :
    ∃ φ : Language.set.BoundedFormula Empty n, φ.IsDelta0 ∧
      ∀ xs : Fin n → ZFSet.{u},
        φ.Realize Empty.elim xs ↔ ZFSet.pair (xs ia) (xs ib) ∈ xs ifun := by
  let isSing (x y : Fin (n + 2)) : Language.set.BoundedFormula Empty (n + 2) :=
    ((bdTerm x).bdMem (bdTerm y)) ⊓
    (BoundedFormula.bdAll (bdTerm y) ((bdTerm (Fin.last (n + 2))).bdEqual (bdTerm x.castSucc)))
  let isUpair (x y z : Fin (n + 2)) : Language.set.BoundedFormula Empty (n + 2) :=
    ((bdTerm x).bdMem (bdTerm z)) ⊓ ((bdTerm y).bdMem (bdTerm z)) ⊓
    (BoundedFormula.bdAll (bdTerm z)
      (((bdTerm (Fin.last (n + 2))).bdEqual (bdTerm x.castSucc)) ⊔
       ((bdTerm (Fin.last (n + 2))).bdEqual (bdTerm y.castSucc))))
  let pIdx : Fin (n + 1) := Fin.last n
  let a1 : Fin (n + 1) := ia.castSucc
  let b1 : Fin (n + 1) := ib.castSucc
  let sIdx : Fin (n + 2) := Fin.last (n + 1)
  let a2 : Fin (n + 2) := a1.castSucc
  let b2 : Fin (n + 2) := b1.castSucc
  let φ : Language.set.BoundedFormula Empty n :=
    BoundedFormula.bdEx (bdTerm ifun)
      ((BoundedFormula.bdEx (bdTerm pIdx) (isSing a2 sIdx)) ⊓
       (BoundedFormula.bdEx (bdTerm pIdx) (isUpair a2 b2 sIdx)) ⊓
       (BoundedFormula.bdAll (bdTerm pIdx) (isSing a2 sIdx ⊔ isUpair a2 b2 sIdx)))
  have hSingD0 : (isSing a2 sIdx).IsDelta0 :=
    .inf (BoundedFormula.IsAtomic.rel _ _).isDelta0
      (.bdAll _ (BoundedFormula.IsAtomic.equal _ _).isDelta0)
  have hUpD0 : (isUpair a2 b2 sIdx).IsDelta0 :=
    .inf (.inf (BoundedFormula.IsAtomic.rel _ _).isDelta0
        (BoundedFormula.IsAtomic.rel _ _).isDelta0)
      (.bdAll _ (.sup (BoundedFormula.IsAtomic.equal _ _).isDelta0
        (BoundedFormula.IsAtomic.equal _ _).isDelta0))
  refine ⟨φ, .bdEx _ (.inf (.inf (.bdEx _ hSingD0) (.bdEx _ hUpD0))
      (.bdAll _ (.sup hSingD0 hUpD0))),
    fun xs ↦ ?_⟩
  simp only [φ, isSing, isUpair, pIdx, a1, b1, sIdx, a2, b2, BoundedFormula.realize_bdEx,
    BoundedFormula.realize_bdAll, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, Term.realize_bdMem, bdTerm, Term.realize_var, Sum.elim_inr,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_last,
    Fin.snoc_castSucc]
  have hSing_iff : ∀ s, (xs ia ∈ s ∧ ∀ z ∈ s, z = xs ia) ↔ s = {xs ia} := fun s ↦
    ⟨fun ⟨h1, h2⟩ ↦ ZFSet.ext fun z ↦ ⟨fun hz ↦ ZFSet.mem_singleton.mpr (h2 z hz),
      fun hz ↦ (ZFSet.mem_singleton.mp hz) ▸ h1⟩,
     fun h ↦ h ▸ ⟨ZFSet.mem_singleton.mpr rfl, fun _ hz ↦ ZFSet.mem_singleton.mp hz⟩⟩
  have hUp_iff : ∀ s, ((xs ia ∈ s ∧ xs ib ∈ s) ∧ ∀ z ∈ s, z = xs ia ∨ z = xs ib) ↔
      s = {xs ia, xs ib} := fun s ↦
    ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
      exact ⟨h3 z, fun h ↦ h.elim (· ▸ h1) (· ▸ h2)⟩,
     fun h ↦ h ▸ ⟨⟨ZFSet.mem_insert _ _,
        ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)⟩,
      fun _ hz ↦ by simpa [ZFSet.mem_insert_iff, ZFSet.mem_singleton] using hz⟩⟩
  refine ⟨fun ⟨p, hpf, ⟨⟨s, hsp, hs⟩, ⟨q, hqp, hq⟩⟩, hall⟩ ↦ ?_, fun hp ↦ ?_⟩
  · have hpEq : p = ZFSet.pair (xs ia) (xs ib) := ZFSet.ext fun r ↦ by
      rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
      exact ⟨fun hr ↦ (hall r hr).imp (hSing_iff r).mp (hUp_iff r).mp,
        fun h ↦ h.elim (fun e ↦ e ▸ ((hSing_iff s).mp hs ▸ hsp))
          (fun e ↦ e ▸ ((hUp_iff q).mp hq ▸ hqp))⟩
    exact hpEq ▸ hpf
  · refine ⟨ZFSet.pair (xs ia) (xs ib), hp,
      ⟨⟨{xs ia}, ZFSet.mem_insert _ _, (hSing_iff _).mpr rfl⟩,
       ⟨{xs ia, xs ib}, ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl),
         (hUp_iff _).mpr rfl⟩⟩,
      fun r hr ↦ by
        rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hr
        exact hr.imp (hSing_iff r).mpr (hUp_iff r).mpr⟩

/-- Every critical point `κ` of an elementary self-embedding of a transitive class `M` (with
`κ.toZFSet ∈ M`) is an `M`-cardinal (`M.IsInnerModelCardinal κ`). -/
theorem HasSelfCriticalPoint.isInnerModelCardinal {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {j : ZFSet.{u} → ZFSet.{u}} {κ : Ordinal.{u}} (hκM : κ.toZFSet ∈ M)
    (hc : M.HasSelfCriticalPoint j κ) : M.IsInnerModelCardinal κ := by
  refine isInnerModelCardinal_iff.mpr ⟨hκM, fun β hβ ⟨f, hfM, hbij⟩ ↦ ?_⟩
  have hβM : β.toZFSet ∈ M := hM.mem_of_mem hκM (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ)
  obtain ⟨pm5s, hpm5s_d0, hpm5s⟩ := isDelta0_pairMemF (n := 5) 4 3 2
  obtain ⟨pm6a, hpm6a_d0, hpm6a⟩ := isDelta0_pairMemF (n := 6) 3 4 2
  obtain ⟨pm6b, hpm6b_d0, hpm6b⟩ := isDelta0_pairMemF (n := 6) 3 5 2
  obtain ⟨pm3, hpm3_d0, hpm3⟩ := isDelta0_pairMemF (n := 3) 0 1 2
  let surjF : Language.set.BoundedFormula Empty 3 :=
    BoundedFormula.bdAll (bdTerm 1) (BoundedFormula.bdEx (bdTerm 0) pm5s)
  have hsurjD0 : surjF.IsDelta0 := .bdAll _ (.bdEx _ hpm5s_d0)
  let uniqF : Language.set.BoundedFormula Empty 3 :=
    BoundedFormula.bdAll (bdTerm 0)
      (BoundedFormula.bdAll (bdTerm 1)
        (BoundedFormula.bdAll (bdTerm 1) (pm6a.imp (pm6b.imp ((bdTerm 4).bdEqual (bdTerm 5))))))
  have huniqD0 : uniqF.IsDelta0 :=
    .bdAll _ (.bdAll _ (.bdAll _ (.imp hpm6a_d0
      (.imp hpm6b_d0 (BoundedFormula.IsAtomic.equal _ _).isDelta0))))
  have hxs3 : ∀ i : Fin 3, ![β.toZFSet, κ.toZFSet, f] i ∈ M :=
    Fin.forall_fin_succ.mpr ⟨hβM, Fin.forall_fin_two.mpr ⟨hκM, hfM⟩⟩
  have hcomp3 : j ∘ ![β.toZFSet, κ.toZFSet, f] = ![j β.toZFSet, j κ.toZFSet, j f] :=
    funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)
  have hsurj : ∀ b ∈ j κ.toZFSet, ∃ a ∈ j β.toZFSet, ZFSet.pair a b ∈ j f := by
    have h := (hc.1.realize_delta0_iff hM hsurjD0 hxs3).mp
    rw [hcomp3] at h
    have hv : surjF.Realize Empty.elim ![β.toZFSet, κ.toZFSet, f] := by
      simp only [surjF, BoundedFormula.realize_bdAll, BoundedFormula.realize_bdEx,
        bdTerm, Term.realize_var, Sum.elim_inr, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      intro b hb; obtain ⟨a, ha, hp⟩ := hbij.2.2 b hb
      exact ⟨a, ha, (hpm5s _).mpr hp⟩
    have hvj := h hv
    simp only [surjF, BoundedFormula.realize_bdAll, BoundedFormula.realize_bdEx,
      bdTerm, Term.realize_var, Sum.elim_inr, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hvj
    intro b hb; obtain ⟨a, ha, hp⟩ := hvj b hb
    exact ⟨a, ha, (hpm5s _).mp hp⟩
  have huniq : ∀ a ∈ j β.toZFSet, ∀ b₁ ∈ j κ.toZFSet, ∀ b₂ ∈ j κ.toZFSet,
      ZFSet.pair a b₁ ∈ j f → ZFSet.pair a b₂ ∈ j f → b₁ = b₂ := by
    have h := (hc.1.realize_delta0_iff hM huniqD0 hxs3).mp
    rw [hcomp3] at h
    have hv : uniqF.Realize Empty.elim ![β.toZFSet, κ.toZFSet, f] := by
      simp only [uniqF, BoundedFormula.realize_bdAll, BoundedFormula.realize_imp,
        BoundedFormula.realize_bdEqual, bdTerm, Term.realize_var, Sum.elim_inr,
        ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro a ha b₁ _ b₂ _ hp₁ hp₂
      exact (hbij.1.2 a ha).unique ((hpm6a _).mp hp₁) ((hpm6b _).mp hp₂)
    have hvj := h hv
    simp only [uniqF, BoundedFormula.realize_bdAll, BoundedFormula.realize_imp,
      BoundedFormula.realize_bdEqual, bdTerm, Term.realize_var, Sum.elim_inr,
      ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one] at hvj
    intro a ha b₁ hb₁ b₂ hb₂ hp₁ hp₂
    exact hvj a ha b₁ hb₁ b₂ hb₂ ((hpm6a _).mpr hp₁) ((hpm6b _).mpr hp₂)
  rw [hc.2.1 β hβ] at hsurj huniq
  obtain ⟨u, hu, hpair_κ⟩ := hsurj κ.toZFSet hc.2.2
  obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
  obtain ⟨v, hpv, _⟩ := hbij.1.2 ξ.toZFSet hu
  have hvκ : v ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hbij.1.1 hpv)).2
  obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hvκ
  have hpair_η : ZFSet.pair (j ξ.toZFSet) (j η.toZFSet) ∈ j f := by
    have h := (hc.1.realize_delta0_iff hM hpm3_d0
      (xs := ![ξ.toZFSet, η.toZFSet, f])
      (Fin.forall_fin_succ.mpr ⟨hM.mem_of_mem hβM hu,
        Fin.forall_fin_two.mpr ⟨hM.mem_of_mem hκM hvκ, hfM⟩⟩)).mp
    have hcomp : j ∘ ![ξ.toZFSet, η.toZFSet, f] = ![j ξ.toZFSet, j η.toZFSet, j f] :=
      funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)
    rw [hcomp, hpm3, hpm3] at h
    exact h hpv
  rw [hc.2.1 ξ (hξ.trans hβ), hc.2.1 η hη] at hpair_η
  have hηjκ : η.toZFSet ∈ j κ.toZFSet :=
    (hc.1.isOrdinal_map hM hκM (ZFSet.isOrdinal_toZFSet κ)).isTransitive.mem_trans hvκ hc.2.2
  exact hη.ne (Ordinal.toZFSet_injective (huniq ξ.toZFSet hu κ.toZFSet hc.2.2 η.toZFSet hηjκ
    hpair_κ hpair_η).symm)

/-- Every critical point `κ` of an elementary self-embedding of a transitive class `M` containing
all ordinals satisfies `ω₁^M ≤ κ`. -/
theorem HasSelfCriticalPoint.innerModelOrdSucc_omega0_le {M : ZFClass.{u}}
    (hM : M.IsTransitiveClass) (hord : ∀ α : Ordinal.{u}, α.toZFSet ∈ M)
    {j : ZFSet.{u} → ZFSet.{u}} {κ : Ordinal.{u}} (hc : M.HasSelfCriticalPoint j κ) :
    M.innerModelOrdSucc Ordinal.omega0 ≤ κ :=
  innerModelOrdSucc_le_of_isInnerModelCardinal hord (hc.omega0_lt hM (hord κ))
    (hc.isInnerModelCardinal hM (hord κ))

end ZFClass

namespace ZFSet

/-- Existence of $0^\#$ (`ZeroSharpExists`): there exists a nontrivial elementary self-embedding
$j : (L, \in) \to (L, \in)$ moving some ordinal. -/
def ZeroSharpExists : Prop :=
  ∃ j : ZFSet.{u} → ZFSet.{u},
    ZFClass.IsElementarySelfEmbedding constructibleClass.{u} j ∧
    ∃ α : Ordinal.{u}, j α.toZFSet ≠ α.toZFSet

theorem zeroSharpExists_def :
    ZeroSharpExists.{u} = (∃ j : ZFSet.{u} → ZFSet.{u},
      ZFClass.IsElementarySelfEmbedding constructibleClass.{u} j ∧
      ∃ α : Ordinal.{u}, j α.toZFSet ≠ α.toZFSet) := rfl

@[grind =] theorem zeroSharpExists_iff :
    ZeroSharpExists.{u} ↔ ∃ j : ZFSet.{u} → ZFSet.{u},
      ZFClass.IsElementarySelfEmbedding constructibleClass.{u} j ∧
      ∃ α : Ordinal.{u}, j α.toZFSet ≠ α.toZFSet := Iff.rfl

/-- $0^\#$ exists if and only if there exists an elementary self-embedding of $L$ with a critical
point `κ`. -/
theorem zeroSharpExists_iff_exists_hasSelfCriticalPoint :
    ZeroSharpExists.{u} ↔
      ∃ (j : ZFSet.{u} → ZFSet.{u}) (κ : Ordinal.{u}),
        constructibleClass.{u}.HasSelfCriticalPoint j κ := by
  refine ⟨fun ⟨j, hj, α, hα⟩ ↦ ?_, fun ⟨j, κ, hc⟩ ↦
    ⟨j, hc.1, κ, fun hEq ↦ mem_irrefl _ (hEq ▸ hc.2.2)⟩⟩
  let S : Set Ordinal.{u} := {β : Ordinal.{u} | j β.toZFSet ≠ β.toZFSet}
  have hne : S.Nonempty := ⟨α, hα⟩
  let κ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hne
  have hκ_ne : j κ.toZFSet ≠ κ.toZFSet := WellFounded.min_mem _ S hne
  have hfix : ∀ ξ < κ, j ξ.toZFSet = ξ.toZFSet := fun ξ hξ ↦
    of_not_not fun hne' ↦ WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S hne' hξ
  have htr : constructibleClass.{u}.IsTransitiveClass :=
    isInnerModel_constructibleClass.isTransitiveClass
  have hordj : (j κ.toZFSet).IsOrdinal :=
    hj.isOrdinal_map htr (toZFSet_mem_constructibleClass κ) (isOrdinal_toZFSet κ)
  let γ := (j κ.toZFSet).rank
  have hγEq : j κ.toZFSet = γ.toZFSet := hordj.toZFSet_rank_eq.symm
  have hκ_lt : κ < γ := by
    rcases lt_trichotomy κ γ with hlt | hEq | hgt
    · exact hlt
    · exact (hκ_ne (hγEq.trans (congrArg Ordinal.toZFSet hEq.symm))).elim
    · have hjγ := hfix γ hgt
      have hEq := hj.injective_on (toZFSet_mem_constructibleClass κ)
        (toZFSet_mem_constructibleClass γ) (hγEq.trans hjγ.symm)
      exact (hgt.ne' (Ordinal.toZFSet_injective hEq)).elim
  exact ⟨j, κ, hj, hfix, hγEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hκ_lt⟩

/-- $0^\#$ exists if and only if there exists an elementary self-embedding of $L$ with critical
point `κ ≥ ω₁^L`. -/
theorem zeroSharpExists_iff_exists_hasSelfCriticalPoint_and_le :
    ZeroSharpExists.{u} ↔
      ∃ (j : ZFSet.{u} → ZFSet.{u}) (κ : Ordinal.{u}),
        constructibleClass.{u}.HasSelfCriticalPoint j κ ∧
        constructibleClass.{u}.innerModelOrdSucc Ordinal.omega0 ≤ κ := by
  rw [zeroSharpExists_iff_exists_hasSelfCriticalPoint]
  exact ⟨fun ⟨j, κ, hc⟩ ↦ ⟨j, κ, hc, hc.innerModelOrdSucc_omega0_le
      isInnerModel_constructibleClass.isTransitiveClass toZFSet_mem_constructibleClass⟩,
    fun ⟨j, κ, hc, _⟩ ↦ ⟨j, κ, hc⟩⟩

end ZFSet

/-! ### 4. Stationary Diamond $\Diamond_\kappa(S)$, Jensen Square $\Box_\kappa$,
and Relativized Model Combinatorics -/

namespace Cardinal

/-- Stationary diamond principle $\Diamond_\kappa(S)$: there exists a guessing sequence
`A : (α : κ.ord.ToType) → Set (Set.Iio α)` such that `{α | α ∈ S ∧ Subtype.val ⁻¹' X = A α}` is
stationary in `κ.ord.ToType` for every `X : Set κ.ord.ToType`. -/
def HasDiamondOn (κ : Cardinal.{u}) (S : Set κ.ord.ToType) : Prop :=
  ∃ A : (α : κ.ord.ToType) → Set (Set.Iio α),
    ∀ X : Set κ.ord.ToType, IsStationary {α : κ.ord.ToType | α ∈ S ∧ Subtype.val ⁻¹' X = A α}

theorem hasDiamondOn_def (κ : Cardinal.{u}) (S : Set κ.ord.ToType) :
    HasDiamondOn κ S = (∃ A : (α : κ.ord.ToType) → Set (Set.Iio α),
      ∀ X : Set κ.ord.ToType,
        IsStationary {α : κ.ord.ToType | α ∈ S ∧ Subtype.val ⁻¹' X = A α}) := rfl

@[simp, grind =] theorem hasDiamondOn_iff {κ : Cardinal.{u}} {S : Set κ.ord.ToType} :
    HasDiamondOn κ S ↔ ∃ A : (α : κ.ord.ToType) → Set (Set.Iio α),
      ∀ X : Set κ.ord.ToType,
        IsStationary {α : κ.ord.ToType | α ∈ S ∧ Subtype.val ⁻¹' X = A α} := Iff.rfl

/-- Bridge to `Order.HasDiamond`: `HasDiamondOn κ Set.univ ↔ Order.HasDiamond κ.ord.ToType`. -/
theorem hasDiamondOn_univ_iff {κ : Cardinal.{u}} :
    HasDiamondOn κ Set.univ ↔ Order.HasDiamond κ.ord.ToType := by
  simp only [hasDiamondOn_iff, Order.hasDiamond_iff, Set.mem_univ, true_and]

/-- Every set `S ⊆ κ` carrying a $\Diamond_\kappa(S)$-sequence is stationary in `κ.ord.ToType`. -/
theorem HasDiamondOn.isStationary {κ : Cardinal.{u}} {S : Set κ.ord.ToType}
    (h : HasDiamondOn κ S) : IsStationary S :=
  let ⟨_, hA⟩ := h; (hA ∅).mono fun _ hα ↦ hα.1

/-- **Cardinal Bound from Stationary Diamond**: for every cardinal `κ` and subset `S`,
$\Diamond_\kappa(S)$ implies $2^{<\kappa} = \kappa$. -/
theorem HasDiamondOn.two_powerlt_eq {κ : Cardinal.{u}} {S : Set κ.ord.ToType}
    (h : HasDiamondOn κ S) : (2 : Cardinal.{u}) ^< κ = κ := by
  classical
  obtain ⟨A, hA⟩ := h
  refine le_antisymm (powerlt_le.mpr fun μ hμ ↦ ?_) (self_le_two_powerlt κ)
  have hord : μ.ord < Ordinal.type (· < · : κ.ord.ToType → κ.ord.ToType → Prop) := by
    rw [Ordinal.type_toType]; exact ord_lt_ord.mpr hμ
  obtain ⟨γ, hγ⟩ := Ordinal.typein_surj (· < · : κ.ord.ToType → κ.ord.ToType → Prop) hord
  have hIio : #(Set.Iio γ) = μ := by rw [← card_ord μ, ← hγ, Ordinal.card_typein]; rfl
  have hIci : IsClub (Set.Ici γ) :=
    ⟨dirSupClosed_iff_of_linearOrder.mpr fun _ hd ⟨b, hb⟩ _ hx ↦ (hd hb).trans (hx.1 hb),
     fun a ↦ ⟨max a γ, Set.mem_Ici.mpr (le_max_right a γ), le_max_left a γ⟩⟩
  have hex : ∀ Y : Set (Set.Iio γ),
      ∃ α : S, γ ≤ α.val ∧ Subtype.val ⁻¹' (Subtype.val '' Y) = A α.val := fun Y ↦ by
    obtain ⟨α, ⟨hαS, hαA⟩, hγα⟩ := hA (Subtype.val '' Y) hIci
    exact ⟨⟨α, hαS⟩, hγα, hαA⟩
  let pick : Set (Set.Iio γ) → S := fun Y ↦ Classical.choose (hex Y)
  have hinj : Function.Injective pick := fun Y₁ Y₂ hEq ↦ by
    have h1 := Classical.choose_spec (hex Y₁)
    have h2 := Classical.choose_spec (hex Y₂)
    have hEq' : (pick Y₁).val = (pick Y₂).val := congrArg Subtype.val hEq
    have hAeq : ∀ {a b : κ.ord.ToType} (hab : a = b) (z : κ.ord.ToType) (hz : z < a),
        (⟨z, hz⟩ : Set.Iio a) ∈ A a ↔ (⟨z, hab ▸ hz⟩ : Set.Iio b) ∈ A b := by
      rintro _ _ rfl _ _; rfl
    ext x
    have hx : x.val < (pick Y₁).val := x.property.trans_le h1.1
    have hiff1 := Set.ext_iff.mp h1.2 ⟨x.val, hx⟩
    have hiff2 := Set.ext_iff.mp h2.2 ⟨x.val, hEq' ▸ hx⟩
    have hiff := hiff1.trans ((hAeq hEq' x.val hx).trans hiff2.symm)
    simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, Set.mem_Iio, exists_and_right,
      exists_eq_right] at hiff
    exact ⟨fun hx1 ↦ (hiff.mp ⟨x.property, hx1⟩).2, fun hx2 ↦ (hiff.mpr ⟨x.property, hx2⟩).2⟩
  calc (2 : Cardinal.{u}) ^ μ = #(Set (Set.Iio γ)) := by rw [mk_set, hIio]
    _ ≤ #S := mk_le_of_injective hinj
    _ ≤ #κ.ord.ToType := mk_set_le S
    _ = κ := by rw [mk_ord_toType]

/-- $\Diamond_{\omega_1}(\omega_1)$ implies the Continuum Hypothesis $2^{\aleph_0} = \aleph_1$. -/
theorem HasDiamondOn.continuum_eq_aleph_one
    (h : HasDiamondOn (ℵ₁ : Cardinal.{u}) Set.univ) :
    (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) = ℵ₁ := by
  have h1 := h.two_powerlt_eq
  rwa [← succ_aleph0, powerlt_succ two_ne_zero, succ_aleph0] at h1

/-- Sharpness witness: $\Diamond_\kappa(\emptyset)$ fails for every nonzero cardinal `κ`. -/
theorem not_hasDiamondOn_empty {κ : Cardinal.{u}} (hκ : κ ≠ 0) : ¬ HasDiamondOn κ ∅ := by
  intro h
  have hne : Nonempty κ.ord.ToType := by
    rw [← mk_ne_zero_iff, mk_ord_toType]; exact hκ
  obtain ⟨α, hα, _⟩ := h.isStationary IsClub.univ
  exact hα

/-- Sharpness witness: $\Diamond_{\aleph_0}(\aleph_0)$ fails unconditionally in $\mathrm{ZFC}$. -/
theorem not_hasDiamondOn_aleph0 : ¬ HasDiamondOn (ℵ₀ : Cardinal.{u}) Set.univ := by
  classical
  rw [hasDiamondOn_univ_iff, Cardinal.ord_aleph0]
  let mkω := Ordinal.ToType.mk (o := Ordinal.omega0)
  let toNat : Ordinal.omega0.ToType → ℕ :=
      fun x ↦ (Ordinal.lt_omega0.mp (mkω.symm x).property).choose
  have htoNat : ∀ x, ((toNat x : ℕ) : Ordinal.{u}) = (mkω.symm x).val := fun x ↦
    (Ordinal.lt_omega0.mp (mkω.symm x).property).choose_spec.symm
  let he : Ordinal.omega0.ToType ≃o ULift.{u} ℕ :=
    { toFun := fun x ↦ ULift.up (toNat x)
      invFun := fun n ↦ mkω ⟨(n.down : Ordinal.{u}), Ordinal.natCast_lt_omega0 n.down⟩
      left_inv := fun x ↦ by
        have h : ((toNat x : ℕ) : Ordinal.{u}) = (mkω.symm x).val := htoNat x
        change mkω ⟨((toNat x : ℕ) : Ordinal.{u}), _⟩ = x
        conv_rhs => rw [← mkω.apply_symm_apply x]
        exact congrArg mkω (Subtype.ext h)
      right_inv := fun n ↦ by
        apply ULift.ext
        have h := htoNat (mkω ⟨(n.down : Ordinal.{u}), Ordinal.natCast_lt_omega0 n.down⟩)
        rw [OrderIso.symm_apply_apply] at h
        exact Nat.cast_injective h
      map_rel_iff' := fun {a b} ↦ by
        change toNat a ≤ toNat b ↔ a ≤ b
        rw [← (Nat.cast_le (α := Ordinal.{u})), htoNat a, htoNat b]
        exact mkω.symm.le_iff_le }
  intro h
  have hnat : Order.HasDiamond ℕ := by
    obtain ⟨S, hS⟩ := Order.hasDiamond_iff.mp ((he.hasDiamond_iff).mp h)
    refine Order.hasDiamond_iff.mpr ⟨fun n ↦
      (fun x : Set.Iio n ↦ ⟨ULift.up x.val, x.property⟩) ⁻¹' S (ULift.up n), fun A ↦ ?_⟩
    have hstat := hS (ULift.down ⁻¹' A)
    intro C hC
    have hC' : IsClub (ULift.down ⁻¹' C : Set (ULift.{u} ℕ)) := by
      refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun d hd hd₀ x hx ↦ ?_,
        fun a ↦ let ⟨c, hc, hac⟩ := hC.isCofinal a.down; ⟨ULift.up c, hc, hac⟩⟩
      refine hC.isLUB_mem (Set.image_subset_iff.mpr hd) (hd₀.image ULift.down)
        ⟨by rintro _ ⟨y, hy, rfl⟩; exact hx.1 hy, fun b hb ↦ hx.2 fun y hy ↦ hb ⟨y, hy, rfl⟩⟩
    obtain ⟨c, hcS, hcC⟩ := hstat hC'
    refine ⟨c.down, ?_, hcC⟩
    ext x; exact Set.ext_iff.mp hcS ⟨ULift.up x.val, x.property⟩
  exact Order.not_hasDiamond_nat hnat

/-- Sharpness witness: if $2^{\aleph_0} = 2^{\aleph_1}$, then $\Diamond_{\omega_1}(\omega_1)$
fails. -/
theorem not_hasDiamondOn_aleph_one_of_two_power_eq
    (heq : (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) = (2 : Cardinal.{u}) ^ (ℵ₁ : Cardinal.{u})) :
    ¬ HasDiamondOn (ℵ₁ : Cardinal.{u}) Set.univ := by
  rw [hasDiamondOn_univ_iff]
  exact Order.not_hasDiamond_aleph_one_of_two_power_eq heq

end Cardinal

namespace Ordinal

/-- `Ordinal.IsLimitPoint C β` asserts that `β` is an accumulation (limit) point of `C ⊆ On`:
`0 < β` and every `ξ < β` admits `η ∈ C` with `ξ < η < β`. -/
def IsLimitPoint (C : Set Ordinal.{u}) (β : Ordinal.{u}) : Prop :=
  0 < β ∧ ∀ ξ < β, ∃ η ∈ C, ξ < η ∧ η < β

theorem isLimitPoint_def (C : Set Ordinal.{u}) (β : Ordinal.{u}) :
    IsLimitPoint C β = (0 < β ∧ ∀ ξ < β, ∃ η ∈ C, ξ < η ∧ η < β) := rfl

@[simp, grind =] theorem isLimitPoint_iff {C : Set Ordinal.{u}} {β : Ordinal.{u}} :
    IsLimitPoint C β ↔ 0 < β ∧ ∀ ξ < β, ∃ η ∈ C, ξ < η ∧ η < β := Iff.rfl

/-- Every limit point of a set of ordinals is a limit ordinal. -/
theorem IsLimitPoint.isSuccLimit {C : Set Ordinal.{u}} {β : Ordinal.{u}}
    (h : IsLimitPoint C β) : Order.IsSuccLimit β :=
  Ordinal.isSuccLimit_iff.mpr ⟨h.1.ne', Order.isSuccPrelimit_iff_succ_lt.mpr fun δ hδ ↦
    let ⟨_, _, hδη, hηβ⟩ := h.2 δ hδ
    (Order.succ_le_of_lt hδη).trans_lt hηβ⟩

/-- Zero is never a limit point of any set of ordinals. -/
theorem not_isLimitPoint_zero (C : Set Ordinal.{u}) : ¬ IsLimitPoint C 0 :=
  fun h ↦ (lt_irrefl 0) h.1

/-- Every limit ordinal `β` is a limit point of its initial segment `Set.Iio β`. -/
theorem isLimitPoint_Iio_of_isSuccLimit {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) :
    IsLimitPoint (Set.Iio β) β :=
  ⟨hβ.pos, fun ξ hξ ↦ ⟨ξ + 1, hβ.add_one_lt hξ, lt_add_one ξ, hβ.add_one_lt hξ⟩⟩

end Ordinal

namespace Cardinal

/-- Jensen's square principle $\Box_\kappa$: there exists a sequence `C : Ordinal → Set Ordinal`
assigning to every limit ordinal `α ∈ (κ, κ⁺)` a club `C α ⊆ α` of order type `≤ κ` coherent at
all limit points `β < α` of `C α`. -/
def HasSquare (κ : Cardinal.{u}) : Prop :=
  ∃ C : Ordinal.{u} → Set Ordinal.{u},
    ∀ α : Ordinal.{u}, κ.ord < α → α < (Order.succ κ).ord → Order.IsSuccLimit α →
      C α ⊆ Set.Iio α ∧
      (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
      (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
      Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} κ.ord ∧
      ∀ β < α, Ordinal.IsLimitPoint (C α) β → C β = C α ∩ Set.Iio β

theorem hasSquare_def (κ : Cardinal.{u}) :
    HasSquare κ = (∃ C : Ordinal.{u} → Set Ordinal.{u},
      ∀ α : Ordinal.{u}, κ.ord < α → α < (Order.succ κ).ord → Order.IsSuccLimit α →
        C α ⊆ Set.Iio α ∧
        (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
        (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
        Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} κ.ord ∧
        ∀ β < α, Ordinal.IsLimitPoint (C α) β → C β = C α ∩ Set.Iio β) := rfl

@[grind =] theorem hasSquare_iff {κ : Cardinal.{u}} :
    HasSquare κ ↔ ∃ C : Ordinal.{u} → Set Ordinal.{u},
      ∀ α : Ordinal.{u}, κ.ord < α → α < (Order.succ κ).ord → Order.IsSuccLimit α →
        C α ⊆ Set.Iio α ∧
        (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
        (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
        Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} κ.ord ∧
        ∀ β < α, Ordinal.IsLimitPoint (C α) β → C β = C α ∩ Set.Iio β := Iff.rfl

/-- Positive witness: `HasSquare (n : Cardinal)` holds vacuously for every finite cardinal `n`. -/
theorem hasSquare_natCast (n : ℕ) : HasSquare (n : Cardinal.{u}) :=
  ⟨fun _ ↦ ∅, fun α h1 h2 _ ↦ by
    have hsucc : Order.succ (n : Cardinal.{u}) = ((n + 1 : ℕ) : Cardinal.{u}) := by
      refine le_antisymm (Order.succ_le_of_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n))) ?_
      have hlt : Order.succ (n : Cardinal.{u}) < ℵ₀ :=
        isSuccLimit_aleph0.succ_lt natCast_lt_aleph0
      obtain ⟨m, hm⟩ := lt_aleph0.mp hlt
      have hnm : (n : Cardinal.{u}) < (m : Cardinal.{u}) := by rw [← hm]; exact Order.lt_succ _
      rw [hm]; exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hnm))
    have hord1 : ((n : Cardinal.{u}).ord) = (n : Ordinal.{u}) := by simp
    have hord2 : (Order.succ (n : Cardinal.{u})).ord = (n : Ordinal.{u}) + 1 := by
      rw [hsucc, Cardinal.ord_natCast, Nat.cast_add, Nat.cast_one]
    rw [hord1] at h1; rw [hord2] at h2
    exact ((Order.lt_add_one_iff.mp h2).not_gt h1).elim⟩

end Cardinal

namespace ZFClass

/-- Relativized stationarity inside a class `M`: `sSet ∈ M` is a subset of `κ` meeting every
`M`-club subset `c ∈ M` of `κ`. -/
def IsModelStationary (M : ZFClass.{u}) (κ : Ordinal.{u}) (sSet : ZFSet.{u}) : Prop :=
  sSet ∈ M ∧ sSet ⊆ κ.toZFSet ∧
  ∀ c ∈ M, c ⊆ κ.toZFSet →
    (∀ ξ < κ, ∃ η < κ, ξ ≤ η ∧ η.toZFSet ∈ c) →
    (∀ β < κ, Ordinal.IsLimitPoint {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} β → β.toZFSet ∈ c) →
    ∃ α ∈ sSet, α ∈ c

theorem isModelStationary_def (M : ZFClass.{u}) (κ : Ordinal.{u}) (sSet : ZFSet.{u}) :
    M.IsModelStationary κ sSet = (sSet ∈ M ∧ sSet ⊆ κ.toZFSet ∧
      ∀ c ∈ M, c ⊆ κ.toZFSet →
        (∀ ξ < κ, ∃ η < κ, ξ ≤ η ∧ η.toZFSet ∈ c) →
        (∀ β < κ, Ordinal.IsLimitPoint {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} β → β.toZFSet ∈ c) →
        ∃ α ∈ sSet, α ∈ c) := rfl

@[grind =] theorem isModelStationary_iff {M : ZFClass.{u}} {κ : Ordinal.{u}} {sSet : ZFSet.{u}} :
    M.IsModelStationary κ sSet ↔ sSet ∈ M ∧ sSet ⊆ κ.toZFSet ∧
      ∀ c ∈ M, c ⊆ κ.toZFSet →
        (∀ ξ < κ, ∃ η < κ, ξ ≤ η ∧ η.toZFSet ∈ c) →
        (∀ β < κ, Ordinal.IsLimitPoint {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} β → β.toZFSet ∈ c) →
        ∃ α ∈ sSet, α ∈ c := Iff.rfl

/-- Relativized stationary diamond $M \models \Diamond_\kappa(S)$ inside a class `M`. -/
def SatisfiesDiamond (M : ZFClass.{u}) (κ : Ordinal.{u}) (sSet : ZFSet.{u}) : Prop :=
  ∃ A ∈ M, ZFSet.IsFunc sSet κ.toZFSet.powerset A ∧
    (∀ α ∈ sSet, ∀ a, ZFSet.pair α a ∈ A → a ⊆ α) ∧
    ∀ X ∈ M, X ⊆ κ.toZFSet →
      M.IsModelStationary κ (sSet.sep (fun α ↦ ∃ a, ZFSet.pair α a ∈ A ∧ X ∩ α = a))

theorem satisfiesDiamond_def (M : ZFClass.{u}) (κ : Ordinal.{u}) (sSet : ZFSet.{u}) :
    M.SatisfiesDiamond κ sSet = (∃ A ∈ M, ZFSet.IsFunc sSet κ.toZFSet.powerset A ∧
      (∀ α ∈ sSet, ∀ a, ZFSet.pair α a ∈ A → a ⊆ α) ∧
      ∀ X ∈ M, X ⊆ κ.toZFSet →
        M.IsModelStationary κ (sSet.sep (fun α ↦ ∃ a, ZFSet.pair α a ∈ A ∧ X ∩ α = a))) := rfl

@[grind =] theorem satisfiesDiamond_iff {M : ZFClass.{u}} {κ : Ordinal.{u}} {sSet : ZFSet.{u}} :
    M.SatisfiesDiamond κ sSet ↔ ∃ A ∈ M, ZFSet.IsFunc sSet κ.toZFSet.powerset A ∧
      (∀ α ∈ sSet, ∀ a, ZFSet.pair α a ∈ A → a ⊆ α) ∧
      ∀ X ∈ M, X ⊆ κ.toZFSet →
        M.IsModelStationary κ (sSet.sep (fun α ↦ ∃ a, ZFSet.pair α a ∈ A ∧ X ∩ α = a)) := Iff.rfl

/-- Relativized Jensen square $M \models \Box_\kappa$ inside a class `M`. -/
def SatisfiesSquare (M : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  ∃ C ∈ M,
    (∀ γ c₁ c₂, ZFSet.pair γ c₁ ∈ C → ZFSet.pair γ c₂ ∈ C → c₁ = c₂) ∧
    ∀ α : Ordinal.{u}, κ < α → α < M.innerModelOrdSucc κ → Order.IsSuccLimit α →
      ∃ c ∈ M, ZFSet.pair α.toZFSet c ∈ C ∧
        c ⊆ α.toZFSet ∧
        (∀ ξ < α, ∃ η < α, ξ ≤ η ∧ η.toZFSet ∈ c) ∧
        (∀ β < α, Ordinal.IsLimitPoint {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} β → β.toZFSet ∈ c) ∧
        Ordinal.type (· < · : {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} → _ → Prop) ≤
          Ordinal.lift.{u + 1} κ ∧
        ∀ β < α, Ordinal.IsLimitPoint {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} β →
          ∃ cβ ∈ M, ZFSet.pair β.toZFSet cβ ∈ C ∧ cβ = c ∩ β.toZFSet

theorem satisfiesSquare_def (M : ZFClass.{u}) (κ : Ordinal.{u}) :
    M.SatisfiesSquare κ = (∃ C ∈ M,
      (∀ γ c₁ c₂, ZFSet.pair γ c₁ ∈ C → ZFSet.pair γ c₂ ∈ C → c₁ = c₂) ∧
      ∀ α : Ordinal.{u}, κ < α → α < M.innerModelOrdSucc κ → Order.IsSuccLimit α →
        ∃ c ∈ M, ZFSet.pair α.toZFSet c ∈ C ∧
          c ⊆ α.toZFSet ∧
          (∀ ξ < α, ∃ η < α, ξ ≤ η ∧ η.toZFSet ∈ c) ∧
          (∀ β < α, Ordinal.IsLimitPoint {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} β → β.toZFSet ∈ c) ∧
          Ordinal.type (· < · : {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} → _ → Prop) ≤
            Ordinal.lift.{u + 1} κ ∧
          ∀ β < α, Ordinal.IsLimitPoint {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} β →
            ∃ cβ ∈ M, ZFSet.pair β.toZFSet cβ ∈ C ∧ cβ = c ∩ β.toZFSet) := rfl

@[grind =] theorem satisfiesSquare_iff {M : ZFClass.{u}} {κ : Ordinal.{u}} :
    M.SatisfiesSquare κ ↔ ∃ C ∈ M,
      (∀ γ c₁ c₂, ZFSet.pair γ c₁ ∈ C → ZFSet.pair γ c₂ ∈ C → c₁ = c₂) ∧
      ∀ α : Ordinal.{u}, κ < α → α < M.innerModelOrdSucc κ → Order.IsSuccLimit α →
        ∃ c ∈ M, ZFSet.pair α.toZFSet c ∈ C ∧
          c ⊆ α.toZFSet ∧
          (∀ ξ < α, ∃ η < α, ξ ≤ η ∧ η.toZFSet ∈ c) ∧
          (∀ β < α, Ordinal.IsLimitPoint {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} β → β.toZFSet ∈ c) ∧
          Ordinal.type (· < · : {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} → _ → Prop) ≤
            Ordinal.lift.{u + 1} κ ∧
          ∀ β < α, Ordinal.IsLimitPoint {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} β →
            ∃ cβ ∈ M, ZFSet.pair β.toZFSet cβ ∈ C ∧ cβ = c ∩ β.toZFSet := Iff.rfl

/-- Upward absoluteness of $\Box_\mu$: if `M ⊨ □_μ` and `(μ^+)^M = (μ^+)^V`, then `□_μ` holds in
`V` (`Cardinal.HasSquare μ`). -/
theorem SatisfiesSquare.hasSquare_of_innerModelCardSucc_eq {M : ZFClass.{u}} {μ : Cardinal.{u}}
    (hsq : M.SatisfiesSquare μ.ord) (heq : M.innerModelCardSucc μ = (Order.succ μ).ord) :
    Cardinal.HasSquare μ := by
  classical
  obtain ⟨C, _, hfun, hC⟩ := satisfiesSquare_iff.mp hsq
  let getSet : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    if h : ∃ c, ZFSet.pair α.toZFSet c ∈ C then {ξ : Ordinal.{u} | ξ.toZFSet ∈ Classical.choose h}
    else ∅
  have hget : ∀ {α : Ordinal.{u}} {c : ZFSet.{u}}, ZFSet.pair α.toZFSet c ∈ C →
      getSet α = {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} := fun {α c} hp ↦ by
    have hex : ∃ c', ZFSet.pair α.toZFSet c' ∈ C := ⟨c, hp⟩
    simp only [getSet, hex, ↓reduceDIte]
    rw [hfun _ (Classical.choose hex) c (Classical.choose_spec hex) hp]
  refine Cardinal.hasSquare_iff.mpr ⟨getSet, fun α h1 h2 hlim ↦ ?_⟩
  have h2' : α < M.innerModelOrdSucc μ.ord := by rwa [← innerModelCardSucc_def, heq]
  obtain ⟨c, _, hp, hsub, hcof, hcl, hotp, hcoh⟩ := hC α h1 h2' hlim
  rw [hget hp]
  refine ⟨fun ξ hξ ↦ Ordinal.toZFSet_mem_toZFSet_iff.mp (hsub hξ),
    fun ξ hξ ↦ let ⟨η, _, hξη, hηc⟩ := hcof ξ hξ; ⟨η, hηc, hξη⟩,
    hcl, hotp, fun β hβα hβlim ↦ ?_⟩
  obtain ⟨cβ, _, hpβ, hEqβ⟩ := hcoh β hβα hβlim
  rw [hget hpβ, hEqβ]
  ext ξ; simp only [Set.mem_ofPred_eq, ZFSet.mem_inter, Set.mem_inter_iff, Set.mem_Iio,
    Ordinal.toZFSet_mem_toZFSet_iff]

/-- In `Set.univ`, relativized `SatisfiesSquare Set.univ μ.ord` is equivalent to
`Cardinal.HasSquare μ`. -/
theorem satisfiesSquare_univ_iff {μ : Cardinal.{u}} :
    SatisfiesSquare (Set.univ : ZFClass.{u}) μ.ord ↔ Cardinal.HasSquare μ := by
  refine ⟨fun h ↦ h.hasSquare_of_innerModelCardSucc_eq (innerModelCardSucc_univ_eq μ), fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := Cardinal.hasSquare_iff.mp h
  let cZF : Ordinal.{u} → ZFSet.{u} := fun α ↦ α.toZFSet.sep fun z ↦ z.rank ∈ C α
  let Cgraph : ZFSet.{u} :=
    ZFSet.iUnion fun α : Set.Iio (Order.succ μ).ord ↦ {ZFSet.pair α.val.toZFSet (cZF α.val)}
  have hmem : ∀ {γ : Ordinal.{u}} {c : ZFSet.{u}},
      ZFSet.pair γ.toZFSet c ∈ Cgraph ↔ γ < (Order.succ μ).ord ∧ c = cZF γ := fun {γ c} ↦ by
    simp only [Cgraph, ZFSet.mem_iUnion, ZFSet.mem_singleton]
    refine ⟨fun ⟨α, hEq⟩ ↦ ?_, fun ⟨hγ, hEq⟩ ↦ ⟨⟨γ, hγ⟩, hEq ▸ rfl⟩⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
    have hαγ : γ = α.val := Ordinal.toZFSet_injective h1
    exact ⟨hαγ ▸ α.property, hαγ ▸ h2⟩
  refine satisfiesSquare_iff.mpr ⟨Cgraph, trivial, fun γ c₁ c₂ hp₁ hp₂ ↦ ?_,
    fun α h1 h2 hlim ↦ ?_⟩
  · obtain ⟨α₁, hEq₁⟩ := by simpa only [Cgraph, ZFSet.mem_iUnion, ZFSet.mem_singleton] using hp₁
    obtain ⟨α₂, hEq₂⟩ := by simpa only [Cgraph, ZFSet.mem_iUnion, ZFSet.mem_singleton] using hp₂
    obtain ⟨h1, h1'⟩ := ZFSet.pair_injective hEq₁; obtain ⟨h2, h2'⟩ := ZFSet.pair_injective hEq₂
    have hαEq : α₁.val = α₂.val := Ordinal.toZFSet_injective (h1.symm.trans h2)
    exact h1'.trans (hαEq ▸ h2'.symm)
  · rw [innerModelOrdSucc_univ_eq, Cardinal.card_ord] at h2
    obtain ⟨hsub, hcof, hcl, hotp, hcoh⟩ := hC α h1 h2 hlim
    have hset : {ξ : Ordinal.{u} | ξ.toZFSet ∈ cZF α} = C α := by
      ext ξ; simp only [cZF, Set.mem_ofPred_eq, ZFSet.mem_sep, Ordinal.toZFSet_mem_toZFSet_iff,
        Ordinal.rank_toZFSet, and_iff_right_iff_imp]
      exact fun hξ ↦ hsub hξ
    refine ⟨cZF α, trivial, hmem.mpr ⟨h2, rfl⟩, fun _ hz ↦ (ZFSet.mem_sep.mp hz).1,
      fun ξ hξ ↦ let ⟨η, hηC, hξη⟩ := hcof ξ hξ
        ⟨η, hsub hηC, hξη, ZFSet.mem_sep.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hsub hηC),
          by simpa using hηC⟩⟩,
      fun β hβα hβlim ↦ by
        rw [hset] at hβlim
        exact ZFSet.mem_sep.mpr
          ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα, by simpa using hcl β hβα hβlim⟩,
      by rwa [hset], fun β hβα hβlim ↦ ?_⟩
    rw [hset] at hβlim
    refine ⟨cZF β, trivial, hmem.mpr ⟨hβα.trans h2, rfl⟩, ZFSet.ext fun z ↦ ?_⟩
    simp only [cZF, ZFSet.mem_inter, ZFSet.mem_sep]
    refine ⟨fun ⟨hzβ, hzCβ⟩ ↦ ?_, fun ⟨⟨_, hzCα⟩, hzβ⟩ ↦ ?_⟩
    · have hzm := (hcoh β hβα hβlim ▸ hzCβ : z.rank ∈ C α ∩ Set.Iio β)
      exact ⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hsub hzm.1) |> fun h ↦
        (ZFSet.isOrdinal_toZFSet β |>.mem hzβ).toZFSet_rank_eq ▸ h, hzm.1⟩, hzβ⟩
    · have hrβ : z.rank < β := Ordinal.rank_toZFSet β ▸ ZFSet.rank_lt_of_mem hzβ
      exact ⟨hzβ, hcoh β hβα hβlim ▸ ⟨hzCα, hrβ⟩⟩

end ZFClass
