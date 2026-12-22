module

public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.Basic.Countable.Small
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Chain-Complete Posets and Markowsky's Theorem

This module develops chain-complete preorders (`Order.IsChainComplete`), Markowsky's theorem
showing that every chain-complete partial order is directed-complete
(`Order.isDirectedComplete_of_isChainComplete`), and the Scott-closedness characterization on
directed-complete partial orders: a lower set is closed under directed suprema (equivalently,
Scott closed) if and only if it is closed under suprema of nonempty chains
(`Order.dirSupClosed_iff_chainSupClosed`,
`Topology.IsScott.isClosed_iff_isLowerSet_and_chainSupClosed`).

## Main declarations

- `Order.IsChainComplete`: mixin class asserting that every nonempty chain in a preorder admits a
  least upper bound, with unfolding characterization `Order.isChainComplete_iff`,
  `Order.chainSup`, `Order.isLUB_chainSup`, transfer across `OrderIso`, instances from
  `Order.IsDirectedComplete` (and hence `CompleteLattice`), and `[Nontrivial]` positive (`Set ℕ`)
  and negative (`ℕ`) witnesses.
- `Order.ChainSupClosed`: predicate asserting that a subset of a preorder contains every least
  upper bound of any of its nonempty chains, with `Order.chainSupClosed_def`,
  `Order.chainSupClosed_iff`, and `Order.DirSupClosed.chainSupClosed`.
- `Order.exists_monotone_cofinal_of_countable_directedOn`: every countable nonempty directed
  subset of a preorder contains a monotone `ℕ`-indexed cofinal sequence.
- `Order.isDirectedComplete_of_isChainComplete`: **Markowsky's Theorem** — every chain-complete
  partial order is directed-complete (`Order.IsDirectedComplete`), using the initial-segment
  cardinality bound `Cardinal.card_Iio_ord_toType_lt`.
- `Order.isDirectedComplete_iff_isChainComplete`: equivalence of directed completeness and chain
  completeness on partial orders.
- `Order.dirSupClosed_iff_chainSupClosed`: on a directed-complete partial order, a lower set is
  `DirSupClosed` if and only if it is `Order.ChainSupClosed`.
- `Topology.IsScott.isClosed_iff_isLowerSet_and_chainSupClosed`: on a directed-complete partial
  order equipped with the Scott topology, a subset is closed if and only if it is a lower set
  closed under suprema of nonempty chains.
-/

@[expose] public section

universe u

open Set Cardinal

namespace Order

/-- A preorder `P` is *chain-complete* (strictly inductive in Markowsky's terminology) if every
nonempty chain `C : Set P` admits a least upper bound in `P`. -/
class IsChainComplete (P : Type*) [Preorder P] : Prop where
  /-- Every nonempty chain has a least upper bound. -/
  exists_isLUB : ∀ ⦃C : Set P⦄, C.Nonempty → IsChain (· ≤ ·) C → ∃ u : P, IsLUB C u

section ChainCompleteDefs

variable {P : Type*} [Preorder P]

/-- Unfolding characterization of `Order.IsChainComplete`. -/
@[simp, grind =]
theorem isChainComplete_iff :
    IsChainComplete P ↔
      ∀ ⦃C : Set P⦄, C.Nonempty → IsChain (· ≤ ·) C → ∃ u : P, IsLUB C u :=
  ⟨fun h ↦ h.exists_isLUB, fun h ↦ ⟨h⟩⟩

/-- Choose a least upper bound of a nonempty chain in a chain-complete preorder. -/
noncomputable def chainSup [IsChainComplete P] (C : Set P) (hC : C.Nonempty)
    (hchain : IsChain (· ≤ ·) C) : P :=
  (IsChainComplete.exists_isLUB hC hchain).choose

/-- Unfolding equation for `Order.chainSup`. -/
theorem chainSup_def [IsChainComplete P] (C : Set P) (hC : C.Nonempty)
    (hchain : IsChain (· ≤ ·) C) :
    chainSup C hC hchain = (IsChainComplete.exists_isLUB hC hchain).choose :=
  rfl

/-- `Order.chainSup C hC hchain` is a least upper bound of `C`. -/
theorem isLUB_chainSup [IsChainComplete P] {C : Set P} (hC : C.Nonempty)
    (hchain : IsChain (· ≤ ·) C) : IsLUB C (chainSup C hC hchain) :=
  (IsChainComplete.exists_isLUB hC hchain).choose_spec

/-- Every directed-complete preorder is chain-complete. -/
instance instIsChainCompleteOfIsDirectedComplete [IsDirectedComplete P] :
    IsChainComplete P where
  exists_isLUB _ hne hchain := IsDirectedComplete.exists_isLUB hne hchain.directedOn

/-- Chain completeness transfers along an order isomorphism. -/
theorem IsChainComplete.of_orderIso {Q : Type*} [Preorder Q] [IsChainComplete P] (e : P ≃o Q) :
    IsChainComplete Q where
  exists_isLUB C hne hchain := by
    have hne' : (e.symm '' C).Nonempty := hne.image _
    have hchain' : IsChain (· ≤ ·) (e.symm '' C) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      rcases hchain.total hx hy with hxy | hyx
      · exact Or.inl (e.symm.monotone hxy)
      · exact Or.inr (e.symm.monotone hyx)
    obtain ⟨u, hu⟩ := IsChainComplete.exists_isLUB hne' hchain'
    refine ⟨e u, fun x hx ↦ ?_, fun b hb ↦ ?_⟩
    · exact e.symm.le_iff_le.mp (by simpa using hu.1 (Set.mem_image_of_mem e.symm hx))
    · exact e.symm.le_iff_le.mp (by
        simpa using hu.2 (by rintro _ ⟨x, hx, rfl⟩; exact e.symm.monotone (hb hx)))

/-- Chain completeness is invariant under order isomorphism. -/
theorem isChainComplete_iff_of_orderIso {Q : Type*} [Preorder Q] (e : P ≃o Q) :
    IsChainComplete P ↔ IsChainComplete Q :=
  ⟨fun _ ↦ .of_orderIso e, fun _ ↦ .of_orderIso e.symm⟩

/-- A subset `s` of a preorder is *closed under nonempty chain suprema* if every least upper bound
of a nonempty chain contained in `s` belongs to `s`. -/
def ChainSupClosed (s : Set P) : Prop :=
  ∀ ⦃C : Set P⦄, C ⊆ s → C.Nonempty → IsChain (· ≤ ·) C → ∀ ⦃u : P⦄, IsLUB C u → u ∈ s

/-- Unfolding equation for `Order.ChainSupClosed`. -/
theorem chainSupClosed_def (s : Set P) :
    ChainSupClosed s =
      (∀ ⦃C : Set P⦄, C ⊆ s → C.Nonempty → IsChain (· ≤ ·) C → ∀ ⦃u : P⦄, IsLUB C u → u ∈ s) :=
  rfl

/-- Characterization of `Order.ChainSupClosed`. -/
@[grind =]
theorem chainSupClosed_iff {s : Set P} :
    ChainSupClosed s ↔
      ∀ ⦃C : Set P⦄, C ⊆ s → C.Nonempty → IsChain (· ≤ ·) C → ∀ ⦃u : P⦄, IsLUB C u → u ∈ s :=
  Iff.rfl

/-- Every set closed under directed suprema is closed under nonempty chain suprema. -/
theorem DirSupClosed.chainSupClosed {s : Set P} (hs : DirSupClosed s) : ChainSupClosed s :=
  fun _ hCs hne hchain _ hu ↦ hs hCs hne hchain.directedOn hu

/-- Positive `[Nontrivial]` witness: `Set ℕ` is chain-complete. -/
theorem isChainComplete_set_nat : IsChainComplete (Set ℕ) :=
  inferInstance

/-- Negative `[Nontrivial]` witness: `ℕ` is not chain-complete. -/
theorem not_isChainComplete_nat : ¬ IsChainComplete ℕ := by
  intro h
  obtain ⟨u, hu⟩ := IsChainComplete.exists_isLUB (C := (Set.univ : Set ℕ)) ⟨0, trivial⟩
    (fun a _ b _ _ ↦ le_total a b)
  exact Nat.not_succ_le_self u (hu.1 (Set.mem_univ (u + 1)))

end ChainCompleteDefs

/-! ### Markowsky's Theorem -/

section Markowsky

/-- Any countable nonempty directed subset of a preorder contains a monotone `ℕ`-sequence that is
cofinal in it. -/
theorem exists_monotone_cofinal_of_countable_directedOn {P : Type*} [Preorder P] {D : Set P}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hcnt : D.Countable) :
    ∃ c : ℕ → P, Monotone c ∧ (∀ n, c n ∈ D) ∧ ∀ d ∈ D, ∃ n, d ≤ c n := by
  classical
  have : Nonempty D := hne.to_subtype
  have : Countable D := hcnt.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat D
  have hstep : ∀ x y : D, ∃ z : D, (x : P) ≤ z ∧ (y : P) ≤ z := fun x y ↦ by
    obtain ⟨z, hzD, hxz, hyz⟩ := hdir x.val x.property y.val y.property
    exact ⟨⟨z, hzD⟩, hxz, hyz⟩
  choose ub hub₁ hub₂ using hstep
  let seq : ℕ → D := fun n ↦ Nat.rec (e 0) (fun k prev ↦ ub prev (e (k + 1))) n
  have hseq_step : ∀ k, (seq k).val ≤ (seq (k + 1)).val := fun k ↦ hub₁ (seq k) (e (k + 1))
  have hseq_mono : Monotone (fun n ↦ (seq n).val) := monotone_nat_of_le_succ hseq_step
  refine ⟨fun n ↦ (seq n).val, hseq_mono, fun n ↦ (seq n).property, fun d hd ↦ ?_⟩
  obtain ⟨n, hn⟩ := he ⟨d, hd⟩
  cases n with
  | zero =>
    have h0 : (seq 0).val = d := congrArg Subtype.val hn
    exact ⟨0, h0.ge⟩
  | succ k =>
    refine ⟨k + 1, ?_⟩
    have hle : (e (k + 1)).val ≤ (seq (k + 1)).val := hub₂ (seq k) (e (k + 1))
    simpa [hn] using hle

/-- Every nonempty subset `S` of a directed set `D` is contained in a nonempty directed subset `T`
of `D` with `#T ≤ max ℵ₀ #S`. -/
private theorem exists_directedOn_closure_card_le {P : Type u} [Preorder P] {D S : Set P}
    (hSD : S ⊆ D) (hSne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ∃ T : Set P, S ⊆ T ∧ T ⊆ D ∧ T.Nonempty ∧ DirectedOn (· ≤ ·) T ∧
      #T ≤ max ℵ₀ #S := by
  classical
  have hpair : ∀ x y : D, ∃ z : D, (x : P) ≤ z ∧ (y : P) ≤ z := fun x y ↦ by
    obtain ⟨z, hzD, hxz, hyz⟩ := hdir x.val x.property y.val y.property
    exact ⟨⟨z, hzD⟩, hxz, hyz⟩
  choose ub hub₁ hub₂ using hpair
  let step : Set D → Set D := fun A ↦ A ∪ (fun p : A × A ↦ ub p.1.val p.2.val) '' Set.univ
  let A₀ : Set D := (↑) ⁻¹' S
  let F : ℕ → Set D := fun n ↦ Nat.rec A₀ (fun _ prev ↦ step prev) n
  have hF_mono : ∀ n, F n ⊆ F (n + 1) := fun n _ hx ↦ Or.inl hx
  have hF_le : ∀ {m n}, m ≤ n → F m ⊆ F n := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hF_mono _)
  let U : Set D := ⋃ n, F n
  let T : Set P := (↑) '' U
  have hST : S ⊆ T := fun x hxS ↦ ⟨⟨x, hSD hxS⟩, Set.mem_iUnion.mpr ⟨0, hxS⟩, rfl⟩
  have hTD : T ⊆ D := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hTne : T.Nonempty := hSne.mono hST
  have hTdir : DirectedOn (· ≤ ·) T := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    let k := max m n
    have hxk : x ∈ F k := hF_le (le_max_left m n) hm
    have hyk : y ∈ F k := hF_le (le_max_right m n) hn
    refine ⟨(ub x y : P), ⟨ub x y, Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩, rfl⟩,
      hub₁ x y, hub₂ x y⟩
    exact ⟨(⟨x, hxk⟩, ⟨y, hyk⟩), Set.mem_univ _, rfl⟩
  let μ : Cardinal.{u} := max ℵ₀ #S
  have hμ_inf : ℵ₀ ≤ μ := le_max_left _ _
  have hF_card : ∀ n, #↥(F n) ≤ μ := by
    intro n
    induction n with
    | zero =>
      have hA₀ : #↥(F 0) = #S := Cardinal.mk_congr
        { toFun := fun x ↦ ⟨x.val.val, x.property⟩
          invFun := fun x ↦ ⟨⟨x.val, hSD x.property⟩, x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact hA₀.le.trans (le_max_right _ _)
    | succ n ihn =>
      have hstep : #↥(step (F n)) ≤ #↥(F n) + #↥(F n) * #↥(F n) := by
        refine (Cardinal.mk_union_le (F n) _).trans (add_le_add le_rfl ?_)
        let g : ↥(F n) × ↥(F n) → D := fun p ↦ ub p.1.val p.2.val
        calc #↥(g '' Set.univ)
            ≤ #(↥(F n) × ↥(F n)) := by
              simpa using Cardinal.mk_image_le (f := g) (s := Set.univ)
          _ = #↥(F n) * #↥(F n) := by simp [Cardinal.mk_prod]
      calc #↥(step (F n))
          ≤ #↥(F n) + #↥(F n) * #↥(F n) := hstep
        _ ≤ μ + μ * μ := add_le_add ihn (mul_le_mul' ihn ihn)
        _ = μ := by
          rw [Cardinal.mul_eq_self hμ_inf, Cardinal.add_eq_self hμ_inf]
  have hU_card : #U ≤ μ := by
    have hsum : #U ≤ Cardinal.sum (fun n : ℕ ↦ #↥(F n)) := by
      have h := Cardinal.mk_iUnion_le_sum_mk_lift (f := F)
      simpa using h
    calc #U ≤ Cardinal.sum (fun n : ℕ ↦ #↥(F n)) := hsum
      _ ≤ Cardinal.sum (fun _ : ℕ ↦ μ) := Cardinal.sum_le_sum _ _ hF_card
      _ = Cardinal.lift.{u, 0} #ℕ * Cardinal.lift.{0, u} μ := Cardinal.sum_const ℕ μ
      _ = ℵ₀ * μ := by simp
      _ = μ := Cardinal.mul_eq_right hμ_inf hμ_inf Cardinal.aleph0_ne_zero
  have hT_card : #T ≤ μ :=
    (Cardinal.mk_image_le (f := (Subtype.val : D → P)) (s := U)).trans hU_card
  exact ⟨T, hST, hTD, hTne, hTdir, hT_card⟩

end Markowsky

end Order

namespace Cardinal

/-- For every cardinal `κ` and `α : κ.ord.ToType`, the strict initial segment `Set.Iio α` has
cardinality strictly less than `κ`. -/
theorem card_Iio_ord_toType_lt {κ : Cardinal.{u}} (α : κ.ord.ToType) :
    #(Set.Iio α) < κ := by
  let β : Ordinal.{u} := Ordinal.ToType.mk.symm α
  have hβ : β < κ.ord := (Ordinal.ToType.mk.symm α).property
  have hbij : Set.Iio α ≃ Set.Iio β :=
    { toFun := fun x ↦ ⟨(Ordinal.ToType.mk.symm x.val).val, Ordinal.ToType.mk.symm.strictMono
        x.property⟩
      invFun := fun y ↦ ⟨Ordinal.ToType.mk ⟨y.val, y.property.trans hβ⟩, by
        have hlt : (⟨y.val, y.property.trans hβ⟩ : Set.Iio κ.ord) < Ordinal.ToType.mk.symm α :=
            y.property
        simpa using Ordinal.ToType.mk.strictMono hlt⟩
      left_inv := fun x ↦ by ext1; simp [Ordinal.ToType.mk.apply_symm_apply]
      right_inv := fun y ↦ by ext1; simp }
  have hcard_lift := Cardinal.lift_mk_eq'.mpr ⟨hbij⟩
  rw [Ordinal.cardinalMk_Iio, Cardinal.lift_id'.{u, u + 1}] at hcard_lift
  rw [Cardinal.lift_inj.mp hcard_lift]
  exact Cardinal.lt_ord.mp hβ

end Cardinal

namespace Order

section Markowsky

/-- Auxiliary Markowsky induction: in a chain-complete partial order, every nonempty directed set
`D` admits a least upper bound, proved by well-founded induction on `#D`. -/
private theorem exists_isLUB_of_directedOn_aux :
    ∀ (κ : Cardinal.{u}) {P : Type u} [PartialOrder P] [IsChainComplete P] {D : Set P},
      #D = κ → D.Nonempty → DirectedOn (· ≤ ·) D → ∃ u : P, IsLUB D u := by
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro P _ _ D hcard hne hdir
    classical
    by_cases hcnt : D.Countable
    · obtain ⟨c, hmono, hcD, hcof⟩ :=
        exists_monotone_cofinal_of_countable_directedOn hne hdir hcnt
      have hCne : (Set.range c).Nonempty := ⟨c 0, 0, rfl⟩
      have hCchain : IsChain (· ≤ ·) (Set.range c) := hmono.isChain_range
      obtain ⟨u, hu⟩ := IsChainComplete.exists_isLUB hCne hCchain
      refine ⟨u, ?_, fun b hb ↦ hu.2 ?_⟩
      · intro d hdD
        obtain ⟨n, hdn⟩ := hcof d hdD
        exact hdn.trans (hu.1 ⟨n, rfl⟩)
      · rintro _ ⟨n, rfl⟩
        exact hb (hcD n)
    · have hκ_gt : ℵ₀ < κ := by
        rw [← hcard]
        refine Cardinal.aleph0_lt_mk_iff.mpr ?_
        exact not_countable_iff.mp fun hc ↦ hcnt (Set.countable_coe_iff.mp hc)
      have hcard_ord : #κ.ord.ToType = #D := by
        rw [Cardinal.mk_toType, Cardinal.card_ord, hcard]
      obtain ⟨e⟩ := Cardinal.eq.mp hcard_ord
      have hIic_lt : ∀ α : κ.ord.ToType, #(Set.Iic α) < κ := by
        intro α
        have hIio : #(Set.Iio α) < κ := Cardinal.card_Iio_ord_toType_lt α
        have hsub : Set.Iic α = insert α (Set.Iio α) := by
          ext β
          simp [le_iff_eq_or_lt]
        rw [hsub]
        calc #(insert α (Set.Iio α) : Set κ.ord.ToType)
            ≤ #(Set.Iio α) + 1 := Cardinal.mk_insert_le
          _ < κ := Cardinal.add_lt_of_lt hκ_gt.le hIio (one_lt_aleph0.trans hκ_gt)
      let Good (α : κ.ord.ToType) (A : Set P) : Prop :=
        A ⊆ D ∧ A.Nonempty ∧ DirectedOn (· ≤ ·) A ∧ (e α : P) ∈ A ∧
          #A ≤ max ℵ₀ #(Set.Iic α)
      have hrec_step :
          ∀ (α : κ.ord.ToType) (f : ∀ β < α, {A : Set P // Good β A}),
            {A : Set P // Good α A ∧ ∀ β (h : β < α), (f β h).val ⊆ A} := by
        intro α f
        let S : Set P := {(e α : P)} ∪ ⋃ (β : {β // β < α}), (f β.val β.property).val
        have hSD : S ⊆ D := by
          intro x hx
          rcases hx with hx1 | hx2
          · rw [Set.mem_singleton_iff.mp hx1]
            exact (e α).property
          · rw [Set.mem_iUnion] at hx2
            obtain ⟨β, hxβ⟩ := hx2
            exact (f β.val β.property).property.1 hxβ
        have hSne : S.Nonempty := ⟨(e α : P), Or.inl rfl⟩
        let μ : Cardinal.{u} := max ℵ₀ #(Set.Iic α)
        have hμ_inf : ℵ₀ ≤ μ := le_max_left _ _
        have hS_le : #S ≤ μ := by
          refine (Cardinal.mk_union_le _ _).trans ?_
          have hsing : #({(e α : P)} : Set P) ≤ μ := by
            simpa using (one_le_aleph0.trans hμ_inf)
          have hU_le : #(⋃ (β : {β // β < α}), (f β.val β.property).val) ≤ μ := by
            have hbound : ∀ β : {β // β < α}, #((f β.val β.property).val) ≤ μ := fun β ↦ by
              refine (f β.val β.property).property.2.2.2.2.trans ?_
              exact max_le_max_left _ (Cardinal.mk_le_mk_of_subset
                (Set.Iic_subset_Iic.mpr β.property.le))
            have hidx : #{β : κ.ord.ToType // β < α} ≤ μ :=
              (Cardinal.mk_le_mk_of_subset (s := Set.Iio α) (t := Set.Iic α)
                Set.Iio_subset_Iic_self).trans (le_max_right _ _)
            calc #(⋃ (β : {β // β < α}), (f β.val β.property).val)
                ≤ Cardinal.sum (fun β : {β // β < α} ↦ #((f β.val β.property).val)) :=
                  Cardinal.mk_iUnion_le_sum_mk
              _ ≤ Cardinal.sum (fun _ : {β // β < α} ↦ μ) :=
                  Cardinal.sum_le_sum _ _ hbound
              _ = #{β : κ.ord.ToType // β < α} * μ := by
                  simp [Cardinal.sum_const]
              _ ≤ μ * μ := mul_le_mul' hidx le_rfl
              _ = μ := Cardinal.mul_eq_self hμ_inf
          calc #({(e α : P)} : Set P) + #(⋃ (β : {β // β < α}), (f β.val β.property).val)
              ≤ μ + μ := add_le_add hsing hU_le
            _ = μ := Cardinal.add_eq_self hμ_inf
        have hcl := exists_directedOn_closure_card_le hSD hSne hdir
        let T := hcl.choose
        have hT := hcl.choose_spec
        refine ⟨T, ⟨hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.1 (Or.inl rfl), ?_⟩, fun β hβα x hx ↦ ?_⟩
        · exact hT.2.2.2.2.trans (max_le hμ_inf hS_le)
        · exact hT.1 (Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hβα⟩, hx⟩))
      let B : κ.ord.ToType → Set P :=
        WellFounded.fix wellFounded_lt fun α f ↦
          if h : ∀ (β : κ.ord.ToType) (hβ : β < α), Good β (f β hβ) then
            (hrec_step α fun β hβ ↦ ⟨f β hβ, h β hβ⟩).val
          else D
      have hB_good : ∀ α, Good α (B α) ∧ ∀ β < α, B β ⊆ B α := by
        intro α
        induction α using WellFoundedLT.induction with
        | ind α ihα =>
          have hprev : ∀ (β : κ.ord.ToType) (hβ : β < α), Good β (B β) :=
            fun β hβ ↦ (ihα β hβ).1
          have hBeq : B α = (hrec_step α fun β hβ ↦ ⟨B β, hprev β hβ⟩).val := by
            have hfix : B α =
                (if h : ∀ (β : κ.ord.ToType) (hβ : β < α), Good β (B β) then
                  (hrec_step α fun β hβ ↦ ⟨B β, h β hβ⟩).val
                else D) := WellFounded.fix_eq _ _ α
            rw [hfix]
            split_ifs
            rfl
          rw [hBeq]
          exact (hrec_step α fun β hβ ↦ ⟨B β, hprev β hβ⟩).property
      have hB_mono : Monotone B := fun α β hαβ ↦ by
        rcases hαβ.eq_or_lt with rfl | hlt
        · exact Subset.rfl
        · exact (hB_good β).2 α hlt
      have hB_lub : ∀ α : κ.ord.ToType, ∃ u : P, IsLUB (B α) u := by
        intro α
        have hcard_lt : #(B α) < κ :=
          (hB_good α).1.2.2.2.2.trans_lt (max_lt hκ_gt (hIic_lt α))
        exact ih #(B α) hcard_lt rfl (hB_good α).1.2.1 (hB_good α).1.2.2.1
      choose u hu using hB_lub
      have hu_mono : Monotone u := fun α β hαβ ↦
        (hu α).2 fun x hx ↦ (hu β).1 (hB_mono hαβ hx)
      have hκ_ne : Nonempty κ.ord.ToType := by
        obtain ⟨d, hd⟩ := hne
        exact ⟨e.symm ⟨d, hd⟩⟩
      have hCne : (Set.range u).Nonempty := Set.range_nonempty u
      have hCchain : IsChain (· ≤ ·) (Set.range u) := hu_mono.isChain_range
      obtain ⟨w, hw⟩ := IsChainComplete.exists_isLUB hCne hCchain
      refine ⟨w, ?_, fun b hb ↦ hw.2 ?_⟩
      · intro d hdD
        let α := e.symm ⟨d, hdD⟩
        have hdB : d ∈ B α := by
          have := (hB_good α).1.2.2.2.1
          simpa [α] using this
        exact ((hu α).1 hdB).trans (hw.1 ⟨α, rfl⟩)
      · rintro _ ⟨α, rfl⟩
        exact (hu α).2 fun x hx ↦ hb ((hB_good α).1.1 hx)

/-- **Markowsky's Theorem**: every chain-complete partial order is directed-complete. -/
theorem isDirectedComplete_of_isChainComplete {P : Type*} [PartialOrder P] [IsChainComplete P] :
    IsDirectedComplete P where
  exists_isLUB _ hne hdir := exists_isLUB_of_directedOn_aux _ rfl hne hdir

/-- On a partial order, directed completeness is equivalent to chain completeness. -/
theorem isDirectedComplete_iff_isChainComplete {P : Type*} [PartialOrder P] :
    IsDirectedComplete P ↔ IsChainComplete P :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isDirectedComplete_of_isChainComplete⟩

/-- On a directed-complete partial order, a lower set is closed under directed suprema if and only
if it is closed under suprema of nonempty chains. -/
theorem dirSupClosed_iff_chainSupClosed {P : Type*} [PartialOrder P] [IsDirectedComplete P]
    {s : Set P} (hs : IsLowerSet s) : DirSupClosed s ↔ ChainSupClosed s := by
  refine ⟨DirSupClosed.chainSupClosed, fun hchain D hDs hne hdir u hu ↦ ?_⟩
  have hcc : IsChainComplete s := by
    refine ⟨fun C hCne hCchain ↦ ?_⟩
    have hneP : (Subtype.val '' C : Set P).Nonempty := hCne.image _
    have hchainP : IsChain (· ≤ ·) (Subtype.val '' C : Set P) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
      exact hCchain.total hx hy
    obtain ⟨w, hw⟩ := IsDirectedComplete.exists_isLUB hneP hchainP.directedOn
    have hws : w ∈ s := hchain (by rintro _ ⟨x, _, rfl⟩; exact x.property) hneP hchainP hw
    refine ⟨⟨w, hws⟩, ?_, ?_⟩
    · intro x hxC
      exact hw.1 ⟨x, hxC, rfl⟩
    · intro b hb
      exact hw.2 (by rintro _ ⟨x, hxC, rfl⟩; exact hb hxC)
  have hdc : IsDirectedComplete s := isDirectedComplete_of_isChainComplete
  let Ds : Set s := Subtype.val ⁻¹' D
  have hDs_ne : Ds.Nonempty := by
    obtain ⟨d, hdD⟩ := hne
    exact ⟨⟨d, hDs hdD⟩, hdD⟩
  have hDs_dir : DirectedOn (· ≤ ·) Ds := by
    intro x hx y hy
    obtain ⟨z, hzD, hxz, hyz⟩ := hdir x.val hx y.val hy
    exact ⟨⟨z, hDs hzD⟩, hzD, hxz, hyz⟩
  obtain ⟨v, hv⟩ := hdc.exists_isLUB hDs_ne hDs_dir
  have huv : u ≤ v.val := hu.2 fun d hdD ↦ by
    have hmem : (⟨d, hDs hdD⟩ : s) ∈ Ds := hdD
    exact hv.1 hmem
  exact hs huv v.property

end Markowsky

end Order

namespace Topology

namespace IsScott

/-- On a directed-complete partial order equipped with the Scott topology, a subset is Scott closed
if and only if it is a lower set closed under suprema of nonempty chains. -/
theorem isClosed_iff_isLowerSet_and_chainSupClosed {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] [TopologicalSpace P] [IsScott P Set.univ] {s : Set P} :
    IsClosed s ↔ IsLowerSet s ∧ Order.ChainSupClosed s := by
  rw [isClosed_iff_isLowerSet_and_dirSupClosed]
  exact and_congr_right fun hs ↦ Order.dirSupClosed_iff_chainSupClosed hs

end IsScott

end Topology
