module

public import PaperLib.Order.Lattice.FilterIdeal
public import PaperLib.Order.Lattice.ZeroOneCongruence
public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.Order.WithBotTop

/-!
# Bounded Extensions via `WithBotTop`: Duality, Filters, Ideals, and $01$-Congruences

This module develops the order-theoretic, filter/ideal, congruence, and cardinal theory of
Mathlib's two-sided bounded extension `WithBotTop L` ($\mathrm{B}(L) = L_{01} = \{0\} \oplus L
\oplus \{1\}$), obtained by adjoining a new strict bottom element $\bot$ and a new strict top
element $\top$ to a type, poset, semilattice, or lattice $L$. Building directly on Mathlib's
`WithBotTop` and `Mathlib.Order.Hom.WithTopBot`, we establish self-duality
`(WithBotTop L)ᵒᵈ ≃o WithBotTop Lᵒᵈ`, functoriality under order isomorphisms, filter and ideal
decompositions, $01$-congruence lifting (`WithBotTop.conZeroOneOrderIso`), and the associated
cardinal identities.

## Main declarations

- `WithBotTop.orderEmbedding`, `WithBotTop.dualOrderIso`, `WithBotTop.orderIsoCongr`: canonical
  interior order embedding $L \hookrightarrow_o \mathrm{B}(L)$, order-duality isomorphism
  $(\mathrm{B}(L))^d \simeq_o \mathrm{B}(L^d)$, and functorial transport of order isomorphisms.
- `WithBotTop.liftPFilter`, `WithBotTop.unliftPFilter`, `WithBotTop.pfilterEquiv`,
  `WithBotTop.idealEquiv`: filter lifting/unlifting and canonical bijections for filters and ideals
  of `WithBotTop L`.
- `WithBotTop.inf_eq_bot_iff`, `WithBotTop.sup_eq_top_iff`: meet-irreducibility of $\bot$ and
  join-irreducibility of $\top$ in `WithBotTop L`.
- `WithBotTop.liftCon`, `WithBotTop.collapseMiddleCon`, `WithBotTop.restrictCon`,
  `WithBotTop.conZeroOneOrderIso`: lifting and restricting lattice congruences on `WithBotTop L`,
  the three-block middle-collapse $01$-congruence, and the canonical order isomorphism
  $\mathrm{Con}(L) \simeq_o \mathrm{Con}_{01}(\mathrm{B}(L))$.
- `Cardinal.mk_withBotTop`, `Cardinal.mk_pfilter_withBotTop`, `Cardinal.mk_ideal_withBotTop`,
  `Cardinal.mk_conZeroOne_withBotTop`: cardinal identities for elements, filters, ideals, and
  $01$-congruences of `WithBotTop L`.
- `WithBotTop.exists_nontrivial_collapseMiddleCon`: non-vacuity witness exhibiting a nontrivial
  $01$-congruence on `WithBotTop Bool`.
-/

@[expose] public section

section WithBotTopBasic

open OrderDual Cardinal

namespace WithBotTop

variable {L : Type*}

/-- Coercion from `L` into `WithBotTop L` is injective as an iff. -/
@[simp, grind =]
lemma coe_inj {x y : L} : (x : WithBotTop L) = y ↔ x = y :=
  coe_injective.eq_iff

/-- The bottom element `⊥` of `WithBotTop L` is distinct from any interior element. -/
lemma bot_ne_coe (x : L) : (⊥ : WithBotTop L) ≠ x :=
  (coe_ne_bot x).symm

/-- The top element `⊤` of `WithBotTop L` is distinct from any interior element. -/
lemma top_ne_coe (x : L) : (⊤ : WithBotTop L) ≠ x :=
  (coe_ne_top x).symm

/-- In `WithBotTop L`, the adjoined bounds `⊥` and `⊤` are distinct. -/
lemma bot_ne_top : (⊥ : WithBotTop L) ≠ ⊤ :=
  top_ne_bot.symm

/-- Every element of `WithBotTop L` is either `⊥`, `⊤`, or `(x : WithBotTop L)` for some `x : L`. -/
theorem eq_bot_or_eq_top_or_exists_coe (z : WithBotTop L) :
    z = ⊥ ∨ z = ⊤ ∨ ∃ x : L, z = x := by
  induction z using WithBotTop.rec with
  | bot => exact Or.inl rfl
  | coe x => exact Or.inr (Or.inr ⟨x, rfl⟩)
  | top => exact Or.inr (Or.inl rfl)

/-- Forward carrier map swapping `⊥` and `⊤` and mapping `(x : WithBotTop L)` to
`WithBotTop.coe (toDual x)` in `WithBotTop Lᵒᵈ`. -/
def dualToFun : WithBotTop L → WithBotTop Lᵒᵈ :=
  WithBotTop.rec ⊤ (fun x ↦ WithBotTop.coe (toDual x)) ⊥

/-- Definitional unfolding of `WithBotTop.dualToFun` via `WithBotTop.rec`. -/
lemma dualToFun_def :
    (dualToFun : WithBotTop L → WithBotTop Lᵒᵈ) =
      WithBotTop.rec ⊤ (fun x ↦ WithBotTop.coe (toDual x)) ⊥ := rfl

/-- Inverse carrier map swapping `⊥` and `⊤` and mapping `(x : WithBotTop Lᵒᵈ)` to
`WithBotTop.coe (ofDual x)` in `WithBotTop L`. -/
def dualInvFun : WithBotTop Lᵒᵈ → WithBotTop L :=
  WithBotTop.rec ⊤ (fun x ↦ WithBotTop.coe (ofDual x)) ⊥

/-- Definitional unfolding of `WithBotTop.dualInvFun` via `WithBotTop.rec`. -/
lemma dualInvFun_def :
    (dualInvFun : WithBotTop Lᵒᵈ → WithBotTop L) =
      WithBotTop.rec ⊤ (fun x ↦ WithBotTop.coe (ofDual x)) ⊥ := rfl

/-- `WithBotTop.dualToFun` maps `⊥` to `⊤`. -/
@[simp, grind =]
lemma dualToFun_bot : dualToFun (⊥ : WithBotTop L) = ⊤ := rfl

/-- `WithBotTop.dualToFun` maps `⊤` to `⊥`. -/
@[simp, grind =]
lemma dualToFun_top : dualToFun (⊤ : WithBotTop L) = ⊥ := rfl

/-- `WithBotTop.dualToFun` maps an interior element `x` to `toDual x`. -/
@[simp, grind =]
lemma dualToFun_coe (x : L) :
    dualToFun (x : WithBotTop L) = WithBotTop.coe (toDual x) := rfl

/-- `WithBotTop.dualInvFun` maps `⊥` to `⊤`. -/
@[simp, grind =]
lemma dualInvFun_bot : dualInvFun (⊥ : WithBotTop Lᵒᵈ) = ⊤ := rfl

/-- `WithBotTop.dualInvFun` maps `⊤` to `⊥`. -/
@[simp, grind =]
lemma dualInvFun_top : dualInvFun (⊤ : WithBotTop Lᵒᵈ) = ⊥ := rfl

/-- `WithBotTop.dualInvFun` maps an interior element `x` to `ofDual x`. -/
@[simp, grind =]
lemma dualInvFun_coe (x : Lᵒᵈ) :
    dualInvFun (x : WithBotTop Lᵒᵈ) = WithBotTop.coe (ofDual x) := rfl

/-- `WithBotTop.dualInvFun` is a left inverse to `WithBotTop.dualToFun`. -/
@[simp, grind =]
lemma dualInvFun_dualToFun (z : WithBotTop L) : dualInvFun (dualToFun z) = z := by
  induction z using WithBotTop.rec <;> rfl

/-- `WithBotTop.dualInvFun` is a right inverse to `WithBotTop.dualToFun`. -/
@[simp, grind =]
lemma dualToFun_dualInvFun (w : WithBotTop Lᵒᵈ) : dualToFun (dualInvFun w) = w := by
  induction w using WithBotTop.rec <;> rfl

end WithBotTop

/-- For any type `L`, `#(WithBotTop L) = #L + 2`. -/
theorem Cardinal.mk_withBotTop (L : Type*) : #(WithBotTop L) = #L + 2 := by
  rw [WithBotTop, WithBot, WithTop, Cardinal.mk_option, Cardinal.mk_option, add_assoc,
    one_add_one_eq_two]

end WithBotTopBasic

section WithBotTopPreorder

open OrderDual

namespace WithBotTop

variable {L : Type*} [Preorder L]

/-- In `WithBotTop L`, `⊤` is not bounded above by any interior element. -/
lemma not_top_le_coe (x : L) : ¬ ((⊤ : WithBotTop L) ≤ x) := by
  rw [show ((⊤ : WithBotTop L) ≤ (x : WithBotTop L)) ↔ (⊤ : WithTop L) ≤ (x : WithTop L) from
    WithBot.coe_le_coe]
  exact WithTop.not_top_le_coe x

/-- In `WithBotTop L`, no interior element is bounded above by `⊥`. -/
lemma not_coe_le_bot (x : L) : ¬ ((x : WithBotTop L) ≤ ⊥) :=
  WithBot.not_coe_le_bot (x : WithTop L)

/-- The canonical order embedding `L ↪o WithBotTop L` obtained by composing `WithTop.coeOrderHom`
with `WithBot.coeOrderHom`. -/
def orderEmbedding : L ↪o WithBotTop L :=
  (WithTop.coeOrderHom (α := L)).trans (WithBot.coeOrderHom (α := WithTop L))

/-- `WithBotTop.orderEmbedding` acts by coercion `WithBotTop.coe`. -/
@[simp, grind =]
lemma orderEmbedding_apply (x : L) : orderEmbedding x = (x : WithBotTop L) := rfl

/-- Definitional unfolding of `WithBotTop.orderEmbedding` as the composition of
`WithTop.coeOrderHom` and `WithBot.coeOrderHom`. -/
lemma orderEmbedding_def :
    (orderEmbedding : L ↪o WithBotTop L) =
      (WithTop.coeOrderHom (α := L)).trans (WithBot.coeOrderHom (α := WithTop L)) := rfl

/-- `WithBotTop.dualToFun` reverses the order relation on `WithBotTop L`. -/
@[grind =]
theorem dualToFun_le_dualToFun_iff {z w : WithBotTop L} :
    dualToFun z ≤ dualToFun w ↔ w ≤ z := by
  rcases eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨x, rfl⟩ <;>
    rcases eq_bot_or_eq_top_or_exists_coe w with rfl | rfl | ⟨y, rfl⟩
  exacts [iff_of_true le_rfl le_rfl,
    iff_of_false (WithBot.not_coe_le_bot _) (WithBot.not_coe_le_bot _),
    iff_of_false (not_top_le_coe (toDual y)) (not_coe_le_bot y),
    iff_of_true bot_le bot_le,
    iff_of_true le_rfl le_rfl,
    iff_of_true bot_le le_top,
    iff_of_true le_top bot_le,
    iff_of_false (not_coe_le_bot (toDual x)) (not_top_le_coe x),
    (coe_le_coe (a := toDual x) (b := toDual y)).trans (coe_le_coe (a := y) (b := x)).symm]

/-- Canonical order isomorphism `(WithBotTop L)ᵒᵈ ≃o WithBotTop Lᵒᵈ` witnessing self-duality of
the two-sided bounded extension. -/
def dualOrderIso : (WithBotTop L)ᵒᵈ ≃o WithBotTop Lᵒᵈ where
  toFun z := dualToFun (ofDual z)
  invFun w := toDual (dualInvFun w)
  left_inv z := congr_arg toDual (dualInvFun_dualToFun (ofDual z))
  right_inv w := dualToFun_dualInvFun w
  map_rel_iff' := dualToFun_le_dualToFun_iff

/-- Underlying function of `WithBotTop.dualOrderIso` via `WithBotTop.dualToFun`. -/
lemma dualOrderIso_def :
    (dualOrderIso : (WithBotTop L)ᵒᵈ → WithBotTop Lᵒᵈ) = fun z ↦ dualToFun (ofDual z) := rfl

/-- Forward evaluation of `WithBotTop.dualOrderIso`. -/
@[simp, grind =]
lemma dualOrderIso_apply (z : (WithBotTop L)ᵒᵈ) :
    dualOrderIso z = dualToFun (ofDual z) := rfl

/-- Inverse evaluation of `WithBotTop.dualOrderIso`. -/
@[simp, grind =]
lemma dualOrderIso_symm_apply (w : WithBotTop Lᵒᵈ) :
    dualOrderIso.symm w = toDual (dualInvFun w) := rfl

end WithBotTop

namespace WithBotTop

/-- Functorial transport of an order isomorphism `α ≃o β` to `WithBotTop α ≃o WithBotTop β`. -/
def orderIsoCongr {α β : Type*} [LE α] [LE β] (e : α ≃o β) :
    WithBotTop α ≃o WithBotTop β :=
  e.withTopCongr.withBotCongr

/-- Definitional unfolding of `WithBotTop.orderIsoCongr` via `withTopCongr` and `withBotCongr`. -/
lemma orderIsoCongr_def {α β : Type*} [LE α] [LE β] (e : α ≃o β) :
    orderIsoCongr e = e.withTopCongr.withBotCongr := rfl

/-- `WithBotTop.orderIsoCongr e` preserves `⊥`. -/
@[simp, grind =]
lemma orderIsoCongr_bot {α β : Type*} [LE α] [LE β] (e : α ≃o β) :
    orderIsoCongr e ⊥ = ⊥ := rfl

/-- `WithBotTop.orderIsoCongr e` preserves `⊤`. -/
@[simp, grind =]
lemma orderIsoCongr_top {α β : Type*} [LE α] [LE β] (e : α ≃o β) :
    orderIsoCongr e ⊤ = ⊤ := rfl

/-- `WithBotTop.orderIsoCongr e` maps `(x : WithBotTop α)` to `(e x : WithBotTop β)`. -/
@[simp, grind =]
lemma orderIsoCongr_coe {α β : Type*} [LE α] [LE β] (e : α ≃o β) (x : α) :
    orderIsoCongr e (x : WithBotTop α) = (e x : WithBotTop β) := rfl

/-- `WithBotTop.orderIsoCongr` preserves the identity order isomorphism. -/
@[simp]
lemma orderIsoCongr_refl (α : Type*) [LE α] :
    orderIsoCongr (OrderIso.refl α) = OrderIso.refl (WithBotTop α) := by
  simp [orderIsoCongr]

/-- `WithBotTop.orderIsoCongr` commutes with `OrderIso.symm`. -/
@[simp]
lemma orderIsoCongr_symm {α β : Type*} [LE α] [LE β] (e : α ≃o β) :
    orderIsoCongr e.symm = (orderIsoCongr e).symm := by
  simp [orderIsoCongr]

/-- `WithBotTop.orderIsoCongr` commutes with composition of order isomorphisms. -/
@[simp]
lemma orderIsoCongr_trans {α β γ : Type*} [LE α] [LE β] [LE γ]
    (e₁ : α ≃o β) (e₂ : β ≃o γ) :
    orderIsoCongr (e₁.trans e₂) = (orderIsoCongr e₁).trans (orderIsoCongr e₂) := by
  simp [orderIsoCongr]

end WithBotTop

end WithBotTopPreorder

section WithBotTopSemilattice

open Set Order OrderDual Cardinal

namespace WithBotTop

variable {L : Type*}

/-- Coercion from a meet-semilattice `L` into `WithBotTop L` preserves binary meets. -/
@[simp, grind =]
lemma coe_inf [SemilatticeInf L] (x y : L) :
    ((x ⊓ y : L) : WithBotTop L) = (x : WithBotTop L) ⊓ y := rfl

/-- Coercion from a join-semilattice `L` into `WithBotTop L` preserves binary joins. -/
@[simp, grind =]
lemma coe_sup [SemilatticeSup L] (x y : L) :
    ((x ⊔ y : L) : WithBotTop L) = (x : WithBotTop L) ⊔ y := rfl

/-- Lifting a filter `F : Order.PFilter L` to the filter `WithBotTop.coe '' F ∪ {⊤}` of
`WithBotTop L`. -/
def liftPFilter [SemilatticeInf L] (F : Order.PFilter L) : Order.PFilter (WithBotTop L) where
  dual :=
    { carrier := {z : (WithBotTop L)ᵒᵈ | ofDual z = ⊤ ∨ ∃ x ∈ F, (x : WithBotTop L) = ofDual z}
      lower' := by
        intro a b hab ha
        have hab' : ofDual a ≤ ofDual b := hab
        rcases ha with htop | ⟨x, hx, hcoe⟩
        · exact Or.inl (top_le_iff.mp (htop ▸ hab'))
        · rw [← hcoe] at hab'
          rcases eq_bot_or_eq_top_or_exists_coe (ofDual b) with hbot | htop | ⟨y, hy⟩
          · exact (not_coe_le_bot x (hbot ▸ hab')).elim
          · exact Or.inl htop
          · exact Or.inr ⟨y, F.mem_of_le (coe_le_coe.mp (hy ▸ hab')) hx, hy.symm⟩
      nonempty' := ⟨toDual ⊤, Or.inl rfl⟩
      directed' := by
        intro a ha b hb
        refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
        have h : ofDual (a ⊔ b) = ofDual a ⊓ ofDual b := rfl
        simp only [Set.mem_ofPred_eq, h]
        rcases ha with ha | ⟨x, hx, hax⟩ <;> rcases hb with hb | ⟨y, hy, hby⟩
        · rw [ha, hb, inf_idem]; exact Or.inl rfl
        · rw [ha, top_inf_eq, ← hby]; exact Or.inr ⟨y, hy, rfl⟩
        · rw [hb, inf_top_eq, ← hax]; exact Or.inr ⟨x, hx, rfl⟩
        · rw [← hax, ← hby, ← coe_inf]; exact Or.inr ⟨x ⊓ y, F.inf_mem hx hy, rfl⟩ }

/-- Membership characterization for `WithBotTop.liftPFilter F`. -/
@[grind =]
lemma mem_liftPFilter_iff [SemilatticeInf L] (F : Order.PFilter L) (z : WithBotTop L) :
    z ∈ liftPFilter F ↔ z = ⊤ ∨ ∃ x ∈ F, (x : WithBotTop L) = z := Iff.rfl

/-- An interior element `(x : WithBotTop L)` lies in `liftPFilter F` iff `x ∈ F`. -/
@[simp, grind =]
lemma coe_mem_liftPFilter_iff [SemilatticeInf L] (F : Order.PFilter L) (x : L) :
    (x : WithBotTop L) ∈ liftPFilter F ↔ x ∈ F := by
  simp [mem_liftPFilter_iff]

/-- The bottom element `⊥` never belongs to `WithBotTop.liftPFilter F`. -/
@[simp]
lemma bot_notMem_liftPFilter [SemilatticeInf L] (F : Order.PFilter L) :
    (⊥ : WithBotTop L) ∉ liftPFilter F := by
  simp [mem_liftPFilter_iff]

/-- Lifting filters from `L` to `WithBotTop L` via `WithBotTop.liftPFilter` is injective. -/
theorem liftPFilter_injective [SemilatticeInf L] :
    Function.Injective (liftPFilter : Order.PFilter L → Order.PFilter (WithBotTop L)) :=
  fun F₁ F₂ h ↦ SetLike.ext fun x ↦ by
    rw [← coe_mem_liftPFilter_iff F₁, ← coe_mem_liftPFilter_iff F₂, h]

/-- If a filter `G : Order.PFilter (WithBotTop L)` contains an interior element
`(x₀ : WithBotTop L)`, its preimage under `WithBotTop.coe` is a filter on `L`. -/
def unliftPFilter [SemilatticeInf L] (G : Order.PFilter (WithBotTop L))
    (hx₀ : ∃ x : L, (x : WithBotTop L) ∈ G) : Order.PFilter L where
  dual :=
    { carrier := {x : Lᵒᵈ | ((ofDual x : L) : WithBotTop L) ∈ G}
      lower' := fun {_ _} hab ha ↦ G.mem_of_le (coe_le_coe.mpr hab) ha
      nonempty' := let ⟨x₀, hx₀⟩ := hx₀; ⟨toDual x₀, hx₀⟩
      directed' := fun a ha b hb ↦
        ⟨a ⊔ b, by
          have h : ofDual (a ⊔ b) = ofDual a ⊓ ofDual b := rfl
          simp only [Set.mem_ofPred_eq, h, coe_inf]
          exact G.inf_mem ha hb, le_sup_left, le_sup_right⟩ }

/-- Membership in `WithBotTop.unliftPFilter G hx₀` is membership of `(x : WithBotTop L)` in `G`. -/
@[simp, grind =]
lemma mem_unliftPFilter_iff [SemilatticeInf L] (G : Order.PFilter (WithBotTop L))
    (hx₀ : ∃ x : L, (x : WithBotTop L) ∈ G) (x : L) :
    x ∈ unliftPFilter G hx₀ ↔ (x : WithBotTop L) ∈ G := Iff.rfl

/-- Lifting `WithBotTop.unliftPFilter G hx₀` recovers `G` when `⊥ ∉ G`. -/
theorem liftPFilter_unliftPFilter [SemilatticeInf L] (G : Order.PFilter (WithBotTop L))
    (hbot : (⊥ : WithBotTop L) ∉ G) (hx₀ : ∃ x : L, (x : WithBotTop L) ∈ G) :
    liftPFilter (unliftPFilter G hx₀) = G := by
  refine SetLike.ext fun z ↦ ?_
  rw [mem_liftPFilter_iff]
  rcases eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨x, rfl⟩
  · simp [hbot]
  · obtain ⟨x₀, hx₀⟩ := hx₀
    exact ⟨fun _ ↦ G.mem_of_le le_top hx₀, fun _ ↦ Or.inl rfl⟩
  · simp [mem_unliftPFilter_iff]

/-- Unlifting `WithBotTop.liftPFilter F` recovers the original filter `F`. -/
@[simp, grind =]
theorem unliftPFilter_liftPFilter [SemilatticeInf L] (F : Order.PFilter L)
    (hx₀ : ∃ x : L, (x : WithBotTop L) ∈ liftPFilter F) :
    unliftPFilter (liftPFilter F) hx₀ = F :=
  SetLike.ext fun x ↦ by simp

variable (L) in
/-- Canonical bijection between filters of `WithBotTop L` and `Option (Option (Order.PFilter L))`,
sending `none` to the improper filter `⊤`, `some none` to the singleton filter `{⊤}`, and
`some (some F)` to `WithBotTop.liftPFilter F`. -/
noncomputable def pfilterEquiv [SemilatticeInf L] :
    Option (Option (Order.PFilter L)) ≃ Order.PFilter (WithBotTop L) where
  toFun | none => ⊤ | some none => Order.PFilter.principal ⊤ | some (some F) => liftPFilter F
  invFun G :=
    @ite _ ((⊥ : WithBotTop L) ∈ G) (Classical.propDecidable _) none
      (@dite _ (∃ x : L, (x : WithBotTop L) ∈ G) (Classical.propDecidable _)
        (fun h ↦ some (some (unliftPFilter G h))) (fun _ ↦ some none))
  left_inv o := by
    classical
    rcases o with _ | (_ | F)
    · have hbot : (⊥ : WithBotTop L) ∈ (⊤ : Order.PFilter (WithBotTop L)) := trivial
      simp only [hbot, ↓reduceIte]
    · have hbot : (⊥ : WithBotTop L) ∉ Order.PFilter.principal (⊤ : WithBotTop L) := by
        rw [Order.PFilter.mem_principal, top_le_iff]; exact bot_ne_top
      have hno : ¬ ∃ x : L, (x : WithBotTop L) ∈ Order.PFilter.principal (⊤ : WithBotTop L) :=
        fun ⟨x, hx⟩ ↦ not_top_le_coe x (Order.PFilter.mem_principal.mp hx)
      simp only [hbot, hno, ↓reduceDIte, ↓reduceIte]
    · obtain ⟨x₀, hx₀⟩ := F.nonempty
      have hhas : ∃ x : L, (x : WithBotTop L) ∈ liftPFilter F :=
        ⟨x₀, (coe_mem_liftPFilter_iff F x₀).mpr hx₀⟩
      have hbot : (⊥ : WithBotTop L) ∉ liftPFilter F := bot_notMem_liftPFilter F
      simp only [hbot, hhas, ↓reduceDIte, ↓reduceIte, unliftPFilter_liftPFilter]
  right_inv G := by
    classical
    by_cases hbot : (⊥ : WithBotTop L) ∈ G
    · simp only [hbot, ↓reduceIte]
      exact SetLike.ext fun _ ↦ ⟨fun _ ↦ G.mem_of_le bot_le hbot, fun _ ↦ trivial⟩
    · by_cases hhas : ∃ x : L, (x : WithBotTop L) ∈ G
      · simp only [hbot, hhas, ↓reduceDIte, ↓reduceIte]
        exact liftPFilter_unliftPFilter G hbot hhas
      · simp only [hbot, hhas, ↓reduceDIte, ↓reduceIte]
        refine SetLike.ext fun z ↦ ?_
        rw [Order.PFilter.mem_principal, top_le_iff]
        rcases eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨x, rfl⟩
        · simp [hbot]
        · obtain ⟨w, hw⟩ := G.nonempty; exact iff_of_true rfl (G.mem_of_le le_top hw)
        · have hx : (x : WithBotTop L) ∉ G := fun hx ↦ hhas ⟨x, hx⟩; simp [hx]

variable (L) in
/-- `WithBotTop.pfilterEquiv` maps `none` to the improper filter `⊤`. -/
@[simp, grind =]
lemma pfilterEquiv_none [SemilatticeInf L] :
    pfilterEquiv L none = ⊤ := rfl

variable (L) in
/-- `WithBotTop.pfilterEquiv` maps `some none` to the principal filter `{⊤}`. -/
@[simp, grind =]
lemma pfilterEquiv_some_none [SemilatticeInf L] :
    pfilterEquiv L (some none) = Order.PFilter.principal ⊤ := rfl

variable (L) in
/-- `WithBotTop.pfilterEquiv` maps `some (some F)` to `WithBotTop.liftPFilter F`. -/
@[simp, grind =]
lemma pfilterEquiv_some_some [SemilatticeInf L] (F : Order.PFilter L) :
    pfilterEquiv L (some (some F)) = liftPFilter F := rfl

variable (L) in
/-- `(WithBotTop.pfilterEquiv L).symm` maps `⊤` to `none`. -/
@[simp, grind =]
lemma pfilterEquiv_symm_top [SemilatticeInf L] :
    (pfilterEquiv L).symm ⊤ = none := (pfilterEquiv L).symm_apply_apply none

variable (L) in
/-- `(WithBotTop.pfilterEquiv L).symm` maps `Order.PFilter.principal ⊤` to `some none`. -/
@[simp, grind =]
lemma pfilterEquiv_symm_principal_top [SemilatticeInf L] :
    (pfilterEquiv L).symm (Order.PFilter.principal ⊤) = some none :=
  (pfilterEquiv L).symm_apply_apply (some none)

variable (L) in
/-- `(WithBotTop.pfilterEquiv L).symm` maps `WithBotTop.liftPFilter F` to `some (some F)`. -/
@[simp, grind =]
lemma pfilterEquiv_symm_liftPFilter [SemilatticeInf L] (F : Order.PFilter L) :
    (pfilterEquiv L).symm (liftPFilter F) = some (some F) :=
  (pfilterEquiv L).symm_apply_apply (some (some F))

variable (L) in
/-- Canonical bijection between ideals of `WithBotTop L` and `Option (Option (Order.Ideal L))`. -/
noncomputable def idealEquiv [SemilatticeSup L] :
    Option (Option (Order.Ideal L)) ≃ Order.Ideal (WithBotTop L) :=
  (Equiv.optionCongr (Equiv.optionCongr
    (Order.PFilter.dualIdealOrderIso L).symm.toEquiv)).trans <|
    (pfilterEquiv Lᵒᵈ).trans <|
      (Order.PFilter.mapOrderIso (dualOrderIso (L := L)).symm).toEquiv.trans
        (Order.PFilter.dualIdealOrderIso (WithBotTop L)).toEquiv

variable (L) in
/-- Definitional unfolding of `WithBotTop.idealEquiv` via duality and
`WithBotTop.pfilterEquiv`. -/
lemma idealEquiv_def [SemilatticeSup L] :
    idealEquiv L =
      ((Equiv.optionCongr (Equiv.optionCongr
        (Order.PFilter.dualIdealOrderIso L).symm.toEquiv)).trans <|
        (pfilterEquiv Lᵒᵈ).trans <|
          (Order.PFilter.mapOrderIso (dualOrderIso (L := L)).symm).toEquiv.trans
            (Order.PFilter.dualIdealOrderIso (WithBotTop L)).toEquiv) := rfl

variable (L) in
/-- Forward evaluation of `WithBotTop.idealEquiv`. -/
@[simp, grind =]
lemma idealEquiv_apply [SemilatticeSup L]
    (o : Option (Option (Order.Ideal L))) :
    idealEquiv L o = Order.PFilter.dualIdealOrderIso (WithBotTop L)
      (Order.PFilter.mapOrderIso (dualOrderIso (L := L)).symm (pfilterEquiv Lᵒᵈ
        (Equiv.optionCongr (Equiv.optionCongr
          (Order.PFilter.dualIdealOrderIso L).symm.toEquiv) o))) := rfl

variable (L) in
/-- Inverse evaluation of `WithBotTop.idealEquiv`. -/
@[simp, grind =]
lemma idealEquiv_symm_apply [SemilatticeSup L]
    (J : Order.Ideal (WithBotTop L)) :
    (idealEquiv L).symm J =
      (Equiv.optionCongr (Equiv.optionCongr
        (Order.PFilter.dualIdealOrderIso L).symm.toEquiv)).symm
        ((pfilterEquiv Lᵒᵈ).symm ((Order.PFilter.mapOrderIso (dualOrderIso (L := L)).symm).symm
          ((Order.PFilter.dualIdealOrderIso (WithBotTop L)).symm J))) := rfl

end WithBotTop

/-- For any meet-semilattice `L`, `#(Order.PFilter (WithBotTop L)) = #(Order.PFilter L) + 2`. -/
theorem Cardinal.mk_pfilter_withBotTop (L : Type*) [SemilatticeInf L] :
    #(Order.PFilter (WithBotTop L)) = #(Order.PFilter L) + 2 := by
  rw [← Cardinal.mk_congr (WithBotTop.pfilterEquiv L), Cardinal.mk_option, Cardinal.mk_option,
    add_assoc, one_add_one_eq_two]

/-- For any join-semilattice `L`, `#(Order.Ideal (WithBotTop L)) = #(Order.Ideal L) + 2`. -/
theorem Cardinal.mk_ideal_withBotTop (L : Type*) [SemilatticeSup L] :
    #(Order.Ideal (WithBotTop L)) = #(Order.Ideal L) + 2 := by
  rw [← Cardinal.mk_congr (WithBotTop.idealEquiv L), Cardinal.mk_option, Cardinal.mk_option,
    add_assoc, one_add_one_eq_two]

end WithBotTopSemilattice

section WithBotTopLattice

open Set Order OrderDual Cardinal

namespace WithBotTop

variable {L : Type*} [Lattice L]

/-- In `WithBotTop L`, the bottom element `⊥` is meet-irreducible: `x ⊓ y = ⊥ ↔ x = ⊥ ∨ y = ⊥`. -/
@[grind =]
theorem inf_eq_bot_iff (x y : WithBotTop L) : x ⊓ y = ⊥ ↔ x = ⊥ ∨ y = ⊥ := by
  rcases eq_bot_or_eq_top_or_exists_coe x with rfl | rfl | ⟨a, rfl⟩ <;>
    rcases eq_bot_or_eq_top_or_exists_coe y with rfl | rfl | ⟨b, rfl⟩ <;>
    simp [← coe_inf]

/-- In `WithBotTop L`, the top element `⊤` is join-irreducible: `x ⊔ y = ⊤ ↔ x = ⊤ ∨ y = ⊤`. -/
@[grind =]
theorem sup_eq_top_iff (x y : WithBotTop L) : x ⊔ y = ⊤ ↔ x = ⊤ ∨ y = ⊤ := by
  rcases eq_bot_or_eq_top_or_exists_coe x with rfl | rfl | ⟨a, rfl⟩ <;>
    rcases eq_bot_or_eq_top_or_exists_coe y with rfl | rfl | ⟨b, rfl⟩ <;>
    simp [← coe_sup]

/-- Binary relation on `WithBotTop L` lifting a lattice congruence `c : LatticeCon L` with
singleton classes `{⊥}` and `{⊤}`. -/
def liftConRel (c : LatticeCon L) : WithBotTop L → WithBotTop L → Prop
  | none, none => True
  | some none, some none => True
  | some (some x), some (some y) => c x y
  | _, _ => False

/-- Lifting a lattice congruence `c : LatticeCon L` to a $01$-congruence on `WithBotTop L`. -/
def liftCon (c : LatticeCon L) : LatticeCon (WithBotTop L) where
  r := liftConRel c
  iseqv :=
    { refl := by rintro (_ | _ | x); exacts [trivial, trivial, c.refl x]
      symm := by rintro (_ | _ | x) (_ | _ | y) h; all_goals first | exact h | exact c.symm h
      trans := by
        rintro (_ | _ | x) (_ | _ | y) (_ | _ | z) h₁ h₂
        all_goals
          first | exact False.elim h₁ | exact False.elim h₂ | exact trivial | exact c.trans h₁ h₂ }
  inf := by
    rintro (_ | _ | w) (_ | _ | x) (_ | _ | y) (_ | _ | z) h₁ h₂
    all_goals first | exact False.elim h₁ | exact False.elim h₂ | exact trivial |
      (first | exact h₂ | exact h₁ | exact c.inf h₁ h₂)
  sup := by
    rintro (_ | _ | w) (_ | _ | x) (_ | _ | y) (_ | _ | z) h₁ h₂
    all_goals first | exact False.elim h₁ | exact False.elim h₂ | exact trivial |
      (first | exact h₂ | exact h₁ | exact c.sup h₁ h₂)

/-- Underlying relation of `WithBotTop.liftCon` as `WithBotTop.liftConRel`. -/
lemma liftCon_def (c : LatticeCon L) : (liftCon c).r = liftConRel c := rfl

/-- `WithBotTop.liftCon c` agrees with `c` on interior elements of `L`. -/
@[simp, grind =]
lemma liftCon_coe_coe (c : LatticeCon L) (x y : L) :
    liftCon c (x : WithBotTop L) y ↔ c x y := Iff.rfl

/-- `WithBotTop.liftCon c` relates `⊥` only to `⊥`. -/
@[simp, grind =]
lemma liftCon_bot_iff (c : LatticeCon L) (z : WithBotTop L) :
    liftCon c ⊥ z ↔ z = ⊥ := by
  rcases z with _ | _ | x
  exacts [iff_of_true trivial rfl, iff_of_false id WithBot.coe_ne_bot,
    iff_of_false id WithBot.coe_ne_bot]

/-- `WithBotTop.liftCon c` relates `⊤` only to `⊤`. -/
@[simp, grind =]
lemma liftCon_top_iff (c : LatticeCon L) (z : WithBotTop L) :
    liftCon c ⊤ z ↔ z = ⊤ := by
  rcases z with _ | _ | x
  exacts [iff_of_false id WithBot.bot_ne_coe, iff_of_true trivial rfl,
    iff_of_false id (coe_ne_top x)]

/-- Every lifted congruence `WithBotTop.liftCon c` is a $01$-congruence on `WithBotTop L`. -/
theorem isZeroOneCon_liftCon (c : LatticeCon L) : (liftCon c).IsZeroOneCon :=
  ⟨fun _ h ↦ (liftCon_bot_iff c _).mp h, fun _ h ↦ (liftCon_top_iff c _).mp h⟩

variable (L) in
/-- The congruence `θ_L = WithBotTop.liftCon ⊤` on `WithBotTop L` collapsing the middle lattice `L`
to a single class while preserving `{⊥}` and `{⊤}` as singletons. -/
def collapseMiddleCon : LatticeCon (WithBotTop L) :=
  liftCon (⊤ : LatticeCon L)

variable (L) in
/-- Definitional equality identifying `WithBotTop.collapseMiddleCon L` with
`WithBotTop.liftCon ⊤`. -/
lemma collapseMiddleCon_def :
    collapseMiddleCon L = liftCon (⊤ : LatticeCon L) := rfl

/-- `WithBotTop.collapseMiddleCon L` relates every pair of interior elements of `L`. -/
@[simp]
lemma collapseMiddleCon_coe_coe (x y : L) :
    collapseMiddleCon L (x : WithBotTop L) y := trivial

/-- `WithBotTop.collapseMiddleCon L` relates `⊥` only to `⊥`. -/
@[simp, grind =]
lemma collapseMiddleCon_bot_iff (z : WithBotTop L) :
    collapseMiddleCon L ⊥ z ↔ z = ⊥ := liftCon_bot_iff ⊤ z

/-- `WithBotTop.collapseMiddleCon L` relates `⊤` only to `⊤`. -/
@[simp, grind =]
lemma collapseMiddleCon_top_iff (z : WithBotTop L) :
    collapseMiddleCon L ⊤ z ↔ z = ⊤ := liftCon_top_iff ⊤ z

variable (L) in
/-- The middle-collapsing congruence `WithBotTop.collapseMiddleCon L` is a $01$-congruence. -/
theorem isZeroOneCon_collapseMiddleCon :
    (collapseMiddleCon L).IsZeroOneCon := isZeroOneCon_liftCon ⊤

/-- Restricting a lattice congruence on `WithBotTop L` along `WithBotTop.coe` to `L`. -/
def restrictCon (θ : LatticeCon (WithBotTop L)) : LatticeCon L where
  r x y := θ (x : WithBotTop L) y
  iseqv := ⟨fun x ↦ θ.refl (x : WithBotTop L), fun h ↦ θ.symm h, fun h₁ h₂ ↦ θ.trans h₁ h₂⟩
  inf h₁ h₂ := θ.inf h₁ h₂
  sup h₁ h₂ := θ.sup h₁ h₂

/-- Underlying relation of `WithBotTop.restrictCon` along interior coercion. -/
lemma restrictCon_def (θ : LatticeCon (WithBotTop L)) :
    (restrictCon θ).r = fun (x y : L) ↦ θ (x : WithBotTop L) y := rfl

/-- Relational characterization of `WithBotTop.restrictCon`. -/
@[simp, grind =]
lemma restrictCon_rel (θ : LatticeCon (WithBotTop L)) (x y : L) :
    restrictCon θ x y ↔ θ (x : WithBotTop L) y := Iff.rfl

/-- Restricting `WithBotTop.liftCon c` along `WithBotTop.coe` recovers `c`. -/
@[simp, grind =]
theorem restrictCon_liftCon (c : LatticeCon L) : restrictCon (liftCon c) = c := by
  ext x y; rfl

/-- Every $01$-congruence on `WithBotTop L` is the lift of its restriction to `L`. -/
theorem liftCon_restrictCon {θ : LatticeCon (WithBotTop L)} (hθ : θ.IsZeroOneCon) :
    liftCon (restrictCon θ) = θ := by
  ext z w
  rcases z with _ | _ | x <;> rcases w with _ | _ | y
  exacts [iff_of_true trivial (θ.refl ⊥),
    iff_of_false id fun h ↦ bot_ne_top (hθ.1 ⊤ h).symm,
    iff_of_false id fun h ↦ coe_ne_bot y (hθ.1 (y : WithBotTop L) h),
    iff_of_false id fun h ↦ bot_ne_top (hθ.1 ⊤ (θ.symm h)).symm,
    iff_of_true trivial (θ.refl ⊤),
    iff_of_false id fun h ↦ coe_ne_top y (hθ.2 (y : WithBotTop L) h),
    iff_of_false id fun h ↦ coe_ne_bot x (hθ.1 (x : WithBotTop L) (θ.symm h)),
    iff_of_false id fun h ↦ coe_ne_top x (hθ.2 (x : WithBotTop L) (θ.symm h)), Iff.rfl]

variable (L) in
/-- Canonical order isomorphism $\mathrm{Con}(L) \simeq_o \mathrm{Con}_{01}(L_{01})$ between
lattice congruences of `L` and $01$-congruences of `WithBotTop L`. -/
def conZeroOneOrderIso : LatticeCon L ≃o {c : LatticeCon (WithBotTop L) // c.IsZeroOneCon} where
  toFun c := ⟨liftCon c, isZeroOneCon_liftCon c⟩
  invFun θ := restrictCon θ.val
  left_inv := restrictCon_liftCon
  right_inv θ := Subtype.ext (liftCon_restrictCon θ.property)
  map_rel_iff' {c₁ c₂} := by
    refine ⟨fun h x y hxy ↦ @h (x : WithBotTop L) y hxy, fun h z w hzw ↦ ?_⟩
    rcases z with _ | _ | x <;> rcases w with _ | _ | y
    all_goals try cases hzw
    exacts [trivial, trivial, h hzw]

/-- Forward evaluation of `WithBotTop.conZeroOneOrderIso` as a congruence on `WithBotTop L`. -/
@[simp, grind =]
lemma conZeroOneOrderIso_apply_coe (c : LatticeCon L) :
    (conZeroOneOrderIso L c : LatticeCon (WithBotTop L)) = liftCon c := rfl

/-- Inverse evaluation of `WithBotTop.conZeroOneOrderIso`. -/
@[simp, grind =]
lemma conZeroOneOrderIso_symm_apply (θ : {c : LatticeCon (WithBotTop L) // c.IsZeroOneCon}) :
    (conZeroOneOrderIso L).symm θ = restrictCon θ.val := rfl

/-- Non-vacuity witness: on `WithBotTop Bool`, the middle-collapsing congruence
`WithBotTop.collapseMiddleCon Bool` is a nontrivial $01$-congruence distinct from `⊥` and `⊤`. -/
theorem exists_nontrivial_collapseMiddleCon :
    ∃ (L : Type) (_ : Lattice L) (_ : Nontrivial L),
      Nontrivial (WithBotTop L) ∧
        (collapseMiddleCon L).IsZeroOneCon ∧
        collapseMiddleCon L ≠ ⊥ ∧
        collapseMiddleCon L ≠ ⊤ := by
  refine ⟨Bool, inferInstance, inferInstance, ⟨⟨⊥, ⊤, bot_ne_top⟩⟩,
    isZeroOneCon_collapseMiddleCon Bool, ?_, ?_⟩
  · intro h
    have hrel : collapseMiddleCon Bool (false : WithBotTop Bool) true :=
      collapseMiddleCon_coe_coe false true
    rw [h, LatticeCon.bot_apply] at hrel
    exact Bool.false_ne_true (coe_inj.mp hrel)
  · intro h
    have hrel : collapseMiddleCon Bool ⊥ ⊤ := by rw [h]; trivial
    exact bot_ne_top ((collapseMiddleCon_bot_iff ⊤).mp hrel).symm

end WithBotTop

/-- For any lattice `L`, the number of $01$-congruences of `WithBotTop L` equals
`#(LatticeCon L)`. -/
theorem Cardinal.mk_conZeroOne_withBotTop (L : Type*) [Lattice L] :
    #{c : LatticeCon (WithBotTop L) // c.IsZeroOneCon} = #(LatticeCon L) :=
  Cardinal.mk_congr (WithBotTop.conZeroOneOrderIso L).symm.toEquiv

end WithBotTopLattice
