module

public import PaperLib.Order.Lattice.FilterIdeal

/-!
# Glued Ordinal Sums of Posets and Bounded Orders

This module formalizes the glued ordinal sum $L \oplus M$ (`OrdinalSum L M`) of a poset `L` with a
top element and a poset `M` with a bottom element, obtained by stacking `M` above `L` while
identifying `⊤ ∈ L` with `⊥ ∈ M`. We establish its subset-collapse quotient setoid, summand order
embeddings, partial order and bounded order instances, order-duality isomorphism
$(L \oplus M)^{\mathrm{op}} \simeq_o M^{\mathrm{op}} \oplus L^{\mathrm{op}}$, the canonical
one-point top extension isomorphism `WithTop α ≃o OrdinalSum α Bool`
($\alpha^\top \simeq_o \alpha \oplus \mathcal{L}_2$), underlying set bijections and cardinal
identity `#(OrdinalSum L M) + 1 = #L + #M`, and the associativity order isomorphism
`OrdinalSum.assoc`.

## Main declarations

- `OrdinalSum`, `OrdinalSum.glueSetoid`, `OrdinalSum.glueSetoid_eq_collapseSubset`,
  `OrdinalSum.inl`, `OrdinalSum.inr`, `OrdinalSum.inlOrderEmbedding`,
  `OrdinalSum.inrOrderEmbedding`: the glued ordinal sum $L \oplus M$, its subset-collapse setoid,
  and canonical summand order embeddings.
- `OrdinalSum.instPartialOrder`, `OrdinalSum.instOrderBot`, `OrdinalSum.instOrderTop`,
  `OrdinalSum.instBoundedOrder`, `OrdinalSum.dualOrderIso`, `OrdinalSum.withTopOrderIsoBool`,
  `OrdinalSum.assoc`: partial order, boundedness, duality
  $(L \oplus M)^{\mathrm{op}} \simeq_o M^{\mathrm{op}} \oplus L^{\mathrm{op}}$, one-point top
  extension $\alpha^\top \simeq_o \alpha \oplus \mathcal{L}_2$, and associativity
  $(L \oplus M) \oplus N \simeq_o L \oplus (M \oplus N)$.
- `OrdinalSum.equivSum`, `OrdinalSum.sumUnitEquiv`, `Cardinal.mk_ordinalSum_add_one`: disjoint
  carrier decompositions and the cardinal identity `#(OrdinalSum L M) + 1 = #L + #M`.
-/

@[expose] public section

section OrdinalSumPartialOrder

open Set Order OrderDual Cardinal

namespace OrdinalSum

variable {L M : Type*} [PartialOrder L] [OrderTop L] [PartialOrder M] [OrderBot M]

/-- Preorder relation on `L ⊕ M` placing every element of `L` below every element of `M` and
identifying `Sum.inl ⊤` with `Sum.inr ⊥`. -/
def PreLe : L ⊕ M → L ⊕ M → Prop
  | Sum.inl a, Sum.inl b => a ≤ b
  | Sum.inr c, Sum.inr d => c ≤ d
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr c, Sum.inl b => c = ⊥ ∧ b = ⊤

/-- On two elements from `L`, `OrdinalSum.PreLe` agrees with `≤` in `L`. -/
@[simp, grind =]
lemma preLe_inl_inl (a b : L) : PreLe (Sum.inl a : L ⊕ M) (Sum.inl b) ↔ a ≤ b := Iff.rfl

/-- On two elements from `M`, `OrdinalSum.PreLe` agrees with `≤` in `M`. -/
@[simp, grind =]
lemma preLe_inr_inr (c d : M) : PreLe (Sum.inr c : L ⊕ M) (Sum.inr d) ↔ c ≤ d := Iff.rfl

/-- Every element of `L` precedes every element of `M` under `OrdinalSum.PreLe`. -/
@[simp]
lemma preLe_inl_inr (a : L) (d : M) : PreLe (Sum.inl a : L ⊕ M) (Sum.inr d) := trivial

/-- An element `c : M` precedes `b : L` under `OrdinalSum.PreLe` iff `c = ⊥` and `b = ⊤`. -/
@[simp, grind =]
lemma preLe_inr_inl (c : M) (b : L) :
    PreLe (Sum.inr c : L ⊕ M) (Sum.inl b) ↔ c = ⊥ ∧ b = ⊤ := Iff.rfl

/-- Reflexivity of `OrdinalSum.PreLe`. -/
lemma preLe_refl (x : L ⊕ M) : PreLe x x := by
  rcases x with a | c <;> exact le_rfl

/-- Transitivity of `OrdinalSum.PreLe`. -/
lemma preLe_trans {x y z : L ⊕ M} (hxy : PreLe x y) (hyz : PreLe y z) : PreLe x z := by
  rcases x with a | c <;> rcases y with b | d <;> rcases z with e | f
  exacts [le_trans hxy hyz, trivial, hyz.2.symm ▸ le_top, trivial,
    ⟨hxy.1, top_le_iff.mp (hxy.2 ▸ hyz)⟩, hxy.1 ▸ bot_le,
    ⟨le_bot_iff.mp (hyz.1 ▸ hxy), hyz.2⟩, le_trans hxy hyz]

/-- The glueing equivalence relation on `L ⊕ M` identifying `Sum.inl ⊤` with `Sum.inr ⊥`. -/
def GlueRel : L ⊕ M → L ⊕ M → Prop
  | Sum.inl a, Sum.inl b => a = b
  | Sum.inr c, Sum.inr d => c = d
  | Sum.inl a, Sum.inr d => a = ⊤ ∧ d = ⊥
  | Sum.inr c, Sum.inl b => c = ⊥ ∧ b = ⊤

/-- On two elements from `L`, `OrdinalSum.GlueRel` coincides with equality. -/
@[simp, grind =]
lemma glueRel_inl_inl (a b : L) : GlueRel (Sum.inl a : L ⊕ M) (Sum.inl b) ↔ a = b := Iff.rfl

/-- On two elements from `M`, `OrdinalSum.GlueRel` coincides with equality. -/
@[simp, grind =]
lemma glueRel_inr_inr (c d : M) : GlueRel (Sum.inr c : L ⊕ M) (Sum.inr d) ↔ c = d := Iff.rfl

/-- `Sum.inl a` and `Sum.inr d` are related by `OrdinalSum.GlueRel` iff `a = ⊤` and `d = ⊥`. -/
@[simp, grind =]
lemma glueRel_inl_inr (a : L) (d : M) :
    GlueRel (Sum.inl a : L ⊕ M) (Sum.inr d) ↔ a = ⊤ ∧ d = ⊥ := Iff.rfl

/-- `Sum.inr c` and `Sum.inl b` are related by `OrdinalSum.GlueRel` iff `c = ⊥` and `b = ⊤`. -/
@[simp, grind =]
lemma glueRel_inr_inl (c : M) (b : L) :
    GlueRel (Sum.inr c : L ⊕ M) (Sum.inl b) ↔ c = ⊥ ∧ b = ⊤ := Iff.rfl

/-- `OrdinalSum.GlueRel` is the antisymmetrization of `OrdinalSum.PreLe`. -/
lemma glueRel_iff_preLe_and_preLe {x y : L ⊕ M} : GlueRel x y ↔ PreLe x y ∧ PreLe y x := by
  rcases x with a | c <;> rcases y with b | d
  exacts [le_antisymm_iff, ⟨fun h ↦ ⟨trivial, h.2, h.1⟩, fun h ↦ ⟨h.2.2, h.2.1⟩⟩,
    ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩, le_antisymm_iff]

variable (L M) in
/-- Setoid on `L ⊕ M` collapsing only `Sum.inl ⊤` and `Sum.inr ⊥`. -/
def glueSetoid : Setoid (L ⊕ M) where
  r := GlueRel
  iseqv :=
    { refl := fun x ↦ glueRel_iff_preLe_and_preLe.mpr ⟨preLe_refl x, preLe_refl x⟩
      symm := fun h ↦ by rw [glueRel_iff_preLe_and_preLe] at h ⊢; exact ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ by
        rw [glueRel_iff_preLe_and_preLe] at h₁ h₂ ⊢
        exact ⟨preLe_trans h₁.1 h₂.1, preLe_trans h₂.2 h₁.2⟩ }

/-- Relational characterization of `OrdinalSum.glueSetoid L M` via `OrdinalSum.GlueRel`. -/
@[simp, grind =]
lemma glueSetoid_rel (x y : L ⊕ M) : glueSetoid L M x y ↔ GlueRel x y := Iff.rfl

/-- `OrdinalSum.glueSetoid L M` coincides with `Setoid.collapseSubset {Sum.inl ⊤, Sum.inr ⊥}`. -/
theorem glueSetoid_eq_collapseSubset :
    glueSetoid L M = Setoid.collapseSubset ({Sum.inl ⊤, Sum.inr ⊥} : Set (L ⊕ M)) := by
  ext x y
  rcases x with a | c <;> rcases y with b | d <;>
    simp only [glueSetoid_rel, GlueRel, Setoid.collapseSubset_rel, mem_insert_iff,
      mem_singleton_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or]
  · exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨ha, hb⟩ ↦ ha.trans hb.symm⟩
  · exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨hc, hd⟩ ↦ hc.trans hd.symm⟩

end OrdinalSum

/-- The glued ordinal sum $L \oplus M$ of a bounded-above poset `L` and a bounded-below poset `M`,
obtained as the quotient of `L ⊕ M` identifying `Sum.inl ⊤` with `Sum.inr ⊥`. -/
def OrdinalSum (L M : Type*) [PartialOrder L] [OrderTop L] [PartialOrder M] [OrderBot M] :
    Type _ := Quotient (OrdinalSum.glueSetoid L M)

namespace OrdinalSum

variable {L M : Type*} [PartialOrder L] [OrderTop L] [PartialOrder M] [OrderBot M]

/-- Canonical embedding of the lower summand `L` into `OrdinalSum L M`. -/
def inl (a : L) : OrdinalSum L M := Quotient.mk (glueSetoid L M) (Sum.inl a)

/-- Canonical embedding of the upper summand `M` into `OrdinalSum L M`. -/
def inr (b : M) : OrdinalSum L M := Quotient.mk (glueSetoid L M) (Sum.inr b)

/-- In `OrdinalSum L M`, the top of `L` is identified with the bottom of `M`. -/
@[simp, grind =]
theorem inl_top_eq_inr_bot : (inl ⊤ : OrdinalSum L M) = inr ⊥ :=
  Quotient.sound ⟨rfl, rfl⟩

/-- The lower summand embedding `OrdinalSum.inl` is injective. -/
theorem inl_injective : Function.Injective (inl (L := L) (M := M)) :=
  fun _ _ h ↦ Quotient.exact h

/-- The upper summand embedding `OrdinalSum.inr` is injective. -/
theorem inr_injective : Function.Injective (inr (L := L) (M := M)) :=
  fun _ _ h ↦ Quotient.exact h

/-- Injectivity equivalence for `OrdinalSum.inl`. -/
@[simp, grind =]
lemma inl_inj {a₁ a₂ : L} : (inl a₁ : OrdinalSum L M) = inl a₂ ↔ a₁ = a₂ :=
  inl_injective.eq_iff

/-- Injectivity equivalence for `OrdinalSum.inr`. -/
@[simp, grind =]
lemma inr_inj {b₁ b₂ : M} : (inr b₁ : OrdinalSum L M) = inr b₂ ↔ b₁ = b₂ :=
  inr_injective.eq_iff

/-- `OrdinalSum.inl a = OrdinalSum.inr b` iff `a = ⊤` and `b = ⊥`. -/
@[simp, grind =]
lemma inl_eq_inr_iff {a : L} {b : M} :
    (inl a : OrdinalSum L M) = inr b ↔ a = ⊤ ∧ b = ⊥ :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- `OrdinalSum.inr b = OrdinalSum.inl a` iff `b = ⊥` and `a = ⊤`. -/
@[simp, grind =]
lemma inr_eq_inl_iff {a : L} {b : M} :
    (inr b : OrdinalSum L M) = inl a ↔ b = ⊥ ∧ a = ⊤ :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- `OrdinalSum L M` is nontrivial whenever the lower summand `L` is nontrivial. -/
instance instNontrivialLeft [Nontrivial L] : Nontrivial (OrdinalSum L M) :=
  inl_injective.nontrivial

/-- `OrdinalSum L M` is nontrivial whenever the upper summand `M` is nontrivial. -/
instance instNontrivialRight [Nontrivial M] : Nontrivial (OrdinalSum L M) :=
  inr_injective.nontrivial

/-- Every element of `OrdinalSum L M` lies in the image of `inl` or `inr`. -/
theorem eq_inl_or_eq_inr (z : OrdinalSum L M) : (∃ a : L, z = inl a) ∨ (∃ b : M, z = inr b) := by
  induction z using Quotient.ind with
  | _ x => rcases x with a | b; exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩]

/-- Every element of `OrdinalSum L M` is either `inl a` with `a ≠ ⊤` or `inr b`. -/
theorem eq_inl_ne_top_or_eq_inr (z : OrdinalSum L M) :
    (∃ a : L, a ≠ ⊤ ∧ z = inl a) ∨ (∃ b : M, z = inr b) := by
  rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : a = ⊤
    · subst ha; exact Or.inr ⟨⊥, inl_top_eq_inr_bot⟩
    · exact Or.inl ⟨a, ha, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

/-- Partial order on `OrdinalSum L M` induced by `OrdinalSum.PreLe`. -/
instance instPartialOrder : PartialOrder (OrdinalSum L M) where
  le := Quotient.lift₂ PreLe fun _ _ _ _ hx hy ↦
    propext
      ⟨fun h ↦ preLe_trans (glueRel_iff_preLe_and_preLe.mp hx).2
        (preLe_trans h (glueRel_iff_preLe_and_preLe.mp hy).1),
       fun h ↦ preLe_trans (glueRel_iff_preLe_and_preLe.mp hx).1
        (preLe_trans h (glueRel_iff_preLe_and_preLe.mp hy).2)⟩
  le_refl z := Quotient.inductionOn z preLe_refl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ ↦ preLe_trans
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h₁ h₂ ↦
    Quotient.sound (glueRel_iff_preLe_and_preLe.mpr ⟨h₁, h₂⟩)

/-- Order comparison of two lower-summand elements in `OrdinalSum L M`. -/
@[simp, grind =]
lemma inl_le_inl {a₁ a₂ : L} : (inl a₁ : OrdinalSum L M) ≤ inl a₂ ↔ a₁ ≤ a₂ := Iff.rfl

/-- Order comparison of two upper-summand elements in `OrdinalSum L M`. -/
@[simp, grind =]
lemma inr_le_inr {b₁ b₂ : M} : (inr b₁ : OrdinalSum L M) ≤ inr b₂ ↔ b₁ ≤ b₂ := Iff.rfl

/-- Every lower-summand element lies below every upper-summand element in `OrdinalSum L M`. -/
@[simp]
lemma inl_le_inr (a : L) (b : M) : (inl a : OrdinalSum L M) ≤ inr b := trivial

/-- An upper-summand element `inr b` lies below `inl a` iff `b = ⊥` and `a = ⊤`. -/
@[simp, grind =]
lemma inr_le_inl_iff {a : L} {b : M} :
    (inr b : OrdinalSum L M) ≤ inl a ↔ b = ⊥ ∧ a = ⊤ := Iff.rfl

/-- Canonical order embedding of `L` into `OrdinalSum L M`. -/
def inlOrderEmbedding : L ↪o OrdinalSum L M := ⟨⟨inl, inl_injective⟩, inl_le_inl⟩

/-- Evaluation of `OrdinalSum.inlOrderEmbedding` agrees with `OrdinalSum.inl`. -/
@[simp, grind =]
lemma inlOrderEmbedding_apply (a : L) : (inlOrderEmbedding a : OrdinalSum L M) = inl a := rfl

/-- Canonical order embedding of `M` into `OrdinalSum L M`. -/
def inrOrderEmbedding : M ↪o OrdinalSum L M := ⟨⟨inr, inr_injective⟩, inr_le_inr⟩

/-- Evaluation of `OrdinalSum.inrOrderEmbedding` agrees with `OrdinalSum.inr`. -/
@[simp, grind =]
lemma inrOrderEmbedding_apply (b : M) : (inrOrderEmbedding b : OrdinalSum L M) = inr b := rfl

/-- Bottom element of `OrdinalSum L M` when `L` has a bottom element. -/
instance instOrderBot [OrderBot L] : OrderBot (OrdinalSum L M) where
  bot := inl ⊥
  bot_le z := by
    rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [inl_le_inl.mpr bot_le, inl_le_inr ⊥ b]

/-- The bottom element of `OrdinalSum L M` is `OrdinalSum.inl ⊥`. -/
@[simp]
lemma bot_eq_inl [OrderBot L] : (⊥ : OrdinalSum L M) = inl ⊥ := rfl

/-- Top element of `OrdinalSum L M` when `M` has a top element. -/
instance instOrderTop [OrderTop M] : OrderTop (OrdinalSum L M) where
  top := inr ⊤
  le_top z := by
    rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [inl_le_inr a ⊤, inr_le_inr.mpr le_top]

/-- The top element of `OrdinalSum L M` is `OrdinalSum.inr ⊤`. -/
@[simp]
lemma top_eq_inr [OrderTop M] : (⊤ : OrdinalSum L M) = inr ⊤ := rfl

/-- Bounded order on `OrdinalSum L M` when both `L` and `M` are bounded. -/
instance instBoundedOrder [OrderBot L] [OrderTop M] : BoundedOrder (OrdinalSum L M) where
  __ := instOrderBot
  __ := instOrderTop

/-- Non-vacuity witness: on nontrivial bounded posets (`Bool`), `OrdinalSum Bool Bool` has strict
chain steps `inl ⊥ < inl ⊤` and `inr ⊥ < inr ⊤` glued at `inl ⊤ = inr ⊥`. -/
theorem exists_nontrivial_lt_chain :
    ∃ (L M : Type) (_ : PartialOrder L) (_ : BoundedOrder L) (_ : Nontrivial L)
      (_ : PartialOrder M) (_ : BoundedOrder M) (_ : Nontrivial M),
      (inl (⊥ : L) : OrdinalSum L M) < inl ⊤ ∧ (inr (⊥ : M) : OrdinalSum L M) < inr ⊤ :=
  ⟨Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inlOrderEmbedding.lt_iff_lt.mpr Bool.false_lt_true,
    inrOrderEmbedding.lt_iff_lt.mpr Bool.false_lt_true⟩

/-- Auxiliary forward map for `OrdinalSum.dualOrderIso`. -/
def dualToFun (z : OrdinalSum L M) : OrdinalSum Mᵒᵈ Lᵒᵈ :=
  Quotient.liftOn z
    (fun x ↦ match x with | Sum.inl a => inr (toDual a) | Sum.inr b => inl (toDual b))
    (by
      rintro (a | c) (b | d) h
      exacts [congr_arg (inr ∘ toDual) h,
        inr_eq_inl_iff.mpr ⟨congr_arg toDual h.1, congr_arg toDual h.2⟩,
        inl_eq_inr_iff.mpr ⟨congr_arg toDual h.1, congr_arg toDual h.2⟩,
        congr_arg (inl ∘ toDual) h])

/-- `OrdinalSum.dualToFun` sends `inl a` to `inr (toDual a)`. -/
@[simp, grind =]
lemma dualToFun_inl (a : L) : dualToFun (inl a : OrdinalSum L M) = inr (toDual a) := rfl

/-- `OrdinalSum.dualToFun` sends `inr b` to `inl (toDual b)`. -/
@[simp, grind =]
lemma dualToFun_inr (b : M) : dualToFun (inr b : OrdinalSum L M) = inl (toDual b) := rfl

/-- Auxiliary inverse map for `OrdinalSum.dualOrderIso`. -/
def dualInvFun (w : OrdinalSum Mᵒᵈ Lᵒᵈ) : OrdinalSum L M :=
  Quotient.liftOn w
    (fun y ↦ match y with | Sum.inl b => inr (ofDual b) | Sum.inr a => inl (ofDual a))
    (by
      rintro (b₁ | a₁) (b₂ | a₂) h
      exacts [congr_arg (inr ∘ ofDual) h,
        inr_eq_inl_iff.mpr ⟨congr_arg ofDual h.1, congr_arg ofDual h.2⟩,
        inl_eq_inr_iff.mpr ⟨congr_arg ofDual h.1, congr_arg ofDual h.2⟩,
        congr_arg (inl ∘ ofDual) h])

/-- `OrdinalSum.dualInvFun` sends `inl b` to `inr (ofDual b)`. -/
@[simp, grind =]
lemma dualInvFun_inl (b : Mᵒᵈ) : dualInvFun (inl b : OrdinalSum Mᵒᵈ Lᵒᵈ) = inr (ofDual b) := rfl

/-- `OrdinalSum.dualInvFun` sends `inr a` to `inl (ofDual a)`. -/
@[simp, grind =]
lemma dualInvFun_inr (a : Lᵒᵈ) : dualInvFun (inr a : OrdinalSum Mᵒᵈ Lᵒᵈ) = inl (ofDual a) := rfl

/-- Canonical order isomorphism `(OrdinalSum L M)ᵒᵈ ≃o OrdinalSum Mᵒᵈ Lᵒᵈ` witnessing the
duality $(L \oplus M)^{\mathrm{op}} \cong M^{\mathrm{op}} \oplus L^{\mathrm{op}}$. -/
def dualOrderIso : (OrdinalSum L M)ᵒᵈ ≃o OrdinalSum Mᵒᵈ Lᵒᵈ where
  toFun z := dualToFun (ofDual z)
  invFun w := toDual (dualInvFun w)
  left_inv z := by
    rcases eq_inl_or_eq_inr (ofDual z) with ⟨a, ha⟩ | ⟨b, hb⟩
    · rw [← toDual_ofDual z, ha]; rfl
    · rw [← toDual_ofDual z, hb]; rfl
  right_inv w := by rcases eq_inl_or_eq_inr w with ⟨b, rfl⟩ | ⟨a, rfl⟩ <;> rfl
  map_rel_iff' {z w} := by
    rcases eq_inl_or_eq_inr (ofDual z) with ⟨a₁, hz⟩ | ⟨b₁, hz⟩ <;>
      rcases eq_inl_or_eq_inr (ofDual w) with ⟨a₂, hw⟩ | ⟨b₂, hw⟩ <;>
      rw [← toDual_ofDual z, ← toDual_ofDual w, hz, hw]
    exacts [(inr_le_inr (b₁ := toDual a₁) (b₂ := toDual a₂)).trans
        (inl_le_inl (a₁ := a₂) (a₂ := a₁)).symm,
      by simp [and_comm], iff_of_true (inl_le_inr _ _) (inl_le_inr _ _),
      (inl_le_inl (a₁ := toDual b₁) (a₂ := toDual b₂)).trans
        (inr_le_inr (b₁ := b₂) (b₂ := b₁)).symm]

/-- `OrdinalSum.dualOrderIso` sends `toDual (inl a)` to `inr (toDual a)`. -/
@[simp, grind =]
lemma dualOrderIso_apply_toDual_inl (a : L) :
    dualOrderIso (toDual (inl a : OrdinalSum L M)) = inr (toDual a) := rfl

/-- `OrdinalSum.dualOrderIso` sends `toDual (inr b)` to `inl (toDual b)`. -/
@[simp, grind =]
lemma dualOrderIso_apply_toDual_inr (b : M) :
    dualOrderIso (toDual (inr b : OrdinalSum L M)) = inl (toDual b) := rfl

/-- The inverse of `OrdinalSum.dualOrderIso` sends `inl b` to `toDual (inr (ofDual b))`. -/
@[simp, grind =]
lemma dualOrderIso_symm_apply_inl (b : Mᵒᵈ) :
    dualOrderIso.symm (inl b : OrdinalSum Mᵒᵈ Lᵒᵈ) = toDual (inr (ofDual b)) := rfl

/-- The inverse of `OrdinalSum.dualOrderIso` sends `inr a` to `toDual (inl (ofDual a))`. -/
@[simp, grind =]
lemma dualOrderIso_symm_apply_inr (a : Lᵒᵈ) :
    dualOrderIso.symm (inr a : OrdinalSum Mᵒᵈ Lᵒᵈ) = toDual (inl (ofDual a)) := rfl

/-- Auxiliary inverse map for `OrdinalSum.withTopOrderIsoBool`, mapping `inl a` to
`(a : WithTop α)`, `inr false` to `((⊤ : α) : WithTop α)`, and `inr true` to `⊤`. -/
def withTopBoolInvFun {α : Type*} [PartialOrder α] [OrderTop α] :
    OrdinalSum α Bool → WithTop α :=
  Quotient.lift
    (fun s ↦ match s with
      | Sum.inl a => (a : WithTop α)
      | Sum.inr false => ((⊤ : α) : WithTop α)
      | Sum.inr true => ⊤)
    (by
      rintro (a₁ | (_ | _)) (a₂ | (_ | _)) h
      exacts [congr_arg WithTop.some h, congr_arg WithTop.some h.1, Bool.noConfusion h.2,
        congr_arg WithTop.some h.2.symm, rfl, Bool.noConfusion h,
        Bool.noConfusion h.1, Bool.noConfusion h, rfl])

/-- Canonical order isomorphism `WithTop α ≃o OrdinalSum α Bool` identifying the one-point top
extension $\alpha^\top$ of a bounded-above poset `α` with the glued ordinal sum $\alpha \oplus
\mathcal{L}_2$. -/
def withTopOrderIsoBool (α : Type*) [PartialOrder α] [OrderTop α] :
    WithTop α ≃o OrdinalSum α Bool where
  toFun := WithTop.recTopCoe (inr true) inl
  invFun := withTopBoolInvFun
  left_inv x := by induction x using WithTop.recTopCoe <;> rfl
  right_inv z := by
    rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨(_ | _), rfl⟩
    exacts [rfl, inl_top_eq_inr_bot, rfl]
  map_rel_iff' {x y} := by
    induction x using WithTop.recTopCoe with
    | top =>
      induction y using WithTop.recTopCoe with
      | top => exact iff_of_true le_rfl le_rfl
      | coe b =>
        exact iff_of_false (fun h ↦ Bool.noConfusion (inr_le_inl_iff.mp h).1)
          (WithTop.not_top_le_coe b)
    | coe a =>
      induction y using WithTop.recTopCoe with
      | top => exact iff_of_true (inl_le_inr a true) le_top
      | coe b => exact inl_le_inl.trans WithTop.coe_le_coe.symm

/-- `OrdinalSum.withTopOrderIsoBool α` sends a coerced element `(a : WithTop α)` to `inl a`. -/
@[simp, grind =]
lemma withTopOrderIsoBool_coe {α : Type*} [PartialOrder α] [OrderTop α] (a : α) :
    withTopOrderIsoBool α (a : WithTop α) = inl a := rfl

/-- `OrdinalSum.withTopOrderIsoBool α` sends the adjoined top `⊤` to `inr true`. -/
@[simp, grind =]
lemma withTopOrderIsoBool_top (α : Type*) [PartialOrder α] [OrderTop α] :
    withTopOrderIsoBool α ⊤ = inr true := rfl

/-- The inverse of `OrdinalSum.withTopOrderIsoBool α` sends `inl a` to `(a : WithTop α)`. -/
@[simp, grind =]
lemma withTopOrderIsoBool_symm_inl {α : Type*} [PartialOrder α] [OrderTop α] (a : α) :
    (withTopOrderIsoBool α).symm (inl a) = ↑a := rfl

/-- The inverse of `OrdinalSum.withTopOrderIsoBool α` sends `inr false` to `((⊤ : α) : WithTop α)`.
-/
@[simp, grind =]
lemma withTopOrderIsoBool_symm_inr_false (α : Type*) [PartialOrder α] [OrderTop α] :
    (withTopOrderIsoBool α).symm (inr false) = ↑(⊤ : α) := rfl

/-- The inverse of `OrdinalSum.withTopOrderIsoBool α` sends `inr true` to `⊤`. -/
@[simp, grind =]
lemma withTopOrderIsoBool_symm_inr_true (α : Type*) [PartialOrder α] [OrderTop α] :
    (withTopOrderIsoBool α).symm (inr true) = ⊤ := rfl

variable (L M) in
/-- Canonical bijection `{a : L // a ≠ ⊤} ⊕ M ≃ OrdinalSum L M`. -/
noncomputable def equivSum : {a : L // a ≠ ⊤} ⊕ M ≃ OrdinalSum L M where
  toFun | Sum.inl a => inl a.val | Sum.inr b => inr b
  invFun z :=
    @dite _ (∃ a : L, a ≠ ⊤ ∧ z = inl a) (Classical.propDecidable _)
      (fun h ↦ Sum.inl ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
      (fun h ↦ Sum.inr (Classical.choose ((eq_inl_ne_top_or_eq_inr z).resolve_left h)))
  left_inv x := by
    classical
    rcases x with ⟨a, ha⟩ | b
    · have h : ∃ a' : L, a' ≠ ⊤ ∧ (inl a : OrdinalSum L M) = inl a' := ⟨a, ha, rfl⟩
      simp only [h, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq]
      exact inl_injective (Classical.choose_spec h).2.symm
    · have h : ¬ ∃ a : L, a ≠ ⊤ ∧ (inr b : OrdinalSum L M) = inl a :=
        fun ⟨_, ha, heq⟩ ↦ ha (inr_eq_inl_iff.mp heq).2
      have hb : ∃ b' : M, (inr b : OrdinalSum L M) = inr b' := ⟨b, rfl⟩
      simp only [h, ↓reduceDIte, Sum.inr.injEq]
      exact inr_injective (Classical.choose_spec hb).symm
  right_inv z := by
    classical
    by_cases h : ∃ a : L, a ≠ ⊤ ∧ z = inl a <;> simp only [h, ↓reduceDIte]
    · exact (Classical.choose_spec h).2.symm
    · exact (Classical.choose_spec ((eq_inl_ne_top_or_eq_inr z).resolve_left h)).symm

/-- `OrdinalSum.equivSum L M` sends `Sum.inl a` to `OrdinalSum.inl a.1`. -/
@[simp, grind =]
lemma equivSum_apply_inl (a : {a : L // a ≠ ⊤}) : equivSum L M (Sum.inl a) = inl a.val := rfl

/-- `OrdinalSum.equivSum L M` sends `Sum.inr b` to `OrdinalSum.inr b`. -/
@[simp, grind =]
lemma equivSum_apply_inr (b : M) : equivSum L M (Sum.inr b) = inr b := rfl

/-- The inverse of `OrdinalSum.equivSum L M` sends `inl a` (with `a ≠ ⊤`) to `Sum.inl ⟨a, ha⟩`. -/
@[simp, grind =]
lemma equivSum_symm_apply_inl {a : L} (ha : a ≠ ⊤) :
    (equivSum L M).symm (inl a) = Sum.inl ⟨a, ha⟩ := (equivSum L M).symm_apply_eq.mpr rfl

/-- The inverse of `OrdinalSum.equivSum L M` sends `inr b` to `Sum.inr b`. -/
@[simp, grind =]
lemma equivSum_symm_apply_inr (b : M) :
    (equivSum L M).symm (inr b) = Sum.inr b := (equivSum L M).symm_apply_eq.mpr rfl

/-- Canonical bijection `{x : α // x ≠ ⊤} ⊕ Unit ≃ α` for any type `α` with a top element. -/
noncomputable def subtypeNeTopSumUnitEquiv (α : Type*) [Top α] :
    {x : α // x ≠ ⊤} ⊕ Unit ≃ α where
  toFun | Sum.inl x => x.val | Sum.inr () => ⊤
  invFun a :=
    @dite _ (a = ⊤) (Classical.propDecidable _) (fun _ ↦ Sum.inr ()) (fun h ↦ Sum.inl ⟨a, h⟩)
  left_inv x := by classical rcases x with ⟨a, ha⟩ | ⟨⟩; exacts [by simp [ha], by simp]
  right_inv a := by classical by_cases h : a = ⊤ <;> simp [h]

/-- `OrdinalSum.subtypeNeTopSumUnitEquiv α` sends `Sum.inl x` to `x.1`. -/
@[simp, grind =]
lemma subtypeNeTopSumUnitEquiv_apply_inl {α : Type*} [Top α] (x : {x : α // x ≠ ⊤}) :
    subtypeNeTopSumUnitEquiv α (Sum.inl x) = x.val := rfl

/-- `OrdinalSum.subtypeNeTopSumUnitEquiv α` sends `Sum.inr u` to `⊤`. -/
@[simp, grind =]
lemma subtypeNeTopSumUnitEquiv_apply_inr {α : Type*} [Top α] (u : Unit) :
    subtypeNeTopSumUnitEquiv α (Sum.inr u) = ⊤ := by rcases u with ⟨⟩; rfl

/-- The inverse of `OrdinalSum.subtypeNeTopSumUnitEquiv α` sends `⊤` to `Sum.inr ()`. -/
@[simp, grind =]
lemma subtypeNeTopSumUnitEquiv_symm_apply_top {α : Type*} [Top α] :
    (subtypeNeTopSumUnitEquiv α).symm (⊤ : α) = Sum.inr () :=
  (subtypeNeTopSumUnitEquiv α).symm_apply_eq.mpr rfl

/-- The inverse of `OrdinalSum.subtypeNeTopSumUnitEquiv α` sends `a ≠ ⊤` to `Sum.inl ⟨a, ha⟩`. -/
@[simp, grind =]
lemma subtypeNeTopSumUnitEquiv_symm_apply_of_ne_top {α : Type*} [Top α] {a : α} (ha : a ≠ ⊤) :
    (subtypeNeTopSumUnitEquiv α).symm a = Sum.inl ⟨a, ha⟩ :=
  (subtypeNeTopSumUnitEquiv α).symm_apply_eq.mpr rfl

variable (L M) in
/-- Canonical bijection `OrdinalSum L M ⊕ Unit ≃ L ⊕ M`. -/
noncomputable def sumUnitEquiv : OrdinalSum L M ⊕ Unit ≃ L ⊕ M :=
  (Equiv.sumCongr (equivSum L M).symm (Equiv.refl Unit)).trans <|
    (Equiv.sumAssoc {a : L // a ≠ ⊤} M Unit).trans <|
      (Equiv.sumCongr (Equiv.refl {a : L // a ≠ ⊤}) (Equiv.sumComm M Unit)).trans <|
        (Equiv.sumAssoc {a : L // a ≠ ⊤} Unit M).symm.trans <|
          Equiv.sumCongr (subtypeNeTopSumUnitEquiv L) (Equiv.refl M)

/-- `OrdinalSum.sumUnitEquiv L M` sends `Sum.inr u` to `Sum.inl ⊤`. -/
@[simp, grind =]
lemma sumUnitEquiv_apply_inr (u : Unit) :
    sumUnitEquiv L M (Sum.inr u) = Sum.inl ⊤ := by rcases u with ⟨⟩; rfl

/-- `OrdinalSum.sumUnitEquiv L M` sends `Sum.inl (inr b)` to `Sum.inr b`. -/
@[simp, grind =]
lemma sumUnitEquiv_apply_inl_inr (b : M) :
    sumUnitEquiv L M (Sum.inl (inr b)) = Sum.inr b := by simp [sumUnitEquiv]

/-- `OrdinalSum.sumUnitEquiv L M` sends `Sum.inl (inl a)` (with `a ≠ ⊤`) to `Sum.inl a`. -/
@[simp, grind =]
lemma sumUnitEquiv_apply_inl_inl_of_ne_top {a : L} (ha : a ≠ ⊤) :
    sumUnitEquiv L M (Sum.inl (inl a)) = Sum.inl a := by simp [sumUnitEquiv, ha]

/-- The inverse of `OrdinalSum.sumUnitEquiv L M` sends `Sum.inr b` to `Sum.inl (inr b)`. -/
@[simp, grind =]
lemma sumUnitEquiv_symm_apply_inr (b : M) :
    (sumUnitEquiv L M).symm (Sum.inr b) = Sum.inl (inr b) := rfl

/-- The inverse of `OrdinalSum.sumUnitEquiv L M` sends `Sum.inl ⊤` to `Sum.inr ()`. -/
@[simp, grind =]
lemma sumUnitEquiv_symm_apply_inl_top :
    (sumUnitEquiv L M).symm (Sum.inl (⊤ : L)) = Sum.inr () := by simp [sumUnitEquiv]

/-- The inverse of `OrdinalSum.sumUnitEquiv L M` sends `Sum.inl a` (with `a ≠ ⊤`) to
`Sum.inl (inl a)`. -/
@[simp, grind =]
lemma sumUnitEquiv_symm_apply_inl_of_ne_top {a : L} (ha : a ≠ ⊤) :
    (sumUnitEquiv L M).symm (Sum.inl a) = Sum.inl (inl a) := by simp [sumUnitEquiv, ha]

end OrdinalSum

/- Both summands `L` and `M` are placed in the same universe `u` so that `#L`, `#M`, and
`#(OrdinalSum L M)` all belong to `Cardinal.{u}` without `Cardinal.lift`. -/
universe u in
/-- For any poset `L` with `⊤` and poset `M` with `⊥` in the same universe,
`#(OrdinalSum L M) + 1 = #L + #M`. -/
theorem Cardinal.mk_ordinalSum_add_one (L M : Type u) [PartialOrder L] [OrderTop L]
    [PartialOrder M] [OrderBot M] : #(OrdinalSum L M) + 1 = #L + #M := by
  have h := Cardinal.mk_congr (OrdinalSum.sumUnitEquiv L M)
  simpa [Cardinal.mk_sum, Cardinal.mk_unit, Cardinal.lift_id] using h

end OrdinalSumPartialOrder

section OrdinalSumAssoc

open Set Order

namespace OrdinalSum

variable {L M N : Type*} [PartialOrder L] [OrderTop L] [PartialOrder M] [BoundedOrder M]
  [PartialOrder N] [OrderBot N]

/-- Map `OrdinalSum L M → OrdinalSum L (OrdinalSum M N)` used to construct `OrdinalSum.assoc`. -/
def assocInl : OrdinalSum L M → OrdinalSum L (OrdinalSum M N) :=
  Quotient.lift (fun s ↦ match s with | Sum.inl a => inl a | Sum.inr b => inr (inl b))
    (by
      rintro (a₁ | b₁) (a₂ | b₂) h
      exacts [congr_arg inl h, by rcases h with ⟨rfl, rfl⟩; exact inl_top_eq_inr_bot,
        by rcases h with ⟨rfl, rfl⟩; exact inl_top_eq_inr_bot.symm, congr_arg (inr ∘ inl) h])

/-- `OrdinalSum.assocInl` sends `inl a` to `inl a`. -/
@[simp, grind =]
lemma assocInl_inl (a : L) : assocInl (N := N) (inl a : OrdinalSum L M) = inl a := rfl

/-- `OrdinalSum.assocInl` sends `inr b` to `inr (inl b)`. -/
@[simp, grind =]
lemma assocInl_inr (b : M) : assocInl (N := N) (inr b : OrdinalSum L M) = inr (inl b) := rfl

/-- Forward map of the associativity isomorphism `OrdinalSum.assoc`. -/
def assocToFun : OrdinalSum (OrdinalSum L M) N → OrdinalSum L (OrdinalSum M N) :=
  Quotient.lift (fun s ↦ match s with | Sum.inl z => assocInl z | Sum.inr c => inr (inr c))
    (by
      rintro (z₁ | c₁) (z₂ | c₂) h
      exacts [congr_arg assocInl h,
        by rcases h with ⟨rfl, rfl⟩; exact congr_arg inr inl_top_eq_inr_bot,
        by rcases h with ⟨rfl, rfl⟩; exact congr_arg inr inl_top_eq_inr_bot.symm,
        congr_arg (inr ∘ inr) h])

/-- `OrdinalSum.assocToFun` sends `inl z` to `OrdinalSum.assocInl z`. -/
@[simp, grind =]
lemma assocToFun_inl (z : OrdinalSum L M) :
    assocToFun (inl z : OrdinalSum (OrdinalSum L M) N) = assocInl z := rfl

/-- `OrdinalSum.assocToFun` sends `inr c` to `inr (inr c)`. -/
@[simp, grind =]
lemma assocToFun_inr (c : N) :
    assocToFun (inr c : OrdinalSum (OrdinalSum L M) N) = inr (inr c) := rfl

/-- Map `OrdinalSum M N → OrdinalSum (OrdinalSum L M) N` used to construct `OrdinalSum.assoc`. -/
def assocInr : OrdinalSum M N → OrdinalSum (OrdinalSum L M) N :=
  Quotient.lift (fun s ↦ match s with | Sum.inl b => inl (inr b) | Sum.inr c => inr c)
    (by
      rintro (b₁ | c₁) (b₂ | c₂) h
      exacts [congr_arg (inl ∘ inr) h, by rcases h with ⟨rfl, rfl⟩; exact inl_top_eq_inr_bot,
        by rcases h with ⟨rfl, rfl⟩; exact inl_top_eq_inr_bot.symm, congr_arg inr h])

/-- `OrdinalSum.assocInr` sends `inl b` to `inl (inr b)`. -/
@[simp, grind =]
lemma assocInr_inl (b : M) : assocInr (L := L) (inl b : OrdinalSum M N) = inl (inr b) := rfl

/-- `OrdinalSum.assocInr` sends `inr c` to `inr c`. -/
@[simp, grind =]
lemma assocInr_inr (c : N) : assocInr (L := L) (inr c : OrdinalSum M N) = inr c := rfl

/-- Inverse map of the associativity isomorphism `OrdinalSum.assoc`. -/
def assocInvFun : OrdinalSum L (OrdinalSum M N) → OrdinalSum (OrdinalSum L M) N :=
  Quotient.lift (fun s ↦ match s with | Sum.inl a => inl (inl a) | Sum.inr w => assocInr w)
    (by
      rintro (a₁ | w₁) (a₂ | w₂) h
      exacts [congr_arg (inl ∘ inl) h,
        by rcases h with ⟨rfl, rfl⟩; exact congr_arg inl inl_top_eq_inr_bot,
        by rcases h with ⟨rfl, rfl⟩; exact congr_arg inl inl_top_eq_inr_bot.symm,
        congr_arg assocInr h])

/-- `OrdinalSum.assocInvFun` sends `inl a` to `inl (inl a)`. -/
@[simp, grind =]
lemma assocInvFun_inl (a : L) :
    assocInvFun (inl a : OrdinalSum L (OrdinalSum M N)) = inl (inl a) := rfl

/-- `OrdinalSum.assocInvFun` sends `inr w` to `OrdinalSum.assocInr w`. -/
@[simp, grind =]
lemma assocInvFun_inr (w : OrdinalSum M N) :
    assocInvFun (inr w : OrdinalSum L (OrdinalSum M N)) = assocInr w := rfl

variable (L M N) in
/-- Canonical associativity order isomorphism
`OrdinalSum (OrdinalSum L M) N ≃o OrdinalSum L (OrdinalSum M N)`. -/
def assoc : OrdinalSum (OrdinalSum L M) N ≃o OrdinalSum L (OrdinalSum M N) where
  toFun := assocToFun
  invFun := assocInvFun
  left_inv u := by
    rcases eq_inl_or_eq_inr u with ⟨z, rfl⟩ | ⟨c, rfl⟩
    · rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rfl
    · rfl
  right_inv v := by
    rcases eq_inl_or_eq_inr v with ⟨a, rfl⟩ | ⟨w, rfl⟩
    · rfl
    · rcases eq_inl_or_eq_inr w with ⟨b, rfl⟩ | ⟨c, rfl⟩ <;> rfl
  map_rel_iff' {u₁ u₂} := by
    rcases eq_inl_or_eq_inr u₁ with ⟨z₁, rfl⟩ | ⟨c₁, rfl⟩ <;>
      rcases eq_inl_or_eq_inr u₂ with ⟨z₂, rfl⟩ | ⟨c₂, rfl⟩
    · rcases eq_inl_or_eq_inr z₁ with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
        rcases eq_inl_or_eq_inr z₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩ <;> simp
    · rcases eq_inl_or_eq_inr z₁ with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;> simp
    · rcases eq_inl_or_eq_inr z₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
      · simp only [Equiv.coe_fn_mk, assocToFun_inr, assocToFun_inl, assocInl_inl, inr_le_inl_iff,
          bot_eq_inl, inr_eq_inl_iff, top_eq_inr, inl_eq_inr_iff]; tauto
      · simp
    · exact Iff.rfl

/-- `OrdinalSum.assoc L M N` sends `inl (inl a)` to `inl a`. -/
@[simp, grind =]
lemma assoc_inl_inl (a : L) : assoc L M N (inl (inl a)) = inl a := rfl

/-- `OrdinalSum.assoc L M N` sends `inl (inr b)` to `inr (inl b)`. -/
@[simp, grind =]
lemma assoc_inl_inr (b : M) : assoc L M N (inl (inr b)) = inr (inl b) := rfl

/-- `OrdinalSum.assoc L M N` sends `inr c` to `inr (inr c)`. -/
@[simp, grind =]
lemma assoc_inr (c : N) : assoc L M N (inr c) = inr (inr c) := rfl

/-- The inverse of `OrdinalSum.assoc L M N` sends `inl a` to `inl (inl a)`. -/
@[simp, grind =]
lemma assoc_symm_inl (a : L) : (assoc L M N).symm (inl a) = inl (inl a) := rfl

/-- The inverse of `OrdinalSum.assoc L M N` sends `inr (inl b)` to `inl (inr b)`. -/
@[simp, grind =]
lemma assoc_symm_inr_inl (b : M) :
    (assoc L M N).symm (inr (inl b)) = inl (inr b) := rfl

/-- The inverse of `OrdinalSum.assoc L M N` sends `inr (inr c)` to `inr c`. -/
@[simp, grind =]
lemma assoc_symm_inr_inr (c : N) : (assoc L M N).symm (inr (inr c)) = inr c := rfl

end OrdinalSum

end OrdinalSumAssoc
