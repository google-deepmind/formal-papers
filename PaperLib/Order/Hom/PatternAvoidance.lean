module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Sigma

/-!
# Induced Subposet Pattern Avoidance and Rank-Two Boolean Algebras

General order-theoretic API for induced subposet pattern containment and avoidance over arbitrary
relational types `[LE Q] [LE P]`, specialized to the rank-2 Boolean algebra
$B_2 = \mathrm{Finset}\,(\mathrm{Fin}\,2)$ and characterized via diamond quadruples in partial
orders.

## Main declarations

- `IsPosetPatternSubposet`, `HasPosetPattern`, `IsPosetPatternFree`: induced subposet pattern
  predicates over `[LE Q] [LE P]`.
- `OrderEmbedding.orderIsoImage`, `isPosetPatternSubposet_range_of_orderEmbedding`,
  `hasPosetPattern_iff_nonempty_orderEmbedding`, `isPosetPatternFree_iff_isEmpty_orderEmbedding`:
  equivalence between induced pattern subposets and order embeddings.
- `HasPosetPattern.refl`, `HasPosetPattern.trans`, `HasPosetPattern.of_orderEmbedding`,
  `IsPosetPatternFree.of_orderEmbedding`, `OrderEmbedding.isPosetPatternSubposet_image_iff`,
  `OrderIso.isPosetPatternSubposet_image_iff`, `OrderIso.isPosetPatternSubposet_left_iff`,
  `OrderIso.isPosetPatternSubposet_congr`, `OrderIso.hasPosetPattern_iff`,
  `OrderIso.hasPosetPattern_left_iff`, `OrderIso.hasPosetPattern_congr`,
  `OrderIso.isPosetPatternFree_iff`, `OrderIso.isPosetPatternFree_left_iff`,
  `OrderIso.isPosetPatternFree_congr`, `hasPosetPattern_subtype_iff`,
  `isPosetPatternFree_subtype_iff`: functoriality, isomorphism invariance, and subtype restrictions.
- `orderIsoFinsetFinTwoBoolProd`, `IsB2PatternSubposet`, `HasB2Pattern`, `IsB2FreePoset`,
  `hasB2Pattern_iff_nonempty_orderEmbedding_bool_prod`: rank-2 Boolean algebra $B_2$ API.
- `IsDiamondQuadruple`, `IsDiamondQuadruple.card_eq_four`, `IsDiamondQuadruple.toOrderEmbedding`,
  `IsDiamondQuadruple.orderIsoFinsetFinTwo`, `isB2PatternSubposet_iff_exists_isDiamondQuadruple`,
  `hasB2Pattern_iff_exists_isDiamondQuadruple`,
  `hasB2Pattern_subtype_iff_exists_isDiamondQuadruple`,
  `isB2FreePoset_iff_not_exists_isDiamondQuadruple`, `isB2FreePoset_orderDual_iff`.
- `isB2FreePoset_of_linearOrder`, `isB2FreePoset_of_isChain`, `isB2FreePoset_of_card_lt_four`,
  `isB2FreePoset_of_comparable_trans`, `isB2FreePoset_sigma_of_forall`, `isB2FreePoset_sigma_iff`.
- `hasB2Pattern_finset_fin_two`, `hasB2Pattern_bool_prod`, `isB2FreePoset_fin_four`,
  `exists_isDiamondQuadruple_finset_fin_two`, `isB2FreePoset_sigma_fin_two_fin_four`:
  concrete nontrivial witnesses and sharpness examples.
-/

@[expose] public section

section PatternAvoidance

/-- A subset `R : Set P` is a `Q`-pattern subposet of `P` if `R`, equipped with the induced
relation from `P`, is order-isomorphic to `Q`. -/
def IsPosetPatternSubposet (Q : Type*) [LE Q] {P : Type*} [LE P] (R : Set P) : Prop :=
  Nonempty (R ≃o Q)

/-- A relational type `P` contains the pattern `Q` if some induced subposet `R : Set P` is
order-isomorphic to `Q`. -/
def HasPosetPattern (Q P : Type*) [LE Q] [LE P] : Prop :=
  ∃ R : Set P, IsPosetPatternSubposet Q R

/-- A relational type `P` is `Q`-free if `P` has no induced subposet order-isomorphic to `Q`. -/
def IsPosetPatternFree (Q P : Type*) [LE Q] [LE P] : Prop :=
  ¬ HasPosetPattern Q P

@[grind =]
lemma isPosetPatternSubposet_iff {Q P : Type*} [LE Q] [LE P] {R : Set P} :
    IsPosetPatternSubposet Q R ↔ Nonempty (R ≃o Q) := Iff.rfl

@[grind =]
lemma hasPosetPattern_iff {Q P : Type*} [LE Q] [LE P] :
    HasPosetPattern Q P ↔ ∃ R : Set P, IsPosetPatternSubposet Q R := Iff.rfl

@[grind =]
lemma isPosetPatternFree_iff {Q P : Type*} [LE Q] [LE P] :
    IsPosetPatternFree Q P ↔ ¬ HasPosetPattern Q P := Iff.rfl

/-- Restricting an order embedding `f : P ↪o P'` to a subset `R : Set P` yields an order
isomorphism `R ≃o (f '' R)`. -/
noncomputable def OrderEmbedding.orderIsoImage {P P' : Type*} [LE P] [LE P']
    (f : P ↪o P') (R : Set P) : R ≃o (f '' R) where
  toEquiv := Equiv.Set.imageOfInjOn f R f.injective.injOn
  map_rel_iff' := by intro x y; exact f.map_rel_iff

@[simp, grind =]
lemma OrderEmbedding.orderIsoImage_apply_coe {P P' : Type*} [LE P] [LE P']
    (f : P ↪o P') (R : Set P) (x : R) :
    ((f.orderIsoImage R x : f '' R) : P') = f x := rfl

section SinglePattern

variable {Q P : Type*} [LE Q] [LE P]

/-- The range of an order embedding `f : Q ↪o P` is a `Q`-pattern subposet of `P`. -/
theorem isPosetPatternSubposet_range_of_orderEmbedding (f : Q ↪o P) :
    IsPosetPatternSubposet Q (Set.range f) :=
  ⟨f.orderIso.symm⟩

/-- A relational type `P` contains a `Q`-pattern iff there exists an order embedding `Q ↪o P`. -/
theorem hasPosetPattern_iff_nonempty_orderEmbedding :
    HasPosetPattern Q P ↔ Nonempty (Q ↪o P) := by
  constructor
  · rintro ⟨R, ⟨e⟩⟩
    exact ⟨⟨⟨fun q ↦ (e.symm q : P), fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩,
      fun {_ _} ↦ e.symm.map_rel_iff⟩⟩
  · rintro ⟨f⟩
    exact ⟨Set.range f, isPosetPatternSubposet_range_of_orderEmbedding f⟩

/-- A relational type `P` is `Q`-free iff the type of order embeddings `Q ↪o P` is empty. -/
theorem isPosetPatternFree_iff_isEmpty_orderEmbedding :
    IsPosetPatternFree Q P ↔ IsEmpty (Q ↪o P) := by
  rw [isPosetPatternFree_iff, hasPosetPattern_iff_nonempty_orderEmbedding, not_nonempty_iff]

end SinglePattern

/-- Every relational type contains itself as an induced subposet pattern. -/
theorem HasPosetPattern.refl (Q : Type*) [LE Q] : HasPosetPattern Q Q :=
  hasPosetPattern_iff_nonempty_orderEmbedding.mpr ⟨(OrderIso.refl Q).toOrderEmbedding⟩

/-- Induced subposet pattern containment is transitive. -/
theorem HasPosetPattern.trans {Q R P : Type*} [LE Q] [LE R] [LE P]
    (hQR : HasPosetPattern Q R) (hRP : HasPosetPattern R P) : HasPosetPattern Q P := by
  rw [hasPosetPattern_iff_nonempty_orderEmbedding] at hQR hRP ⊢
  obtain ⟨f⟩ := hQR; obtain ⟨g⟩ := hRP; exact ⟨f.trans g⟩

section Functoriality

variable {Q P P' : Type*} [LE Q] [LE P] [LE P']

/-- Pattern containment is covariant under order embeddings into a larger relational type. -/
theorem HasPosetPattern.of_orderEmbedding (f : P ↪o P') (h : HasPosetPattern Q P) :
    HasPosetPattern Q P' := by
  rw [hasPosetPattern_iff_nonempty_orderEmbedding] at h ⊢
  obtain ⟨g⟩ := h; exact ⟨g.trans f⟩

/-- Pattern avoidance is hereditary (contravariant) under order embeddings. -/
theorem IsPosetPatternFree.of_orderEmbedding (f : P ↪o P') (h : IsPosetPatternFree Q P') :
    IsPosetPatternFree Q P :=
  fun hP ↦ h (hP.of_orderEmbedding f)

/-- Order embeddings preserve and reflect `Q`-pattern subposets under direct image. -/
@[simp]
theorem OrderEmbedding.isPosetPatternSubposet_image_iff (f : P ↪o P') {R : Set P} :
    IsPosetPatternSubposet Q (f '' R) ↔ IsPosetPatternSubposet Q R :=
  ⟨fun ⟨e⟩ ↦ ⟨(f.orderIsoImage R).trans e⟩, fun ⟨e⟩ ↦ ⟨(f.orderIsoImage R).symm.trans e⟩⟩

/-- Order isomorphisms preserve and reflect `Q`-pattern subposets under direct image. -/
@[simp]
theorem OrderIso.isPosetPatternSubposet_image_iff (e : P ≃o P') {R : Set P} :
    IsPosetPatternSubposet Q (e '' R) ↔ IsPosetPatternSubposet Q R :=
  e.toOrderEmbedding.isPosetPatternSubposet_image_iff

/-- Pattern containment is invariant under order isomorphism of the host relational type. -/
theorem OrderIso.hasPosetPattern_iff (e : P ≃o P') :
    HasPosetPattern Q P ↔ HasPosetPattern Q P' :=
  ⟨fun h ↦ h.of_orderEmbedding e.toOrderEmbedding,
   fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding⟩

/-- Pattern avoidance is invariant under order isomorphism of the host relational type. -/
theorem OrderIso.isPosetPatternFree_iff (e : P ≃o P') :
    IsPosetPatternFree Q P ↔ IsPosetPatternFree Q P' :=
  not_congr e.hasPosetPattern_iff

end Functoriality

/-- A subset `S : Set P` contains a `Q`-pattern iff some `R ⊆ S` is a `Q`-pattern subposet. -/
theorem hasPosetPattern_subtype_iff {Q P : Type*} [LE Q] [LE P] (S : Set P) :
    HasPosetPattern Q ↥S ↔ ∃ R : Set P, R ⊆ S ∧ IsPosetPatternSubposet Q R := by
  let emb : ↥S ↪o P := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  constructor
  · rintro ⟨R', hR'⟩
    exact ⟨emb '' R', fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property,
      emb.isPosetPatternSubposet_image_iff.mpr hR'⟩
  · rintro ⟨R, hRS, hR⟩
    refine ⟨emb ⁻¹' R, emb.isPosetPatternSubposet_image_iff.mp ?_⟩
    have himg : emb '' (emb ⁻¹' R) = R := by
      ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hRS hx⟩, hx, rfl⟩⟩
    rwa [himg]

/-- A subset `S : Set P` is `Q`-free iff no subset `R ⊆ S` is a `Q`-pattern subposet of `P`. -/
theorem isPosetPatternFree_subtype_iff {Q P : Type*} [LE Q] [LE P] (S : Set P) :
    IsPosetPatternFree Q ↥S ↔ ∀ R : Set P, R ⊆ S → ¬ IsPosetPatternSubposet Q R := by
  rw [isPosetPatternFree_iff, hasPosetPattern_subtype_iff]; push Not; rfl

section PatternCongr

variable {Q₁ Q₂ P₁ P₂ : Type*} [LE Q₁] [LE Q₂] [LE P₁] [LE P₂]

/-- Being a `Q`-pattern subposet depends only on the order-isomorphism class of `Q`. -/
theorem OrderIso.isPosetPatternSubposet_left_iff (e : Q₁ ≃o Q₂) {R : Set P₁} :
    IsPosetPatternSubposet Q₁ R ↔ IsPosetPatternSubposet Q₂ R :=
  ⟨fun ⟨f⟩ ↦ ⟨f.trans e⟩, fun ⟨f⟩ ↦ ⟨f.trans e.symm⟩⟩

/-- Simultaneous invariance of `IsPosetPatternSubposet` in both pattern and host. -/
theorem OrderIso.isPosetPatternSubposet_congr (eQ : Q₁ ≃o Q₂) (eP : P₁ ≃o P₂) {R : Set P₁} :
    IsPosetPatternSubposet Q₂ (eP '' R) ↔ IsPosetPatternSubposet Q₁ R :=
  (eP.isPosetPatternSubposet_image_iff).trans (eQ.isPosetPatternSubposet_left_iff).symm

/-- Pattern containment is invariant under order isomorphism of the pattern. -/
theorem OrderIso.hasPosetPattern_left_iff (e : Q₁ ≃o Q₂) :
    HasPosetPattern Q₁ P₁ ↔ HasPosetPattern Q₂ P₁ :=
  exists_congr fun _ ↦ e.isPosetPatternSubposet_left_iff

/-- Pattern containment is invariant under order isomorphisms of both pattern and host. -/
theorem OrderIso.hasPosetPattern_congr (eQ : Q₁ ≃o Q₂) (eP : P₁ ≃o P₂) :
    HasPosetPattern Q₁ P₁ ↔ HasPosetPattern Q₂ P₂ :=
  (eQ.hasPosetPattern_left_iff).trans eP.hasPosetPattern_iff

/-- Pattern avoidance is invariant under order isomorphism of the pattern. -/
theorem OrderIso.isPosetPatternFree_left_iff (e : Q₁ ≃o Q₂) :
    IsPosetPatternFree Q₁ P₁ ↔ IsPosetPatternFree Q₂ P₁ :=
  not_congr e.hasPosetPattern_left_iff

/-- Pattern avoidance is invariant under order isomorphisms of both pattern and host. -/
theorem OrderIso.isPosetPatternFree_congr (eQ : Q₁ ≃o Q₂) (eP : P₁ ≃o P₂) :
    IsPosetPatternFree Q₁ P₁ ↔ IsPosetPatternFree Q₂ P₂ :=
  not_congr (eQ.hasPosetPattern_congr eP)

end PatternCongr

end PatternAvoidance

section RankTwoBooleanAlgebra

private lemma finset_fin_two_cases (s : Finset (Fin 2)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · right; right; right; ext ⟨i, hi⟩; match i, hi with | 0, _ => simp [h0] | 1, _ => simp [h1]
  · right; left; ext ⟨i, hi⟩; match i, hi with | 0, _ => simp [h0] | 1, _ => simp [h1]
  · right; right; left; ext ⟨i, hi⟩; match i, hi with | 0, _ => simp [h0] | 1, _ => simp [h1]
  · left; ext ⟨i, hi⟩; match i, hi with | 0, _ => simp [h0] | 1, _ => simp [h1]

/-- Canonical order isomorphism identifying the rank-2 Boolean algebra `Finset (Fin 2)` with the
coordinatewise product `Bool × Bool`. -/
def orderIsoFinsetFinTwoBoolProd : Finset (Fin 2) ≃o Bool × Bool where
  toFun s := (decide ((0 : Fin 2) ∈ s), decide ((1 : Fin 2) ∈ s))
  invFun
    | (false, false) => ∅
    | (true, false) => {0}
    | (false, true) => {1}
    | (true, true) => {0, 1}
  left_inv s := by rcases finset_fin_two_cases s with rfl | rfl | rfl | rfl <;> decide
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide
  map_rel_iff' := by
    intro s t
    rcases finset_fin_two_cases s with rfl | rfl | rfl | rfl <;>
      rcases finset_fin_two_cases t with rfl | rfl | rfl | rfl <;> decide

@[simp, grind =]
lemma orderIsoFinsetFinTwoBoolProd_apply (s : Finset (Fin 2)) :
    orderIsoFinsetFinTwoBoolProd s = (decide ((0 : Fin 2) ∈ s), decide ((1 : Fin 2) ∈ s)) := rfl

lemma orderIsoFinsetFinTwoBoolProd_symm_def (p : Bool × Bool) :
    orderIsoFinsetFinTwoBoolProd.symm p =
      (if p.1 then {0} else ∅) ∪ (if p.2 then {1} else ∅) := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide

@[simp]
lemma orderIsoFinsetFinTwoBoolProd_symm_false_false :
    orderIsoFinsetFinTwoBoolProd.symm (false, false) = ∅ := rfl

@[simp]
lemma orderIsoFinsetFinTwoBoolProd_symm_true_false :
    orderIsoFinsetFinTwoBoolProd.symm (true, false) = {0} := rfl

@[simp]
lemma orderIsoFinsetFinTwoBoolProd_symm_false_true :
    orderIsoFinsetFinTwoBoolProd.symm (false, true) = {1} := rfl

@[simp]
lemma orderIsoFinsetFinTwoBoolProd_symm_true_true :
    orderIsoFinsetFinTwoBoolProd.symm (true, true) = {0, 1} := rfl

@[simp]
lemma zero_mem_orderIsoFinsetFinTwoBoolProd_symm (p : Bool × Bool) :
    (0 : Fin 2) ∈ orderIsoFinsetFinTwoBoolProd.symm p ↔ p.1 = true := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide

@[simp]
lemma one_mem_orderIsoFinsetFinTwoBoolProd_symm (p : Bool × Bool) :
    (1 : Fin 2) ∈ orderIsoFinsetFinTwoBoolProd.symm p ↔ p.2 = true := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide

/-- A subset `R : Set P` is a $B_2$-pattern subposet if it is order-isomorphic to
`Finset (Fin 2)`. -/
def IsB2PatternSubposet {P : Type*} [LE P] (R : Set P) : Prop :=
  IsPosetPatternSubposet (Finset (Fin 2)) R

/-- A relational type `P` contains a $B_2$-pattern if some induced subposet is order-isomorphic to
`Finset (Fin 2)`. -/
def HasB2Pattern (P : Type*) [LE P] : Prop :=
  HasPosetPattern (Finset (Fin 2)) P

/-- A relational type `P` is $B_2$-free if it contains no induced subposet order-isomorphic to
`Finset (Fin 2)`. -/
def IsB2FreePoset (P : Type*) [LE P] : Prop :=
  IsPosetPatternFree (Finset (Fin 2)) P

section B2Basic

variable {P : Type*} [LE P]

lemma isB2PatternSubposet_def {R : Set P} :
    IsB2PatternSubposet R ↔ IsPosetPatternSubposet (Finset (Fin 2)) R := Iff.rfl

@[grind =]
lemma isB2PatternSubposet_iff {R : Set P} :
    IsB2PatternSubposet R ↔ Nonempty (R ≃o Finset (Fin 2)) := Iff.rfl

lemma hasB2Pattern_def : HasB2Pattern P ↔ HasPosetPattern (Finset (Fin 2)) P := Iff.rfl

@[grind =]
lemma hasB2Pattern_iff : HasB2Pattern P ↔ ∃ R : Set P, IsB2PatternSubposet R := Iff.rfl

lemma isB2FreePoset_def : IsB2FreePoset P ↔ IsPosetPatternFree (Finset (Fin 2)) P := Iff.rfl

@[grind =]
lemma isB2FreePoset_iff : IsB2FreePoset P ↔ ¬ HasB2Pattern P := Iff.rfl

/-- `P` contains a $B_2$-pattern iff there exists an order embedding `Finset (Fin 2) ↪o P`. -/
theorem hasB2Pattern_iff_nonempty_orderEmbedding :
    HasB2Pattern P ↔ Nonempty (Finset (Fin 2) ↪o P) :=
  hasPosetPattern_iff_nonempty_orderEmbedding

/-- `P` contains a $B_2$-pattern iff there exists an order embedding `Bool × Bool ↪o P`. -/
theorem hasB2Pattern_iff_nonempty_orderEmbedding_bool_prod :
    HasB2Pattern P ↔ Nonempty (Bool × Bool ↪o P) :=
  (orderIsoFinsetFinTwoBoolProd.hasPosetPattern_left_iff).trans
    hasPosetPattern_iff_nonempty_orderEmbedding

/-- `P` is $B_2$-free iff there is no order embedding `Bool × Bool ↪o P`. -/
theorem isB2FreePoset_iff_isEmpty_orderEmbedding_bool_prod :
    IsB2FreePoset P ↔ IsEmpty (Bool × Bool ↪o P) := by
  rw [isB2FreePoset_iff, hasB2Pattern_iff_nonempty_orderEmbedding_bool_prod, not_nonempty_iff]

/-- A subset `S : Set P` contains a $B_2$-pattern iff some `R ⊆ S` is a $B_2$-pattern subposet. -/
theorem hasB2Pattern_subtype_iff (S : Set P) :
    HasB2Pattern ↥S ↔ ∃ R : Set P, R ⊆ S ∧ IsB2PatternSubposet R :=
  hasPosetPattern_subtype_iff S

/-- A subset `S : Set P` is $B_2$-free iff no subset `R ⊆ S` is a $B_2$-pattern subposet. -/
theorem isB2FreePoset_subtype_iff (S : Set P) :
    IsB2FreePoset ↥S ↔ ∀ R : Set P, R ⊆ S → ¬ IsB2PatternSubposet R :=
  isPosetPatternFree_subtype_iff S

end B2Basic

section B2Functoriality

variable {P₁ P₂ : Type*} [LE P₁] [LE P₂]

/-- Order embeddings preserve and reflect $B_2$-pattern subposets under direct image. -/
@[simp]
theorem OrderEmbedding.isB2PatternSubposet_image_iff (f : P₁ ↪o P₂) {R : Set P₁} :
    IsB2PatternSubposet (f '' R) ↔ IsB2PatternSubposet R :=
  f.isPosetPatternSubposet_image_iff

/-- Order isomorphisms preserve and reflect $B_2$-pattern subposets under direct image. -/
@[simp]
theorem OrderIso.isB2PatternSubposet_image_iff (e : P₁ ≃o P₂) {R : Set P₁} :
    IsB2PatternSubposet (e '' R) ↔ IsB2PatternSubposet R :=
  e.isPosetPatternSubposet_image_iff

/-- Containment of a $B_2$-pattern is invariant under order isomorphism. -/
theorem OrderIso.hasB2Pattern_iff (e : P₁ ≃o P₂) : HasB2Pattern P₁ ↔ HasB2Pattern P₂ :=
  e.hasPosetPattern_iff

/-- $B_2$-freeness is invariant under order isomorphism. -/
theorem OrderIso.isB2FreePoset_iff (e : P₁ ≃o P₂) : IsB2FreePoset P₁ ↔ IsB2FreePoset P₂ :=
  e.isPosetPatternFree_iff

/-- Containment of a $B_2$-pattern is covariant under order embeddings. -/
theorem HasB2Pattern.of_orderEmbedding (f : P₁ ↪o P₂) (h : HasB2Pattern P₁) :
    HasB2Pattern P₂ :=
  HasPosetPattern.of_orderEmbedding f h

/-- $B_2$-freeness is hereditary under order embeddings. -/
theorem IsB2FreePoset.of_orderEmbedding (f : P₁ ↪o P₂) (h : IsB2FreePoset P₂) :
    IsB2FreePoset P₁ :=
  IsPosetPatternFree.of_orderEmbedding f h

end B2Functoriality

end RankTwoBooleanAlgebra

section DiamondQuadruple

/-- A quadruple `(top, b, c, bot)` in a partial order `P` is a diamond quadruple (representing
the Hasse diagram of $B_2$) if `bot < b`, `bot < c`, `b < top`, `c < top`, and `b, c` are
incomparable. -/
def IsDiamondQuadruple {P : Type*} [PartialOrder P] (top b c bot : P) : Prop :=
  bot < b ∧ bot < c ∧ b < top ∧ c < top ∧ ¬ b ≤ c ∧ ¬ c ≤ b

@[grind =]
lemma isDiamondQuadruple_iff {P : Type*} [PartialOrder P] {top b c bot : P} :
    IsDiamondQuadruple top b c bot ↔
      bot < b ∧ bot < c ∧ b < top ∧ c < top ∧ ¬ b ≤ c ∧ ¬ c ≤ b := Iff.rfl

namespace IsDiamondQuadruple

variable {P : Type*} [PartialOrder P] {top b c bot : P}

lemma bot_lt_left (h : IsDiamondQuadruple top b c bot) : bot < b := h.1

lemma bot_lt_right (h : IsDiamondQuadruple top b c bot) : bot < c := h.2.1

lemma left_lt_top (h : IsDiamondQuadruple top b c bot) : b < top := h.2.2.1

lemma right_lt_top (h : IsDiamondQuadruple top b c bot) : c < top := h.2.2.2.1

lemma not_le (h : IsDiamondQuadruple top b c bot) : ¬ b ≤ c := h.2.2.2.2.1

lemma not_ge (h : IsDiamondQuadruple top b c bot) : ¬ c ≤ b := h.2.2.2.2.2

lemma bot_lt_top (h : IsDiamondQuadruple top b c bot) : bot < top :=
  h.bot_lt_left.trans h.left_lt_top

lemma top_ne_left (h : IsDiamondQuadruple top b c bot) : top ≠ b := h.left_lt_top.ne'

lemma top_ne_right (h : IsDiamondQuadruple top b c bot) : top ≠ c := h.right_lt_top.ne'

lemma top_ne_bot (h : IsDiamondQuadruple top b c bot) : top ≠ bot := h.bot_lt_top.ne'

lemma left_ne_right (h : IsDiamondQuadruple top b c bot) : b ≠ c := fun e ↦ h.not_le e.le

lemma left_ne_bot (h : IsDiamondQuadruple top b c bot) : b ≠ bot := h.bot_lt_left.ne'

lemma right_ne_bot (h : IsDiamondQuadruple top b c bot) : c ≠ bot := h.bot_lt_right.ne'

/-- Swapping the two incomparable middle elements `b` and `c` preserves `IsDiamondQuadruple`. -/
lemma swap (h : IsDiamondQuadruple top b c bot) : IsDiamondQuadruple top c b bot :=
  ⟨h.bot_lt_right, h.bot_lt_left, h.right_lt_top, h.left_lt_top, h.not_ge, h.not_le⟩

/-- Passing to the order dual exchanges `top` and `bot` in a diamond quadruple. -/
lemma dual (h : IsDiamondQuadruple top b c bot) :
    IsDiamondQuadruple (OrderDual.toDual bot) (OrderDual.toDual b)
      (OrderDual.toDual c) (OrderDual.toDual top) :=
  ⟨h.left_lt_top, h.right_lt_top, h.bot_lt_left, h.bot_lt_right, h.not_ge, h.not_le⟩

/-- The four elements of a diamond quadruple form a finite set of cardinality `4`. -/
theorem card_eq_four [DecidableEq P] (h : IsDiamondQuadruple top b c bot) :
    ({top, b, c, bot} : Finset P).card = 4 := by
  have h1 : top ∉ ({b, c, bot} : Finset P) := by
    simp [h.top_ne_left, h.top_ne_right, h.top_ne_bot]
  have h2 : b ∉ ({c, bot} : Finset P) := by simp [h.left_ne_right, h.left_ne_bot]
  have h3 : c ∉ ({bot} : Finset P) := by simp [h.right_ne_bot]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- Explicit order embedding `Bool × Bool ↪o P` associated to a diamond quadruple
`(top, b, c, bot)`. -/
def toOrderEmbeddingBoolProd (h : IsDiamondQuadruple top b c bot) : Bool × Bool ↪o P where
  toFun
    | (false, false) => bot
    | (true, false) => b
    | (false, true) => c
    | (true, true) => top
  inj' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hst
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> first
      | rfl | exact absurd hst h.top_ne_left | exact absurd hst h.top_ne_right
      | exact absurd hst h.top_ne_bot | exact absurd hst h.left_ne_right
      | exact absurd hst h.left_ne_bot | exact absurd hst h.right_ne_bot
      | exact absurd hst.symm h.top_ne_left | exact absurd hst.symm h.top_ne_right
      | exact absurd hst.symm h.top_ne_bot | exact absurd hst.symm h.left_ne_right
      | exact absurd hst.symm h.left_ne_bot | exact absurd hst.symm h.right_ne_bot
  map_rel_iff' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> first
      | exact iff_of_true le_rfl (by decide) | exact iff_of_true h.bot_lt_left.le (by decide)
      | exact iff_of_true h.bot_lt_right.le (by decide)
      | exact iff_of_true h.bot_lt_top.le (by decide)
      | exact iff_of_true h.left_lt_top.le (by decide)
      | exact iff_of_true h.right_lt_top.le (by decide)
      | exact iff_of_false h.bot_lt_left.not_ge (by decide)
      | exact iff_of_false h.bot_lt_right.not_ge (by decide)
      | exact iff_of_false h.bot_lt_top.not_ge (by decide)
      | exact iff_of_false h.left_lt_top.not_ge (by decide)
      | exact iff_of_false h.right_lt_top.not_ge (by decide)
      | exact iff_of_false h.not_le (by decide) | exact iff_of_false h.not_ge (by decide)

@[simp] lemma toOrderEmbeddingBoolProd_false_false (h : IsDiamondQuadruple top b c bot) :
    h.toOrderEmbeddingBoolProd (false, false) = bot := rfl

@[simp] lemma toOrderEmbeddingBoolProd_true_false (h : IsDiamondQuadruple top b c bot) :
    h.toOrderEmbeddingBoolProd (true, false) = b := rfl

@[simp] lemma toOrderEmbeddingBoolProd_false_true (h : IsDiamondQuadruple top b c bot) :
    h.toOrderEmbeddingBoolProd (false, true) = c := rfl

@[simp] lemma toOrderEmbeddingBoolProd_true_true (h : IsDiamondQuadruple top b c bot) :
    h.toOrderEmbeddingBoolProd (true, true) = top := rfl

/-- Explicit order embedding `Finset (Fin 2) ↪o P` associated to a diamond quadruple, sending
`∅ ↦ bot`, `{0} ↦ b`, `{1} ↦ c`, and `{0, 1} ↦ top`. -/
def toOrderEmbedding (h : IsDiamondQuadruple top b c bot) : Finset (Fin 2) ↪o P :=
  orderIsoFinsetFinTwoBoolProd.toOrderEmbedding.trans h.toOrderEmbeddingBoolProd

@[simp] lemma toOrderEmbedding_empty (h : IsDiamondQuadruple top b c bot) :
    h.toOrderEmbedding ∅ = bot := rfl

@[simp] lemma toOrderEmbedding_zero (h : IsDiamondQuadruple top b c bot) :
    h.toOrderEmbedding {0} = b := rfl

@[simp] lemma toOrderEmbedding_one (h : IsDiamondQuadruple top b c bot) :
    h.toOrderEmbedding {1} = c := rfl

@[simp] lemma toOrderEmbedding_pair (h : IsDiamondQuadruple top b c bot) :
    h.toOrderEmbedding {0, 1} = top := rfl

/-- The range of `h.toOrderEmbedding` is precisely the four-element set `{top, b, c, bot}`. -/
lemma range_toOrderEmbedding (h : IsDiamondQuadruple top b c bot) :
    Set.range h.toOrderEmbedding = ({top, b, c, bot} : Set P) := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl⟩; rcases finset_fin_two_cases s with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨{0, 1}, rfl⟩
    · exact ⟨{0}, rfl⟩
    · exact ⟨{1}, rfl⟩
    · exact ⟨∅, rfl⟩

/-- Canonical order isomorphism from `{top, b, c, bot}` to `Finset (Fin 2)`. -/
noncomputable def orderIsoFinsetFinTwo (h : IsDiamondQuadruple top b c bot) :
    ({top, b, c, bot} : Set P) ≃o Finset (Fin 2) :=
  (Set.orderIsoOfEq _ _ h.range_toOrderEmbedding.symm).trans h.toOrderEmbedding.orderIso.symm

@[simp, grind =]
lemma orderIsoFinsetFinTwo_symm_apply_coe (h : IsDiamondQuadruple top b c bot)
    (s : Finset (Fin 2)) :
    (h.orderIsoFinsetFinTwo.symm s : P) = h.toOrderEmbedding s := rfl

@[simp] lemma orderIsoFinsetFinTwo_top (h : IsDiamondQuadruple top b c bot) :
    h.orderIsoFinsetFinTwo ⟨top, by simp⟩ = {0, 1} :=
  (h.orderIsoFinsetFinTwo.eq_symm_apply).mp (Subtype.ext h.toOrderEmbedding_pair.symm)

@[simp] lemma orderIsoFinsetFinTwo_left (h : IsDiamondQuadruple top b c bot) :
    h.orderIsoFinsetFinTwo ⟨b, by simp⟩ = {0} :=
  (h.orderIsoFinsetFinTwo.eq_symm_apply).mp (Subtype.ext h.toOrderEmbedding_zero.symm)

@[simp] lemma orderIsoFinsetFinTwo_right (h : IsDiamondQuadruple top b c bot) :
    h.orderIsoFinsetFinTwo ⟨c, by simp⟩ = {1} :=
  (h.orderIsoFinsetFinTwo.eq_symm_apply).mp (Subtype.ext h.toOrderEmbedding_one.symm)

@[simp] lemma orderIsoFinsetFinTwo_bot (h : IsDiamondQuadruple top b c bot) :
    h.orderIsoFinsetFinTwo ⟨bot, by simp⟩ = ∅ :=
  (h.orderIsoFinsetFinTwo.eq_symm_apply).mp (Subtype.ext h.toOrderEmbedding_empty.symm)

/-- The underlying four-element set `{top, b, c, bot}` of a diamond quadruple is a
$B_2$-pattern subposet. -/
theorem isB2PatternSubposet (h : IsDiamondQuadruple top b c bot) :
    IsB2PatternSubposet ({top, b, c, bot} : Set P) := ⟨h.orderIsoFinsetFinTwo⟩

/-- Any poset admitting a diamond quadruple contains a $B_2$-pattern. -/
theorem hasB2Pattern (h : IsDiamondQuadruple top b c bot) : HasB2Pattern P :=
  ⟨{top, b, c, bot}, h.isB2PatternSubposet⟩

end IsDiamondQuadruple

/-- Order embeddings preserve and reflect diamond quadruples. -/
@[simp]
theorem OrderEmbedding.isDiamondQuadruple_iff {P P' : Type*} [PartialOrder P] [PartialOrder P']
    (f : P ↪o P') {top b c bot : P} :
    IsDiamondQuadruple (f top) (f b) (f c) (f bot) ↔ IsDiamondQuadruple top b c bot := by
  simp only [_root_.isDiamondQuadruple_iff, f.lt_iff_lt, f.le_iff_le]

/-- Order isomorphisms preserve and reflect diamond quadruples. -/
@[simp]
theorem OrderIso.isDiamondQuadruple_iff {P P' : Type*} [PartialOrder P] [PartialOrder P']
    (e : P ≃o P') {top b c bot : P} :
    IsDiamondQuadruple (e top) (e b) (e c) (e bot) ↔ IsDiamondQuadruple top b c bot :=
  e.toOrderEmbedding.isDiamondQuadruple_iff

section DiamondCharacterizations

variable {P : Type*} [PartialOrder P]

/-- A quadruple in `Pᵒᵈ` is a diamond quadruple iff reversing `top` and `bot` yields a diamond
quadruple in `P`. -/
theorem isDiamondQuadruple_dual_iff {top b c bot : P} :
    IsDiamondQuadruple (OrderDual.toDual bot) (OrderDual.toDual b)
      (OrderDual.toDual c) (OrderDual.toDual top) ↔ IsDiamondQuadruple top b c bot :=
  ⟨fun h ↦ ⟨h.left_lt_top, h.right_lt_top, h.bot_lt_left, h.bot_lt_right, h.not_ge, h.not_le⟩,
   IsDiamondQuadruple.dual⟩

/-- A subset `R : Set P` of a partial order `P` is a $B_2$-pattern subposet iff `R` is the
four-element set `{top, b, c, bot}` of a diamond quadruple in `P`. -/
theorem isB2PatternSubposet_iff_exists_isDiamondQuadruple (R : Set P) :
    IsB2PatternSubposet R ↔
      ∃ top b c bot : P, IsDiamondQuadruple top b c bot ∧ R = {top, b, c, bot} := by
  constructor
  · rintro ⟨e⟩
    refine ⟨(e.symm {0, 1} : P), (e.symm {0} : P), (e.symm {1} : P), (e.symm ∅ : P), ?_, ?_⟩
    · exact ⟨e.symm.lt_iff_lt.mpr (by decide : (∅ : Finset (Fin 2)) < {0}),
        e.symm.lt_iff_lt.mpr (by decide : (∅ : Finset (Fin 2)) < {1}),
        e.symm.lt_iff_lt.mpr (by decide : ({0} : Finset (Fin 2)) < {0, 1}),
        e.symm.lt_iff_lt.mpr (by decide : ({1} : Finset (Fin 2)) < {0, 1}),
        fun h ↦ absurd (e.symm.le_iff_le.mp h) (by decide : ¬ ({0} : Finset (Fin 2)) ≤ {1}),
        fun h ↦ absurd (e.symm.le_iff_le.mp h) (by decide : ¬ ({1} : Finset (Fin 2)) ≤ {0})⟩
    · ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        have hx' : (e.symm (e ⟨x, hx⟩) : P) = x :=
          congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
        rcases finset_fin_two_cases (e ⟨x, hx⟩) with h | h | h | h
        · right; right; right; rw [← hx', h]
        · right; left; rw [← hx', h]
        · right; right; left; rw [← hx', h]
        · left; rw [← hx', h]
      · rintro (rfl | rfl | rfl | rfl)
        · exact (e.symm {0, 1}).property
        · exact (e.symm {0}).property
        · exact (e.symm {1}).property
        · exact (e.symm ∅).property
  · rintro ⟨_, _, _, _, hd, rfl⟩; exact hd.isB2PatternSubposet

/-- A partial order `P` contains a $B_2$-pattern iff it contains a diamond quadruple. -/
theorem hasB2Pattern_iff_exists_isDiamondQuadruple :
    HasB2Pattern P ↔ ∃ top b c bot : P, IsDiamondQuadruple top b c bot :=
  ⟨fun ⟨R, hR⟩ ↦ let ⟨top, b, c, bot, hd, _⟩ :=
      (isB2PatternSubposet_iff_exists_isDiamondQuadruple R).mp hR; ⟨top, b, c, bot, hd⟩,
   fun ⟨_, _, _, _, hd⟩ ↦ hd.hasB2Pattern⟩

/-- A subset `S : Set P` contains a $B_2$-pattern iff there is a diamond quadruple in `P` all
four of whose elements lie in `S`. -/
theorem hasB2Pattern_subtype_iff_exists_isDiamondQuadruple (S : Set P) :
    HasB2Pattern ↥S ↔
      ∃ top b c bot : P,
        top ∈ S ∧ b ∈ S ∧ c ∈ S ∧ bot ∈ S ∧ IsDiamondQuadruple top b c bot := by
  rw [hasB2Pattern_iff_exists_isDiamondQuadruple]
  exact ⟨fun ⟨⟨top, ht⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨bot, hbot⟩, hd⟩ ↦
      ⟨top, b, c, bot, ht, hb, hc, hbot, hd⟩,
    fun ⟨top, b, c, bot, ht, hb, hc, hbot, hd⟩ ↦
      ⟨⟨top, ht⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨bot, hbot⟩, hd⟩⟩

/-- A partial order `P` is $B_2$-free iff it contains no diamond quadruple. -/
theorem isB2FreePoset_iff_not_exists_isDiamondQuadruple :
    IsB2FreePoset P ↔ ¬ ∃ top b c bot : P, IsDiamondQuadruple top b c bot :=
  not_congr hasB2Pattern_iff_exists_isDiamondQuadruple

/-- A subset `S : Set P` is $B_2$-free iff no diamond quadruple of `P` lies inside `S`. -/
theorem isB2FreePoset_subtype_iff_not_exists_isDiamondQuadruple (S : Set P) :
    IsB2FreePoset ↥S ↔
      ¬ ∃ top b c bot : P,
        top ∈ S ∧ b ∈ S ∧ c ∈ S ∧ bot ∈ S ∧ IsDiamondQuadruple top b c bot :=
  not_congr (hasB2Pattern_subtype_iff_exists_isDiamondQuadruple S)

/-- Containment of a $B_2$-pattern is invariant under reversing the order (`OrderDual`). -/
theorem hasB2Pattern_orderDual_iff : HasB2Pattern Pᵒᵈ ↔ HasB2Pattern P := by
  simp only [hasB2Pattern_iff_exists_isDiamondQuadruple]
  exact ⟨fun ⟨top, b, c, bot, hd⟩ ↦ ⟨OrderDual.ofDual bot, OrderDual.ofDual b,
      OrderDual.ofDual c, OrderDual.ofDual top, isDiamondQuadruple_dual_iff.mp hd⟩,
    fun ⟨top, b, c, bot, hd⟩ ↦ ⟨OrderDual.toDual bot, OrderDual.toDual b,
      OrderDual.toDual c, OrderDual.toDual top, hd.dual⟩⟩

/-- $B_2$-freeness is invariant under reversing the order (`OrderDual`). -/
theorem isB2FreePoset_orderDual_iff : IsB2FreePoset Pᵒᵈ ↔ IsB2FreePoset P :=
  not_congr hasB2Pattern_orderDual_iff

end DiamondCharacterizations

end DiamondQuadruple

section CriteriaAndClosure

/-- Every linear order is $B_2$-free. -/
theorem isB2FreePoset_of_linearOrder (P : Type*) [LinearOrder P] : IsB2FreePoset P := by
  rw [isB2FreePoset_iff_not_exists_isDiamondQuadruple]
  rintro ⟨_, b, c, _, hd⟩
  rcases le_total b c with hbc | hcb
  · exact hd.not_le hbc
  · exact hd.not_ge hcb

/-- Every chain inside a partial order is $B_2$-free as an induced subposet. -/
theorem isB2FreePoset_of_isChain {P : Type*} [PartialOrder P] {S : Set P}
    (hS : IsChain (· ≤ ·) S) : IsB2FreePoset ↥S := by
  rw [isB2FreePoset_subtype_iff_not_exists_isDiamondQuadruple]
  rintro ⟨_, b, c, _, -, hb, hc, -, hd⟩
  rcases hS hb hc hd.left_ne_right with hbc | hcb
  · exact hd.not_le hbc
  · exact hd.not_ge hcb

/-- Every finite partial order with fewer than `4` elements is $B_2$-free. -/
theorem isB2FreePoset_of_card_lt_four {P : Type*} [PartialOrder P] [Fintype P]
    (h : Fintype.card P < 4) : IsB2FreePoset P := by
  classical
  rw [isB2FreePoset_iff_not_exists_isDiamondQuadruple]
  rintro ⟨top, b, c, bot, hd⟩
  have hcard : ({top, b, c, bot} : Finset P).card = 4 := hd.card_eq_four
  have hle : ({top, b, c, bot} : Finset P).card ≤ Fintype.card P := Finset.card_le_univ _
  omega

/-- Any partial order whose comparability relation is transitive (e.g., a disjoint union of
chains) is $B_2$-free. -/
theorem isB2FreePoset_of_comparable_trans {P : Type*} [PartialOrder P]
    (hcomp : ∀ ⦃x y z : P⦄, (x ≤ y ∨ y ≤ x) → (y ≤ z ∨ z ≤ y) → x ≤ z ∨ z ≤ x) :
    IsB2FreePoset P := by
  rw [isB2FreePoset_iff_not_exists_isDiamondQuadruple]
  rintro ⟨_, b, c, _, hd⟩
  rcases hcomp (Or.inr hd.bot_lt_left.le) (Or.inl hd.bot_lt_right.le) with hbc | hcb
  · exact hd.not_le hbc
  · exact hd.not_ge hcb

/-- A disjoint dependent sum `Σ i, α i` (discrete fiberwise partial order) contains a
$B_2$-pattern iff some fiber `α i` contains a $B_2$-pattern. -/
theorem hasB2Pattern_sigma_iff {ι : Type*} {α : ι → Type*} [∀ i, PartialOrder (α i)] :
    HasB2Pattern (Σ i, α i) ↔ ∃ i, HasB2Pattern (α i) := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, hd⟩ := hasB2Pattern_iff_exists_isDiamondQuadruple.mp h
    obtain ⟨i, bot', b', hbotb⟩ := hd.bot_lt_left
    obtain ⟨_, _, c', hbotc⟩ := hd.bot_lt_right
    obtain ⟨_, _, top', hbtop⟩ := hd.left_lt_top
    have hctop : c' < top' := Sigma.mk_lt_mk_iff.mp hd.right_lt_top
    have hnotle : ¬ b' ≤ c' := fun hle ↦ hd.not_le (Sigma.mk_le_mk_iff.mpr hle)
    have hnotge : ¬ c' ≤ b' := fun hle ↦ hd.not_ge (Sigma.mk_le_mk_iff.mpr hle)
    exact ⟨i, hasB2Pattern_iff_exists_isDiamondQuadruple.mpr
      ⟨top', b', c', bot', hbotb, hbotc, hbtop, hctop, hnotle, hnotge⟩⟩
  · rintro ⟨i, hi⟩
    let emb : α i ↪o Σ j, α j :=
      ⟨⟨Sigma.mk i, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩, Sigma.mk_le_mk_iff⟩
    exact hi.of_orderEmbedding emb

/-- A disjoint dependent sum `Σ i, α i` is $B_2$-free iff every fiber `α i` is $B_2$-free. -/
theorem isB2FreePoset_sigma_iff {ι : Type*} {α : ι → Type*} [∀ i, PartialOrder (α i)] :
    IsB2FreePoset (Σ i, α i) ↔ ∀ i, IsB2FreePoset (α i) := by
  rw [isB2FreePoset_iff, hasB2Pattern_sigma_iff]; push Not; rfl

/-- If every fiber `α i` is $B_2$-free, then `Σ i, α i` is $B_2$-free. -/
theorem isB2FreePoset_sigma_of_forall {ι : Type*} {α : ι → Type*} [∀ i, PartialOrder (α i)]
    (h : ∀ i, IsB2FreePoset (α i)) : IsB2FreePoset (Σ i, α i) :=
  isB2FreePoset_sigma_iff.mpr h

end CriteriaAndClosure

section Witnesses

/-- Concrete diamond quadruple in `Finset (Fin 2)`: `({0, 1}, {0}, {1}, ∅)`. -/
theorem isDiamondQuadruple_finset_fin_two :
    IsDiamondQuadruple ({0, 1} : Finset (Fin 2)) {0} {1} ∅ :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Non-vacuity witness showing `Finset (Fin 2)` admits a diamond quadruple. -/
theorem exists_isDiamondQuadruple_finset_fin_two :
    ∃ top b c bot : Finset (Fin 2), IsDiamondQuadruple top b c bot :=
  ⟨{0, 1}, {0}, {1}, ∅, isDiamondQuadruple_finset_fin_two⟩

/-- `Finset (Fin 2)` contains a $B_2$-pattern. -/
theorem hasB2Pattern_finset_fin_two : HasB2Pattern (Finset (Fin 2)) :=
  HasPosetPattern.refl (Finset (Fin 2))

/-- `Finset (Fin 2)` is not $B_2$-free. -/
theorem not_isB2FreePoset_finset_fin_two : ¬ IsB2FreePoset (Finset (Fin 2)) :=
  fun h ↦ h hasB2Pattern_finset_fin_two

/-- Concrete diamond quadruple in `Bool × Bool`: `((true, true), (true, false), (false, true),
(false, false))`. -/
theorem isDiamondQuadruple_bool_prod :
    IsDiamondQuadruple (true, true) (true, false) (false, true) (false, false) :=
  orderIsoFinsetFinTwoBoolProd.isDiamondQuadruple_iff.mpr isDiamondQuadruple_finset_fin_two

/-- `Bool × Bool` contains a $B_2$-pattern. -/
theorem hasB2Pattern_bool_prod : HasB2Pattern (Bool × Bool) :=
  orderIsoFinsetFinTwoBoolProd.hasB2Pattern_iff.mp hasB2Pattern_finset_fin_two

/-- `Bool × Bool` is not $B_2$-free. -/
theorem not_isB2FreePoset_bool_prod : ¬ IsB2FreePoset (Bool × Bool) :=
  fun h ↦ h hasB2Pattern_bool_prod

/-- The four-element chain `Fin 4` is $B_2$-free. -/
theorem isB2FreePoset_fin_four : IsB2FreePoset (Fin 4) :=
  isB2FreePoset_of_linearOrder (Fin 4)

/-- The disjoint union `Σ _ : Fin 2, Fin 4` of two four-element chains is $B_2$-free, showing
that neither linearity nor cardinality `< 4` is necessary for $B_2$-freeness. -/
theorem isB2FreePoset_sigma_fin_two_fin_four : IsB2FreePoset (Σ _ : Fin 2, Fin 4) :=
  isB2FreePoset_sigma_of_forall fun _ ↦ isB2FreePoset_fin_four

end Witnesses
