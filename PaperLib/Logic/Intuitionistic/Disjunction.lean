module

public import PaperLib.Logic.Intuitionistic.Kripke

/-!
# Aczel Cone Gluing, Harrop Formulas, and the Disjunction Property

Aczel cone gluing of families of preorders with saturated persistent valuations, Rasiowa–Harrop
disjunction-free positive premise formulas (`IntFormula.IsHarrop`), Harrop root persistence, and
the Harrop and pure Disjunction Properties of intuitionistic propositional logic (`IntProvable`)
together with classical and non-Harrop separation witnesses over an arbitrary universe-polymorphic
propositional variable carrier `P : Type u`.

## Main declarations

- `Order.AczelCone`, `Order.AczelCone.inlPseudoEpimorphism`,
  `Order.saturatedConeValuation`: Aczel cone $\{\star\} \sqcup \bigsqcup_{i \in I} W_i$ realized
  canonically as `WithBot (Σ i, W i)`, pseudo-epimorphism summand inclusions, and saturated
  persistent cone valuations.
- `IntFormula.IsHarrop`, `IntFormula.isHarrop_top`, `IntFormula.isHarrop_neg`,
  `IntFormula.isHarrop_biimp_iff`: inductive predicate of Harrop formulas and closure properties.
- `IntFormula.forces_saturatedConeValuation_inl_iff`,
  `IntFormula.IsHarrop.forces_saturatedConeValuation_root`,
  `IntFormula.IsHarrop.validInKripke_saturatedConeValuation`: summand forcing transfer and Harrop
  root persistence on Aczel cones.
- `IntProvable.or_iff_of_forall_isHarrop`, `IntProvable.empty_or_iff`: the Harrop Disjunction
  Property and the pure Disjunction Property of intuitionistic propositional logic.
- `ClassicIntProvable.not_classicIntProvable_empty_var`,
  `ClassicIntProvable.not_classicIntProvable_empty_neg_var`,
  `ClassicIntProvable.disjunction_property_counterexample`,
  `IntProvable.non_harrop_disjunction_counterexample`: classical failure of the disjunction
  property and non-Harrop intuitionistic separation witnesses.
-/

@[expose] public section

universe u v w

/-! ### Aczel Cone Preorder and Saturated Cone Valuation -/

namespace Order

/-- The Aczel cone $\{\star\} \sqcup \bigsqcup_{i \in I} W_i$ of an indexed family of types
`W : I → Type w`, realized canonically as `WithBot (Σ i, W i)` adjoining a fresh least root
`Order.AczelCone.root` below the disjoint sum of the summands `W i`. -/
abbrev AczelCone {I : Type v} (W : I → Type w) : Type (max v w) := WithBot (Σ i, W i)

namespace AczelCone
section Basic
variable {I : Type v} {W : I → Type w}

/-- Fresh least root world $\star$ below all summand worlds in `Order.AczelCone W`. -/
def root : AczelCone W := ⊥

/-- Definitional unfolding of `Order.AczelCone.root` as `⊥ : WithBot (Σ i, W i)`. -/
lemma root_def : (root : AczelCone W) = ⊥ := rfl

/-- Inclusion $\mathrm{inl}_i(w)$ of a world `w : W i` from the `i`-th summand into
`Order.AczelCone W`. -/
def inl (i : I) (w : W i) : AczelCone W := (⟨i, w⟩ : Σ i, W i)

/-- Definitional unfolding of `Order.AczelCone.inl`. -/
lemma inl_def (i : I) (w : W i) : inl (W := W) i w = (⟨i, w⟩ : Σ i, W i) := rfl

/-- `root` is distinct from every summand world `inl i w`. -/
@[simp] theorem root_ne_inl (i : I) (w : W i) : (root : AczelCone W) ≠ inl i w :=
  WithBot.bot_ne_coe

/-- Every summand world `inl i w` is distinct from `root`. -/
@[simp] theorem inl_ne_root (i : I) (w : W i) : inl (W := W) i w ≠ root :=
  WithBot.coe_ne_bot

/-- Same-fiber injectivity of `Order.AczelCone.inl i`. -/
theorem inl_injective (i : I) : Function.Injective (inl (W := W) i) :=
  WithBot.coe_injective.comp sigma_mk_injective

/-- Equality characterization for summand worlds across arbitrary indices `i, j : I`. -/
theorem inl_eq_inl_iff {i j : I} {w : W i} {u : W j} :
    inl i w = inl j u ↔ ∃ h : i = j, h ▸ w = u := by
  refine ⟨fun h ↦ ?_, fun ⟨h, hwu⟩ ↦ by subst h; exact congrArg (inl i) hwu⟩
  rcases Sigma.mk.inj (WithBot.coe_injective h) with ⟨rfl, hwu⟩
  exact ⟨rfl, eq_of_heq hwu⟩

/-- `Order.AczelCone W` is nontrivial whenever some summand `W i` is nonempty. -/
theorem nontrivial_of_exists_nonempty (h : ∃ i : I, Nonempty (W i)) :
    Nontrivial (AczelCone W) :=
  let ⟨i, ⟨w⟩⟩ := h
  ⟨⟨root, inl i w, root_ne_inl i w⟩⟩

/-- The bottom element `⊥` of `Order.AczelCone W` coincides with `Order.AczelCone.root`. -/
lemma bot_eq_root : (⊥ : AczelCone W) = root := rfl
end Basic
section Preorder
variable {I : Type v} {W : I → Type w} [∀ i, Preorder (W i)]

/-- The cone root `root` is below every world in `Order.AczelCone W`. -/
@[simp] theorem root_le (x : AczelCone W) : root ≤ x := bot_le

/-- No summand world `inl i w` is below `root`. -/
theorem not_inl_le_root (i : I) (w : W i) : ¬ (inl (W := W) i w ≤ root) :=
  WithBot.not_coe_le_bot _

/-- Across arbitrary summand indices `i, j : I`, `inl i w ≤ inl j u` holds iff `i = j` and `w` is
below `u` along the fiber transport. -/
@[grind =] theorem inl_le_inl_iff_exists {i j : I} {w : W i} {u : W j} :
    inl (W := W) i w ≤ inl j u ↔ ∃ h : i = j, h ▸ w ≤ u := by
  rw [inl_def, inl_def, WithBot.coe_le_coe, Sigma.le_def]

/-- Within a single summand `W i`, `inl i w ≤ inl i u` holds if and only if `w ≤ u`. -/
@[simp, grind =] theorem inl_le_inl_iff {i : I} {w u : W i} :
    inl (W := W) i w ≤ inl i u ↔ w ≤ u := by
  rw [inl_def, inl_def, WithBot.coe_le_coe, Sigma.mk_le_mk_iff]

/-- Distinct summands of `Order.AczelCone W` are order-incomparable. -/
theorem not_inl_le_inl_of_ne {i j : I} (hij : i ≠ j) (w : W i) (u : W j) :
    ¬ (inl (W := W) i w ≤ inl j u) := fun h ↦
  let ⟨heq, _⟩ := inl_le_inl_iff_exists.mp h
  hij heq

/-- Monotonicity of the `i`-th summand inclusion `Order.AczelCone.inl i`. -/
theorem monotone_inl (i : I) : Monotone (inl (W := W) i) := fun _ _ hle ↦
  inl_le_inl_iff.mpr hle

/-- Every summand inclusion `Order.AczelCone.inl i : W i → Order.AczelCone W` as a
`PseudoEpimorphism` ($p$-morphism). -/
def inlPseudoEpimorphism (i : I) : PseudoEpimorphism (W i) (AczelCone W) where
  toOrderHom := ⟨inl i, monotone_inl i⟩
  exists_map_eq_of_map_le' w x hle := by
    induction x using WithBot.recBotCoe with
    | bot => exact (not_inl_le_root i w hle).elim
    | coe a =>
      rcases a with ⟨j, u⟩
      rcases inl_le_inl_iff_exists.mp hle with ⟨rfl, hwu⟩
      exact ⟨u, hwu, rfl⟩

/-- Underlying coercion of `Order.AczelCone.inlPseudoEpimorphism i` is `Order.AczelCone.inl i`. -/
@[simp, grind =] lemma coe_inlPseudoEpimorphism (i : I) :
    (inlPseudoEpimorphism (W := W) i : W i → AczelCone W) = inl i := rfl

/-- Pointwise evaluation of `Order.AczelCone.inlPseudoEpimorphism i` at `w : W i`. -/
@[simp, grind =] lemma inlPseudoEpimorphism_apply (i : I) (w : W i) :
    inlPseudoEpimorphism (W := W) i w = inl i w := rfl
end Preorder
end AczelCone
section SaturatedConeValuation
variable {P : Type u} {I : Type v} {W : I → Type w} [∀ i, Preorder (W i)]

/-- The saturated persistent valuation $V_{\mathrm{sat}} : P \to \mathcal{U}(\mathrm{Cone}_i W_i)$
gluing persistent valuations `V : ∀ i, P → UpperSet (W i)`: an atomic variable `p` holds at
`inl i w` iff `w ∈ V i p`, and holds at `root` iff `w ∈ V i p` for every `i : I` and `w : W i`. -/
def saturatedConeValuation (V : ∀ i, P → UpperSet (W i)) (p : P) : UpperSet (AczelCone W) where
  carrier := {x | match x with
    | ⊥ => ∀ (i : I) (w : W i), w ∈ V i p
    | (⟨i, w⟩ : Σ i, W i) => w ∈ V i p}
  upper' a b hab ha := by
    induction a using WithBot.recBotCoe with
    | bot =>
      induction b using WithBot.recBotCoe with
      | bot => exact ha
      | coe b => exact ha b.1 b.2
    | coe a =>
      rcases a with ⟨i, w⟩
      induction b using WithBot.recBotCoe with
      | bot => exact (AczelCone.not_inl_le_root i w hab).elim
      | coe b =>
        rcases b with ⟨j, u⟩
        rcases AczelCone.inl_le_inl_iff_exists.mp hab with ⟨rfl, hwu⟩
        exact (V i p).upper hwu ha

/-- Membership of `root` in `Order.saturatedConeValuation V p` holds iff `p` holds everywhere in
every summand `W i`. -/
@[simp, grind =] theorem root_mem_saturatedConeValuation_iff (V : ∀ i, P → UpperSet (W i))
    (p : P) : AczelCone.root ∈ saturatedConeValuation V p ↔ ∀ (i : I) (w : W i), w ∈ V i p :=
  Iff.rfl

/-- Membership of `inl i w` in `Order.saturatedConeValuation V p` agrees with `w ∈ V i p`. -/
@[simp, grind =] theorem inl_mem_saturatedConeValuation_iff (V : ∀ i, P → UpperSet (W i))
    (p : P) (i : I) (w : W i) : AczelCone.inl i w ∈ saturatedConeValuation V p ↔ w ∈ V i p :=
  Iff.rfl

/-- Pulling back `Order.saturatedConeValuation V p` along the `i`-th summand inclusion recovers
`V i p`. -/
@[simp, grind =] theorem comap_saturatedConeValuation (V : ∀ i, P → UpperSet (W i))
    (i : I) (p : P) :
    UpperSet.comap (OrderHom.ofClass (AczelCone.inlPseudoEpimorphism (W := W) i))
      (saturatedConeValuation V p) = V i p := by
  ext w
  rfl
end SaturatedConeValuation
end Order

/-! ### Harrop Formulas (Rasiowa–Harrop Disjunction-Free Positive Premises) -/

namespace IntFormula
section Harrop
variable {P : Type u} {Q : Type v}

/-- Inductive predicate characterizing Harrop formulas (Rasiowa–Harrop disjunction-free positive
premises) in `IntFormula P`: atomic variables and `⊥` are Harrop, conjunction preserves Harropness,
and `φ → ψ` is Harrop whenever its consequent `ψ` is Harrop (for any antecedent `φ`). -/
inductive IsHarrop : IntFormula P → Prop where
  /-- Atomic propositional variables `var p` are Harrop. -/
  | var (p : P) : IsHarrop (.var p)
  /-- Falsum `bot` is Harrop. -/
  | bot : IsHarrop .bot
  /-- Conjunctions of Harrop formulas are Harrop. -/
  | and {φ ψ : IntFormula P} : IsHarrop φ → IsHarrop ψ → IsHarrop (φ.and ψ)
  /-- An implication `φ.imp ψ` with an arbitrary antecedent `φ` and Harrop consequent `ψ` is
  Harrop. -/
  | imp (φ : IntFormula P) {ψ : IntFormula P} : IsHarrop ψ → IsHarrop (φ.imp ψ)

/-- Atomic variables are Harrop formulas. -/
@[simp, grind .] theorem isHarrop_var (p : P) : (var p).IsHarrop := .var p

/-- Falsum `bot` is a Harrop formula. -/
@[simp, grind .] theorem isHarrop_bot : (bot : IntFormula P).IsHarrop := .bot

/-- A conjunction `φ.and ψ` is Harrop if and only if both `φ` and `ψ` are Harrop. -/
@[simp, grind =] theorem isHarrop_and_iff {φ ψ : IntFormula P} :
    (φ.and ψ).IsHarrop ↔ φ.IsHarrop ∧ ψ.IsHarrop :=
  ⟨fun h ↦ by cases h with | and h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ .and h₁ h₂⟩

/-- An implication `φ.imp ψ` is Harrop if and only if its consequent `ψ` is Harrop. -/
@[simp, grind =] theorem isHarrop_imp_iff {φ ψ : IntFormula P} :
    (φ.imp ψ).IsHarrop ↔ ψ.IsHarrop :=
  ⟨fun h ↦ by cases h with | imp _ hψ => exact hψ, .imp φ⟩

/-- No syntactic disjunction `φ.or ψ` is a Harrop formula. -/
@[simp] theorem not_isHarrop_or (φ ψ : IntFormula P) : ¬ (φ.or ψ).IsHarrop := nofun

/-- Syntactic verum `top` is a Harrop formula. -/
@[simp, grind .] theorem isHarrop_top : (top : IntFormula P).IsHarrop := .imp bot .bot

/-- Every negated formula `φ.neg` (`φ → ⊥`) is a Harrop formula, regardless of `φ`. -/
@[simp, grind .] theorem isHarrop_neg (φ : IntFormula P) : φ.neg.IsHarrop := .imp φ .bot

/-- A bi-implication `φ.biimp ψ` is Harrop if and only if both `φ` and `ψ` are Harrop. -/
@[simp, grind =] theorem isHarrop_biimp_iff {φ ψ : IntFormula P} :
    (φ.biimp ψ).IsHarrop ↔ φ.IsHarrop ∧ ψ.IsHarrop := by
  rw [biimp_def, isHarrop_and_iff, isHarrop_imp_iff, isHarrop_imp_iff, and_comm]

/-- Variable renaming `IntFormula.map f` preserves and reflects `IntFormula.IsHarrop`. -/
@[simp, grind =] theorem isHarrop_map_iff (f : P → Q) {φ : IntFormula P} :
    (φ.map f).IsHarrop ↔ φ.IsHarrop := by
  induction φ <;> simp [*]

/-- Non-vacuity witness on the nontrivial carrier `IntFormula P`: there exists a Harrop formula. -/
theorem exists_isHarrop : ∃ φ : IntFormula P, φ.IsHarrop := ⟨top, isHarrop_top⟩

/-- Non-tautology witness on the nontrivial carrier `IntFormula P`: there exists a non-Harrop
formula. -/
theorem exists_not_isHarrop : ∃ φ : IntFormula P, ¬ φ.IsHarrop :=
  ⟨bot.or top, not_isHarrop_or bot top⟩
end Harrop

/-! ### Aczel Cone Summand Transfer and Harrop Root Persistence -/
section AczelConeForcing
variable {P : Type u} {I : Type v} {W : I → Type w} [∀ i, Preorder (W i)]

/-- **Aczel Cone Summand Forcing Transfer**: at any summand world `Order.AczelCone.inl i w`,
intuitionistic Kripke forcing under `Order.saturatedConeValuation V` coincides with forcing in the
summand `(W i, V i)` for every formula `χ : IntFormula P`. -/
@[simp, grind =] theorem forces_saturatedConeValuation_inl_iff (V : ∀ i, P → UpperSet (W i))
    (i : I) (w : W i) (χ : IntFormula P) :
    Forces (Order.saturatedConeValuation V) (Order.AczelCone.inl i w) χ ↔ Forces (V i) w χ := by
  have h := forces_comap_iff (Order.AczelCone.inlPseudoEpimorphism (W := W) i)
    (Order.saturatedConeValuation V) w χ
  simpa only [Order.comap_saturatedConeValuation, Order.AczelCone.inlPseudoEpimorphism_apply] using
    h.symm

/-- Global validity of `χ` in the Aczel cone implies global validity of `χ` in every summand
`(W i, V i)`. -/
theorem validInKripke_saturatedConeValuation_imp_validInKripke {V : ∀ i, P → UpperSet (W i)}
    {χ : IntFormula P} (hvalid : ValidInKripke (Order.saturatedConeValuation V) χ) (i : I) :
    ValidInKripke (V i) χ := fun w ↦
  (forces_saturatedConeValuation_inl_iff V i w χ).mp (hvalid (Order.AczelCone.inl i w))

/-- **Harrop Root Persistence**: if the disjoint union `Σ i, W i` is nonempty, then every Harrop
formula `θ` globally valid in `(W i, V i)` for all `i : I` is forced at the root of the Aczel cone
under `Order.saturatedConeValuation V`. -/
theorem IsHarrop.forces_saturatedConeValuation_root [hne : Nonempty (Σ i, W i)]
    {V : ∀ i, P → UpperSet (W i)} {θ : IntFormula P} (hθ : θ.IsHarrop)
    (hvalid : ∀ i : I, ValidInKripke (V i) θ) :
    Forces (Order.saturatedConeValuation V) Order.AczelCone.root θ := by
  induction hθ with
  | var p =>
    rw [forces_var, Order.root_mem_saturatedConeValuation_iff]
    exact fun i w ↦ hvalid i w
  | bot =>
    obtain ⟨⟨i₀, w₀⟩⟩ := hne
    exact (forces_bot (V i₀) w₀ (hvalid i₀ w₀)).elim
  | and _ _ ih₁ ih₂ =>
    exact ⟨ih₁ fun i w ↦ (hvalid i w).1, ih₂ fun i w ↦ (hvalid i w).2⟩
  | imp φ _ ihψ =>
    intro x _ hxφ
    induction x using WithBot.recBotCoe with
    | bot =>
      refine ihψ fun i w ↦ ?_
      have hwi : Forces (V i) w φ :=
        (forces_saturatedConeValuation_inl_iff V i w φ).mp
          (hxφ.mono (Order.AczelCone.root_le (Order.AczelCone.inl i w)))
      exact hvalid i w le_rfl hwi
    | coe a =>
      rcases a with ⟨i, w⟩
      have hwi : Forces (V i) w φ := (forces_saturatedConeValuation_inl_iff V i w φ).mp hxφ
      exact (forces_saturatedConeValuation_inl_iff V i w _).mpr (hvalid i w le_rfl hwi)

/-- **Harrop Cone Validity**: over a nonempty family of worlds `Nonempty (Σ i, W i)`, every Harrop
formula `θ` valid in every summand `(W i, V i)` is globally valid on the Aczel cone under
`Order.saturatedConeValuation V`. -/
theorem IsHarrop.validInKripke_saturatedConeValuation [Nonempty (Σ i, W i)]
    {V : ∀ i, P → UpperSet (W i)} {θ : IntFormula P} (hθ : θ.IsHarrop)
    (hvalid : ∀ i : I, ValidInKripke (V i) θ) :
    ValidInKripke (Order.saturatedConeValuation V) θ := fun x ↦
  (hθ.forces_saturatedConeValuation_root hvalid).mono (Order.AczelCone.root_le x)
end AczelConeForcing
end IntFormula

/-! ### Harrop Disjunction Property, Pure Disjunction Property, and Separation Witnesses -/

namespace IntProvable
section DisjunctionProperty
variable {P : Type u}

private abbrev BinaryConeWorld (W₁ W₂ : Type u) : Bool → Type u
  | false => W₁
  | true => W₂

private instance instPartialOrderBinaryConeWorld (W₁ W₂ : Type u) [PartialOrder W₁]
    [PartialOrder W₂] : ∀ b : Bool, PartialOrder (BinaryConeWorld W₁ W₂ b)
  | false => inferInstanceAs (PartialOrder W₁)
  | true => inferInstanceAs (PartialOrder W₂)

private def binaryConeVal {W₁ W₂ : Type u} [PartialOrder W₁] [PartialOrder W₂]
    (V₁ : P → UpperSet W₁) (V₂ : P → UpperSet W₂) :
    ∀ b : Bool, P → UpperSet (BinaryConeWorld W₁ W₂ b)
  | false => V₁
  | true => V₂

/-- **Harrop Disjunction Property**: for any intuitionistic theory `Γ : Set (IntFormula P)`
consisting entirely of Harrop formulas and any `φ ψ : IntFormula P`, `Γ` intuitionistically proves
`φ ∨ ψ` if and only if `Γ` intuitionistically proves `φ` or `Γ` intuitionistically proves `ψ`. -/
theorem or_iff_of_forall_isHarrop {Γ : Set (IntFormula P)}
    (hΓ : ∀ θ ∈ Γ, θ.IsHarrop) {φ ψ : IntFormula P} :
    IntProvable Γ (φ.or ψ) ↔ IntProvable Γ φ ∨ IntProvable Γ ψ := by
  refine ⟨fun hor ↦ ?_, fun h ↦ h.elim (.mp (.axD1 φ ψ)) (.mp (.axD2 φ ψ))⟩
  classical
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hnφ, hnψ⟩
  rw [iff_forall_partialOrder_validInKripke] at hnφ hnψ
  push Not at hnφ hnψ
  rcases hnφ with ⟨W₁, inst₁, V₁, hΓ₁, hnv₁⟩
  rcases hnψ with ⟨W₂, inst₂, V₂, hΓ₂, hnv₂⟩
  rw [IntFormula.validInKripke_iff] at hnv₁ hnv₂
  push Not at hnv₁ hnv₂
  rcases hnv₁ with ⟨w₁, hnw₁⟩
  rcases hnv₂ with ⟨w₂, hnw₂⟩
  let V := binaryConeVal V₁ V₂
  have hne : Nonempty (Σ b : Bool, BinaryConeWorld W₁ W₂ b) := ⟨⟨false, w₁⟩⟩
  have hconeΓ : ∀ θ ∈ Γ, IntFormula.ValidInKripke (Order.saturatedConeValuation V) θ :=
    fun θ hθ ↦ (hΓ θ hθ).validInKripke_saturatedConeValuation fun
      | false => hΓ₁ θ hθ
      | true => hΓ₂ θ hθ
  have hroot : IntFormula.Forces (Order.saturatedConeValuation V) Order.AczelCone.root (φ.or ψ) :=
    hor.validInKripke_of_forall_validInKripke hconeΓ Order.AczelCone.root
  rcases hroot with hφ | hψ
  · have hw₁ : IntFormula.Forces V₁ w₁ φ :=
      (IntFormula.forces_saturatedConeValuation_inl_iff V false w₁ φ).mp
        (hφ.mono (Order.AczelCone.root_le (Order.AczelCone.inl (W := BinaryConeWorld W₁ W₂)
          false w₁)))
    exact hnw₁ hw₁
  · have hw₂ : IntFormula.Forces V₂ w₂ ψ :=
      (IntFormula.forces_saturatedConeValuation_inl_iff V true w₂ ψ).mp
        (hψ.mono (Order.AczelCone.root_le (Order.AczelCone.inl (W := BinaryConeWorld W₁ W₂)
          true w₂)))
    exact hnw₂ hw₂

/-- **Pure Disjunction Property of Intuitionistic Propositional Logic**: `∅ ⊢_IPC φ ∨ ψ` holds if
and only if `∅ ⊢_IPC φ` or `∅ ⊢_IPC ψ`. -/
@[simp] theorem empty_or_iff {φ ψ : IntFormula P} :
    IntProvable (∅ : Set (IntFormula P)) (φ.or ψ) ↔
      IntProvable (∅ : Set (IntFormula P)) φ ∨ IntProvable (∅ : Set (IntFormula P)) ψ :=
  or_iff_of_forall_isHarrop fun _ ↦ False.elim
end DisjunctionProperty
end IntProvable

namespace ClassicIntProvable
section ClassicalFailure
variable {P : Type u}

/-- No atomic propositional variable `var p` is classically provable from `∅` (refuted by
`p ↦ false` in `Bool`). -/
theorem not_classicIntProvable_empty_var (p : P) :
    ¬ ClassicIntProvable (∅ : Set (IntFormula P)) (.var p) := fun h ↦
  Bool.false_ne_true (h.eval_eq_top (v := fun _ ↦ false) (IntFormula.modelsTheory_empty _))

/-- No negated atomic propositional variable `(var p).neg` is classically provable from `∅`
(refuted by `p ↦ true` in `Bool`). -/
theorem not_classicIntProvable_empty_neg_var (p : P) :
    ¬ ClassicIntProvable (∅ : Set (IntFormula P)) (IntFormula.var p).neg := fun h ↦ by
  have heval := h.eval_eq_top (v := fun _ ↦ true) (IntFormula.modelsTheory_empty _)
  simp at heval

/-- Classical failure of the disjunction property: for every variable `p : P`, classical logic
proves `p ∨ ¬p` from `∅` while proving neither `p` nor `¬p` from `∅`. -/
theorem disjunction_property_counterexample (p : P) :
    ClassicIntProvable (∅ : Set (IntFormula P)) ((IntFormula.var p).or (IntFormula.var p).neg) ∧
      ¬ ClassicIntProvable (∅ : Set (IntFormula P)) (.var p) ∧
      ¬ ClassicIntProvable (∅ : Set (IntFormula P)) (IntFormula.var p).neg :=
  ⟨em (.var p), not_classicIntProvable_empty_var p, not_classicIntProvable_empty_neg_var p⟩
end ClassicalFailure
end ClassicIntProvable

namespace IntProvable
section NonHarropFailure
variable {P : Type u}

/-- The singleton excluded-middle theory `{p ∨ ¬p}` does not intuitionistically prove `p`. -/
theorem not_intProvable_em_singleton_var (p : P) :
    ¬ IntProvable {(IntFormula.var p).or (IntFormula.var p).neg} (.var p) := fun h ↦
  ClassicIntProvable.not_classicIntProvable_empty_var p
    (h.toClassic.of_forall_provable fun _ hmem ↦
      (Set.mem_singleton_iff.mp hmem) ▸ ClassicIntProvable.em (.var p))

/-- The singleton excluded-middle theory `{p ∨ ¬p}` does not intuitionistically prove `¬p`. -/
theorem not_intProvable_em_singleton_neg_var (p : P) :
    ¬ IntProvable {(IntFormula.var p).or (IntFormula.var p).neg} (IntFormula.var p).neg := fun h ↦
  ClassicIntProvable.not_classicIntProvable_empty_neg_var p
    (h.toClassic.of_forall_provable fun _ hmem ↦
      (Set.mem_singleton_iff.mp hmem) ▸ ClassicIntProvable.em (.var p))

/-- Sharpness of the Harrop hypothesis in `IntProvable.or_iff_of_forall_isHarrop`: for any variable
`p : P`, the non-Harrop intuitionistic theory `Γ = {p ∨ ¬p}` proves `p ∨ ¬p` without proving either
`p` or `¬p`. -/
theorem non_harrop_disjunction_counterexample (p : P) :
    let emForm : IntFormula P := (IntFormula.var p).or (IntFormula.var p).neg
    ¬ emForm.IsHarrop ∧
      IntProvable {emForm} emForm ∧
      ¬ IntProvable {emForm} (.var p) ∧
      ¬ IntProvable {emForm} (IntFormula.var p).neg :=
  ⟨IntFormula.not_isHarrop_or _ _, .hyp (Set.mem_singleton _),
    not_intProvable_em_singleton_var p, not_intProvable_em_singleton_neg_var p⟩
end NonHarropFailure
end IntProvable
