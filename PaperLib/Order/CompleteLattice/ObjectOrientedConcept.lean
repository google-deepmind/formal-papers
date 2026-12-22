module

public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import PaperLib.Order.DoubleBooleanAlgebra.Basic
public import Mathlib.Order.Concept

/-!
# Modal Operators and Object-Oriented Concepts, Semiconcepts, and Protoconcepts

This module develops Düntsch–Gediga–Yao modal/rough approximation operators
$(A^\blacksquare, A^\blacklozenge, B^\square, B^\lozenge)$ associated to a formal context
$r : \alpha \to \beta \to \mathrm{Prop}$, together with Wille's algebras of classical
protoconcepts and semiconcepts (`Protoconcept`, `Semiconcept`) and the Yao–Howlader–Banerjee
theories of object-oriented concepts, semiconcepts, and protoconcepts (`ObjOrientedConcept`,
`ObjOrientedSemiconcept`, `ObjOrientedProtoconcept`).

## Main declarations

- Modal/rough approximation operators: `objNec`, `objPos`, `propNec`, `propPos`, Galois
  connections `gc_propPos_objNec` and `gc_objPos_propNec`, monotonicity, union/intersection/empty/
  univ/sUnion/sInter preservation, complement dualities, complementary-relation bridges to
  `upperPolar` and `lowerPolar`, triple-operator identities, interior/closure operators
  `objOrientedInterior` (`Order.IsIdempotentPosetComonad`) and `objOrientedClosure`
  (`ClosureOperator`), function/bijection specializations, and context-isomorphism equivariance.
- Classical Wille protoconcepts and semiconcepts: `Protoconcept`, `Semiconcept`, their
  `DoubleBooleanAlgebra` instances, `IsFullyContextual (Protoconcept α β r)`,
  `IsPure (Semiconcept α β r)`, quasi-order characterizations `dbaLE_iff`, and pure-subalgebra
  isomorphism `Semiconcept.isoPureSubalgebra`.
- Object-oriented concepts, semiconcepts, and protoconcepts: `ObjOrientedConcept` (with
  `CompleteLattice` and canonical order isomorphism `ObjOrientedConcept.orderIsoConceptComplDual`
  to `(Concept α β (fun x y ↦ ¬ r x y))ᵒᵈ`), `ObjOrientedSemiconcept`, `ObjOrientedProtoconcept`,
  their `DoubleBooleanAlgebra` instances, `IsFullyContextual (ObjOrientedProtoconcept α β r)`,
  `IsPure (ObjOrientedSemiconcept α β r)`, quasi-order characterizations `dbaLE_iff`, the pure
  subalgebra isomorphism `ObjOrientedSemiconcept.isoPureSubalgebra`, complementary-context
  isomorphisms `Protoconcept.isoObjOrientedProtoconceptCompl` and
  `Semiconcept.isoObjOrientedSemiconceptCompl`, and context-isomorphism transports
  `ObjOrientedProtoconcept.isoOfContextIso` and `ObjOrientedSemiconcept.isoOfContextIso`.
- Concrete finite witness: `exists_finite_ooProtoconcept_separation` on `Fin 2 × Fin 2`
  demonstrating that `ObjOrientedProtoconcept` is nontrivial, fully contextual, and not pure,
  while `ObjOrientedSemiconcept` is nontrivial, pure, and not fully contextual.

## References

* Prosenjit Howlader, Mohua Banerjee, *Topological Representation of Double Boolean Algebras*,
  arXiv:2103.11387 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Concept

open Function Set Order
open scoped Order.DoubleBooleanAlgebra
/-! ### Modal / rough approximation operators of a formal context -/

section ModalApprox

variable {α β : Type*} (r : α → β → Prop)

/-- The object-necessity operator $A_r^\blacksquare := \{y \in \beta \mid \forall x,\, r\,x\,y
\to x \in A\}$. -/
def objNec (A : Set α) : Set β := { y : β | ∀ ⦃x : α⦄, r x y → x ∈ A }

/-- The object-possibility operator $A_r^\blacklozenge := \{y \in \beta \mid \exists x \in A,\,
r\,x\,y\}$. -/
def objPos (A : Set α) : Set β := { y : β | ∃ x ∈ A, r x y }

/-- The property-necessity operator $B_r^\square := \{x \in \alpha \mid \forall y,\, r\,x\,y
\to y \in B\}$. -/
def propNec (B : Set β) : Set α := { x : α | ∀ ⦃y : β⦄, r x y → y ∈ B }

/-- The property-possibility operator $B_r^\lozenge := \{x \in \alpha \mid \exists y \in B,\,
r\,x\,y\}$. -/
def propPos (B : Set β) : Set α := { x : α | ∃ y ∈ B, r x y }

/-- Definitional unfolding of `objNec`. -/
theorem objNec_def (A : Set α) : objNec r A = { y : β | ∀ ⦃x : α⦄, r x y → x ∈ A } := rfl

/-- Definitional unfolding of `objPos`. -/
theorem objPos_def (A : Set α) : objPos r A = { y : β | ∃ x ∈ A, r x y } := rfl

/-- Definitional unfolding of `propNec`. -/
theorem propNec_def (B : Set β) : propNec r B = { x : α | ∀ ⦃y : β⦄, r x y → y ∈ B } := rfl

/-- Definitional unfolding of `propPos`. -/
theorem propPos_def (B : Set β) : propPos r B = { x : α | ∃ y ∈ B, r x y } := rfl

@[simp, grind =] theorem mem_objNec_iff {A : Set α} {y : β} :
    y ∈ objNec r A ↔ ∀ ⦃x : α⦄, r x y → x ∈ A := Iff.rfl
@[simp, grind =] theorem mem_objPos_iff {A : Set α} {y : β} :
    y ∈ objPos r A ↔ ∃ x ∈ A, r x y := Iff.rfl
@[simp, grind =] theorem mem_propNec_iff {B : Set β} {x : α} :
    x ∈ propNec r B ↔ ∀ ⦃y : β⦄, r x y → y ∈ B := Iff.rfl
@[simp, grind =] theorem mem_propPos_iff {B : Set β} {x : α} :
    x ∈ propPos r B ↔ ∃ y ∈ B, r x y := Iff.rfl

/-- Symmetry between `propNec` and `objNec` under relation transposition. -/
theorem propNec_swap (A : Set α) : propNec (Function.swap r) A = objNec r A := rfl
/-- Symmetry between `propPos` and `objPos` under relation transposition. -/
theorem propPos_swap (A : Set α) : propPos (Function.swap r) A = objPos r A := rfl
/-- Symmetry between `objNec` and `propNec` under relation transposition. -/
theorem objNec_swap (B : Set β) : objNec (Function.swap r) B = propNec r B := rfl
/-- Symmetry between `objPos` and `propPos` under relation transposition. -/
theorem objPos_swap (B : Set β) : objPos (Function.swap r) B = propPos r B := rfl

/-- The fundamental Galois connection $B_r^\lozenge \subseteq A \iff B \subseteq A_r^\blacksquare$
between `propPos r` and `objNec r`. -/
theorem gc_propPos_objNec : GaloisConnection (propPos r) (objNec r) := fun _ _ ↦
  ⟨fun h y hy _ hxy ↦ h ⟨y, hy, hxy⟩, fun h _ ⟨_, hy, hxy⟩ ↦ h hy hxy⟩

/-- The dual Galois connection $A_r^\blacklozenge \subseteq B \iff A \subseteq B_r^\square$
between `objPos r` and `propNec r`. -/
theorem gc_objPos_propNec : GaloisConnection (objPos r) (propNec r) :=
  gc_propPos_objNec (Function.swap r)

/-- Monotonicity of `objNec r`. -/
theorem objNec_mono : Monotone (objNec r) := (gc_propPos_objNec r).monotone_u
/-- Monotonicity of `objPos r`. -/
theorem objPos_mono : Monotone (objPos r) := (gc_objPos_propNec r).monotone_l
/-- Monotonicity of `propNec r`. -/
theorem propNec_mono : Monotone (propNec r) := (gc_objPos_propNec r).monotone_u
/-- Monotonicity of `propPos r`. -/
theorem propPos_mono : Monotone (propPos r) := (gc_propPos_objNec r).monotone_l

@[simp, grind =] theorem propNec_inter (B₁ B₂ : Set β) :
    propNec r (B₁ ∩ B₂) = propNec r B₁ ∩ propNec r B₂ := (gc_objPos_propNec r).u_inf
@[simp, grind =] theorem propPos_union (B₁ B₂ : Set β) :
    propPos r (B₁ ∪ B₂) = propPos r B₁ ∪ propPos r B₂ := (gc_propPos_objNec r).l_sup
@[simp, grind =] theorem objNec_inter (A₁ A₂ : Set α) :
    objNec r (A₁ ∩ A₂) = objNec r A₁ ∩ objNec r A₂ := (gc_propPos_objNec r).u_inf
@[simp, grind =] theorem objPos_union (A₁ A₂ : Set α) :
    objPos r (A₁ ∪ A₂) = objPos r A₁ ∪ objPos r A₂ := (gc_objPos_propNec r).l_sup
@[simp, grind =] theorem propNec_univ : propNec r univ = univ := (gc_objPos_propNec r).u_top
@[simp, grind =] theorem propPos_empty : propPos r ∅ = ∅ := (gc_propPos_objNec r).l_bot
@[simp, grind =] theorem objNec_univ : objNec r univ = univ := (gc_propPos_objNec r).u_top
@[simp, grind =] theorem objPos_empty : objPos r ∅ = ∅ := (gc_objPos_propNec r).l_bot

/-- `propPos r` preserves arbitrary unions. -/
theorem propPos_sUnion (S : Set (Set β)) : propPos r (⋃₀ S) = ⋃ B ∈ S, propPos r B := by
  ext x
  simp only [mem_propPos_iff, mem_sUnion, mem_iUnion]
  exact ⟨fun ⟨y, ⟨B, hBS, hyB⟩, hxy⟩ ↦ ⟨B, hBS, y, hyB, hxy⟩,
    fun ⟨B, hBS, y, hyB, hxy⟩ ↦ ⟨y, ⟨B, hBS, hyB⟩, hxy⟩⟩

/-- `objPos r` preserves arbitrary unions. -/
theorem objPos_sUnion (S : Set (Set α)) : objPos r (⋃₀ S) = ⋃ A ∈ S, objPos r A :=
  propPos_sUnion (Function.swap r) S
/-- `propNec r` preserves arbitrary intersections. -/
theorem propNec_sInter (S : Set (Set β)) : propNec r (⋂₀ S) = ⋂ B ∈ S, propNec r B := by
  ext x
  simp only [mem_propNec_iff, mem_sInter, mem_iInter]
  exact ⟨fun h B hBS y hxy ↦ h hxy B hBS, fun h y hxy B hBS ↦ h B hBS hxy⟩
/-- `objNec r` preserves arbitrary intersections. -/
theorem objNec_sInter (S : Set (Set α)) : objNec r (⋂₀ S) = ⋂ A ∈ S, objNec r A :=
  propNec_sInter (Function.swap r) S

/-- Complement duality $B^\square = ((B^c)^\lozenge)^c$. -/
theorem propNec_eq_compl_propPos_compl (B : Set β) : propNec r B = (propPos r Bᶜ)ᶜ := by
  ext x
  simp only [mem_propNec_iff, mem_compl_iff, mem_propPos_iff]
  exact ⟨fun h ⟨y, hy, hxy⟩ ↦ hy (h hxy), fun h y hxy ↦ by_contra fun hy ↦ h ⟨y, hy, hxy⟩⟩
/-- Complement duality $A^\blacksquare = ((A^c)^\blacklozenge)^c$. -/
theorem objNec_eq_compl_objPos_compl (A : Set α) : objNec r A = (objPos r Aᶜ)ᶜ :=
  propNec_eq_compl_propPos_compl (Function.swap r) A
/-- Complement duality $B^\lozenge = ((B^c)^\square)^c$. -/
theorem propPos_eq_compl_propNec_compl (B : Set β) : propPos r B = (propNec r Bᶜ)ᶜ := by
  rw [propNec_eq_compl_propPos_compl, compl_compl, compl_compl]
/-- Complement duality $A^\blacklozenge = ((A^c)^\blacksquare)^c$. -/
theorem objPos_eq_compl_objNec_compl (A : Set α) : objPos r A = (objNec r Aᶜ)ᶜ :=
  propPos_eq_compl_propNec_compl (Function.swap r) A

/-- Complementary-relation bridge: $A_r^\blacksquare = (A^c)'_{\neg r}$. -/
theorem objNec_eq_upperPolar_compl (A : Set α) :
    objNec r A = upperPolar (fun x y ↦ ¬ r x y) Aᶜ := by
  ext y
  simp only [mem_objNec_iff, mem_upperPolar_iff, mem_compl_iff]
  exact ⟨fun h x hx hxy ↦ hx (h hxy), fun h x hxy ↦ by_contra fun hx ↦ h hx hxy⟩
/-- Complementary-relation bridge: $B_r^\square = (B^c)'_{\neg r}$. -/
theorem propNec_eq_lowerPolar_compl (B : Set β) :
    propNec r B = lowerPolar (fun x y ↦ ¬ r x y) Bᶜ :=
  objNec_eq_upperPolar_compl (Function.swap r) B
/-- Complementary-relation bridge: $A_r^\blacklozenge = (A'_{\neg r})^c$. -/
theorem objPos_eq_compl_upperPolar_compl (A : Set α) :
    objPos r A = (upperPolar (fun x y ↦ ¬ r x y) A)ᶜ := by
  rw [objPos_eq_compl_objNec_compl, objNec_eq_upperPolar_compl, compl_compl]
/-- Complementary-relation bridge: $B_r^\lozenge = (B'_{\neg r})^c$. -/
theorem propPos_eq_compl_lowerPolar_compl (B : Set β) :
    propPos r B = (lowerPolar (fun x y ↦ ¬ r x y) B)ᶜ :=
  objPos_eq_compl_upperPolar_compl (Function.swap r) B

/-- Triple-operator identity: $B^{\lozenge\blacksquare\lozenge} = B^\lozenge$. -/
@[simp, grind =] theorem propPos_objNec_propPos (B : Set β) :
    propPos r (objNec r (propPos r B)) = propPos r B :=
  (gc_propPos_objNec r).l_u_l_eq_l B

/-- Triple-operator identity: $A^{\blacksquare\lozenge\blacksquare} = A^\blacksquare$. -/
@[simp, grind =] theorem objNec_propPos_objNec (A : Set α) :
    objNec r (propPos r (objNec r A)) = objNec r A :=
  (gc_propPos_objNec r).u_l_u_eq_u A

/-- Triple-operator identity: $A^{\blacklozenge\square\blacklozenge} = A^\blacklozenge$. -/
@[simp, grind =] theorem objPos_propNec_objPos (A : Set α) :
    objPos r (propNec r (objPos r A)) = objPos r A :=
  (gc_objPos_propNec r).l_u_l_eq_l A

/-- Triple-operator identity: $B^{\square\blacklozenge\square} = B^\square$. -/
@[simp, grind =] theorem propNec_objPos_propNec (B : Set β) :
    propNec r (objPos r (propNec r B)) = propNec r B :=
  (gc_objPos_propNec r).u_l_u_eq_u B

/-- Contraction (deflationarity): $A^{\blacksquare\lozenge} \subseteq A$. -/
theorem propPos_objNec_subset (A : Set α) : propPos r (objNec r A) ⊆ A :=
  (gc_propPos_objNec r).l_u_le A

/-- Extension (inflationarity): $B \subseteq B^{\lozenge\blacksquare}$. -/
theorem subset_objNec_propPos (B : Set β) : B ⊆ objNec r (propPos r B) :=
  (gc_propPos_objNec r).le_u_l B

/-- Idempotence of the object-oriented interior operator:
$A^{\blacksquare\lozenge\blacksquare\lozenge} = A^{\blacksquare\lozenge}$. -/
@[grind =] theorem propPos_objNec_idem (A : Set α) :
    propPos r (objNec r (propPos r (objNec r A))) = propPos r (objNec r A) := by
  rw [objNec_propPos_objNec]

/-- Idempotence of the object-oriented closure operator:
$B^{\lozenge\blacksquare\lozenge\blacksquare} = B^{\lozenge\blacksquare}$. -/
@[grind =] theorem objNec_propPos_idem (B : Set β) :
    objNec r (propPos r (objNec r (propPos r B))) = objNec r (propPos r B) := by
  rw [propPos_objNec_propPos]

/-- The object-oriented interior operator $A \mapsto A^{\blacksquare\lozenge}$ on `Set α`,
forming an idempotent poset comonad. -/
def objOrientedInterior (A : Set α) : Set α := propPos r (objNec r A)

/-- Definitional unfolding of `objOrientedInterior`. -/
theorem objOrientedInterior_def (A : Set α) :
    objOrientedInterior r A = propPos r (objNec r A) := rfl

/-- `objOrientedInterior r` is an idempotent poset comonad (interior operator) on `Set α`. -/
theorem isIdempotentPosetComonad_objOrientedInterior :
    Order.IsIdempotentPosetComonad (objOrientedInterior r) :=
  ⟨(propPos_mono r).comp (objNec_mono r), propPos_objNec_subset r, propPos_objNec_idem r⟩

/-- The object-oriented closure operator $B \mapsto B^{\lozenge\blacksquare}$ on `Set β`. -/
def objOrientedClosure : ClosureOperator (Set β) :=
  (gc_propPos_objNec r).closureOperator

@[simp, grind =] theorem objOrientedClosure_apply (B : Set β) :
    objOrientedClosure r B = objNec r (propPos r B) := rfl

/-- For the graph of a function $f : \alpha \to \beta$, $B^\lozenge = f^{-1}(B)$. -/
theorem propPos_graph (f : α → β) (B : Set β) :
    propPos (fun x y ↦ f x = y) B = f ⁻¹' B := by
  ext x
  simp only [mem_propPos_iff, mem_preimage]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy.symm ▸ hy, fun hx ↦ ⟨f x, hx, rfl⟩⟩

/-- For the graph of a function $f : \alpha \to \beta$, $B^\square = f^{-1}(B)$. -/
theorem propNec_graph (f : α → β) (B : Set β) :
    propNec (fun x y ↦ f x = y) B = f ⁻¹' B := by
  ext x
  simp only [mem_propNec_iff, mem_preimage]
  exact ⟨fun h ↦ h rfl, fun hx y hxy ↦ hxy ▸ hx⟩

/-- For the graph of a bijection $e : \alpha \simeq \beta$, $A^\blacklozenge = e(A)$. -/
theorem objPos_equiv (e : α ≃ β) (A : Set α) :
    objPos (fun x y ↦ e x = y) A = e '' A := by
  ext y
  simp only [mem_objPos_iff, mem_image]

/-- For the graph of a bijection $e : \alpha \simeq \beta$, $A^\blacksquare = e(A)$. -/
theorem objNec_equiv (e : α ≃ β) (A : Set α) :
    objNec (fun x y ↦ e x = y) A = e '' A := by
  ext y
  simp only [mem_objNec_iff, mem_image]
  refine ⟨fun h ↦ ⟨e.symm y, h (e.apply_symm_apply y), e.apply_symm_apply y⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩ x' hx'
  exact e.injective hx' ▸ hx

section ContextIsoEquivariance

variable {α₁ β₁ α₂ β₂ : Type*} {r₁ : α₁ → β₁ → Prop} {r₂ : α₂ → β₂ → Prop}

/-- Equivariance of `objNec` under a context isomorphism $(e_\alpha, e_\beta)$. -/
theorem objNec_image_equiv (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y)) (A : Set α₁) :
    objNec r₂ (eα '' A) = eβ '' objNec r₁ A := by
  ext y₂
  obtain ⟨y₁, rfl⟩ := eβ.surjective y₂
  simp only [mem_objNec_iff, mem_image]
  refine ⟨fun h ↦ ⟨y₁, fun x₁ hx₁ ↦ ?_, rfl⟩, ?_⟩
  · obtain ⟨x₁', hx₁', hEq⟩ := h ((hr x₁ y₁).1 hx₁)
    exact eα.injective hEq ▸ hx₁'
  · rintro ⟨y₁', hy₁', hEq⟩ x₂ hx₂
    obtain ⟨x₁, rfl⟩ := eα.surjective x₂
    have hy : y₁' = y₁ := eβ.injective hEq
    subst hy
    exact ⟨x₁, hy₁' ((hr x₁ y₁').2 hx₂), rfl⟩

/-- Equivariance of `objPos` under a context isomorphism $(e_\alpha, e_\beta)$. -/
theorem objPos_image_equiv (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y)) (A : Set α₁) :
    objPos r₂ (eα '' A) = eβ '' objPos r₁ A := by
  ext y₂
  obtain ⟨y₁, rfl⟩ := eβ.surjective y₂
  simp only [mem_objPos_iff, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨x₂, ⟨x₁, hx₁, rfl⟩, hrel⟩
    exact ⟨y₁, ⟨x₁, hx₁, (hr x₁ y₁).2 hrel⟩, rfl⟩
  · rintro ⟨y₁', ⟨x₁, hx₁, hrel⟩, hEq⟩
    have hy : y₁' = y₁ := eβ.injective hEq
    subst hy
    exact ⟨eα x₁, ⟨x₁, hx₁, rfl⟩, (hr x₁ y₁').1 hrel⟩

/-- Equivariance of `propNec` under a context isomorphism $(e_\alpha, e_\beta)$. -/
theorem propNec_image_equiv (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y)) (B : Set β₁) :
    propNec r₂ (eβ '' B) = eα '' propNec r₁ B :=
  objNec_image_equiv eβ eα (fun y x ↦ hr x y) B

/-- Equivariance of `propPos` under a context isomorphism $(e_\alpha, e_\beta)$. -/
theorem propPos_image_equiv (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂)
    (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y)) (B : Set β₁) :
    propPos r₂ (eβ '' B) = eα '' propPos r₁ B :=
  objPos_image_equiv eβ eα (fun y x ↦ hr x y) B

end ContextIsoEquivariance

end ModalApprox

/-! ### Classical Wille protoconcepts and semiconcepts -/

section ClassicalProtoSemi

variable {α β : Type*} (r : α → β → Prop)

/-- Equivalence of the two defining equations for classical protoconcepts:
$A'' = B' \iff A' = B''$. -/
theorem protoconcept_iff {A : Set α} {B : Set β} :
    lowerPolar r (upperPolar r A) = lowerPolar r B ↔
      upperPolar r A = upperPolar r (lowerPolar r B) :=
  ⟨fun h ↦ by rw [← upperPolar_lowerPolar_upperPolar r A, h],
   fun h ↦ by rw [← lowerPolar_upperPolar_lowerPolar r B, ← h]⟩

/-- A **protoconcept** of a formal context `r : α → β → Prop` (Wille 2000) is a pair $(A, B)$
of subsets with $A'' = B'$ (equivalently $A' = B''$). -/
@[ext]
structure Protoconcept (α β : Type*) (r : α → β → Prop) where
  /-- The extent $A \subseteq \alpha$. -/
  extent : Set α
  /-- The intent $B \subseteq \beta$. -/
  intent : Set β
  /-- The protoconcept condition $A'' = B'$. -/
  lowerPolar_upperPolar_extent : lowerPolar r (upperPolar r extent) = lowerPolar r intent

/-- A **semiconcept** of a formal context `r : α → β → Prop` (Wille 2000) is a pair $(A, B)$
of subsets with $A' = B$ or $B' = A$. -/
@[ext]
structure Semiconcept (α β : Type*) (r : α → β → Prop) where
  /-- The extent $A \subseteq \alpha$. -/
  extent : Set α
  /-- The intent $B \subseteq \beta$. -/
  intent : Set β
  /-- The semiconcept condition $A' = B \lor B' = A$. -/
  upperPolar_eq_or_lowerPolar_eq : upperPolar r extent = intent ∨ lowerPolar r intent = extent

variable {r}

/-- Alternate protoconcept equation $A' = B''$ for any `p : Protoconcept α β r`. -/
theorem Protoconcept.upperPolar_extent_eq (p : Protoconcept α β r) :
    upperPolar r p.extent = upperPolar r (lowerPolar r p.intent) :=
  (protoconcept_iff r).mp p.lowerPolar_upperPolar_extent

/-- The canonical `DoubleBooleanAlgebra` structure on `Protoconcept α β r`. -/
instance Protoconcept.instDoubleBooleanAlgebra : DoubleBooleanAlgebra (Protoconcept α β r) where
  min p q := ⟨p.extent ∩ q.extent, upperPolar r (p.extent ∩ q.extent), rfl⟩
  max p q := ⟨lowerPolar r (p.intent ∩ q.intent), p.intent ∩ q.intent,
    lowerPolar_upperPolar_lowerPolar r _⟩
  neg p := ⟨p.extentᶜ, upperPolar r p.extentᶜ, rfl⟩
  opp p := ⟨lowerPolar r p.intentᶜ, p.intentᶜ, lowerPolar_upperPolar_lowerPolar r _⟩
  top := ⟨univ, ∅, by
    rw [lowerPolar_empty]
    exact Subset.antisymm (subset_univ _) (subset_lowerPolar_upperPolar r univ)⟩
  bot := ⟨∅, univ, by rw [upperPolar_empty]⟩
  inf_self_inf p q := Protoconcept.ext (by dsimp; rw [inter_self]) (by dsimp; rw [inter_self])
  inf_comm p q := Protoconcept.ext (inter_comm _ _) (by dsimp; rw [inter_comm])
  inf_assoc p q s := Protoconcept.ext (inter_assoc _ _ _).symm (by dsimp; rw [inter_assoc])
  neg_inf_self p := Protoconcept.ext (by dsimp; rw [inter_self]) (by dsimp; rw [inter_self])
  inf_sup_self p q := by
    have h : p.extent ∩ lowerPolar r (p.intent ∩ q.intent) = p.extent := by
      refine inter_eq_left.2 (Subset.trans (subset_lowerPolar_upperPolar r p.extent) ?_)
      rw [p.lowerPolar_upperPolar_extent]
      exact lowerPolar_anti r inter_subset_left
    exact Protoconcept.ext (by dsimp; rw [h, inter_self]) (by dsimp; rw [h, inter_self])
  inf_bSup_distrib p q s := by
    have he : p.extent ∩ (q.extentᶜ ∩ s.extentᶜ)ᶜ =
        ((p.extent ∩ q.extent)ᶜ ∩ (p.extent ∩ s.extent)ᶜ)ᶜ := by
      rw [compl_inter, compl_compl, compl_compl, inter_union_distrib_left,
        compl_inter, compl_compl, compl_compl]
    exact Protoconcept.ext he (congrArg (upperPolar r) he)
  inf_bSup_self p q := by
    have he : p.extent ∩ (p.extentᶜ ∩ q.extentᶜ)ᶜ = p.extent ∩ p.extent := by
      ext a; simp only [mem_inter_iff, mem_compl_iff]; tauto
    exact Protoconcept.ext he (congrArg (upperPolar r) he)
  neg_neg_inf p q := Protoconcept.ext (compl_compl _) (by dsimp; rw [compl_compl])
  inf_neg_self p := Protoconcept.ext (inter_compl_self _)
    (by dsimp; rw [inter_compl_self, upperPolar_empty])
  neg_bot := Protoconcept.ext (by dsimp; rw [compl_empty, inter_self])
    (by dsimp; rw [compl_empty, inter_self])
  neg_top := Protoconcept.ext compl_univ (by dsimp; rw [compl_univ, upperPolar_empty])
  sup_self_sup p q := Protoconcept.ext (by dsimp; rw [inter_self]) (by dsimp; rw [inter_self])
  sup_comm p q := Protoconcept.ext (by dsimp; rw [inter_comm]) (inter_comm _ _)
  sup_assoc p q s := Protoconcept.ext (by dsimp; rw [inter_assoc]) (inter_assoc _ _ _).symm
  opp_sup_self p := Protoconcept.ext (by dsimp; rw [inter_self]) (by dsimp; rw [inter_self])
  sup_inf_self p q := by
    have h : p.intent ∩ upperPolar r (p.extent ∩ q.extent) = p.intent := by
      refine inter_eq_left.2 (Subset.trans (subset_upperPolar_lowerPolar r p.intent) ?_)
      rw [← p.upperPolar_extent_eq]
      exact upperPolar_anti r inter_subset_left
    exact Protoconcept.ext (by dsimp; rw [h, inter_self]) (by dsimp; rw [h, inter_self])
  sup_bInf_distrib p q s := by
    have hi : p.intent ∩ (q.intentᶜ ∩ s.intentᶜ)ᶜ =
        ((p.intent ∩ q.intent)ᶜ ∩ (p.intent ∩ s.intent)ᶜ)ᶜ := by
      rw [compl_inter, compl_compl, compl_compl, inter_union_distrib_left,
        compl_inter, compl_compl, compl_compl]
    exact Protoconcept.ext (congrArg (lowerPolar r) hi) hi
  sup_bInf_self p q := by
    have hi : p.intent ∩ (p.intentᶜ ∩ q.intentᶜ)ᶜ = p.intent ∩ p.intent := by
      ext b; simp only [mem_inter_iff, mem_compl_iff]; tauto
    exact Protoconcept.ext (congrArg (lowerPolar r) hi) hi
  opp_opp_sup p q := Protoconcept.ext (by dsimp; rw [compl_compl]) (compl_compl _)
  sup_opp_self p := Protoconcept.ext (by dsimp; rw [inter_compl_self, lowerPolar_empty])
    (inter_compl_self _)
  opp_top := Protoconcept.ext (by dsimp; rw [compl_empty, inter_self])
    (by dsimp; rw [compl_empty, inter_self])
  opp_bot := Protoconcept.ext (by dsimp; rw [compl_univ, lowerPolar_empty]) compl_univ
  inf_self_sup_self p := Protoconcept.ext
    (by dsimp; rw [inter_self, inter_self, inter_self, inter_self, p.lowerPolar_upperPolar_extent])
    (by dsimp; rw [inter_self, inter_self, inter_self, inter_self, p.upperPolar_extent_eq])

@[simp, grind =] theorem Protoconcept.inf_extent (p q : Protoconcept α β r) :
    (p ⊓ q).extent = p.extent ∩ q.extent := rfl
@[simp, grind =] theorem Protoconcept.inf_intent (p q : Protoconcept α β r) :
    (p ⊓ q).intent = upperPolar r (p.extent ∩ q.extent) := rfl
@[simp, grind =] theorem Protoconcept.sup_extent (p q : Protoconcept α β r) :
    (p ⊔ q).extent = lowerPolar r (p.intent ∩ q.intent) := rfl
@[simp, grind =] theorem Protoconcept.sup_intent (p q : Protoconcept α β r) :
    (p ⊔ q).intent = p.intent ∩ q.intent := rfl
@[simp, grind =] theorem Protoconcept.neg_extent (p : Protoconcept α β r) :
    (DoubleBooleanAlgebra.neg p).extent = p.extentᶜ := rfl
@[simp, grind =] theorem Protoconcept.neg_intent (p : Protoconcept α β r) :
    (DoubleBooleanAlgebra.neg p).intent = upperPolar r p.extentᶜ := rfl
@[simp, grind =] theorem Protoconcept.opp_extent (p : Protoconcept α β r) :
    (DoubleBooleanAlgebra.opp p).extent = lowerPolar r p.intentᶜ := rfl
@[simp, grind =] theorem Protoconcept.opp_intent (p : Protoconcept α β r) :
    (DoubleBooleanAlgebra.opp p).intent = p.intentᶜ := rfl
@[simp, grind =] theorem Protoconcept.top_extent : (⊤ : Protoconcept α β r).extent = univ := rfl
@[simp, grind =] theorem Protoconcept.top_intent : (⊤ : Protoconcept α β r).intent = ∅ := rfl
@[simp, grind =] theorem Protoconcept.bot_extent : (⊥ : Protoconcept α β r).extent = ∅ := rfl
@[simp, grind =] theorem Protoconcept.bot_intent : (⊥ : Protoconcept α β r).intent = univ := rfl

/-- Characterization of Wille's quasi-order on classical protoconcepts:
$(A_1, B_1) \sqsubseteq (A_2, B_2) \iff A_1 \subseteq A_2 \land B_2 \subseteq B_1$. -/
@[simp, grind =] theorem Protoconcept.dbaLE_iff (p q : Protoconcept α β r) :
    p ⊑ q ↔ p.extent ⊆ q.extent ∧ q.intent ⊆ p.intent := by
  rw [DoubleBooleanAlgebra.dbaLE_def]
  constructor
  · rintro ⟨h1, h2⟩
    have he := congrArg Protoconcept.extent h1
    have hi := congrArg Protoconcept.intent h2
    simp only [inf_extent, sup_intent, inter_self] at he hi
    exact ⟨inter_eq_left.1 he, inter_eq_right.1 hi⟩
  · rintro ⟨he, hi⟩
    exact ⟨Protoconcept.ext (by simp [inter_eq_left.2 he]) (by simp [inter_eq_left.2 he]),
      Protoconcept.ext (by simp [inter_eq_right.2 hi]) (by simp [inter_eq_right.2 hi])⟩

/-- The algebra of classical protoconcepts `Protoconcept α β r` is fully contextual. -/
instance Protoconcept.instIsFullyContextual :
    DoubleBooleanAlgebra.IsFullyContextual (Protoconcept α β r) where
  le_antisymm {p q} hpq hqp := by
    rw [Protoconcept.dbaLE_iff] at hpq hqp
    exact Protoconcept.ext (Subset.antisymm hpq.1 hqp.1) (Subset.antisymm hqp.2 hpq.2)
  exists_unique_of_eq {y x} hy hx hyx := by
    have hyi : y.intent = upperPolar r y.extent := by
      simpa using (congrArg Protoconcept.intent hy).symm
    have hxe : x.extent = lowerPolar r x.intent := by
      simpa using (congrArg Protoconcept.extent hx).symm
    have hcompat : lowerPolar r (upperPolar r y.extent) = lowerPolar r x.intent := by
      have h := congrArg Protoconcept.extent hyx
      simp only [sup_extent, inf_extent, inter_self, hyi, hxe] at h
      exact h
    refine ⟨⟨y.extent, x.intent, hcompat⟩, ⟨?_, ?_⟩, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
    · exact Protoconcept.ext (by simp) (by simp [hyi])
    · exact Protoconcept.ext (by simp [hxe]) (by simp)
    · have hze : z.extent = y.extent := by simpa using congrArg Protoconcept.extent hz1
      have hzi : z.intent = x.intent := by simpa using congrArg Protoconcept.intent hz2
      exact Protoconcept.ext hze hzi

/-- Coercion from `Semiconcept α β r` into `Protoconcept α β r`. -/
def Semiconcept.toProtoconcept (s : Semiconcept α β r) : Protoconcept α β r where
  extent := s.extent
  intent := s.intent
  lowerPolar_upperPolar_extent := by
    rcases s.upperPolar_eq_or_lowerPolar_eq with h | h
    · rw [h]
    · rw [← h, lowerPolar_upperPolar_lowerPolar]

/-- Definitional unfolding of `Semiconcept.toProtoconcept`. -/
theorem Semiconcept.toProtoconcept_def (s : Semiconcept α β r) :
    s.toProtoconcept = ⟨s.extent, s.intent, by
      rcases s.upperPolar_eq_or_lowerPolar_eq with h | h
      · rw [h]
      · rw [← h, lowerPolar_upperPolar_lowerPolar]⟩ := rfl

@[simp, grind =] theorem Semiconcept.toProtoconcept_extent (s : Semiconcept α β r) :
    s.toProtoconcept.extent = s.extent := rfl
@[simp, grind =] theorem Semiconcept.toProtoconcept_intent (s : Semiconcept α β r) :
    s.toProtoconcept.intent = s.intent := rfl

/-- `Semiconcept.toProtoconcept` is injective. -/
theorem Semiconcept.toProtoconcept_injective :
    Injective (Semiconcept.toProtoconcept (r := r)) := fun _ _ h ↦
  Semiconcept.ext (congrArg Protoconcept.extent h) (congrArg Protoconcept.intent h)

/-- The canonical `DoubleBooleanAlgebra` structure on `Semiconcept α β r`. -/
instance Semiconcept.instDoubleBooleanAlgebra : DoubleBooleanAlgebra (Semiconcept α β r) where
  min p q := ⟨p.extent ∩ q.extent, upperPolar r (p.extent ∩ q.extent), Or.inl rfl⟩
  max p q := ⟨lowerPolar r (p.intent ∩ q.intent), p.intent ∩ q.intent, Or.inr rfl⟩
  neg p := ⟨p.extentᶜ, upperPolar r p.extentᶜ, Or.inl rfl⟩
  opp p := ⟨lowerPolar r p.intentᶜ, p.intentᶜ, Or.inr rfl⟩
  top := ⟨univ, ∅, Or.inr (lowerPolar_empty r)⟩
  bot := ⟨∅, univ, Or.inl (upperPolar_empty r)⟩
  inf_self_inf p q := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_self_inf p.toProtoconcept q.toProtoconcept)
  inf_comm p q := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_comm p.toProtoconcept q.toProtoconcept)
  inf_assoc p q s := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_assoc p.toProtoconcept q.toProtoconcept s.toProtoconcept)
  neg_inf_self p := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.neg_inf_self p.toProtoconcept)
  inf_sup_self p q := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_sup_self p.toProtoconcept q.toProtoconcept)
  inf_bSup_distrib p q s := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_bSup_distrib p.toProtoconcept q.toProtoconcept s.toProtoconcept)
  inf_bSup_self p q := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_bSup_self p.toProtoconcept q.toProtoconcept)
  neg_neg_inf p q := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.neg_neg_inf p.toProtoconcept q.toProtoconcept)
  inf_neg_self p := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_neg_self p.toProtoconcept)
  neg_bot := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.neg_bot (D := Protoconcept α β r))
  neg_top := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.neg_top (D := Protoconcept α β r))
  sup_self_sup p q := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_self_sup p.toProtoconcept q.toProtoconcept)
  sup_comm p q := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_comm p.toProtoconcept q.toProtoconcept)
  sup_assoc p q s := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_assoc p.toProtoconcept q.toProtoconcept s.toProtoconcept)
  opp_sup_self p := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.opp_sup_self p.toProtoconcept)
  sup_inf_self p q := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_inf_self p.toProtoconcept q.toProtoconcept)
  sup_bInf_distrib p q s := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_bInf_distrib p.toProtoconcept q.toProtoconcept s.toProtoconcept)
  sup_bInf_self p q := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_bInf_self p.toProtoconcept q.toProtoconcept)
  opp_opp_sup p q := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.opp_opp_sup p.toProtoconcept q.toProtoconcept)
  sup_opp_self p := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_opp_self p.toProtoconcept)
  opp_top := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.opp_top (D := Protoconcept α β r))
  opp_bot := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.opp_bot (D := Protoconcept α β r))
  inf_self_sup_self p := Semiconcept.toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_self_sup_self p.toProtoconcept)

@[simp, grind =] theorem Semiconcept.inf_extent (p q : Semiconcept α β r) :
    (p ⊓ q).extent = p.extent ∩ q.extent := rfl
@[simp, grind =] theorem Semiconcept.inf_intent (p q : Semiconcept α β r) :
    (p ⊓ q).intent = upperPolar r (p.extent ∩ q.extent) := rfl
@[simp, grind =] theorem Semiconcept.sup_extent (p q : Semiconcept α β r) :
    (p ⊔ q).extent = lowerPolar r (p.intent ∩ q.intent) := rfl
@[simp, grind =] theorem Semiconcept.sup_intent (p q : Semiconcept α β r) :
    (p ⊔ q).intent = p.intent ∩ q.intent := rfl
@[simp, grind =] theorem Semiconcept.neg_extent (p : Semiconcept α β r) :
    (DoubleBooleanAlgebra.neg p).extent = p.extentᶜ := rfl
@[simp, grind =] theorem Semiconcept.neg_intent (p : Semiconcept α β r) :
    (DoubleBooleanAlgebra.neg p).intent = upperPolar r p.extentᶜ := rfl
@[simp, grind =] theorem Semiconcept.opp_extent (p : Semiconcept α β r) :
    (DoubleBooleanAlgebra.opp p).extent = lowerPolar r p.intentᶜ := rfl
@[simp, grind =] theorem Semiconcept.opp_intent (p : Semiconcept α β r) :
    (DoubleBooleanAlgebra.opp p).intent = p.intentᶜ := rfl
@[simp, grind =] theorem Semiconcept.top_extent : (⊤ : Semiconcept α β r).extent = univ := rfl
@[simp, grind =] theorem Semiconcept.top_intent : (⊤ : Semiconcept α β r).intent = ∅ := rfl
@[simp, grind =] theorem Semiconcept.bot_extent : (⊥ : Semiconcept α β r).extent = ∅ := rfl
@[simp, grind =] theorem Semiconcept.bot_intent : (⊥ : Semiconcept α β r).intent = univ := rfl

/-- The algebra of classical semiconcepts `Semiconcept α β r` is pure. -/
instance Semiconcept.instIsPure : DoubleBooleanAlgebra.IsPure (Semiconcept α β r) where
  inf_self_or_sup_self s := by
    rcases s.upperPolar_eq_or_lowerPolar_eq with h | h
    · exact Or.inl (Semiconcept.ext (by simp) (by simp [h]))
    · exact Or.inr (Semiconcept.ext (by simp [h]) (by simp))

/-- Characterization of Wille's quasi-order on classical semiconcepts:
$(A_1, B_1) \sqsubseteq (A_2, B_2) \iff A_1 \subseteq A_2 \land B_2 \subseteq B_1$. -/
@[simp, grind =] theorem Semiconcept.dbaLE_iff (p q : Semiconcept α β r) :
    p ⊑ q ↔ p.extent ⊆ q.extent ∧ q.intent ⊆ p.intent := by
  rw [DoubleBooleanAlgebra.dbaLE_def]
  constructor
  · rintro ⟨h1, h2⟩
    have he := congrArg Semiconcept.extent h1
    have hi := congrArg Semiconcept.intent h2
    simp only [inf_extent, sup_intent, inter_self] at he hi
    exact ⟨inter_eq_left.1 he, inter_eq_right.1 hi⟩
  · rintro ⟨he, hi⟩
    exact ⟨Semiconcept.ext (by simp [inter_eq_left.2 he]) (by simp [inter_eq_left.2 he]),
      Semiconcept.ext (by simp [inter_eq_right.2 hi]) (by simp [inter_eq_right.2 hi])⟩

/-- Canonical isomorphism identifying `Semiconcept α β r` with the pure subalgebra of
`Protoconcept α β r`. -/
def Semiconcept.isoPureSubalgebra :
    DoubleBooleanIso (Semiconcept α β r)
      (DoubleBooleanAlgebra.PureSubalgebra (Protoconcept α β r)) where
  toFun s := ⟨s.toProtoconcept, by
    rcases s.upperPolar_eq_or_lowerPolar_eq with h | h
    · exact Or.inl (Protoconcept.ext (by simp) (by simp [h]))
    · exact Or.inr (Protoconcept.ext (by simp [h]) (by simp))⟩
  invFun p := ⟨p.val.extent, p.val.intent, by
    rcases p.property with h | h
    · exact Or.inl (by simpa using congrArg Protoconcept.intent h)
    · exact Or.inr (by simpa using congrArg Protoconcept.extent h)⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Protoconcept.ext rfl rfl)
  map_inf' _ _ := Subtype.ext (Protoconcept.ext rfl rfl)
  map_sup' _ _ := Subtype.ext (Protoconcept.ext rfl rfl)
  map_neg' _ := Subtype.ext (Protoconcept.ext rfl rfl)
  map_opp' _ := Subtype.ext (Protoconcept.ext rfl rfl)
  map_top' := Subtype.ext (Protoconcept.ext rfl rfl)
  map_bot' := Subtype.ext (Protoconcept.ext rfl rfl)

@[simp, grind =] theorem Semiconcept.isoPureSubalgebra_apply (s : Semiconcept α β r) :
    (Semiconcept.isoPureSubalgebra s).val = s.toProtoconcept := rfl

end ClassicalProtoSemi

/-! ### Object-oriented concepts, semiconcepts, and protoconcepts -/

section ObjectOriented

variable {α β : Type*} (r : α → β → Prop)

/-- Equivalence of the two defining equations for object-oriented protoconcepts:
$A^{\blacksquare\lozenge} = B^\lozenge \iff A^\blacksquare = B^{\lozenge\blacksquare}$. -/
theorem ooProtoconcept_iff {A : Set α} {B : Set β} :
    propPos r (objNec r A) = propPos r B ↔ objNec r A = objNec r (propPos r B) :=
  ⟨fun h ↦ by rw [← objNec_propPos_objNec r A, h],
   fun h ↦ by rw [← propPos_objNec_propPos r B, ← h]⟩

/-- An **object-oriented concept** of a formal context `r : α → β → Prop` (Yao 2004) is a pair
$(A, B)$ satisfying $A^\blacksquare = B$ and $B^\lozenge = A$. -/
structure ObjOrientedConcept (α β : Type*) (r : α → β → Prop) where
  /-- The extent $A \subseteq \alpha$. -/
  extent : Set α
  /-- The intent $B \subseteq \beta$. -/
  intent : Set β
  /-- The intent is the object-necessity of the extent: $A^\blacksquare = B$. -/
  objNec_extent : objNec r extent = intent
  /-- The extent is the property-possibility of the intent: $B^\lozenge = A$. -/
  propPos_intent : propPos r intent = extent

/-- An **object-oriented semiconcept** of a formal context `r : α → β → Prop`
(Howlader–Banerjee 2018) is a pair $(A, B)$ satisfying $A^\blacksquare = B$ or
$B^\lozenge = A$. -/
@[ext]
structure ObjOrientedSemiconcept (α β : Type*) (r : α → β → Prop) where
  /-- The extent $A \subseteq \alpha$. -/
  extent : Set α
  /-- The intent $B \subseteq \beta$. -/
  intent : Set β
  /-- The object-oriented semiconcept condition $A^\blacksquare = B \lor B^\lozenge = A$. -/
  objNec_eq_or_propPos_eq : objNec r extent = intent ∨ propPos r intent = extent

/-- An **object-oriented protoconcept** of a formal context `r : α → β → Prop`
(Howlader–Banerjee 2020) is a pair $(A, B)$ satisfying $A^{\blacksquare\lozenge} = B^\lozenge$
(equivalently $A^\blacksquare = B^{\lozenge\blacksquare}$). -/
@[ext]
structure ObjOrientedProtoconcept (α β : Type*) (r : α → β → Prop) where
  /-- The extent $A \subseteq \alpha$. -/
  extent : Set α
  /-- The intent $B \subseteq \beta$. -/
  intent : Set β
  /-- The object-oriented protoconcept condition $A^{\blacksquare\lozenge} = B^\lozenge$. -/
  propPos_objNec_extent : propPos r (objNec r extent) = propPos r intent

variable {r}

/-! #### Lattice of object-oriented concepts -/

namespace ObjOrientedConcept

/-- Two object-oriented concepts coincide iff their extents coincide. -/
@[ext] theorem ext {c d : ObjOrientedConcept α β r} (h : c.extent = d.extent) : c = d := by
  obtain ⟨e₁, i₁, rfl, _⟩ := c
  obtain ⟨e₂, i₂, rfl, _⟩ := d
  subst h; rfl

/-- Two object-oriented concepts coincide iff their intents coincide. -/
theorem ext' {c d : ObjOrientedConcept α β r} (h : c.intent = d.intent) : c = d := by
  obtain ⟨e₁, i₁, _, rfl⟩ := c
  obtain ⟨e₂, i₂, _, rfl⟩ := d
  subst h; rfl

/-- `ObjOrientedConcept.extent` is injective. -/
theorem extent_injective : Injective (ObjOrientedConcept.extent (r := r)) := fun _ _ ↦ ext
/-- `ObjOrientedConcept.intent` is injective. -/
theorem intent_injective : Injective (ObjOrientedConcept.intent (r := r)) := fun _ _ ↦ ext'

/-- Partial order on `ObjOrientedConcept α β r` given by inclusion of extents
(equivalently, inclusion of intents). -/
instance instPartialOrder : PartialOrder (ObjOrientedConcept α β r) :=
  PartialOrder.lift ObjOrientedConcept.extent extent_injective

@[simp, grind =] theorem le_iff_extent_subset (c d : ObjOrientedConcept α β r) :
    c ≤ d ↔ c.extent ⊆ d.extent := Iff.rfl

/-- Order on `ObjOrientedConcept α β r` is equivalent to inclusion of intents. -/
theorem le_iff_intent_subset (c d : ObjOrientedConcept α β r) :
    c ≤ d ↔ c.intent ⊆ d.intent := by
  rw [le_iff_extent_subset]
  exact ⟨fun h ↦ c.objNec_extent ▸ d.objNec_extent ▸ objNec_mono r h,
    fun h ↦ c.propPos_intent ▸ d.propPos_intent ▸ propPos_mono r h⟩

/-- Canonical order isomorphism between `ObjOrientedConcept α β r` and the dual concept lattice
`(Concept α β (fun x y ↦ ¬ r x y))ᵒᵈ` via $(A, B) \mapsto (A^c, B)$. -/
def orderIsoConceptComplDual :
    ObjOrientedConcept α β r ≃o (Concept α β (fun x y ↦ ¬ r x y))ᵒᵈ where
  toFun c := OrderDual.toDual
    { extent := c.extentᶜ
      intent := c.intent
      upperPolar_extent := by rw [← objNec_eq_upperPolar_compl, c.objNec_extent]
      lowerPolar_intent := by
        rw [← compl_compl (lowerPolar _ _), ← propPos_eq_compl_lowerPolar_compl, c.propPos_intent] }
  invFun d :=
    { extent := (OrderDual.ofDual d).extentᶜ
      intent := (OrderDual.ofDual d).intent
      objNec_extent := by
        rw [objNec_eq_upperPolar_compl, compl_compl, (OrderDual.ofDual d).upperPolar_extent]
      propPos_intent := by
        rw [propPos_eq_compl_lowerPolar_compl, (OrderDual.ofDual d).lowerPolar_intent] }
  left_inv c := ext (compl_compl c.extent)
  right_inv d := OrderDual.ofDual.injective (Concept.ext (compl_compl (OrderDual.ofDual d).extent))
  map_rel_iff' {c d} := by
    change d.extentᶜ ⊆ c.extentᶜ ↔ c.extent ⊆ d.extent
    exact compl_subset_compl

@[simp, grind =] theorem orderIsoConceptComplDual_apply_extent (c : ObjOrientedConcept α β r) :
    (OrderDual.ofDual (orderIsoConceptComplDual c)).extent = c.extentᶜ := rfl
@[simp, grind =] theorem orderIsoConceptComplDual_apply_intent (c : ObjOrientedConcept α β r) :
    (OrderDual.ofDual (orderIsoConceptComplDual c)).intent = c.intent := rfl

/-- `ObjOrientedConcept α β r` forms a complete lattice, with suprema determined by
$\mathrm{extent}(\bigvee S) = \bigcup_{c \in S} c.\mathrm{extent}$ and infima determined by
$\mathrm{intent}(\bigwedge S) = \bigcap_{c \in S} c.\mathrm{intent}$. -/
instance instCompleteLattice : CompleteLattice (ObjOrientedConcept α β r) where
  __ := instPartialOrder
  sup c d := ⟨c.extent ∪ d.extent, objNec r (c.extent ∪ d.extent), rfl, by
    refine Subset.antisymm (propPos_objNec_subset r _) (union_subset ?_ ?_)
    · calc c.extent = propPos r (objNec r c.extent) := by rw [c.objNec_extent, c.propPos_intent]
        _ ⊆ propPos r (objNec r (c.extent ∪ d.extent)) :=
          propPos_mono r (objNec_mono r subset_union_left)
    · calc d.extent = propPos r (objNec r d.extent) := by rw [d.objNec_extent, d.propPos_intent]
        _ ⊆ propPos r (objNec r (c.extent ∪ d.extent)) :=
          propPos_mono r (objNec_mono r subset_union_right)⟩
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ h₁ h₂ := union_subset h₁ h₂
  inf c d := ⟨propPos r (c.intent ∩ d.intent), c.intent ∩ d.intent, by
    refine Subset.antisymm (subset_inter ?_ ?_) (subset_objNec_propPos r _)
    · calc objNec r (propPos r (c.intent ∩ d.intent))
          ⊆ objNec r (propPos r c.intent) := objNec_mono r (propPos_mono r inter_subset_left)
        _ = c.intent := by rw [c.propPos_intent, c.objNec_extent]
    · calc objNec r (propPos r (c.intent ∩ d.intent))
          ⊆ objNec r (propPos r d.intent) := objNec_mono r (propPos_mono r inter_subset_right)
        _ = d.intent := by rw [d.propPos_intent, d.objNec_extent], rfl⟩
  inf_le_left c _ := by
    change propPos r (c.intent ∩ _) ⊆ c.extent
    exact c.propPos_intent ▸ propPos_mono r inter_subset_left
  inf_le_right _ d := by
    change propPos r (_ ∩ d.intent) ⊆ d.extent
    exact d.propPos_intent ▸ propPos_mono r inter_subset_right
  le_inf c d e h₁ h₂ := by
    change c.extent ⊆ propPos r (d.intent ∩ e.intent)
    exact c.propPos_intent ▸ propPos_mono r
      (subset_inter ((le_iff_intent_subset c d).1 h₁) ((le_iff_intent_subset c e).1 h₂))
  top := ⟨propPos r univ, univ,
    Subset.antisymm (subset_univ _) (subset_objNec_propPos r univ), rfl⟩
  bot := ⟨∅, objNec r ∅, rfl, Subset.antisymm (propPos_objNec_subset r ∅) (empty_subset _)⟩
  le_top c := by
    change c.extent ⊆ propPos r univ
    exact c.propPos_intent ▸ propPos_mono r (subset_univ _)
  bot_le _ := empty_subset _
  sSup S := ⟨⋃ c ∈ S, c.extent, objNec r (⋃ c ∈ S, c.extent), rfl, by
    refine Subset.antisymm (propPos_objNec_subset r _) (iUnion₂_subset fun c hc ↦ ?_)
    calc c.extent = propPos r (objNec r c.extent) := by rw [c.objNec_extent, c.propPos_intent]
      _ ⊆ propPos r (objNec r (⋃ c ∈ S, c.extent)) :=
        propPos_mono r (objNec_mono r (subset_biUnion_of_mem hc))⟩
  sInf S := ⟨propPos r (⋂ c ∈ S, c.intent), ⋂ c ∈ S, c.intent, by
    refine Subset.antisymm (subset_iInter₂ fun c hc ↦ ?_) (subset_objNec_propPos r _)
    calc objNec r (propPos r (⋂ c ∈ S, c.intent))
        ⊆ objNec r (propPos r c.intent) := objNec_mono r (propPos_mono r (biInter_subset_of_mem hc))
      _ = c.intent := by rw [c.propPos_intent, c.objNec_extent], rfl⟩
  isLUB_sSup _ := ⟨fun _ hc ↦ subset_biUnion_of_mem hc, fun _ h ↦ iUnion₂_subset h⟩
  isGLB_sInf _ :=
    ⟨fun c hc ↦ by
      change propPos r _ ⊆ c.extent
      exact c.propPos_intent ▸ propPos_mono r (biInter_subset_of_mem hc),
     fun d h ↦ by
      change d.extent ⊆ propPos r _
      exact d.propPos_intent ▸ propPos_mono r
        (subset_iInter₂ fun c hc ↦ (le_iff_intent_subset d c).1 (h hc))⟩

@[simp, grind =] theorem sup_extent (c d : ObjOrientedConcept α β r) :
    (c ⊔ d).extent = c.extent ∪ d.extent := rfl
@[simp, grind =] theorem sup_intent (c d : ObjOrientedConcept α β r) :
    (c ⊔ d).intent = objNec r (c.extent ∪ d.extent) := rfl
@[simp, grind =] theorem inf_extent (c d : ObjOrientedConcept α β r) :
    (c ⊓ d).extent = propPos r (c.intent ∩ d.intent) := rfl
@[simp, grind =] theorem inf_intent (c d : ObjOrientedConcept α β r) :
    (c ⊓ d).intent = c.intent ∩ d.intent := rfl
@[simp, grind =] theorem top_extent :
    (⊤ : ObjOrientedConcept α β r).extent = propPos r univ := rfl
@[simp, grind =] theorem top_intent :
    (⊤ : ObjOrientedConcept α β r).intent = univ := rfl
@[simp, grind =] theorem bot_extent :
    (⊥ : ObjOrientedConcept α β r).extent = ∅ := rfl
@[simp, grind =] theorem bot_intent :
    (⊥ : ObjOrientedConcept α β r).intent = objNec r ∅ := rfl
@[simp, grind =] theorem sSup_extent (S : Set (ObjOrientedConcept α β r)) :
    (sSup S).extent = ⋃ c ∈ S, c.extent := rfl
@[simp, grind =] theorem sInf_intent (S : Set (ObjOrientedConcept α β r)) :
    (sInf S).intent = ⋂ c ∈ S, c.intent := rfl

end ObjOrientedConcept

/-! #### Double Boolean algebra of object-oriented protoconcepts -/

namespace ObjOrientedProtoconcept

/-- Alternate object-oriented protoconcept equation $A^\blacksquare = B^{\lozenge\blacksquare}$. -/
theorem objNec_extent_eq (p : ObjOrientedProtoconcept α β r) :
    objNec r p.extent = objNec r (propPos r p.intent) :=
  (ooProtoconcept_iff r).mp p.propPos_objNec_extent

/-- The canonical `DoubleBooleanAlgebra` structure on `ObjOrientedProtoconcept α β r`:
$(A, B) \sqcap (C, D) = (A \cup C, (A \cup C)^\blacksquare)$,
$(A, B) \sqcup (C, D) = ((B \cap D)^\lozenge, B \cap D)$,
$\neg(A, B) = (A^c, (A^c)^\blacksquare)$, $\lrcorner(A, B) = ((B^c)^\lozenge, B^c)$,
$\top = (\emptyset, \emptyset)$, $\bot = (\alpha, \beta)$. -/
instance instDoubleBooleanAlgebra : DoubleBooleanAlgebra (ObjOrientedProtoconcept α β r) where
  min p q := ⟨p.extent ∪ q.extent, objNec r (p.extent ∪ q.extent), rfl⟩
  max p q := ⟨propPos r (p.intent ∩ q.intent), p.intent ∩ q.intent, propPos_objNec_propPos r _⟩
  neg p := ⟨p.extentᶜ, objNec r p.extentᶜ, rfl⟩
  opp p := ⟨propPos r p.intentᶜ, p.intentᶜ, propPos_objNec_propPos r _⟩
  top := ⟨∅, ∅, by
    rw [propPos_empty]
    exact Subset.antisymm (propPos_objNec_subset r ∅) (empty_subset _)⟩
  bot := ⟨univ, univ, by rw [objNec_univ]⟩
  inf_self_inf p q := ObjOrientedProtoconcept.ext (by dsimp; rw [union_self])
    (by dsimp; rw [union_self])
  inf_comm p q := ObjOrientedProtoconcept.ext (union_comm _ _) (by dsimp; rw [union_comm])
  inf_assoc p q s := ObjOrientedProtoconcept.ext (union_assoc _ _ _).symm
    (by dsimp; rw [union_assoc])
  neg_inf_self p := ObjOrientedProtoconcept.ext (by dsimp; rw [union_self])
    (by dsimp; rw [union_self])
  inf_sup_self p q := by
    have h : p.extent ∪ propPos r (p.intent ∩ q.intent) = p.extent := by
      refine union_eq_left.2 (Subset.trans ?_ (propPos_objNec_subset r p.extent))
      rw [p.propPos_objNec_extent]
      exact propPos_mono r inter_subset_left
    exact ObjOrientedProtoconcept.ext (by dsimp; rw [h, union_self])
      (by dsimp; rw [h, union_self])
  inf_bSup_distrib p q s := by
    have he : p.extent ∪ (q.extentᶜ ∪ s.extentᶜ)ᶜ =
        ((p.extent ∪ q.extent)ᶜ ∪ (p.extent ∪ s.extent)ᶜ)ᶜ := by
      rw [compl_union, compl_compl, compl_compl, union_inter_distrib_left,
        compl_union, compl_compl, compl_compl]
    exact ObjOrientedProtoconcept.ext he (congrArg (objNec r) he)
  inf_bSup_self p q := by
    have he : p.extent ∪ (p.extentᶜ ∪ q.extentᶜ)ᶜ = p.extent ∪ p.extent := by
      ext a; simp only [mem_union, mem_compl_iff]; tauto
    exact ObjOrientedProtoconcept.ext he (congrArg (objNec r) he)
  neg_neg_inf p q := ObjOrientedProtoconcept.ext (compl_compl _) (by dsimp; rw [compl_compl])
  inf_neg_self p := ObjOrientedProtoconcept.ext (union_compl_self _)
    (by dsimp; rw [union_compl_self, objNec_univ])
  neg_bot := ObjOrientedProtoconcept.ext (by dsimp; rw [compl_univ, union_self])
    (by dsimp; rw [compl_univ, union_self])
  neg_top := ObjOrientedProtoconcept.ext compl_empty (by dsimp; rw [compl_empty, objNec_univ])
  sup_self_sup p q := ObjOrientedProtoconcept.ext (by dsimp; rw [inter_self])
    (by dsimp; rw [inter_self])
  sup_comm p q := ObjOrientedProtoconcept.ext (by dsimp; rw [inter_comm]) (inter_comm _ _)
  sup_assoc p q s := ObjOrientedProtoconcept.ext (by dsimp; rw [inter_assoc])
    (inter_assoc _ _ _).symm
  opp_sup_self p := ObjOrientedProtoconcept.ext (by dsimp; rw [inter_self])
    (by dsimp; rw [inter_self])
  sup_inf_self p q := by
    have h : p.intent ∩ objNec r (p.extent ∪ q.extent) = p.intent := by
      refine inter_eq_left.2 (Subset.trans (subset_objNec_propPos r p.intent) ?_)
      rw [← p.objNec_extent_eq]
      exact objNec_mono r subset_union_left
    exact ObjOrientedProtoconcept.ext (by dsimp; rw [h, inter_self])
      (by dsimp; rw [h, inter_self])
  sup_bInf_distrib p q s := by
    have hi : p.intent ∩ (q.intentᶜ ∩ s.intentᶜ)ᶜ =
        ((p.intent ∩ q.intent)ᶜ ∩ (p.intent ∩ s.intent)ᶜ)ᶜ := by
      rw [compl_inter, compl_compl, compl_compl, inter_union_distrib_left,
        compl_inter, compl_compl, compl_compl]
    exact ObjOrientedProtoconcept.ext (congrArg (propPos r) hi) hi
  sup_bInf_self p q := by
    have hi : p.intent ∩ (p.intentᶜ ∩ q.intentᶜ)ᶜ = p.intent ∩ p.intent := by
      ext b; simp only [mem_inter_iff, mem_compl_iff]; tauto
    exact ObjOrientedProtoconcept.ext (congrArg (propPos r) hi) hi
  opp_opp_sup p q := ObjOrientedProtoconcept.ext (by dsimp; rw [compl_compl]) (compl_compl _)
  sup_opp_self p := ObjOrientedProtoconcept.ext (by dsimp; rw [inter_compl_self, propPos_empty])
    (inter_compl_self _)
  opp_top := ObjOrientedProtoconcept.ext (by dsimp; rw [compl_empty, inter_self])
    (by dsimp; rw [compl_empty, inter_self])
  opp_bot := ObjOrientedProtoconcept.ext (by dsimp; rw [compl_univ, propPos_empty]) compl_univ
  inf_self_sup_self p := ObjOrientedProtoconcept.ext
    (by dsimp; rw [union_self, inter_self, inter_self, union_self, p.propPos_objNec_extent])
    (by dsimp; rw [union_self, inter_self, inter_self, union_self, p.objNec_extent_eq])

@[simp, grind =] theorem inf_extent (p q : ObjOrientedProtoconcept α β r) :
    (p ⊓ q).extent = p.extent ∪ q.extent := rfl
@[simp, grind =] theorem inf_intent (p q : ObjOrientedProtoconcept α β r) :
    (p ⊓ q).intent = objNec r (p.extent ∪ q.extent) := rfl
@[simp, grind =] theorem sup_extent (p q : ObjOrientedProtoconcept α β r) :
    (p ⊔ q).extent = propPos r (p.intent ∩ q.intent) := rfl
@[simp, grind =] theorem sup_intent (p q : ObjOrientedProtoconcept α β r) :
    (p ⊔ q).intent = p.intent ∩ q.intent := rfl
@[simp, grind =] theorem neg_extent (p : ObjOrientedProtoconcept α β r) :
    (DoubleBooleanAlgebra.neg p).extent = p.extentᶜ := rfl
@[simp, grind =] theorem neg_intent (p : ObjOrientedProtoconcept α β r) :
    (DoubleBooleanAlgebra.neg p).intent = objNec r p.extentᶜ := rfl
@[simp, grind =] theorem opp_extent (p : ObjOrientedProtoconcept α β r) :
    (DoubleBooleanAlgebra.opp p).extent = propPos r p.intentᶜ := rfl
@[simp, grind =] theorem opp_intent (p : ObjOrientedProtoconcept α β r) :
    (DoubleBooleanAlgebra.opp p).intent = p.intentᶜ := rfl
@[simp, grind =] theorem top_extent : (⊤ : ObjOrientedProtoconcept α β r).extent = ∅ := rfl
@[simp, grind =] theorem top_intent : (⊤ : ObjOrientedProtoconcept α β r).intent = ∅ := rfl
@[simp, grind =] theorem bot_extent : (⊥ : ObjOrientedProtoconcept α β r).extent = univ := rfl
@[simp, grind =] theorem bot_intent : (⊥ : ObjOrientedProtoconcept α β r).intent = univ := rfl

/-- Characterization of Wille's quasi-order on object-oriented protoconcepts:
$(A, B) \sqsubseteq (C, D) \iff C \subseteq A \land D \subseteq B$. -/
@[simp, grind =] theorem dbaLE_iff (p q : ObjOrientedProtoconcept α β r) :
    p ⊑ q ↔ q.extent ⊆ p.extent ∧ q.intent ⊆ p.intent := by
  rw [DoubleBooleanAlgebra.dbaLE_def]
  constructor
  · rintro ⟨h1, h2⟩
    have he := congrArg ObjOrientedProtoconcept.extent h1
    have hi := congrArg ObjOrientedProtoconcept.intent h2
    simp only [inf_extent, sup_intent, union_self, inter_self] at he hi
    exact ⟨union_eq_left.1 he, inter_eq_right.1 hi⟩
  · rintro ⟨he, hi⟩
    exact ⟨ObjOrientedProtoconcept.ext (by simp [union_eq_left.2 he])
        (by simp [union_eq_left.2 he]),
      ObjOrientedProtoconcept.ext (by simp [inter_eq_right.2 hi])
        (by simp [inter_eq_right.2 hi])⟩

/-- The algebra of object-oriented protoconcepts `ObjOrientedProtoconcept α β r` is fully
contextual. -/
instance instIsFullyContextual :
    DoubleBooleanAlgebra.IsFullyContextual (ObjOrientedProtoconcept α β r) where
  le_antisymm {p q} hpq hqp := by
    rw [dbaLE_iff] at hpq hqp
    exact ObjOrientedProtoconcept.ext (Subset.antisymm hqp.1 hpq.1) (Subset.antisymm hqp.2 hpq.2)
  exists_unique_of_eq {y x} hy hx hyx := by
    have hyi : y.intent = objNec r y.extent := by
      simpa using (congrArg ObjOrientedProtoconcept.intent hy).symm
    have hxe : x.extent = propPos r x.intent := by
      simpa using (congrArg ObjOrientedProtoconcept.extent hx).symm
    have hcompat : propPos r (objNec r y.extent) = propPos r x.intent := by
      have h := congrArg ObjOrientedProtoconcept.extent hyx
      simp only [sup_extent, inf_extent, union_self, inter_self, hyi, hxe] at h
      exact h
    refine ⟨⟨y.extent, x.intent, hcompat⟩, ⟨?_, ?_⟩, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
    · exact ObjOrientedProtoconcept.ext (by simp) (by simp [hyi])
    · exact ObjOrientedProtoconcept.ext (by simp [hxe]) (by simp)
    · have hze : z.extent = y.extent := by simpa using congrArg ObjOrientedProtoconcept.extent hz1
      have hzi : z.intent = x.intent := by simpa using congrArg ObjOrientedProtoconcept.intent hz2
      exact ObjOrientedProtoconcept.ext hze hzi

/-- Transport of `ObjOrientedProtoconcept` along a context isomorphism $(e_\alpha, e_\beta)$
preserving $r_1(x, y) \iff r_2(e_\alpha(x), e_\beta(y))$. -/
def isoOfContextIso {α₁ β₁ α₂ β₂ : Type*} {r₁ : α₁ → β₁ → Prop} {r₂ : α₂ → β₂ → Prop}
    (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂) (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y)) :
    DoubleBooleanIso (ObjOrientedProtoconcept α₁ β₁ r₁) (ObjOrientedProtoconcept α₂ β₂ r₂) where
  toFun p :=
    { extent := eα '' p.extent
      intent := eβ '' p.intent
      propPos_objNec_extent := by
        rw [objNec_image_equiv eα eβ hr, propPos_image_equiv eα eβ hr,
          propPos_image_equiv eα eβ hr, p.propPos_objNec_extent] }
  invFun q :=
    { extent := eα.symm '' q.extent
      intent := eβ.symm '' q.intent
      propPos_objNec_extent := by
        have hr' : ∀ x y, r₂ x y ↔ r₁ (eα.symm x) (eβ.symm y) := fun x y ↦ by
          simpa only [Equiv.apply_symm_apply] using (hr (eα.symm x) (eβ.symm y)).symm
        rw [objNec_image_equiv eα.symm eβ.symm hr', propPos_image_equiv eα.symm eβ.symm hr',
          propPos_image_equiv eα.symm eβ.symm hr', q.propPos_objNec_extent] }
  left_inv p := ObjOrientedProtoconcept.ext (by simp [image_image]) (by simp [image_image])
  right_inv q := ObjOrientedProtoconcept.ext (by simp [image_image]) (by simp [image_image])
  map_inf' p q := ObjOrientedProtoconcept.ext (image_union _ _ _)
    (by dsimp; rw [← image_union, objNec_image_equiv eα eβ hr])
  map_sup' p q := ObjOrientedProtoconcept.ext
    (by dsimp; rw [← image_inter eβ.injective, propPos_image_equiv eα eβ hr])
    (image_inter eβ.injective)
  map_neg' p := ObjOrientedProtoconcept.ext (eα.image_compl _)
    (by dsimp; rw [← eα.image_compl, objNec_image_equiv eα eβ hr])
  map_opp' p := ObjOrientedProtoconcept.ext
    (by dsimp; rw [← eβ.image_compl, propPos_image_equiv eα eβ hr])
    (eβ.image_compl _)
  map_top' := ObjOrientedProtoconcept.ext (image_empty _) (image_empty _)
  map_bot' := ObjOrientedProtoconcept.ext
    (by dsimp; rw [image_univ]; exact eα.surjective.range_eq)
    (by dsimp; rw [image_univ]; exact eβ.surjective.range_eq)

@[simp, grind =] theorem isoOfContextIso_apply_extent
    {α₁ β₁ α₂ β₂ : Type*} {r₁ : α₁ → β₁ → Prop} {r₂ : α₂ → β₂ → Prop}
    (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂) (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y))
    (p : ObjOrientedProtoconcept α₁ β₁ r₁) :
    (isoOfContextIso eα eβ hr p).extent = eα '' p.extent := rfl

@[simp, grind =] theorem isoOfContextIso_apply_intent
    {α₁ β₁ α₂ β₂ : Type*} {r₁ : α₁ → β₁ → Prop} {r₂ : α₂ → β₂ → Prop}
    (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂) (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y))
    (p : ObjOrientedProtoconcept α₁ β₁ r₁) :
    (isoOfContextIso eα eβ hr p).intent = eβ '' p.intent := rfl

end ObjOrientedProtoconcept

/-! #### Pure double Boolean algebra of object-oriented semiconcepts -/

namespace ObjOrientedSemiconcept

/-- Coercion from `ObjOrientedSemiconcept α β r` into `ObjOrientedProtoconcept α β r`. -/
def toProtoconcept (s : ObjOrientedSemiconcept α β r) : ObjOrientedProtoconcept α β r where
  extent := s.extent
  intent := s.intent
  propPos_objNec_extent := by
    rcases s.objNec_eq_or_propPos_eq with h | h
    · rw [h]
    · rw [← h, propPos_objNec_propPos]

/-- Definitional unfolding of `ObjOrientedSemiconcept.toProtoconcept`. -/
theorem toProtoconcept_def (s : ObjOrientedSemiconcept α β r) :
    s.toProtoconcept = ⟨s.extent, s.intent, by
      rcases s.objNec_eq_or_propPos_eq with h | h
      · rw [h]
      · rw [← h, propPos_objNec_propPos]⟩ := rfl

@[simp, grind =] theorem toProtoconcept_extent (s : ObjOrientedSemiconcept α β r) :
    s.toProtoconcept.extent = s.extent := rfl
@[simp, grind =] theorem toProtoconcept_intent (s : ObjOrientedSemiconcept α β r) :
    s.toProtoconcept.intent = s.intent := rfl

/-- `ObjOrientedSemiconcept.toProtoconcept` is injective. -/
theorem toProtoconcept_injective :
    Injective (ObjOrientedSemiconcept.toProtoconcept (r := r)) := fun _ _ h ↦
  ObjOrientedSemiconcept.ext (congrArg ObjOrientedProtoconcept.extent h)
    (congrArg ObjOrientedProtoconcept.intent h)

/-- Every object-oriented concept embeds into `ObjOrientedSemiconcept α β r`. -/
def ofConcept (c : ObjOrientedConcept α β r) : ObjOrientedSemiconcept α β r :=
  ⟨c.extent, c.intent, Or.inl c.objNec_extent⟩

@[simp, grind =] theorem ofConcept_extent (c : ObjOrientedConcept α β r) :
    (ofConcept c).extent = c.extent := rfl
@[simp, grind =] theorem ofConcept_intent (c : ObjOrientedConcept α β r) :
    (ofConcept c).intent = c.intent := rfl

/-- The canonical `DoubleBooleanAlgebra` structure on `ObjOrientedSemiconcept α β r`. -/
instance instDoubleBooleanAlgebra : DoubleBooleanAlgebra (ObjOrientedSemiconcept α β r) where
  min p q := ⟨p.extent ∪ q.extent, objNec r (p.extent ∪ q.extent), Or.inl rfl⟩
  max p q := ⟨propPos r (p.intent ∩ q.intent), p.intent ∩ q.intent, Or.inr rfl⟩
  neg p := ⟨p.extentᶜ, objNec r p.extentᶜ, Or.inl rfl⟩
  opp p := ⟨propPos r p.intentᶜ, p.intentᶜ, Or.inr rfl⟩
  top := ⟨∅, ∅, Or.inr (propPos_empty r)⟩
  bot := ⟨univ, univ, Or.inl (objNec_univ r)⟩
  inf_self_inf p q := toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_self_inf p.toProtoconcept q.toProtoconcept)
  inf_comm p q := toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_comm p.toProtoconcept q.toProtoconcept)
  inf_assoc p q s := toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_assoc p.toProtoconcept q.toProtoconcept s.toProtoconcept)
  neg_inf_self p := toProtoconcept_injective
    (DoubleBooleanAlgebra.neg_inf_self p.toProtoconcept)
  inf_sup_self p q := toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_sup_self p.toProtoconcept q.toProtoconcept)
  inf_bSup_distrib p q s := toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_bSup_distrib p.toProtoconcept q.toProtoconcept s.toProtoconcept)
  inf_bSup_self p q := toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_bSup_self p.toProtoconcept q.toProtoconcept)
  neg_neg_inf p q := toProtoconcept_injective
    (DoubleBooleanAlgebra.neg_neg_inf p.toProtoconcept q.toProtoconcept)
  inf_neg_self p := toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_neg_self p.toProtoconcept)
  neg_bot := toProtoconcept_injective
    (DoubleBooleanAlgebra.neg_bot (D := ObjOrientedProtoconcept α β r))
  neg_top := toProtoconcept_injective
    (DoubleBooleanAlgebra.neg_top (D := ObjOrientedProtoconcept α β r))
  sup_self_sup p q := toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_self_sup p.toProtoconcept q.toProtoconcept)
  sup_comm p q := toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_comm p.toProtoconcept q.toProtoconcept)
  sup_assoc p q s := toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_assoc p.toProtoconcept q.toProtoconcept s.toProtoconcept)
  opp_sup_self p := toProtoconcept_injective
    (DoubleBooleanAlgebra.opp_sup_self p.toProtoconcept)
  sup_inf_self p q := toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_inf_self p.toProtoconcept q.toProtoconcept)
  sup_bInf_distrib p q s := toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_bInf_distrib p.toProtoconcept q.toProtoconcept s.toProtoconcept)
  sup_bInf_self p q := toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_bInf_self p.toProtoconcept q.toProtoconcept)
  opp_opp_sup p q := toProtoconcept_injective
    (DoubleBooleanAlgebra.opp_opp_sup p.toProtoconcept q.toProtoconcept)
  sup_opp_self p := toProtoconcept_injective
    (DoubleBooleanAlgebra.sup_opp_self p.toProtoconcept)
  opp_top := toProtoconcept_injective
    (DoubleBooleanAlgebra.opp_top (D := ObjOrientedProtoconcept α β r))
  opp_bot := toProtoconcept_injective
    (DoubleBooleanAlgebra.opp_bot (D := ObjOrientedProtoconcept α β r))
  inf_self_sup_self p := toProtoconcept_injective
    (DoubleBooleanAlgebra.inf_self_sup_self p.toProtoconcept)

@[simp, grind =] theorem inf_extent (p q : ObjOrientedSemiconcept α β r) :
    (p ⊓ q).extent = p.extent ∪ q.extent := rfl
@[simp, grind =] theorem inf_intent (p q : ObjOrientedSemiconcept α β r) :
    (p ⊓ q).intent = objNec r (p.extent ∪ q.extent) := rfl
@[simp, grind =] theorem sup_extent (p q : ObjOrientedSemiconcept α β r) :
    (p ⊔ q).extent = propPos r (p.intent ∩ q.intent) := rfl
@[simp, grind =] theorem sup_intent (p q : ObjOrientedSemiconcept α β r) :
    (p ⊔ q).intent = p.intent ∩ q.intent := rfl
@[simp, grind =] theorem neg_extent (p : ObjOrientedSemiconcept α β r) :
    (DoubleBooleanAlgebra.neg p).extent = p.extentᶜ := rfl
@[simp, grind =] theorem neg_intent (p : ObjOrientedSemiconcept α β r) :
    (DoubleBooleanAlgebra.neg p).intent = objNec r p.extentᶜ := rfl
@[simp, grind =] theorem opp_extent (p : ObjOrientedSemiconcept α β r) :
    (DoubleBooleanAlgebra.opp p).extent = propPos r p.intentᶜ := rfl
@[simp, grind =] theorem opp_intent (p : ObjOrientedSemiconcept α β r) :
    (DoubleBooleanAlgebra.opp p).intent = p.intentᶜ := rfl
@[simp, grind =] theorem top_extent : (⊤ : ObjOrientedSemiconcept α β r).extent = ∅ := rfl
@[simp, grind =] theorem top_intent : (⊤ : ObjOrientedSemiconcept α β r).intent = ∅ := rfl
@[simp, grind =] theorem bot_extent : (⊥ : ObjOrientedSemiconcept α β r).extent = univ := rfl
@[simp, grind =] theorem bot_intent : (⊥ : ObjOrientedSemiconcept α β r).intent = univ := rfl

/-- The algebra of object-oriented semiconcepts `ObjOrientedSemiconcept α β r` is pure. -/
instance instIsPure : DoubleBooleanAlgebra.IsPure (ObjOrientedSemiconcept α β r) where
  inf_self_or_sup_self s := by
    rcases s.objNec_eq_or_propPos_eq with h | h
    · exact Or.inl (ObjOrientedSemiconcept.ext (by simp) (by simp [h]))
    · exact Or.inr (ObjOrientedSemiconcept.ext (by simp [h]) (by simp))

/-- Characterization of Wille's quasi-order on object-oriented semiconcepts:
$(A, B) \sqsubseteq (C, D) \iff C \subseteq A \land D \subseteq B$. -/
@[simp, grind =] theorem dbaLE_iff (p q : ObjOrientedSemiconcept α β r) :
    p ⊑ q ↔ q.extent ⊆ p.extent ∧ q.intent ⊆ p.intent := by
  rw [DoubleBooleanAlgebra.dbaLE_def]
  constructor
  · rintro ⟨h1, h2⟩
    have he := congrArg ObjOrientedSemiconcept.extent h1
    have hi := congrArg ObjOrientedSemiconcept.intent h2
    simp only [inf_extent, sup_intent, union_self, inter_self] at he hi
    exact ⟨union_eq_left.1 he, inter_eq_right.1 hi⟩
  · rintro ⟨he, hi⟩
    exact ⟨ObjOrientedSemiconcept.ext (by simp [union_eq_left.2 he])
        (by simp [union_eq_left.2 he]),
      ObjOrientedSemiconcept.ext (by simp [inter_eq_right.2 hi])
        (by simp [inter_eq_right.2 hi])⟩

/-- Canonical isomorphism identifying `ObjOrientedSemiconcept α β r` with the largest pure
subalgebra `PureSubalgebra (ObjOrientedProtoconcept α β r)`. -/
def isoPureSubalgebra :
    DoubleBooleanIso (ObjOrientedSemiconcept α β r)
      (DoubleBooleanAlgebra.PureSubalgebra (ObjOrientedProtoconcept α β r)) where
  toFun s := ⟨s.toProtoconcept, by
    rcases s.objNec_eq_or_propPos_eq with h | h
    · exact Or.inl (ObjOrientedProtoconcept.ext (by simp) (by simp [h]))
    · exact Or.inr (ObjOrientedProtoconcept.ext (by simp [h]) (by simp))⟩
  invFun p := ⟨p.val.extent, p.val.intent, by
    rcases p.property with h | h
    · exact Or.inl (by simpa using congrArg ObjOrientedProtoconcept.intent h)
    · exact Or.inr (by simpa using congrArg ObjOrientedProtoconcept.extent h)⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (ObjOrientedProtoconcept.ext rfl rfl)
  map_inf' _ _ := Subtype.ext (ObjOrientedProtoconcept.ext rfl rfl)
  map_sup' _ _ := Subtype.ext (ObjOrientedProtoconcept.ext rfl rfl)
  map_neg' _ := Subtype.ext (ObjOrientedProtoconcept.ext rfl rfl)
  map_opp' _ := Subtype.ext (ObjOrientedProtoconcept.ext rfl rfl)
  map_top' := Subtype.ext (ObjOrientedProtoconcept.ext rfl rfl)
  map_bot' := Subtype.ext (ObjOrientedProtoconcept.ext rfl rfl)

@[simp, grind =] theorem isoPureSubalgebra_apply (s : ObjOrientedSemiconcept α β r) :
    (isoPureSubalgebra s).val = s.toProtoconcept := rfl

/-- Transport of `ObjOrientedSemiconcept` along a context isomorphism $(e_\alpha, e_\beta)$. -/
def isoOfContextIso {α₁ β₁ α₂ β₂ : Type*} {r₁ : α₁ → β₁ → Prop} {r₂ : α₂ → β₂ → Prop}
    (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂) (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y)) :
    DoubleBooleanIso (ObjOrientedSemiconcept α₁ β₁ r₁) (ObjOrientedSemiconcept α₂ β₂ r₂) where
  toFun s :=
    { extent := eα '' s.extent
      intent := eβ '' s.intent
      objNec_eq_or_propPos_eq := by
        rcases s.objNec_eq_or_propPos_eq with h | h
        · exact Or.inl (by rw [objNec_image_equiv eα eβ hr, h])
        · exact Or.inr (by rw [propPos_image_equiv eα eβ hr, h]) }
  invFun t :=
    { extent := eα.symm '' t.extent
      intent := eβ.symm '' t.intent
      objNec_eq_or_propPos_eq := by
        have hr' : ∀ x y, r₂ x y ↔ r₁ (eα.symm x) (eβ.symm y) := fun x y ↦ by
          simpa only [Equiv.apply_symm_apply] using (hr (eα.symm x) (eβ.symm y)).symm
        rcases t.objNec_eq_or_propPos_eq with h | h
        · exact Or.inl (by rw [objNec_image_equiv eα.symm eβ.symm hr', h])
        · exact Or.inr (by rw [propPos_image_equiv eα.symm eβ.symm hr', h]) }
  left_inv _ := ObjOrientedSemiconcept.ext (by simp [image_image]) (by simp [image_image])
  right_inv _ := ObjOrientedSemiconcept.ext (by simp [image_image]) (by simp [image_image])
  map_inf' p q := ObjOrientedSemiconcept.ext (image_union _ _ _)
    (by dsimp; rw [← image_union, objNec_image_equiv eα eβ hr])
  map_sup' p q := ObjOrientedSemiconcept.ext
    (by dsimp; rw [← image_inter eβ.injective, propPos_image_equiv eα eβ hr])
    (image_inter eβ.injective)
  map_neg' p := ObjOrientedSemiconcept.ext (eα.image_compl _)
    (by dsimp; rw [← eα.image_compl, objNec_image_equiv eα eβ hr])
  map_opp' p := ObjOrientedSemiconcept.ext
    (by dsimp; rw [← eβ.image_compl, propPos_image_equiv eα eβ hr])
    (eβ.image_compl _)
  map_top' := ObjOrientedSemiconcept.ext (image_empty _) (image_empty _)
  map_bot' := ObjOrientedSemiconcept.ext
    (by dsimp; rw [image_univ]; exact eα.surjective.range_eq)
    (by dsimp; rw [image_univ]; exact eβ.surjective.range_eq)

@[simp, grind =] theorem isoOfContextIso_apply_extent
    {α₁ β₁ α₂ β₂ : Type*} {r₁ : α₁ → β₁ → Prop} {r₂ : α₂ → β₂ → Prop}
    (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂) (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y))
    (s : ObjOrientedSemiconcept α₁ β₁ r₁) :
    (isoOfContextIso eα eβ hr s).extent = eα '' s.extent := rfl

@[simp, grind =] theorem isoOfContextIso_apply_intent
    {α₁ β₁ α₂ β₂ : Type*} {r₁ : α₁ → β₁ → Prop} {r₂ : α₂ → β₂ → Prop}
    (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂) (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y))
    (s : ObjOrientedSemiconcept α₁ β₁ r₁) :
    (isoOfContextIso eα eβ hr s).intent = eβ '' s.intent := rfl

end ObjOrientedSemiconcept

/-! #### Complementary-context isomorphisms between classical and object-oriented algebras -/

/-- Complementary-relation identity: $(A^c)_{\neg r}^\blacksquare = A'_r$. -/
theorem objNec_not_eq_upperPolar (A : Set α) :
    objNec (fun x y ↦ ¬ r x y) Aᶜ = upperPolar r A := by
  rw [objNec_eq_upperPolar_compl, compl_compl]
  have h : (fun x y ↦ ¬ ¬ r x y) = r := funext fun x ↦ funext fun y ↦ propext not_not
  rw [h]

/-- Complementary-relation identity: $B_{\neg r}^\lozenge = (B'_r)^c$. -/
theorem propPos_not_eq_compl_lowerPolar (B : Set β) :
    propPos (fun x y ↦ ¬ r x y) B = (lowerPolar r B)ᶜ := by
  rw [propPos_eq_compl_lowerPolar_compl]
  have h : (fun x y ↦ ¬ ¬ r x y) = r := funext fun x ↦ funext fun y ↦ propext not_not
  rw [h]

/-- Canonical isomorphism between classical protoconcepts of `r` and object-oriented
protoconcepts of the complementary context `fun x y ↦ ¬ r x y`, sending
$(A, B) \mapsto (A^c, B)$. -/
def Protoconcept.isoObjOrientedProtoconceptCompl :
    DoubleBooleanIso (Protoconcept α β r) (ObjOrientedProtoconcept α β (fun x y ↦ ¬ r x y)) where
  toFun p :=
    { extent := p.extentᶜ
      intent := p.intent
      propPos_objNec_extent := by
        rw [objNec_not_eq_upperPolar, propPos_not_eq_compl_lowerPolar,
          propPos_not_eq_compl_lowerPolar, p.lowerPolar_upperPolar_extent] }
  invFun q :=
    { extent := q.extentᶜ
      intent := q.intent
      lowerPolar_upperPolar_extent := by
        have h := congrArg compl q.propPos_objNec_extent
        rw [propPos_not_eq_compl_lowerPolar, propPos_not_eq_compl_lowerPolar,
          compl_compl, compl_compl] at h
        have hobj : objNec (fun x y ↦ ¬ r x y) q.extent = upperPolar r q.extentᶜ := by
          simpa only [compl_compl] using objNec_not_eq_upperPolar (r := r) q.extentᶜ
        rwa [hobj] at h }
  left_inv _ := Protoconcept.ext (compl_compl _) rfl
  right_inv _ := ObjOrientedProtoconcept.ext (compl_compl _) rfl
  map_inf' p q := ObjOrientedProtoconcept.ext (compl_inter _ _)
    (by dsimp; rw [← compl_inter, objNec_not_eq_upperPolar])
  map_sup' p q := ObjOrientedProtoconcept.ext
    (by dsimp; exact (propPos_not_eq_compl_lowerPolar (p.intent ∩ q.intent)).symm) rfl
  map_neg' p := ObjOrientedProtoconcept.ext rfl
    (by dsimp; rw [objNec_not_eq_upperPolar])
  map_opp' p := ObjOrientedProtoconcept.ext
    (by dsimp; exact (propPos_not_eq_compl_lowerPolar p.intentᶜ).symm) rfl
  map_top' := ObjOrientedProtoconcept.ext compl_univ rfl
  map_bot' := ObjOrientedProtoconcept.ext compl_empty rfl

@[simp, grind =] theorem Protoconcept.isoObjOrientedProtoconceptCompl_apply_extent
    (p : Protoconcept α β r) :
    (Protoconcept.isoObjOrientedProtoconceptCompl p).extent = p.extentᶜ := rfl

@[simp, grind =] theorem Protoconcept.isoObjOrientedProtoconceptCompl_apply_intent
    (p : Protoconcept α β r) :
    (Protoconcept.isoObjOrientedProtoconceptCompl p).intent = p.intent := rfl

/-- Canonical isomorphism between classical semiconcepts of `r` and object-oriented
semiconcepts of the complementary context `fun x y ↦ ¬ r x y`, sending
$(A, B) \mapsto (A^c, B)$. -/
def Semiconcept.isoObjOrientedSemiconceptCompl :
    DoubleBooleanIso (Semiconcept α β r) (ObjOrientedSemiconcept α β (fun x y ↦ ¬ r x y)) where
  toFun s :=
    { extent := s.extentᶜ
      intent := s.intent
      objNec_eq_or_propPos_eq := by
        rcases s.upperPolar_eq_or_lowerPolar_eq with h | h
        · exact Or.inl (by rw [objNec_not_eq_upperPolar, h])
        · exact Or.inr (by rw [propPos_not_eq_compl_lowerPolar, h]) }
  invFun t :=
    { extent := t.extentᶜ
      intent := t.intent
      upperPolar_eq_or_lowerPolar_eq := by
        rcases t.objNec_eq_or_propPos_eq with h | h
        · refine Or.inl ?_
          have hobj : objNec (fun x y ↦ ¬ r x y) t.extent = upperPolar r t.extentᶜ := by
            simpa only [compl_compl] using objNec_not_eq_upperPolar (r := r) t.extentᶜ
          rwa [← hobj]
        · refine Or.inr ?_
          have hc := congrArg compl h
          rw [propPos_not_eq_compl_lowerPolar, compl_compl] at hc
          exact hc }
  left_inv _ := Semiconcept.ext (compl_compl _) rfl
  right_inv _ := ObjOrientedSemiconcept.ext (compl_compl _) rfl
  map_inf' p q := ObjOrientedSemiconcept.ext (compl_inter _ _)
    (by dsimp; rw [← compl_inter, objNec_not_eq_upperPolar])
  map_sup' p q := ObjOrientedSemiconcept.ext
    (by dsimp; exact (propPos_not_eq_compl_lowerPolar (p.intent ∩ q.intent)).symm) rfl
  map_neg' p := ObjOrientedSemiconcept.ext rfl
    (by dsimp; rw [objNec_not_eq_upperPolar])
  map_opp' p := ObjOrientedSemiconcept.ext
    (by dsimp; exact (propPos_not_eq_compl_lowerPolar p.intentᶜ).symm) rfl
  map_top' := ObjOrientedSemiconcept.ext compl_univ rfl
  map_bot' := ObjOrientedSemiconcept.ext compl_empty rfl

@[simp, grind =] theorem Semiconcept.isoObjOrientedSemiconceptCompl_apply_extent
    (s : Semiconcept α β r) :
    (Semiconcept.isoObjOrientedSemiconceptCompl s).extent = s.extentᶜ := rfl

@[simp, grind =] theorem Semiconcept.isoObjOrientedSemiconceptCompl_apply_intent
    (s : Semiconcept α β r) :
    (Semiconcept.isoObjOrientedSemiconceptCompl s).intent = s.intent := rfl

end ObjectOriented

/-! ### Concrete finite separation witness -/

section FiniteWitness

private def sepRel : Fin 2 → Fin 2 → Prop := fun x y ↦ x = 0 ∧ y = 0

/-- Concrete finite separation witness on `Fin 2 × Fin 2` (`r x y ↔ x = 0 ∧ y = 0`):
`ObjOrientedProtoconcept (Fin 2) (Fin 2) r` is nontrivial, fully contextual, and not pure
(witnessed by `(univ, {0})`), whereas its pure subalgebra
`ObjOrientedSemiconcept (Fin 2) (Fin 2) r` is nontrivial, pure, and not fully contextual. -/
theorem exists_finite_ooProtoconcept_separation :
    ∃ r : Fin 2 → Fin 2 → Prop,
      Nontrivial (ObjOrientedProtoconcept (Fin 2) (Fin 2) r) ∧
      DoubleBooleanAlgebra.IsFullyContextual (ObjOrientedProtoconcept (Fin 2) (Fin 2) r) ∧
      ¬ DoubleBooleanAlgebra.IsPure (ObjOrientedProtoconcept (Fin 2) (Fin 2) r) ∧
      Nontrivial (ObjOrientedSemiconcept (Fin 2) (Fin 2) r) ∧
      DoubleBooleanAlgebra.IsPure (ObjOrientedSemiconcept (Fin 2) (Fin 2) r) ∧
      ¬ DoubleBooleanAlgebra.IsFullyContextual (ObjOrientedSemiconcept (Fin 2) (Fin 2) r) := by
  refine ⟨sepRel, ?_, inferInstance, ?_, ?_, inferInstance, ?_⟩
  · refine ⟨⟨⊤, ⊥, fun h ↦ ?_⟩⟩
    have hv := congrArg ObjOrientedProtoconcept.extent h
    simp only [ObjOrientedProtoconcept.top_extent, ObjOrientedProtoconcept.bot_extent] at hv
    have h0 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := hv.symm ▸ mem_univ 0
    exact h0
  · intro hpure
    have hpp : propPos sepRel (objNec sepRel univ) = propPos sepRel {0} := by
      ext x
      simp only [objNec_univ, mem_propPos_iff, mem_univ, true_and, mem_singleton_iff, sepRel]
      exact ⟨fun ⟨_, hx, _⟩ ↦ ⟨0, rfl, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ ⟨0, hx, rfl⟩⟩
    let p : ObjOrientedProtoconcept (Fin 2) (Fin 2) sepRel := ⟨univ, {0}, hpp⟩
    rcases @DoubleBooleanAlgebra.IsPure.inf_self_or_sup_self _ _ hpure p with h | h
    · have hi := congrArg ObjOrientedProtoconcept.intent h
      simp only [ObjOrientedProtoconcept.inf_intent, p, union_self, objNec_univ] at hi
      have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hi ▸ mem_univ 1
      exact absurd h1 (by decide)
    · have he := congrArg ObjOrientedProtoconcept.extent h
      simp only [ObjOrientedProtoconcept.sup_extent, p, inter_self] at he
      have h1 : (1 : Fin 2) ∈ propPos sepRel {0} := he ▸ mem_univ 1
      rcases h1 with ⟨_, _, h10, _⟩
      exact absurd h10 (by decide)
  · refine ⟨⟨⊤, ⊥, fun h ↦ ?_⟩⟩
    have hv := congrArg ObjOrientedSemiconcept.extent h
    simp only [ObjOrientedSemiconcept.top_extent, ObjOrientedSemiconcept.bot_extent] at hv
    have h0 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := hv.symm ▸ mem_univ 0
    exact h0
  · intro hfc
    let y : ObjOrientedSemiconcept (Fin 2) (Fin 2) sepRel := ⟨univ, univ, Or.inl (objNec_univ _)⟩
    let x : ObjOrientedSemiconcept (Fin 2) (Fin 2) sepRel :=
      ⟨propPos sepRel {0}, {0}, Or.inr rfl⟩
    have hy : y ⊓ y = y := ObjOrientedSemiconcept.ext (by simp [y]) (by simp [y])
    have hx : x ⊔ x = x := ObjOrientedSemiconcept.ext (by simp [x]) (by simp [x])
    have hyx : y ⊔ y = x ⊓ x := ObjOrientedSemiconcept.ext
      (by
        dsimp [y, x]
        rw [inter_self, union_self]
        ext a
        simp only [mem_propPos_iff, mem_univ, true_and, mem_singleton_iff, sepRel]
        exact ⟨fun ⟨_, ha, _⟩ ↦ ⟨0, rfl, ha, rfl⟩, fun ⟨_, _, ha, _⟩ ↦ ⟨0, ha, rfl⟩⟩)
      (by
        dsimp [y, x]
        rw [inter_self, union_self]
        ext b
        simp only [mem_univ, mem_objNec_iff, mem_propPos_iff, mem_singleton_iff, sepRel, true_iff]
        intro a ⟨ha, _⟩
        exact ⟨0, rfl, ha, rfl⟩)
    rcases hfc.exists_unique_of_eq hy hx hyx with ⟨z, ⟨hz1, hz2⟩, _⟩
    have hze : z.extent = univ := by
      simpa [y] using congrArg ObjOrientedSemiconcept.extent hz1
    have hzi : z.intent = {0} := by
      simpa [x] using congrArg ObjOrientedSemiconcept.intent hz2
    rcases z.objNec_eq_or_propPos_eq with h | h
    · rw [hze, hzi, objNec_univ] at h
      have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ mem_univ 1
      exact absurd h1 (by decide)
    · rw [hze, hzi] at h
      have h1 : (1 : Fin 2) ∈ propPos sepRel {0} := h ▸ mem_univ 1
      rcases h1 with ⟨_, _, h10, _⟩
      exact absurd h10 (by decide)

end FiniteWitness
end Concept
