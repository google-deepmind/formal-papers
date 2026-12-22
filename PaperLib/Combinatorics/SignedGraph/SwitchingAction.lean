module

public import PaperLib.Combinatorics.SignedGraph.Simple
public import PaperLib.Combinatorics.SignedGraph.SimpleSwitching
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Int.Order.Units
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Signed Graph Isomorphisms, Automorphisms, and Switching-Class Orbits

This module develops signed graph isomorphisms and switching-isomorphism equivalence relations on
`SimpleGraph.SignedOn` (bridging to `SimpleGraph.SignedGraph.IsSignedIso` and
`SimpleGraph.SignedGraph.IsSwitchingIso`), signed automorphism groups, the left action of `Aut(Γ)`
on signed graphs and switching classes `Ω_s(Γ)`, signed vertex degrees, and the minimum
negative-edge invariant `μ[Γ, σ]`:

1. **Signed graph isomorphisms, automorphism action on `S(Γ)`, and switching isomorphisms**:
   `SimpleGraph.SignedOn.IsIso`, `SimpleGraph.SignedOn.isIso_iff_isSignedIso`,
   `SimpleGraph.SignedOn.instSMulIso`, `SimpleGraph.SignedOn.instMulActionIso`,
   `SimpleGraph.SignedOn.switch_smul_comp_symm`, `SimpleGraph.SignedOn.isIso_iff_exists_smul`,
   `SimpleGraph.SignedOn.negGraphSmulIso`, `SimpleGraph.SignedOn.posGraphSmulIso`,
   `SimpleGraph.SignedOn.IsSwitchingIso`,
   `SimpleGraph.SignedOn.isSwitchingIso_iff_isSwitchingIso`, `SimpleGraph.switchingIsoSetoid`,
   `SimpleGraph.SwitchingIsoClass`, and `SimpleGraph.switchingIsoCount`.
2. **Automorphism subgroups and Zaslavsky's intersection identities**:
   `SimpleGraph.permAutSubgroup`, `SimpleGraph.permAutSubgroupMulEquiv`,
   `SimpleGraph.SignedOn.autSubgroup`, `SimpleGraph.SignedOn.autPermSubgroup`,
   `SimpleGraph.SignedOn.autPermSubgroupMulEquiv`,
   `SimpleGraph.SignedOn.autPermSubgroup_eq_inf_posGraph`,
   `SimpleGraph.SignedOn.inf_posGraph_autPermSubgroup_eq_inf_negGraph`, and
   `SimpleGraph.SignedOn.inf_negGraph_autPermSubgroup_eq_posGraph_inf_negGraph`.
3. **Action of `Aut(Γ)` on `Ω_s(Γ)` and orbit characterization**:
   `SimpleGraph.instSMulIsoSwitchingClass`, `SimpleGraph.instMulActionIsoSwitchingClass`,
   `SimpleGraph.isSwitchingIso_iff_orbitRel`,
   `SimpleGraph.switchingIsoClassEquivOrbitQuotient`, and
   `SimpleGraph.switchingIsoCount_eq_card_orbitQuotient`.
4. **Signed degrees, minimum negative edges, and `K_3` witnesses**:
   `SimpleGraph.SignedOn.posDegree`, `SimpleGraph.SignedOn.negDegree`,
   `SimpleGraph.SignedOn.posDegree_add_negDegree`, `SimpleGraph.minNegEdges`,
   `SimpleGraph.exists_minNegEdges`, `SimpleGraph.minNegEdges_smul`,
   `SimpleGraph.card_switchingClass_completeGraph_fin_three`, and
   `SimpleGraph.switchingIsoCount_completeGraph_fin_three`.

## Main declarations

* `SimpleGraph.SignedOn.IsIso`, `SimpleGraph.SignedOn.isIso_iff_isSignedIso`,
  `SimpleGraph.SignedOn.isIso_symm`, `SimpleGraph.SignedOn.isIso_trans`,
  `SimpleGraph.SignedOn.IsSwitchingIso`, `SimpleGraph.SignedOn.isSwitchingIso_symm`,
  `SimpleGraph.SignedOn.isSwitchingIso_trans`,
  `SimpleGraph.SignedOn.isSwitchingIso_iff_isSwitchingIso`, `SimpleGraph.switchingIsoSetoid`,
  `SimpleGraph.SwitchingIsoClass`, `SimpleGraph.switchingIsoCount`.
* `SimpleGraph.SignedOn.instSMulIso`, `SimpleGraph.SignedOn.instMulActionIso`,
  `SimpleGraph.SignedOn.switch_smul_comp_symm`, `SimpleGraph.SignedOn.isSwitchingEquiv_smul`,
  `SimpleGraph.SignedOn.isIso_iff_exists_smul`, `SimpleGraph.SignedOn.negGraphSmulIso`,
  `SimpleGraph.SignedOn.posGraphSmulIso`.
* `SimpleGraph.permAutSubgroup`, `SimpleGraph.permAutSubgroupMulEquiv`,
  `SimpleGraph.SignedOn.autSubgroup`, `SimpleGraph.SignedOn.autPermSubgroup`,
  `SimpleGraph.SignedOn.autPermSubgroupMulEquiv`,
  `SimpleGraph.SignedOn.autPermSubgroup_eq_inf_posGraph`,
  `SimpleGraph.SignedOn.inf_posGraph_autPermSubgroup_eq_inf_negGraph`,
  `SimpleGraph.SignedOn.inf_negGraph_autPermSubgroup_eq_posGraph_inf_negGraph`.
* `SimpleGraph.instSMulIsoSwitchingClass`, `SimpleGraph.instMulActionIsoSwitchingClass`,
  `SimpleGraph.isSwitchingIso_iff_orbitRel`,
  `SimpleGraph.switchingIsoClassEquivOrbitQuotient`,
  `SimpleGraph.switchingIsoCount_eq_card_orbitQuotient`.
* `SimpleGraph.SignedOn.posDegree`, `SimpleGraph.SignedOn.negDegree`,
  `SimpleGraph.SignedOn.posDegree_eq_degree`, `SimpleGraph.SignedOn.negDegree_eq_degree`,
  `SimpleGraph.SignedOn.posDegree_add_negDegree`, `SimpleGraph.minNegEdges`,
  `SimpleGraph.minNegEdges_le`, `SimpleGraph.exists_minNegEdges`, `SimpleGraph.minNegEdges_smul`,
  `SimpleGraph.card_switchingClass_completeGraph_fin_three`,
  `SimpleGraph.switchingIsoCount_completeGraph_fin_three`.

## References

* Yousef Bagheri, Alireza Moghadamfar, Farzaneh Ramezani, *Concerning Some Properties of Signed
  Graphs Associated With Specific Graphs*, arXiv:1909.06819 (2019) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

private lemma mapEdgeSet_mk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {u v : V} (h : G.Adj u v) :
    φ.mapEdgeSet ⟨s(u, v), G.mem_edgeSet.mpr h⟩ =
      ⟨s(φ u, φ v), H.mem_edgeSet.mpr (φ.map_adj_iff.mpr h)⟩ := rfl

private lemma mapEdgeSet_refl {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    (Iso.refl : G ≃g G).mapEdgeSet e = e := by
  rcases e with ⟨e, _⟩; induction e using Sym2.inductionOn with | _ u v => rfl

private lemma mapEdgeSet_one {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    (1 : G ≃g G).mapEdgeSet e = e := by
  rcases e with ⟨e, _⟩; induction e using Sym2.inductionOn with | _ u v => rfl

private lemma mapEdgeSet_symm_cancel {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : H.edgeSet) : φ.mapEdgeSet (φ.symm.mapEdgeSet e) = e := by
  ext : 1; simp [Iso.mapEdgeSet, Sym2.map_map]

private lemma mapEdgeSet_cancel_symm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : G.edgeSet) : φ.symm.mapEdgeSet (φ.mapEdgeSet e) = e := by
  ext : 1; simp [Iso.mapEdgeSet, Sym2.map_map]

/-! ### 1. Signed Graph Isomorphisms, Automorphism Action, and Switching Isomorphisms -/

namespace SignedOn

section Iso

variable {V : Type*} {Γ : SimpleGraph V}

/-- Two signed graphs `sg₁, sg₂ : Γ.SignedOn` are isomorphic if there is an automorphism
`φ : Γ ≃g Γ` preserving edge signs. -/
@[expose] def IsIso (sg₁ sg₂ : Γ.SignedOn) : Prop :=
  ∃ φ : Γ ≃g Γ, ∀ e : Γ.edgeSet, sg₂.sign (φ.mapEdgeSet e) = sg₁.sign e

/-- Definitional unfolding of `SignedOn.IsIso`. -/
theorem isIso_def (sg₁ sg₂ : Γ.SignedOn) :
    sg₁.IsIso sg₂ ↔ ∃ φ : Γ ≃g Γ, ∀ e : Γ.edgeSet, sg₂.sign (φ.mapEdgeSet e) = sg₁.sign e :=
  Iff.rfl

/-- Characterization of `SignedOn.IsIso` via `SimpleGraph.SignedGraph.IsSignedIso`. -/
theorem isIso_iff_isSignedIso (sg₁ sg₂ : Γ.SignedOn) :
    sg₁.IsIso sg₂ ↔ sg₁.toSimpleSignedGraph.IsSignedIso sg₂.toSimpleSignedGraph := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨⟨φ, fun {u v} h ↦ ?_⟩⟩
    rw [toSimpleSignedGraph_edgeSign sg₂ (φ.map_adj_iff.mpr h), toSimpleSignedGraph_edgeSign sg₁ h]
    exact hφ ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩
  · rintro ⟨f⟩
    refine ⟨f.toIso, fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : Γ.Adj u v := Γ.mem_edgeSet.mp he
      have hf := f.map_edgeSign huv
      rw [toSimpleSignedGraph_edgeSign sg₂ (f.toIso.map_adj_iff.mpr huv),
        toSimpleSignedGraph_edgeSign sg₁ huv] at hf
      exact hf

/-- Reflexivity of `SignedOn.IsIso`. -/
theorem isIso_refl (sg : Γ.SignedOn) : sg.IsIso sg :=
  ⟨Iso.refl, fun e ↦ by rw [mapEdgeSet_refl]⟩

/-- Symmetry of `SignedOn.IsIso`. -/
theorem isIso_symm {sg₁ sg₂ : Γ.SignedOn} (h : sg₁.IsIso sg₂) : sg₂.IsIso sg₁ :=
  (isIso_iff_isSignedIso sg₂ sg₁).mpr ((isIso_iff_isSignedIso sg₁ sg₂).mp h).symm

/-- Transitivity of `SignedOn.IsIso`. -/
theorem isIso_trans {sg₁ sg₂ sg₃ : Γ.SignedOn} (h₁₂ : sg₁.IsIso sg₂) (h₂₃ : sg₂.IsIso sg₃) :
    sg₁.IsIso sg₃ :=
  (isIso_iff_isSignedIso sg₁ sg₃).mpr
    (((isIso_iff_isSignedIso sg₁ sg₂).mp h₁₂).trans
      ((isIso_iff_isSignedIso sg₂ sg₃).mp h₂₃))

end Iso

section Action

variable {V : Type*} {Γ : SimpleGraph V}

/-- Left action of `Γ ≃g Γ` on `Γ.SignedOn` via
`(φ • sg).sign e = sg.sign (φ.symm.mapEdgeSet e)`. -/
instance instSMulIso : SMul (Γ ≃g Γ) Γ.SignedOn where
  smul φ sg := SignedOn.mk fun e ↦ sg.sign (φ.symm.mapEdgeSet e)

@[simp, grind =]
theorem smul_sign (φ : Γ ≃g Γ) (sg : Γ.SignedOn) (e : Γ.edgeSet) :
    (φ • sg).sign e = sg.sign (φ.symm.mapEdgeSet e) := rfl

/-- Evaluation of `(φ • sg).sign` on an adjacent pair `u ~ v`. -/
theorem smul_sign_mk (φ : Γ ≃g Γ) (sg : Γ.SignedOn) {u v : V} (h : Γ.Adj u v) :
    (φ • sg).sign ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩ =
      sg.sign ⟨s(φ.symm u, φ.symm v), Γ.mem_edgeSet.mpr (φ.symm.map_adj_iff.mpr h)⟩ := rfl

/-- `MulAction (Γ ≃g Γ) Γ.SignedOn`. -/
instance instMulActionIso : MulAction (Γ ≃g Γ) Γ.SignedOn where
  one_smul sg := SignedOn.ext (funext fun ⟨e, _⟩ ↦ by
    induction e using Sym2.inductionOn with | _ u v => rfl)
  mul_smul φ ψ sg := SignedOn.ext (funext fun e ↦ by
    have hmul : (φ * ψ).symm.mapEdgeSet e = ψ.symm.mapEdgeSet (φ.symm.mapEdgeSet e) := by
      ext : 1; simp [Iso.mapEdgeSet, Sym2.map_map]; rfl
    exact congrArg sg.sign hmul)

/-- Equivariance of vertex switching under graph automorphisms:
`(φ • sg).switch (θ ∘ φ.symm) = φ • (sg.switch θ)`. -/
theorem switch_smul_comp_symm (φ : Γ ≃g Γ) (sg : Γ.SignedOn) (θ : V → ℤˣ) :
    (φ • sg).switch (θ ∘ φ.symm) = φ • (sg.switch θ) := by
  refine SignedOn.ext_adj fun u v huv ↦ ?_
  have hsymm : Γ.Adj (φ.symm u) (φ.symm v) := φ.symm.map_adj_iff.mpr huv
  rw [switch_sign_mk _ _ huv, smul_sign_mk φ sg huv, smul_sign_mk φ (sg.switch θ) huv,
    switch_sign_mk sg θ hsymm]
  rfl

/-- Graph automorphisms preserve switching equivalence on `Γ.SignedOn`. -/
theorem isSwitchingEquiv_smul (φ : Γ ≃g Γ) {sg₁ sg₂ : Γ.SignedOn}
    (h : sg₁.IsSwitchingEquiv sg₂) : (φ • sg₁).IsSwitchingEquiv (φ • sg₂) := by
  rcases h with ⟨θ, rfl⟩
  exact ⟨θ ∘ φ.symm, (switch_smul_comp_symm φ sg₁ θ).symm⟩

/-- Two signed graphs on `Γ` are isomorphic iff one is obtained from the other by an element
of `Γ ≃g Γ`. -/
theorem isIso_iff_exists_smul (sg₁ sg₂ : Γ.SignedOn) :
    sg₁.IsIso sg₂ ↔ ∃ φ : Γ ≃g Γ, φ • sg₁ = sg₂ := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, SignedOn.ext (funext fun e ↦ ?_)⟩, fun ⟨φ, h⟩ ↦ ⟨φ, fun e ↦ ?_⟩⟩
  · rw [smul_sign, ← hφ (φ.symm.mapEdgeSet e), mapEdgeSet_symm_cancel]
  · rw [← h, smul_sign, mapEdgeSet_cancel_symm]

/-- Explicit isomorphism `(φ • sg).negGraph ≃g sg.negGraph`. -/
@[expose] def negGraphSmulIso (φ : Γ ≃g Γ) (sg : Γ.SignedOn) :
    (φ • sg).negGraph ≃g sg.negGraph where
  toEquiv := φ.symm.toEquiv
  map_rel_iff' {u v} := by
    simp only [negGraph_adj]
    refine ⟨fun ⟨hsymm, hsign⟩ ↦ ?_, fun ⟨huv, hsign⟩ ↦ ?_⟩
    · have huv : Γ.Adj u v := φ.symm.map_rel_iff.mp hsymm
      exact ⟨huv, by simpa [smul_sign_mk φ sg huv] using hsign⟩
    · exact ⟨φ.symm.map_adj_iff.mpr huv, by simpa [smul_sign_mk φ sg huv] using hsign⟩

@[simp, grind =]
theorem negGraphSmulIso_apply (φ : Γ ≃g Γ) (sg : Γ.SignedOn) (v : V) :
    negGraphSmulIso φ sg v = φ.symm v := rfl

/-- Nonemptiness of `(φ • sg).negGraph ≃g sg.negGraph`. -/
theorem nonempty_negGraph_smul_iso (φ : Γ ≃g Γ) (sg : Γ.SignedOn) :
    Nonempty ((φ • sg).negGraph ≃g sg.negGraph) := ⟨negGraphSmulIso φ sg⟩

/-- Explicit isomorphism `(φ • sg).posGraph ≃g sg.posGraph`. -/
@[expose] def posGraphSmulIso (φ : Γ ≃g Γ) (sg : Γ.SignedOn) :
    (φ • sg).posGraph ≃g sg.posGraph where
  toEquiv := φ.symm.toEquiv
  map_rel_iff' {u v} := by
    simp only [posGraph_adj]
    refine ⟨fun ⟨hsymm, hsign⟩ ↦ ?_, fun ⟨huv, hsign⟩ ↦ ?_⟩
    · have huv : Γ.Adj u v := φ.symm.map_rel_iff.mp hsymm
      exact ⟨huv, by simpa [smul_sign_mk φ sg huv] using hsign⟩
    · exact ⟨φ.symm.map_adj_iff.mpr huv, by simpa [smul_sign_mk φ sg huv] using hsign⟩

@[simp, grind =]
theorem posGraphSmulIso_apply (φ : Γ ≃g Γ) (sg : Γ.SignedOn) (v : V) :
    posGraphSmulIso φ sg v = φ.symm v := rfl

end Action

section SwitchingIso

variable {V : Type*} {Γ : SimpleGraph V}

/-- Two signed graphs `sg₁, sg₂ : Γ.SignedOn` are switching isomorphic if `sg₁` is isomorphic
to some signed graph switching equivalent to `sg₂`. -/
@[expose] def IsSwitchingIso (sg₁ sg₂ : Γ.SignedOn) : Prop :=
  ∃ sg₃ : Γ.SignedOn, sg₂.IsSwitchingEquiv sg₃ ∧ sg₁.IsIso sg₃

/-- Definitional unfolding of `SignedOn.IsSwitchingIso`. -/
theorem isSwitchingIso_def (sg₁ sg₂ : Γ.SignedOn) :
    sg₁.IsSwitchingIso sg₂ ↔
      ∃ sg₃ : Γ.SignedOn, sg₂.IsSwitchingEquiv sg₃ ∧ sg₁.IsIso sg₃ :=
  Iff.rfl

/-- Reflexivity of `SignedOn.IsSwitchingIso`. -/
theorem isSwitchingIso_refl (sg : Γ.SignedOn) : sg.IsSwitchingIso sg :=
  ⟨sg, sg.isSwitchingEquiv_refl, isIso_refl sg⟩

/-- Symmetry of `SignedOn.IsSwitchingIso`. -/
theorem isSwitchingIso_symm {sg₁ sg₂ : Γ.SignedOn} (h : sg₁.IsSwitchingIso sg₂) :
    sg₂.IsSwitchingIso sg₁ := by
  rcases h with ⟨sg₃, ⟨θ, rfl⟩, hiso⟩
  rcases (isIso_iff_exists_smul sg₁ (sg₂.switch θ)).mp hiso with ⟨φ, hφ⟩
  have hcomp : (θ ∘ φ) ∘ φ.symm = θ := funext fun v ↦ congrArg θ (φ.apply_symm_apply v)
  have hsmul : φ • sg₁.switch (θ ∘ φ) = sg₂ := by
    rw [← switch_smul_comp_symm φ sg₁ (θ ∘ φ), hcomp, hφ, switch_switch_self]
  refine ⟨sg₁.switch (θ ∘ φ), ⟨θ ∘ φ, rfl⟩,
    (isIso_iff_exists_smul sg₂ (sg₁.switch (θ ∘ φ))).mpr ⟨φ⁻¹, ?_⟩⟩
  rw [← hsmul, inv_smul_smul]

/-- Transitivity of `SignedOn.IsSwitchingIso`. -/
theorem isSwitchingIso_trans {sg₁ sg₂ sg₃ : Γ.SignedOn}
    (h₁₂ : sg₁.IsSwitchingIso sg₂) (h₂₃ : sg₂.IsSwitchingIso sg₃) : sg₁.IsSwitchingIso sg₃ := by
  rcases h₁₂ with ⟨sg₂', ⟨θ₁, rfl⟩, hiso₁₂⟩
  rcases h₂₃ with ⟨sg₃', ⟨θ₂, rfl⟩, hiso₂₃⟩
  rcases (isIso_iff_exists_smul sg₁ (sg₂.switch θ₁)).mp hiso₁₂ with ⟨φ, hφ⟩
  rcases (isIso_iff_exists_smul sg₂ (sg₃.switch θ₂)).mp hiso₂₃ with ⟨ψ, hψ⟩
  refine ⟨sg₃.switch (θ₂ * (θ₁ ∘ ψ.symm)), ⟨θ₂ * (θ₁ ∘ ψ.symm), rfl⟩,
    (isIso_iff_exists_smul sg₁ _).mpr ⟨ψ * φ, ?_⟩⟩
  rw [mul_smul, hφ, ← switch_smul_comp_symm ψ sg₂ θ₁, hψ, switch_switch]

/-- Characterization of `SignedOn.IsSwitchingIso` via `SimpleGraph.SignedGraph.IsSwitchingIso`. -/
theorem isSwitchingIso_iff_isSwitchingIso [Finite V] (sg₁ sg₂ : Γ.SignedOn) :
    sg₁.IsSwitchingIso sg₂ ↔
      sg₁.toSimpleSignedGraph.IsSwitchingIso sg₂.toSimpleSignedGraph := by
  constructor
  · rintro ⟨sg₃, hsw, hiso⟩
    exact ⟨sg₃.toSimpleSignedGraph, (isIso_iff_isSignedIso sg₁ sg₃).mp hiso,
      (isSwitchingEquiv_iff_simple.mp hsw).symm⟩
  · rintro ⟨T, hiso, hsw⟩
    obtain ⟨θ, hθ⟩ := hsw.symm.exists_switchBy
    rw [← toSimpleSignedGraph_switch] at hθ
    subst hθ
    exact ⟨sg₂.switch θ, ⟨θ, rfl⟩, (isIso_iff_isSignedIso sg₁ (sg₂.switch θ)).mpr hiso⟩

end SwitchingIso

end SignedOn

section SwitchingIsoQuotient

variable {V : Type*}

/-- The setoid of switching isomorphism on `Γ.SignedOn`. -/
@[expose] def switchingIsoSetoid (Γ : SimpleGraph V) : Setoid Γ.SignedOn where
  r := SignedOn.IsSwitchingIso
  iseqv :=
    ⟨SignedOn.isSwitchingIso_refl, SignedOn.isSwitchingIso_symm, SignedOn.isSwitchingIso_trans⟩

/-- Definitional unfolding of `SimpleGraph.switchingIsoSetoid`. -/
theorem switchingIsoSetoid_rel (Γ : SimpleGraph V) (sg₁ sg₂ : Γ.SignedOn) :
    (switchingIsoSetoid Γ).r sg₁ sg₂ ↔ sg₁.IsSwitchingIso sg₂ := Iff.rfl

/-- The type of switching isomorphism classes of signed graphs on `Γ`. -/
abbrev SwitchingIsoClass (Γ : SimpleGraph V) : Type _ := Quotient (switchingIsoSetoid Γ)

/-- Scoped `Fintype` instance on `Γ.SwitchingIsoClass` when `Γ.edgeSet` is finite. -/
noncomputable scoped instance instFintypeSwitchingIsoClass (Γ : SimpleGraph V)
    [Fintype Γ.edgeSet] : Fintype Γ.SwitchingIsoClass := by
  classical exact Quotient.fintype (switchingIsoSetoid Γ)

/-- The number of switching non-isomorphic signed graphs on `Γ`. -/
@[expose] noncomputable def switchingIsoCount (Γ : SimpleGraph V) : ℕ :=
  Nat.card Γ.SwitchingIsoClass

/-- Definitional unfolding of `SimpleGraph.switchingIsoCount`. -/
theorem switchingIsoCount_def (Γ : SimpleGraph V) :
    switchingIsoCount Γ = Nat.card Γ.SwitchingIsoClass := rfl

end SwitchingIsoQuotient

/-! ### 2. Automorphism Subgroups and Zaslavsky's Intersection Identities -/

section AutomorphismSubgroups

variable {V : Type*}

/-- The automorphism group of `G : SimpleGraph V` realized as a subgroup of `Equiv.Perm V`. -/
@[expose] def permAutSubgroup (G : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {π : Equiv.Perm V | ∀ u v, G.Adj (π u) (π v) ↔ G.Adj u v}
  mul_mem' {π₁ π₂} h₁ h₂ u v := (h₁ _ _).trans (h₂ _ _)
  one_mem' _ _ := Iff.rfl
  inv_mem' {π} h u v := by simpa [Equiv.Perm.coe_inv] using (h (π⁻¹ u) (π⁻¹ v)).symm

/-- Definitional unfolding of `SimpleGraph.permAutSubgroup`. -/
theorem permAutSubgroup_def (G : SimpleGraph V) :
    (G.permAutSubgroup : Set (Equiv.Perm V)) =
      {π : Equiv.Perm V | ∀ u v, G.Adj (π u) (π v) ↔ G.Adj u v} := rfl

@[simp, grind =]
theorem mem_permAutSubgroup_iff (G : SimpleGraph V) (π : Equiv.Perm V) :
    π ∈ G.permAutSubgroup ↔ ∀ u v, G.Adj (π u) (π v) ↔ G.Adj u v := Iff.rfl

/-- Canonical group isomorphism `G.permAutSubgroup ≃* (G ≃g G)`. -/
@[expose] def permAutSubgroupMulEquiv (G : SimpleGraph V) : G.permAutSubgroup ≃* (G ≃g G) where
  toFun π := ⟨π.val, π.property _ _⟩
  invFun φ := ⟨φ.toEquiv, fun _ _ ↦ φ.map_rel_iff⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =]
theorem permAutSubgroupMulEquiv_apply (G : SimpleGraph V) (π : G.permAutSubgroup) (v : V) :
    permAutSubgroupMulEquiv G π v = π.val v := rfl

@[simp, grind =]
theorem permAutSubgroupMulEquiv_symm_apply (G : SimpleGraph V) (φ : G ≃g G) (v : V) :
    ((permAutSubgroupMulEquiv G).symm φ).val v = φ v := rfl

end AutomorphismSubgroups

namespace SignedOn

section AutGroup

variable {V : Type*} {Γ : SimpleGraph V}

/-- The signed automorphism group `Aut(sg)` as a subgroup of `Γ ≃g Γ`. -/
@[expose] def autSubgroup (sg : Γ.SignedOn) : Subgroup (Γ ≃g Γ) where
  carrier := {φ : Γ ≃g Γ | ∀ e : Γ.edgeSet, sg.sign (φ.mapEdgeSet e) = sg.sign e}
  mul_mem' {φ ψ} hφ hψ e := by
    have hcomp : (φ * ψ).mapEdgeSet e = φ.mapEdgeSet (ψ.mapEdgeSet e) := by
      ext : 1; simp [Iso.mapEdgeSet, Sym2.map_map, RelIso.coe_mul]
    rw [hcomp, hφ, hψ]
  one_mem' e := by rw [mapEdgeSet_one]
  inv_mem' {φ} hφ e := by
    have h := hφ (φ.symm.mapEdgeSet e)
    rw [mapEdgeSet_symm_cancel] at h
    exact h.symm

/-- Definitional unfolding of `SignedOn.autSubgroup`. -/
theorem autSubgroup_def (sg : Γ.SignedOn) :
    (sg.autSubgroup : Set (Γ ≃g Γ)) =
      {φ : Γ ≃g Γ | ∀ e : Γ.edgeSet, sg.sign (φ.mapEdgeSet e) = sg.sign e} := rfl

@[simp, grind =]
theorem mem_autSubgroup_iff (sg : Γ.SignedOn) (φ : Γ ≃g Γ) :
    φ ∈ sg.autSubgroup ↔ ∀ e : Γ.edgeSet, sg.sign (φ.mapEdgeSet e) = sg.sign e := Iff.rfl

/-- An automorphism `φ : Γ ≃g Γ` preserves signs of `sg` iff it preserves adjacency in
`sg.posGraph`. -/
theorem mem_autSubgroup_iff_posGraph (sg : Γ.SignedOn) (φ : Γ ≃g Γ) :
    φ ∈ sg.autSubgroup ↔ ∀ u v, sg.posGraph.Adj (φ u) (φ v) ↔ sg.posGraph.Adj u v := by
  rw [mem_autSubgroup_iff]
  constructor
  · intro hφ u v
    refine ⟨fun ⟨h1, hs1⟩ ↦ ?_, fun ⟨huv, hs⟩ ↦ ?_⟩
    · have huv : Γ.Adj u v := φ.map_rel_iff.mp h1
      have h := hφ ⟨s(u, v), Γ.mem_edgeSet.mpr huv⟩
      rw [mapEdgeSet_mk φ huv] at h
      exact ⟨huv, h.symm.trans hs1⟩
    · have h := hφ ⟨s(u, v), Γ.mem_edgeSet.mpr huv⟩
      rw [mapEdgeSet_mk φ huv] at h
      exact ⟨φ.map_rel_iff.mpr huv, h.trans hs⟩
  · intro hpos ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : Γ.Adj u v := Γ.mem_edgeSet.mp he
      have hfuv : Γ.Adj (φ u) (φ v) := φ.map_rel_iff.mpr huv
      have hp := hpos u v
      simp only [posGraph_adj] at hp
      change sg.sign (φ.mapEdgeSet ⟨s(u, v), Γ.mem_edgeSet.mpr huv⟩) =
        sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr huv⟩
      rw [mapEdgeSet_mk φ huv]
      rcases Int.units_eq_one_or (sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr huv⟩) with hs | hs
      · exact ((hp.mpr ⟨huv, hs⟩).2).trans hs.symm
      · rcases Int.units_eq_one_or (sg.sign ⟨s(φ u, φ v), Γ.mem_edgeSet.mpr hfuv⟩) with h2 | h2
        · exact absurd ((hp.mp ⟨hfuv, h2⟩).2.symm.trans hs) (by decide)
        · exact h2.trans hs.symm

/-- An automorphism `φ : Γ ≃g Γ` preserves signs of `sg` iff it preserves adjacency in
`sg.negGraph`. -/
theorem mem_autSubgroup_iff_negGraph (sg : Γ.SignedOn) (φ : Γ ≃g Γ) :
    φ ∈ sg.autSubgroup ↔ ∀ u v, sg.negGraph.Adj (φ u) (φ v) ↔ sg.negGraph.Adj u v := by
  rw [mem_autSubgroup_iff_posGraph]
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
  · rw [negGraph_adj_iff_adj_and_not_posGraph, negGraph_adj_iff_adj_and_not_posGraph,
      φ.map_rel_iff, h u v]
  · rw [posGraph_adj_iff_adj_and_not_negGraph, posGraph_adj_iff_adj_and_not_negGraph,
      φ.map_rel_iff, h u v]

/-- The signed automorphism group `Aut(sg)` realized as a subgroup of `Equiv.Perm V`. -/
@[expose] def autPermSubgroup (sg : Γ.SignedOn) : Subgroup (Equiv.Perm V) where
  carrier := {π : Equiv.Perm V |
    ∃ hπ : π ∈ Γ.permAutSubgroup, Γ.permAutSubgroupMulEquiv ⟨π, hπ⟩ ∈ sg.autSubgroup}
  mul_mem' {π₁ π₂} h₁ h₂ := by
    rcases h₁ with ⟨hπ₁, hs₁⟩
    rcases h₂ with ⟨hπ₂, hs₂⟩
    refine ⟨Γ.permAutSubgroup.mul_mem hπ₁ hπ₂, ?_⟩
    rw [show Γ.permAutSubgroupMulEquiv ⟨π₁ * π₂, Γ.permAutSubgroup.mul_mem hπ₁ hπ₂⟩ =
      Γ.permAutSubgroupMulEquiv ⟨π₁, hπ₁⟩ * Γ.permAutSubgroupMulEquiv ⟨π₂, hπ₂⟩ from by ext; rfl]
    exact sg.autSubgroup.mul_mem hs₁ hs₂
  one_mem' := ⟨Γ.permAutSubgroup.one_mem, by
    rw [show Γ.permAutSubgroupMulEquiv ⟨1, Γ.permAutSubgroup.one_mem⟩ = 1 from by ext; rfl]
    exact sg.autSubgroup.one_mem⟩
  inv_mem' {π} h := by
    rcases h with ⟨hπ, hs⟩
    refine ⟨Γ.permAutSubgroup.inv_mem hπ, ?_⟩
    rw [show Γ.permAutSubgroupMulEquiv ⟨π⁻¹, Γ.permAutSubgroup.inv_mem hπ⟩ =
      (Γ.permAutSubgroupMulEquiv ⟨π, hπ⟩)⁻¹ from by ext; rfl]
    exact sg.autSubgroup.inv_mem hs

/-- Definitional unfolding of `SignedOn.autPermSubgroup`. -/
theorem autPermSubgroup_def (sg : Γ.SignedOn) :
    (sg.autPermSubgroup : Set (Equiv.Perm V)) = {π : Equiv.Perm V |
      ∃ hπ : π ∈ Γ.permAutSubgroup, Γ.permAutSubgroupMulEquiv ⟨π, hπ⟩ ∈ sg.autSubgroup} := rfl

@[simp, grind =]
theorem mem_autPermSubgroup_iff (sg : Γ.SignedOn) (π : Equiv.Perm V) :
    π ∈ sg.autPermSubgroup ↔
      ∃ hπ : π ∈ Γ.permAutSubgroup, Γ.permAutSubgroupMulEquiv ⟨π, hπ⟩ ∈ sg.autSubgroup := Iff.rfl

/-- Canonical group isomorphism `sg.autPermSubgroup ≃* sg.autSubgroup`. -/
@[expose] def autPermSubgroupMulEquiv (sg : Γ.SignedOn) : sg.autPermSubgroup ≃* sg.autSubgroup where
  toFun π := ⟨Γ.permAutSubgroupMulEquiv ⟨π.val, π.property.1⟩, π.property.2⟩
  invFun φ := ⟨φ.val.toEquiv, ⟨fun _ _ ↦ φ.val.map_rel_iff, by convert φ.property; ext; rfl⟩⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =]
theorem autPermSubgroupMulEquiv_apply (sg : Γ.SignedOn) (π : sg.autPermSubgroup) (v : V) :
    (sg.autPermSubgroupMulEquiv π).val v = π.val v := rfl

@[simp, grind =]
theorem autPermSubgroupMulEquiv_symm_apply (sg : Γ.SignedOn) (φ : sg.autSubgroup) (v : V) :
    ((sg.autPermSubgroupMulEquiv).symm φ).val v = φ.val v := rfl

/-- Zaslavsky's automorphism intersection identity (part 1):
`Aut(sg) = Aut(Γ) ⊓ Aut(sg⁺)` in `Equiv.Perm V`. -/
theorem autPermSubgroup_eq_inf_posGraph (sg : Γ.SignedOn) :
    sg.autPermSubgroup = Γ.permAutSubgroup ⊓ sg.posGraph.permAutSubgroup := by
  ext π
  simp only [mem_autPermSubgroup_iff, Subgroup.mem_inf, SimpleGraph.mem_permAutSubgroup_iff]
  exact ⟨fun ⟨hπ, hs⟩ ↦ ⟨hπ, (sg.mem_autSubgroup_iff_posGraph _).mp hs⟩,
    fun ⟨hπ, hpos⟩ ↦ ⟨hπ, (sg.mem_autSubgroup_iff_posGraph _).mpr hpos⟩⟩

/-- Zaslavsky's automorphism intersection identity (part 2):
`Aut(Γ) ⊓ Aut(sg⁺) = Aut(Γ) ⊓ Aut(sg⁻)` in `Equiv.Perm V`. -/
theorem inf_posGraph_autPermSubgroup_eq_inf_negGraph (sg : Γ.SignedOn) :
    Γ.permAutSubgroup ⊓ sg.posGraph.permAutSubgroup =
      Γ.permAutSubgroup ⊓ sg.negGraph.permAutSubgroup := by
  ext π
  simp only [Subgroup.mem_inf, SimpleGraph.mem_permAutSubgroup_iff]
  refine ⟨fun ⟨hΓ, hpos⟩ ↦ ⟨hΓ, fun u v ↦ ?_⟩, fun ⟨hΓ, hneg⟩ ↦ ⟨hΓ, fun u v ↦ ?_⟩⟩
  · rw [negGraph_adj_iff_adj_and_not_posGraph, negGraph_adj_iff_adj_and_not_posGraph,
      hΓ u v, hpos u v]
  · rw [posGraph_adj_iff_adj_and_not_negGraph, posGraph_adj_iff_adj_and_not_negGraph,
      hΓ u v, hneg u v]

/-- Zaslavsky's automorphism intersection identity (part 3):
`Aut(Γ) ⊓ Aut(sg⁻) = Aut(sg⁺) ⊓ Aut(sg⁻)` in `Equiv.Perm V`. -/
theorem inf_negGraph_autPermSubgroup_eq_posGraph_inf_negGraph (sg : Γ.SignedOn) :
    Γ.permAutSubgroup ⊓ sg.negGraph.permAutSubgroup =
      sg.posGraph.permAutSubgroup ⊓ sg.negGraph.permAutSubgroup := by
  rw [← inf_posGraph_autPermSubgroup_eq_inf_negGraph sg]
  ext π
  simp only [Subgroup.mem_inf, SimpleGraph.mem_permAutSubgroup_iff]
  refine ⟨fun ⟨hΓ, hpos⟩ ↦ ⟨hpos, fun u v ↦ ?_⟩, fun ⟨hpos, hneg⟩ ↦ ⟨fun u v ↦ ?_, hpos⟩⟩
  · rw [negGraph_adj_iff_adj_and_not_posGraph, negGraph_adj_iff_adj_and_not_posGraph,
      hΓ u v, hpos u v]
  · rw [← sg.posGraph_sup_negGraph, SimpleGraph.sup_adj, SimpleGraph.sup_adj, hpos u v, hneg u v]

end AutGroup

end SignedOn

/-! ### 3. Action of `Aut(Γ)` on `Ω_s(Γ)` and Orbit Characterization -/

section SwitchingClassAction

variable {V : Type*} {Γ : SimpleGraph V}

/-- Induced left action of `Γ ≃g Γ` on `Γ.SwitchingClass`. -/
instance instSMulIsoSwitchingClass : SMul (Γ ≃g Γ) Γ.SwitchingClass where
  smul φ := Quotient.map (φ • ·) fun _ _ h ↦ SignedOn.isSwitchingEquiv_smul φ h

@[simp]
theorem smul_mk (φ : Γ ≃g Γ) (sg : Γ.SignedOn) :
    φ • (⟦sg⟧ : Γ.SwitchingClass) = (⟦φ • sg⟧ : Γ.SwitchingClass) := rfl

/-- `MulAction (Γ ≃g Γ) Γ.SwitchingClass`. -/
instance instMulActionIsoSwitchingClass : MulAction (Γ ≃g Γ) Γ.SwitchingClass where
  one_smul c := Quotient.inductionOn c fun sg ↦ by rw [smul_mk, one_smul]
  mul_smul φ ψ c := Quotient.inductionOn c fun sg ↦ by rw [smul_mk, smul_mk, smul_mk, mul_smul]

/-- Orbit characterization of switching isomorphism: `sg₁` and `sg₂` are switching isomorphic
iff `⟦sg₁⟧` and `⟦sg₂⟧` lie in the same `(Γ ≃g Γ)`-orbit on `Γ.SwitchingClass`. -/
theorem isSwitchingIso_iff_orbitRel (sg₁ sg₂ : Γ.SignedOn) :
    sg₁.IsSwitchingIso sg₂ ↔ MulAction.orbitRel (Γ ≃g Γ) Γ.SwitchingClass ⟦sg₁⟧ ⟦sg₂⟧ := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨sg₃, hsw, hiso⟩
    rcases (SignedOn.isIso_iff_exists_smul sg₁ sg₃).mp hiso with ⟨φ, rfl⟩
    refine ⟨φ⁻¹, ?_⟩
    rw [smul_mk]
    apply Quotient.sound
    rw [signedOn_equiv_iff]
    simpa [inv_smul_smul] using SignedOn.isSwitchingEquiv_smul φ⁻¹ hsw
  · rintro ⟨φ, hφ⟩
    rw [smul_mk] at hφ
    have hsw' : sg₂.IsSwitchingEquiv (φ⁻¹ • sg₁) := by
      simpa [inv_smul_smul] using SignedOn.isSwitchingEquiv_smul φ⁻¹ (Quotient.exact hφ)
    exact ⟨φ⁻¹ • sg₁, hsw', (SignedOn.isIso_iff_exists_smul sg₁ (φ⁻¹ • sg₁)).mpr ⟨φ⁻¹, rfl⟩⟩

/-- Canonical bijection between `Γ.SwitchingIsoClass` and the quotient of `Γ.SwitchingClass`
by the `(Γ ≃g Γ)`-orbit relation. -/
@[expose] def switchingIsoClassEquivOrbitQuotient (Γ : SimpleGraph V) :
    Γ.SwitchingIsoClass ≃ Quotient (MulAction.orbitRel (Γ ≃g Γ) Γ.SwitchingClass) where
  toFun := Quotient.lift
    (fun sg ↦ Quotient.mk (MulAction.orbitRel (Γ ≃g Γ) Γ.SwitchingClass) ⟦sg⟧)
    fun sg₁ sg₂ h ↦ Quotient.sound ((isSwitchingIso_iff_orbitRel sg₁ sg₂).mp h)
  invFun := Quotient.lift
    (Quotient.lift (fun sg ↦ Quotient.mk (switchingIsoSetoid Γ) sg)
      fun sg₁ _ h ↦ Quotient.sound ⟨_, SignedOn.isSwitchingEquiv_symm h, SignedOn.isIso_refl sg₁⟩)
    fun c₁ c₂ h ↦ by
      induction c₁ using Quotient.inductionOn with | h sg₁ =>
      induction c₂ using Quotient.inductionOn with | h sg₂ =>
      exact Quotient.sound ((isSwitchingIso_iff_orbitRel sg₁ sg₂).mpr h)
  left_inv x := Quotient.inductionOn x fun _ ↦ rfl
  right_inv y := by
    induction y using Quotient.inductionOn with | h c =>
    induction c using Quotient.inductionOn with | h sg => rfl

@[simp]
theorem switchingIsoClassEquivOrbitQuotient_mk (Γ : SimpleGraph V) (sg : Γ.SignedOn) :
    switchingIsoClassEquivOrbitQuotient Γ (Quotient.mk (switchingIsoSetoid Γ) sg) =
      Quotient.mk (MulAction.orbitRel (Γ ≃g Γ) Γ.SwitchingClass) ⟦sg⟧ := rfl

@[simp]
theorem switchingIsoClassEquivOrbitQuotient_symm_mk (Γ : SimpleGraph V) (sg : Γ.SignedOn) :
    (switchingIsoClassEquivOrbitQuotient Γ).symm
        (Quotient.mk (MulAction.orbitRel (Γ ≃g Γ) Γ.SwitchingClass) ⟦sg⟧) =
      Quotient.mk (switchingIsoSetoid Γ) sg := rfl

/-- The number of switching non-isomorphic signed graphs on `Γ` equals the number of
`(Γ ≃g Γ)`-orbits on `Ω_s(Γ)`. -/
theorem switchingIsoCount_eq_card_orbitQuotient (Γ : SimpleGraph V) :
    switchingIsoCount Γ = Nat.card (Quotient (MulAction.orbitRel (Γ ≃g Γ) Γ.SwitchingClass)) :=
  Nat.card_congr (switchingIsoClassEquivOrbitQuotient Γ)

end SwitchingClassAction

/-! ### 4. Signed Degrees, Minimum Negative Edges, and `K_3` Witnesses -/

namespace SignedOn

section Degrees

variable {V : Type*} {Γ : SimpleGraph V}

/-- The positive degree `d⁺_sg(v)` of `v` in `sg : Γ.SignedOn`. -/
@[expose] def posDegree (sg : Γ.SignedOn) (v : V) [Fintype (Γ.neighborSet v)] : ℕ :=
  ((Γ.neighborFinset v).attach.filter (fun w ↦ sg.sign
    ⟨s(v, w.val), Γ.mem_edgeSet.mpr ((Γ.mem_neighborFinset v w.val).mp w.property)⟩ = 1)).card

/-- The negative degree `d⁻_sg(v)` of `v` in `sg : Γ.SignedOn`. -/
@[expose] def negDegree (sg : Γ.SignedOn) (v : V) [Fintype (Γ.neighborSet v)] : ℕ :=
  ((Γ.neighborFinset v).attach.filter (fun w ↦ sg.sign
    ⟨s(v, w.val), Γ.mem_edgeSet.mpr ((Γ.mem_neighborFinset v w.val).mp w.property)⟩ = -1)).card

/-- Definitional unfolding of `SignedOn.posDegree`. -/
theorem posDegree_def (sg : Γ.SignedOn) (v : V) [Fintype (Γ.neighborSet v)] :
    sg.posDegree v = ((Γ.neighborFinset v).attach.filter (fun w ↦ sg.sign
      ⟨s(v, w.val), Γ.mem_edgeSet.mpr ((Γ.mem_neighborFinset v w.val).mp w.property)⟩ =
          1)).card := rfl

/-- Definitional unfolding of `SignedOn.negDegree`. -/
theorem negDegree_def (sg : Γ.SignedOn) (v : V) [Fintype (Γ.neighborSet v)] :
    sg.negDegree v = ((Γ.neighborFinset v).attach.filter (fun w ↦ sg.sign
      ⟨s(v, w.val), Γ.mem_edgeSet.mpr ((Γ.mem_neighborFinset v w.val).mp w.property)⟩ =
          -1)).card := rfl

/-- Positive degree equals degree in `sg.posGraph`. -/
theorem posDegree_eq_degree (sg : Γ.SignedOn) (v : V) [Fintype (Γ.neighborSet v)]
    [Fintype (sg.posGraph.neighborSet v)] : sg.posDegree v = sg.posGraph.degree v := by
  classical
  rw [posDegree_def, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.val) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hw
    rw [mem_neighborFinset, posGraph_adj]
    exact ⟨(Γ.mem_neighborFinset v w.val).mp w.property, hw⟩
  · rw [mem_neighborFinset, posGraph_adj] at hu
    exact ⟨⟨u, (Γ.mem_neighborFinset v u).mpr hu.1⟩, by simp [hu.2], rfl⟩

/-- Negative degree equals degree in `sg.negGraph`. -/
theorem negDegree_eq_degree (sg : Γ.SignedOn) (v : V) [Fintype (Γ.neighborSet v)]
    [Fintype (sg.negGraph.neighborSet v)] : sg.negDegree v = sg.negGraph.degree v := by
  classical
  rw [negDegree_def, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.val) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hw
    rw [mem_neighborFinset, negGraph_adj]
    exact ⟨(Γ.mem_neighborFinset v w.val).mp w.property, hw⟩
  · rw [mem_neighborFinset, negGraph_adj] at hu
    exact ⟨⟨u, (Γ.mem_neighborFinset v u).mpr hu.1⟩, by simp [hu.2], rfl⟩

/-- The positive and negative degrees at `v` sum to `Γ.degree v`. -/
theorem posDegree_add_negDegree (sg : Γ.SignedOn) (v : V) [Fintype (Γ.neighborSet v)] :
    sg.posDegree v + sg.negDegree v = Γ.degree v := by
  rw [posDegree_def, negDegree_def, ← card_neighborFinset_eq_degree]
  conv_rhs => rw [← Finset.card_attach]
  have hneg_eq :
      ((Γ.neighborFinset v).attach.filter (fun w ↦ sg.sign
        ⟨s(v, w.val), Γ.mem_edgeSet.mpr ((Γ.mem_neighborFinset v w.val).mp w.property)⟩ = -1)) =
      ((Γ.neighborFinset v).attach.filter (fun w ↦ ¬ sg.sign
        ⟨s(v, w.val), Γ.mem_edgeSet.mpr ((Γ.mem_neighborFinset v w.val).mp w.property)⟩ = 1)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_attach, true_and]
    rcases Int.units_eq_one_or (sg.sign
      ⟨s(v, w.val), Γ.mem_edgeSet.mpr
          ((Γ.mem_neighborFinset v w.val).mp w.property)⟩) with h | h <;>
      simp [h]
  rw [hneg_eq, Finset.card_filter_add_card_filter_not]

end Degrees

end SignedOn

section MinNegEdges

variable {V : Type*} {Γ : SimpleGraph V}

/-- The minimum number of negative edges `μ[Γ, σ] = min_{sg ∈ c} |E_{sg⁻}|` over all signed
graphs in a switching class `c : Γ.SwitchingClass`. -/
@[expose] noncomputable def minNegEdges [Fintype V] [DecidableRel Γ.Adj] (c : Γ.SwitchingClass) :
    ℕ :=
  sInf {n : ℕ | ∃ sg : Γ.SignedOn, ⟦sg⟧ = c ∧ n = sg.negGraph.edgeFinset.card}

/-- Definitional unfolding of `SimpleGraph.minNegEdges`. -/
theorem minNegEdges_def [Fintype V] [DecidableRel Γ.Adj] (c : Γ.SwitchingClass) :
    minNegEdges c =
      sInf {n : ℕ | ∃ sg : Γ.SignedOn, ⟦sg⟧ = c ∧ n = sg.negGraph.edgeFinset.card} := rfl

/-- Upper bound `minNegEdges ⟦sg⟧ ≤ |E(sg⁻)|` for any representative `sg`. -/
theorem minNegEdges_le [Fintype V] [DecidableRel Γ.Adj] (sg : Γ.SignedOn) :
    minNegEdges (⟦sg⟧ : Γ.SwitchingClass) ≤ sg.negGraph.edgeFinset.card :=
  Nat.sInf_le ⟨sg, rfl, rfl⟩

/-- The minimum `minNegEdges c` is attained by some representative `sg ∈ c`. -/
theorem exists_minNegEdges [Fintype V] [DecidableRel Γ.Adj] (c : Γ.SwitchingClass) :
    ∃ sg : Γ.SignedOn, ⟦sg⟧ = c ∧ sg.negGraph.edgeFinset.card = minNegEdges c := by
  obtain ⟨sg₀, hsg₀⟩ := Quotient.exists_rep c
  have hne : {n : ℕ | ∃ sg : Γ.SignedOn, ⟦sg⟧ = c ∧ n = sg.negGraph.edgeFinset.card}.Nonempty :=
    ⟨sg₀.negGraph.edgeFinset.card, sg₀, hsg₀, rfl⟩
  obtain ⟨sg, hsgc, hcard⟩ := Nat.sInf_mem hne
  exact ⟨sg, hsgc, hcard.symm⟩

/-- `(Γ ≃g Γ)`-invariance of `minNegEdges`. -/
theorem minNegEdges_smul [Fintype V] [DecidableRel Γ.Adj] (φ : Γ ≃g Γ)
    (c : Γ.SwitchingClass) : minNegEdges (φ • c) = minNegEdges c := by
  rw [minNegEdges_def, minNegEdges_def]
  congr 1
  ext n
  constructor
  · rintro ⟨sg, hsg, rfl⟩
    refine ⟨φ⁻¹ • sg, ?_, (SignedOn.negGraphSmulIso φ⁻¹ sg).card_edgeFinset_eq.symm⟩
    rw [← smul_mk, hsg, inv_smul_smul]
  · rintro ⟨sg, hsg, rfl⟩
    refine ⟨φ • sg, ?_, (SignedOn.negGraphSmulIso φ sg).card_edgeFinset_eq.symm⟩
    rw [← smul_mk, hsg]

end MinNegEdges

section ConcreteWitnesses

/-- Non-vacuity check on `K₃`: there are exactly `2` switching equivalence classes on
`completeGraph (Fin 3)`. -/
theorem card_switchingClass_completeGraph_fin_three :
    Nat.card (SwitchingClass (completeGraph (Fin 3))) = 2 := by
  rw [card_switchingClass_of_connected connected_top,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- Non-vacuity check on `K₃`: there are exactly `2` switching isomorphism classes on
`completeGraph (Fin 3)`. -/
theorem switchingIsoCount_completeGraph_fin_three :
    switchingIsoCount (completeGraph (Fin 3)) = 2 := by
  rw [switchingIsoCount_eq_card_orbitQuotient]
  let K₃ := completeGraph (Fin 3)
  let sgPos : K₃.SignedOn := SignedOn.allPos K₃
  let sgNeg : K₃.SignedOn := SignedOn.mk fun _ ↦ -1
  have hminPos : minNegEdges (⟦sgPos⟧ : K₃.SwitchingClass) = 0 := by
    have hle := minNegEdges_le sgPos
    have h0 : sgPos.negGraph.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
      ext u v
      simp [sgPos]
    omega
  have hminNeg_pos : 0 < minNegEdges (⟦sgNeg⟧ : K₃.SwitchingClass) := by
    obtain ⟨sg, hsgc, hcard⟩ := exists_minNegEdges (⟦sgNeg⟧ : K₃.SwitchingClass)
    rw [← hcard]
    by_contra hzero
    have h0 : sg.negGraph.edgeFinset.card = 0 := by omega
    rw [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty] at h0
    have hsg_eq_pos : sg = sgPos := by
      apply SignedOn.ext_negGraph_iff.mpr
      rw [h0]
      ext u v
      simp [sgPos]
    subst hsg_eq_pos
    rcases Quotient.exact hsgc with ⟨θ, hθ⟩
    have h01 := congrArg (fun S : K₃.SignedOn ↦ S.sign ⟨s(0, 1), by decide⟩) hθ
    have h12 := congrArg (fun S : K₃.SignedOn ↦ S.sign ⟨s(1, 2), by decide⟩) hθ
    have h02 := congrArg (fun S : K₃.SignedOn ↦ S.sign ⟨s(0, 2), by decide⟩) hθ
    simp only [sgPos, sgNeg, SignedOn.sign_mk] at h01 h12 h02
    rw [SignedOn.switch_sign_mk (SignedOn.allPos K₃) θ (by decide : K₃.Adj 0 1)] at h01
    rw [SignedOn.switch_sign_mk (SignedOn.allPos K₃) θ (by decide : K₃.Adj 1 2)] at h12
    rw [SignedOn.switch_sign_mk (SignedOn.allPos K₃) θ (by decide : K₃.Adj 0 2)] at h02
    simp only [SignedOn.allPos_sign, mul_one] at h01 h12 h02
    have hprod : (-1 : ℤˣ) * (-1) * (-1) = (θ 0 * θ 1) * (θ 1 * θ 2) * (θ 0 * θ 2) := by
      rw [← h01, ← h12, ← h02]
    have hprod1 : (θ 0 * θ 1) * (θ 1 * θ 2) * (θ 0 * θ 2) = 1 := by
      calc (θ 0 * θ 1) * (θ 1 * θ 2) * (θ 0 * θ 2)
          = (θ 0 * θ 0) * (θ 1 * θ 1) * (θ 2 * θ 2) := by ac_rfl
        _ = 1 := by simp [Int.units_mul_self]
    rw [hprod1] at hprod
    exact absurd hprod (by decide)
  have hneq_orbit :
      Quotient.mk (MulAction.orbitRel (K₃ ≃g K₃) K₃.SwitchingClass) ⟦sgPos⟧ ≠
      Quotient.mk (MulAction.orbitRel (K₃ ≃g K₃) K₃.SwitchingClass) ⟦sgNeg⟧ := by
    intro h
    obtain ⟨φ, hφ⟩ := Quotient.exact h
    dsimp only at hφ
    have hmin := minNegEdges_smul φ (⟦sgNeg⟧ : K₃.SwitchingClass)
    rw [hφ, hminPos] at hmin
    omega
  have hle2 : Nat.card (Quotient (MulAction.orbitRel (K₃ ≃g K₃) K₃.SwitchingClass)) ≤ 2 := by
    rw [← card_switchingClass_completeGraph_fin_three]
    exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  have hge2 : 2 ≤ Nat.card (Quotient (MulAction.orbitRel (K₃ ≃g K₃) K₃.SwitchingClass)) := by
    have hinj : Function.Injective (fun b : Bool ↦
        if b then Quotient.mk (MulAction.orbitRel (K₃ ≃g K₃) K₃.SwitchingClass) ⟦sgPos⟧
        else Quotient.mk (MulAction.orbitRel (K₃ ≃g K₃) K₃.SwitchingClass) ⟦sgNeg⟧) := by
      intro a b hab
      cases a <;> cases b <;> simp_all [hneq_orbit.symm]
    simpa using Nat.card_le_card_of_injective _ hinj
  exact le_antisymm hle2 hge2

end ConcreteWitnesses

end SimpleGraph
