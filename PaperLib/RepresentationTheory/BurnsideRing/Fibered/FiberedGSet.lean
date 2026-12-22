module

public import PaperLib.RepresentationTheory.BurnsideRing.Fibered.Subcharacter
public import Mathlib.Algebra.Group.Action.Sum

/-!
# Fibered $G$-Sets and the Orbit-Stabilizer Correspondence

This module defines genuine $A$-fibered $G$-sets `RepresentationTheory.FiberedGSet` (with finite
$(G \times A)$-orbit space and free $A$-fibers, requiring no finiteness of $A$), equivariant
equivalence `IsEquiv`, constructors (`empty`, `unit`, `sum`, `tensorProd`, `ofSubcharacter`), and
the orbit-stabilizer correspondence (`pointSubgroup`, `pointHom`, `pointSubcharacter`,
`orbitSubcharacter`).

## Main declarations

- `RepresentationTheory.FiberedGSet`, `RepresentationTheory.FiberedGSet.IsEquiv`: $A$-fibered
  $G$-sets and equivariant equivalence.
- `RepresentationTheory.FiberedGSet.empty`, `RepresentationTheory.FiberedGSet.unit`,
  `RepresentationTheory.FiberedGSet.sum`, `RepresentationTheory.FiberedGSet.tensorProd`,
  `RepresentationTheory.FiberedGSet.ofSubcharacter`: algebraic constructors and homogeneous
  $A$-fibered $G$-sets.
- `RepresentationTheory.FiberedGSet.pointSubgroup`, `RepresentationTheory.FiberedGSet.pointHom`,
  `RepresentationTheory.FiberedGSet.pointSubcharacter`,
  `RepresentationTheory.FiberedGSet.orbitSubcharacter`: orbit-stabilizer theorem for $A$-free
  $(G \times A)$-sets.

## References

* Benjamín García, Alberto G. Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and
  cyclic fiber groups*, arXiv:2406.14513 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

universe u v w w₁ w₂ w₃

namespace RepresentationTheory

/-! ### 1. Fibered $G$-Sets and Orbit-Stabilizer Correspondence -/

/-- An $A$-fibered $G$-set: a type with a $(G \times A)$-action having finitely many orbits and
free $A$-fibers. -/
structure FiberedGSet (G : Type u) (A : Type v) [Group G] [Group A] : Type (max u v (w + 1)) where
  /-- The underlying carrier set. -/
  carrier : Type w
  /-- The left action of $G \times A$ on the carrier. -/
  action : MulAction (G × A) carrier
  /-- Finiteness of the set of $(G \times A)$-orbits. -/
  finiteOrbits : Finite (MulAction.orbitRel.Quotient (G × A) carrier)
  /-- Freeness of the fiber action of $A$: if $(1, a) \cdot x = x$ then $a = 1$. -/
  free_fiber : ∀ (a : A) (x : carrier), ((1 : G), a) • x = x → a = 1

attribute [instance] FiberedGSet.action FiberedGSet.finiteOrbits

namespace FiberedGSet

section EquivAndConstructors

variable {G : Type u} {A : Type v} [Group G] [Group A]

/-- Two $A$-fibered $G$-sets are isomorphic if there is a $(G \times A)$-equivariant bijection. -/
def IsEquiv (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) : Prop :=
  ∃ e : X.carrier ≃ Y.carrier, MulAction.IsEquivariant (G × A) e

/-- Unfolding lemma for `FiberedGSet.IsEquiv`. -/
lemma isEquiv_def (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) :
    X.IsEquiv Y = ∃ e : X.carrier ≃ Y.carrier, MulAction.IsEquivariant (G × A) e := rfl

/-- Characterization of `FiberedGSet.IsEquiv` via an equivariant bijection. -/
@[simp, grind =]
lemma isEquiv_iff (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) :
    X.IsEquiv Y ↔ ∃ e : X.carrier ≃ Y.carrier, MulAction.IsEquivariant (G × A) e := Iff.rfl

/-- Equivalence of $A$-fibered $G$-sets is reflexive. -/
lemma IsEquiv.refl (X : FiberedGSet.{u, v, w} G A) : X.IsEquiv X :=
  ⟨Equiv.refl X.carrier, fun _ _ ↦ rfl⟩

/-- Equivalence of $A$-fibered $G$-sets is symmetric. -/
lemma IsEquiv.symm {X : FiberedGSet.{u, v, w₁} G A} {Y : FiberedGSet.{u, v, w₂} G A}
    (h : X.IsEquiv Y) : Y.IsEquiv X :=
  let ⟨e, he⟩ := h; ⟨e.symm, he.symm⟩

/-- Equivalence of $A$-fibered $G$-sets is transitive. -/
lemma IsEquiv.trans {X : FiberedGSet.{u, v, w₁} G A} {Y : FiberedGSet.{u, v, w₂} G A}
    {Z : FiberedGSet.{u, v, w₃} G A} (h₁ : X.IsEquiv Y) (h₂ : Y.IsEquiv Z) : X.IsEquiv Z :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₁.trans e₂, he₂.comp he₁⟩

/-- Disjoint union $X \sqcup Y$ of two $A$-fibered $G$-sets. -/
def sum (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) :
    FiberedGSet.{u, v, max w₁ w₂} G A where
  carrier := X.carrier ⊕ Y.carrier
  action := inferInstance
  finiteOrbits := by
    let f : MulAction.orbitRel.Quotient (G × A) X.carrier ⊕
        MulAction.orbitRel.Quotient (G × A) Y.carrier →
        MulAction.orbitRel.Quotient (G × A) (X.carrier ⊕ Y.carrier) :=
      Sum.elim (Quotient.map Sum.inl fun _ _ ⟨g, hg⟩ ↦ ⟨g, congrArg Sum.inl hg⟩)
        (Quotient.map Sum.inr fun _ _ ⟨g, hg⟩ ↦ ⟨g, congrArg Sum.inr hg⟩)
    refine Finite.of_surjective f fun q ↦ Quotient.inductionOn q fun xy ↦ ?_
    rcases xy with x | y
    · exact ⟨Sum.inl (Quotient.mk _ x), rfl⟩
    · exact ⟨Sum.inr (Quotient.mk _ y), rfl⟩
  free_fiber a xy h := by
    rcases xy with x | y
    · exact X.free_fiber a x (Sum.inl.inj h)
    · exact Y.free_fiber a y (Sum.inr.inj h)

/-- Unfolding lemma for `FiberedGSet.sum`. -/
lemma sum_def (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) :
    X.sum Y = { carrier := X.carrier ⊕ Y.carrier, action := inferInstance
                finiteOrbits := (X.sum Y).finiteOrbits, free_fiber := (X.sum Y).free_fiber } :=
  rfl

/-- Homogeneous $A$-fibered $G$-set $(G \times A) / \Gamma_\varphi(H)$ for $(H, \varphi)$. -/
def ofSubcharacter (p : Subcharacter G A) : FiberedGSet.{u, v, max u v} G A where
  carrier := (G × A) ⧸ p.graph
  action := inferInstance
  finiteOrbits :=
    have : Subsingleton (MulAction.orbitRel.Quotient (G × A) ((G × A) ⧸ p.graph)) :=
      ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ ↦ by
        induction x₁ using QuotientGroup.induction_on with | H g₁ =>
        induction x₂ using QuotientGroup.induction_on with | H g₂ =>
        exact Quotient.sound ⟨g₁ * g₂⁻¹, by
          change (((g₁ * g₂⁻¹) * g₂ : G × A) : (G × A) ⧸ p.graph) = (g₁ : (G × A) ⧸ p.graph)
          rw [inv_mul_cancel_right]⟩⟩
    Finite.of_subsingleton
  free_fiber a x h := by
    induction x using QuotientGroup.induction_on with | H gb =>
    rcases gb with ⟨g, b⟩
    change (((1, a) * (g, b) : G × A) : (G × A) ⧸ p.graph) = ((g, b) : (G × A) ⧸ p.graph) at h
    rw [Prod.mk_mul_mk, one_mul, QuotientGroup.eq] at h
    have hmem : ((1 : G), b⁻¹ * a⁻¹ * b) ∈ p.graph := by simpa [mul_assoc] using h
    obtain ⟨hx1, ha⟩ := (Subcharacter.mem_graph_iff p ((1 : G), b⁻¹ * a⁻¹ * b)).mp hmem
    have h1 : p.hom ⟨1, hx1⟩ = 1 := map_one p.hom
    rw [h1] at ha
    have ha1 : a⁻¹ = 1 := by simpa [mul_assoc] using congr_arg (fun z ↦ b * z * b⁻¹) ha
    exact inv_eq_one.mp ha1

/-- Unfolding lemma for `FiberedGSet.ofSubcharacter`. -/
lemma ofSubcharacter_def (p : Subcharacter G A) :
    ofSubcharacter p = { carrier := (G × A) ⧸ p.graph, action := inferInstance
                         finiteOrbits := (ofSubcharacter p).finiteOrbits
                         free_fiber := (ofSubcharacter p).free_fiber } := rfl

end EquivAndConstructors

section ExplicitConstructors

variable (G : Type u) (A : Type v) [Group G] [Group A]

/-- The empty $A$-fibered $G$-set. -/
def empty : FiberedGSet.{u, v, w} G A where
  carrier := PEmpty.{w + 1}
  action := { smul := fun _ x ↦ PEmpty.elim x, one_smul := fun x ↦ PEmpty.elim x
              mul_smul := fun _ _ x ↦ PEmpty.elim x }
  finiteOrbits := Finite.of_subsingleton
  free_fiber _ x := PEmpty.elim x

/-- Unfolding lemma for `FiberedGSet.empty`. -/
lemma empty_def :
    (empty G A : FiberedGSet.{u, v, w} G A) =
      { carrier := PEmpty.{w + 1}, action := (empty G A : FiberedGSet.{u, v, w} G A).action
        finiteOrbits := Finite.of_subsingleton, free_fiber := fun _ x ↦ PEmpty.elim x } := rfl

/-- The carrier of `FiberedGSet.empty G A` is empty. -/
instance instIsEmptyEmpty : IsEmpty (empty G A : FiberedGSet.{u, v, w} G A).carrier :=
  inferInstanceAs (IsEmpty PEmpty.{w + 1})

/-- The unit $A$-fibered $G$-set with carrier $A$ and action $(g, a) \cdot b = a b$. -/
def unit : FiberedGSet.{u, v, v} G A where
  carrier := A
  action := { smul := fun ga b ↦ ga.2 * b, one_smul := one_mul
              mul_smul := fun _ _ _ ↦ mul_assoc _ _ _ }
  finiteOrbits :=
    let _ : MulAction (G × A) A :=
      { smul := fun ga b ↦ ga.2 * b, one_smul := one_mul, mul_smul := fun _ _ _ ↦ mul_assoc _ _ _ }
    have : Subsingleton (MulAction.orbitRel.Quotient (G × A) A) :=
      ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun b₁ b₂ ↦
        Quotient.sound ⟨(1, b₁ * b₂⁻¹), by
          change ((1 : G), b₁ * b₂⁻¹).2 * b₂ = b₁; simp⟩⟩
    Finite.of_subsingleton
  free_fiber a b h := by change a * b = b at h; exact mul_eq_right.mp h

/-- Unfolding lemma for `FiberedGSet.unit`. -/
lemma unit_def :
    unit G A = { carrier := A, action := (unit G A).action
                 finiteOrbits := (unit G A).finiteOrbits, free_fiber := (unit G A).free_fiber } :=
  rfl

/-- Action formula on `FiberedGSet.unit G A`: $(g, a) \cdot b = a b$. -/
@[simp, grind =]
lemma unit_smul (g : G) (a b : A) :
    ((unit G A).action.smul (g, a) b) = a * b := rfl

end ExplicitConstructors

section TensorProdAndOfSubcharComm

variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- Two homogeneous $A$-fibered $G$-sets `ofSubcharacter p` and `ofSubcharacter q` are
equivariantly isomorphic iff $p$ and $q$ lie in the same $G$-orbit (for abelian $A$). -/
theorem isEquiv_ofSubcharacter_iff (p q : Subcharacter G A) :
    (ofSubcharacter p).IsEquiv (ofSubcharacter q) ↔
      SubcharacterOrbit.mk p = SubcharacterOrbit.mk q := by
  rw [SubcharacterOrbit.mk_eq_mk_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · let x₀ : (ofSubcharacter p).carrier := ((1 : G × A) : (G × A) ⧸ p.graph)
    let y₀ : (ofSubcharacter q).carrier := e x₀
    have hstab : MulAction.stabilizer (G × A) y₀ = p.graph := by
      ext ga
      rw [MulAction.mem_stabilizer_iff]
      have heq : ga • y₀ = e (ga • x₀) := (he ga x₀).symm
      rw [heq, Equiv.apply_eq_iff_eq]
      change ga ∈ MulAction.stabilizer (G × A) x₀ ↔ ga ∈ p.graph
      change ga ∈ MulAction.stabilizer (G × A) ((1 : G × A) : (G × A) ⧸ p.graph) ↔ ga ∈ p.graph
      rw [MulAction.stabilizer_quotient]
    rcases Quotient.exists_rep y₀ with ⟨ga, hga⟩
    have hstab' : MulAction.stabilizer (G × A) ((ga : G × A) : (G × A) ⧸ q.graph) = p.graph := by
      have hga' : ((ga : G × A) : (G × A) ⧸ q.graph) = y₀ := hga
      exact (congrArg (fun z : (ofSubcharacter q).carrier ↦
        MulAction.stabilizer (G × A) z) hga').trans hstab
    rw [MulAction.stabilizer_quotient_mk] at hstab'
    obtain ⟨g, hg⟩ := Subcharacter.isConjugate_graph_iff.mp ⟨ga, hstab'⟩
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  · subst hg
    have hconj : MulAut.conj (g, (1 : A)) • p.graph = (g • p).graph :=
      Subcharacter.conj_one_smul_graph g p
    let e : (G × A) ⧸ p.graph ≃ (G × A) ⧸ (g • p).graph :=
      { toFun := Quotient.map' (fun x ↦ x * (g, (1 : A))⁻¹) fun x₁ x₂ h ↦ by
          rw [QuotientGroup.leftRel_apply] at h ⊢
          have hmem : (g, (1 : A)) * (x₁⁻¹ * x₂) * (g, (1 : A))⁻¹ ∈ (g • p).graph := by
            rw [← hconj]
            exact Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simpa [mul_assoc] using h)
          simpa [mul_assoc, mul_inv_rev] using hmem
        invFun := Quotient.map' (fun y ↦ y * (g, (1 : A))) fun y₁ y₂ h ↦ by
          rw [QuotientGroup.leftRel_apply] at h ⊢
          have hmem : (g, (1 : A))⁻¹ * (y₁⁻¹ * y₂) * (g, (1 : A)) ∈ p.graph := by
            have h' : y₁⁻¹ * y₂ ∈ MulAut.conj (g, (1 : A)) • p.graph := hconj ▸ h
            simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp h'
          simpa [mul_assoc, mul_inv_rev] using hmem
        left_inv := fun x ↦ by
          induction x using QuotientGroup.induction_on with | H ga =>
          change Quotient.mk'' (ga * (g, (1 : A))⁻¹ * (g, (1 : A))) = Quotient.mk'' ga
          rw [mul_assoc, inv_mul_cancel, mul_one]
        right_inv := fun y ↦ by
          induction y using QuotientGroup.induction_on with | H ga =>
          change Quotient.mk'' (ga * (g, (1 : A)) * (g, (1 : A))⁻¹) = Quotient.mk'' ga
          rw [mul_assoc, mul_inv_cancel, mul_one] }
    refine ⟨e, fun ga x ↦ ?_⟩
    induction x using QuotientGroup.induction_on with | H x₀ =>
    change Quotient.mk'' (ga * x₀ * (g, 1)⁻¹) = Quotient.mk'' (ga * (x₀ * (g, 1)⁻¹))
    rw [mul_assoc]

/-- Equivalence relation $(x, y) \sim ((1, a) \cdot x, (1, a^{-1}) \cdot y)$ for $X \otimes_A Y$.
-/
def tensorProdRel (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A)
    (p q : X.carrier × Y.carrier) : Prop :=
  ∃ a : A, q.1 = ((1 : G), a) • p.1 ∧ q.2 = ((1 : G), a⁻¹) • p.2

/-- Unfolding lemma for `FiberedGSet.tensorProdRel`. -/
lemma tensorProdRel_def (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A)
    (p q : X.carrier × Y.carrier) :
    tensorProdRel X Y p q = ∃ a : A, q.1 = ((1 : G), a) • p.1 ∧ q.2 = ((1 : G), a⁻¹) • p.2 := rfl

lemma tensorProdRel_equiv (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) :
    Equivalence (tensorProdRel X Y) where
  refl p := ⟨1, by change p.1 = (1 : G × A) • p.1; simp,
    by simp only [inv_one]; change p.2 = (1 : G × A) • p.2; simp⟩
  symm {p q} h := by
    rcases h with ⟨a, h1, h2⟩
    refine ⟨a⁻¹, ?_, ?_⟩
    · rw [h1, ← mul_smul, Prod.mk_mul_mk, one_mul, inv_mul_cancel]
      change p.1 = (1 : G × A) • p.1; simp
    · rw [h2, inv_inv, ← mul_smul, Prod.mk_mul_mk, one_mul, mul_inv_cancel]
      change p.2 = (1 : G × A) • p.2; simp
  trans {p q r} hpq hqr := by
    rcases hpq with ⟨a, ha1, ha2⟩; rcases hqr with ⟨b, hb1, hb2⟩
    refine ⟨b * a, ?_, ?_⟩
    · rw [hb1, ha1, ← mul_smul, Prod.mk_mul_mk, one_mul]
    · rw [hb2, ha2, ← mul_smul, Prod.mk_mul_mk, one_mul, mul_inv_rev, mul_comm a⁻¹ b⁻¹]

/-- Setoid associated with `FiberedGSet.tensorProdRel`. -/
def tensorProdSetoid (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) :
    Setoid (X.carrier × Y.carrier) where
  r := tensorProdRel X Y
  iseqv := tensorProdRel_equiv X Y

/-- Unfolding lemma for `FiberedGSet.tensorProdSetoid`. -/
lemma tensorProdSetoid_def (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) :
    (tensorProdSetoid X Y).r = tensorProdRel X Y := rfl

/-- Underlying quotient type $X \otimes_A Y$. -/
abbrev TensorProdCarrier (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) :
    Type (max w₁ w₂) :=
  Quotient (tensorProdSetoid X Y)

/-- Action of $G \times A$ on `TensorProdCarrier X Y`. -/
instance tensorProdAction (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) :
    MulAction (G × A) (TensorProdCarrier X Y) where
  smul ga := Quotient.map (fun p : X.carrier × Y.carrier ↦ (ga • p.1, (ga.1, (1 : A)) • p.2))
    (fun p q ⟨a, h1, h2⟩ ↦ ⟨a, by
      dsimp only
      rw [h1, ← mul_smul, ← mul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul,
        mul_comm ga.2 a], by
      dsimp only
      rw [h2, ← mul_smul, ← mul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul,
        one_mul, mul_one]⟩)
  one_smul z := Quotient.inductionOn (s := tensorProdSetoid X Y) z fun p ↦ by
    change Quotient.mk (tensorProdSetoid X Y) ((1 : G × A) • p.1, (1 : G × A) • p.2) =
      Quotient.mk (tensorProdSetoid X Y) p
    simp
  mul_smul g₁ g₂ z := Quotient.inductionOn (s := tensorProdSetoid X Y) z fun p ↦ by
    change Quotient.mk (tensorProdSetoid X Y) ((g₁ * g₂) • p.1, ((g₁ * g₂).1, (1 : A)) • p.2) =
      Quotient.mk (tensorProdSetoid X Y)
        (g₁ • (g₂ • p.1), (g₁.1, (1 : A)) • ((g₂.1, (1 : A)) • p.2))
    rw [mul_smul]
    refine congrArg (Quotient.mk (tensorProdSetoid X Y)) (Prod.ext rfl ?_)
    dsimp only
    rw [← mul_smul]
    simp only [Prod.fst_mul, Prod.mk_mul_mk, mul_one]

/-- Tensor product $X \otimes_A Y$ of two $A$-fibered $G$-sets over finite $G$ and abelian $A$. -/
def tensorProd [Finite G] (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) :
    FiberedGSet.{u, v, max w₁ w₂} G A where
  carrier := TensorProdCarrier X Y
  action := tensorProdAction X Y
  finiteOrbits := by
    let _ := tensorProdAction X Y
    let f : MulAction.orbitRel.Quotient (G × A) X.carrier ×
        MulAction.orbitRel.Quotient (G × A) Y.carrier × G →
        MulAction.orbitRel.Quotient (G × A) (TensorProdCarrier X Y) :=
      fun ⟨q₁, q₂, g⟩ ↦ Quotient.mk (MulAction.orbitRel (G × A) (TensorProdCarrier X Y))
        (Quotient.mk (tensorProdSetoid X Y) (q₁.out, (g, (1 : A)) • q₂.out))
    refine Finite.of_surjective f fun q ↦ Quotient.inductionOn q fun z ↦
      Quotient.inductionOn (s := tensorProdSetoid X Y) z fun ⟨x, y⟩ ↦ ?_
    let q₁ := Quotient.mk (MulAction.orbitRel (G × A) X.carrier) x
    let q₂ := Quotient.mk (MulAction.orbitRel (G × A) Y.carrier) y
    obtain ⟨⟨g₁, a₁⟩, hx⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq q₁))
    obtain ⟨⟨g₂, a₂⟩, hy⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq q₂))
    have hx' : (g₁⁻¹, a₁⁻¹) • q₁.out = x := by
      rw [← hx, ← mul_smul, Prod.mk_mul_mk, inv_mul_cancel, inv_mul_cancel]
      change (1 : G × A) • x = x; simp
    have hy' : (g₂⁻¹, a₂⁻¹) • q₂.out = y := by
      rw [← hy, ← mul_smul, Prod.mk_mul_mk, inv_mul_cancel, inv_mul_cancel]
      change (1 : G × A) • y = y; simp
    refine ⟨(q₁, q₂, g₁ * g₂⁻¹), Quotient.sound ⟨(g₁, a₁ * a₂), ?_⟩⟩
    have hrel : Quotient.mk (tensorProdSetoid X Y) (x, y) =
        Quotient.mk (tensorProdSetoid X Y)
          ((g₁⁻¹, a₁⁻¹ * a₂⁻¹) • q₁.out, (g₂⁻¹, (1 : A)) • q₂.out) := by
      refine Quotient.sound ⟨a₂⁻¹, ?_, ?_⟩
      · rw [← hx', ← mul_smul, Prod.mk_mul_mk, one_mul, mul_comm a₂⁻¹ a₁⁻¹]
      · rw [← hy', inv_inv, ← mul_smul, Prod.mk_mul_mk, one_mul, mul_inv_cancel]
    rw [hrel]
    have h1 : (g₁, a₁ * a₂) • ((g₁⁻¹, a₁⁻¹ * a₂⁻¹) • q₁.out) = q₁.out := by
      rw [← mul_smul, Prod.mk_mul_mk, mul_inv_cancel, ← mul_inv_rev, mul_comm a₂ a₁, mul_inv_cancel]
      change (1 : G × A) • q₁.out = q₁.out; simp
    have h2 : (g₁, (1 : A)) • ((g₂⁻¹, (1 : A)) • q₂.out) = (g₁ * g₂⁻¹, (1 : A)) • q₂.out := by
      rw [← mul_smul, Prod.mk_mul_mk, mul_one]
    change Quotient.mk (tensorProdSetoid X Y)
        ((g₁, a₁ * a₂) • ((g₁⁻¹, a₁⁻¹ * a₂⁻¹) • q₁.out),
          (g₁, (1 : A)) • ((g₂⁻¹, (1 : A)) • q₂.out)) =
      Quotient.mk (tensorProdSetoid X Y) (q₁.out, (g₁ * g₂⁻¹, (1 : A)) • q₂.out)
    rw [h1, h2]
  free_fiber c z h := by
    induction z using Quotient.inductionOn (s := tensorProdSetoid X Y) with | h xy =>
    rcases xy with ⟨x, y⟩
    change Quotient.mk (tensorProdSetoid X Y) (((1 : G), c) • x, ((1 : G), (1 : A)) • y) =
      Quotient.mk (tensorProdSetoid X Y) (x, y) at h
    rcases Quotient.exact h with ⟨a, hx, hy⟩
    dsimp only at hx hy
    have h1y : ((1 : G), (1 : A)) • y = y := one_smul (G × A) y
    rw [h1y] at hy
    have ha : a = 1 := inv_eq_one.mp (Y.free_fiber a⁻¹ y hy.symm)
    subst ha
    have h1x : ((1 : G), (1 : A)) • ((1 : G), c) • x = ((1 : G), c) • x :=
      one_smul (G × A) (((1 : G), c) • x)
    rw [h1x] at hx
    exact X.free_fiber c x hx.symm

/-- Unfolding lemma for `FiberedGSet.tensorProd`. -/
lemma tensorProd_def [Finite G] (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) :
    X.tensorProd Y = { carrier := TensorProdCarrier X Y, action := tensorProdAction X Y
                       finiteOrbits := (X.tensorProd Y).finiteOrbits
                       free_fiber := (X.tensorProd Y).free_fiber } := rfl

/-- Action formula on `FiberedGSet.tensorProd`:
$(g, a) \cdot [x, y] = [(g, a) \cdot x, (g, 1) \cdot y]$. -/
@[simp, grind =]
lemma tensorProd_smul_mk (X : FiberedGSet.{u, v, w₁} G A)
    (Y : FiberedGSet.{u, v, w₂} G A) (g : G) (a : A) (x : X.carrier) (y : Y.carrier) :
    ((g, a) • (Quotient.mk (tensorProdSetoid X Y) (x, y) : TensorProdCarrier X Y)) =
      (Quotient.mk (tensorProdSetoid X Y) ((g, a) • x, (g, (1 : A)) • y) :
        TensorProdCarrier X Y) := rfl

end TensorProdAndOfSubcharComm

section OrbitStabilizer

variable {G : Type u} {A : Type v} [Group G] [Group A]

/-- The subgroup $H_x = \{g \in G \mid \exists a \in A,\, (g, a) \cdot x = x\} \le G$. -/
def pointSubgroup {X : FiberedGSet.{u, v, w} G A} (x : X.carrier) : Subgroup G :=
  (MulAction.stabilizer (G × A) x).map (MonoidHom.fst G A)

/-- Unfolding lemma for `FiberedGSet.pointSubgroup`. -/
lemma pointSubgroup_def {X : FiberedGSet.{u, v, w} G A} (x : X.carrier) :
    pointSubgroup x = (MulAction.stabilizer (G × A) x).map (MonoidHom.fst G A) := rfl

/-- Membership characterization for `FiberedGSet.pointSubgroup`. -/
@[simp, grind =]
lemma mem_pointSubgroup_iff {X : FiberedGSet.{u, v, w} G A} {x : X.carrier} {g : G} :
    g ∈ pointSubgroup x ↔ ∃ a : A, (g, a) • x = x := by
  simp [pointSubgroup, MulAction.mem_stabilizer_iff]

/-- Uniqueness of the fiber element $a \in A$ witnessing $(g, a) \cdot x = x$. -/
lemma pointSubgroup_unique_fiber {X : FiberedGSet.{u, v, w} G A} (x : X.carrier)
    {g : G} {a₁ a₂ : A} (h₁ : (g, a₁) • x = x) (h₂ : (g, a₂) • x = x) : a₁ = a₂ := by
  have h : ((1 : G), a₁ * a₂⁻¹) • x = x := by
    have heq : ((1 : G), a₁ * a₂⁻¹) = (g, a₁) * (g, a₂)⁻¹ := by simp
    rw [heq, mul_smul, inv_smul_eq_iff.mpr h₂.symm, h₁]
  exact mul_inv_eq_one.mp (X.free_fiber (a₁ * a₂⁻¹) x h)

/-- The unique homomorphism $\varphi_x : H_x \to^* A$ satisfying $(g, \varphi_x(g)) \cdot x = x$.
-/
noncomputable def pointHom {X : FiberedGSet.{u, v, w} G A} (x : X.carrier) :
    pointSubgroup x →* A where
  toFun g := Classical.choose (mem_pointSubgroup_iff.mp g.property)
  map_one' := pointSubgroup_unique_fiber x
    (Classical.choose_spec (mem_pointSubgroup_iff.mp (pointSubgroup x).one_mem))
    (by change (1 : G × A) • x = x; simp)
  map_mul' g₁ g₂ := by
    have h₁ := Classical.choose_spec (mem_pointSubgroup_iff.mp g₁.property)
    have h₂ := Classical.choose_spec (mem_pointSubgroup_iff.mp g₂.property)
    have h₁₂ := Classical.choose_spec (mem_pointSubgroup_iff.mp (g₁ * g₂).property)
    refine pointSubgroup_unique_fiber x h₁₂ ?_
    rw [Subgroup.coe_mul, ← Prod.mk_mul_mk, mul_smul, h₂, h₁]

/-- Unfolding lemma for `FiberedGSet.pointHom`. -/
lemma pointHom_def {X : FiberedGSet.{u, v, w} G A} (x : X.carrier) :
    pointHom x = { toFun := fun g ↦ Classical.choose (mem_pointSubgroup_iff.mp g.property)
                   map_one' := (pointHom x).map_one', map_mul' := (pointHom x).map_mul' } := rfl

/-- Characterization of `FiberedGSet.pointHom x g`: `(g, pointHom x g) • x = x`. -/
lemma pointHom_spec {X : FiberedGSet.{u, v, w} G A} (x : X.carrier) (g : pointSubgroup x) :
    (g.val, pointHom x g) • x = x := Classical.choose_spec (mem_pointSubgroup_iff.mp g.property)

/-- The unique subcharacter $(H_x, \varphi_x)$ attached to $x \in X$. -/
noncomputable def pointSubcharacter {X : FiberedGSet.{u, v, w} G A} (x : X.carrier) :
    Subcharacter G A := ⟨pointSubgroup x, pointHom x⟩

/-- Unfolding lemma for `FiberedGSet.pointSubcharacter`. -/
lemma pointSubcharacter_def {X : FiberedGSet.{u, v, w} G A} (x : X.carrier) :
    pointSubcharacter x = ⟨pointSubgroup x, pointHom x⟩ := rfl

/-- Orbit-stabilizer theorem: `(pointSubcharacter x).graph = MulAction.stabilizer (G × A) x`. -/
@[simp, grind =]
theorem pointSubcharacter_graph {X : FiberedGSet.{u, v, w} G A} (x : X.carrier) :
    (pointSubcharacter x).graph = MulAction.stabilizer (G × A) x := by
  ext ⟨g, a⟩
  rw [Subcharacter.mem_graph_iff, MulAction.mem_stabilizer_iff]
  refine ⟨fun ⟨hg, ha⟩ ↦ ?_, fun h ↦ ?_⟩
  · have ha' : a = pointHom x ⟨g, hg⟩ := ha
    rw [ha']; exact pointHom_spec x ⟨g, hg⟩
  · have hg : g ∈ pointSubgroup x := mem_pointSubgroup_iff.mpr ⟨a, h⟩
    exact ⟨hg, pointSubgroup_unique_fiber x h (pointHom_spec x ⟨g, hg⟩)⟩

/-- Uniqueness of `FiberedGSet.pointSubcharacter x`. -/
theorem pointSubcharacter_unique {X : FiberedGSet.{u, v, w} G A} (x : X.carrier)
    {p : Subcharacter G A} (hp : p.graph = MulAction.stabilizer (G × A) x) :
    p = pointSubcharacter x :=
  Subcharacter.graph_eq_iff.mp (hp.trans (pointSubcharacter_graph x).symm)

/-- Acting by $(g, 1) \in G \times A$ conjugates `pointSubcharacter x` by $g$. -/
lemma pointSubcharacter_smul_one {X : FiberedGSet.{u, v, w} G A} (g : G) (x : X.carrier) :
    pointSubcharacter ((g, (1 : A)) • x) = g • pointSubcharacter x := by
  rw [← Subcharacter.graph_eq_iff, pointSubcharacter_graph, MulAction.stabilizer_smul_eq,
    ← pointSubcharacter_graph x, Subcharacter.conj_one_smul_graph]

end OrbitStabilizer

section OrbitStabilizerComm

variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- When $A$ is abelian, acting by $(g, a)$ conjugates `pointSubcharacter x` by $g$. -/
lemma pointSubcharacter_smul {X : FiberedGSet.{u, v, w} G A} (g : G) (a : A) (x : X.carrier) :
    pointSubcharacter ((g, a) • x) = g • pointSubcharacter x := by
  rw [← Subcharacter.graph_eq_iff, pointSubcharacter_graph, MulAction.stabilizer_smul_eq,
    ← pointSubcharacter_graph x, Subcharacter.conj_smul_graph]

/-- The subcharacter orbit $[H_x, \varphi_x]_G$ of a $(G \times A)$-orbit when $A$ is abelian. -/
noncomputable def orbitSubcharacter {X : FiberedGSet.{u, v, w} G A}
    (q : MulAction.orbitRel.Quotient (G × A) X.carrier) : SubcharacterOrbit G A :=
  Quotient.lift (s := MulAction.orbitRel (G × A) X.carrier)
    (fun x : X.carrier ↦ SubcharacterOrbit.mk (pointSubcharacter x))
    (fun _ _ ⟨⟨g, a⟩, hg⟩ ↦ by rw [← hg, pointSubcharacter_smul, SubcharacterOrbit.conj_smul_mk]) q

/-- Unfolding lemma for `FiberedGSet.orbitSubcharacter`. -/
lemma orbitSubcharacter_def {X : FiberedGSet.{u, v, w} G A}
    (q : MulAction.orbitRel.Quotient (G × A) X.carrier) :
    orbitSubcharacter q = Quotient.lift (s := MulAction.orbitRel (G × A) X.carrier)
      (fun x : X.carrier ↦ SubcharacterOrbit.mk (pointSubcharacter x))
      (fun _ _ ⟨⟨g, a⟩, hg⟩ ↦ by
        rw [← hg, pointSubcharacter_smul, SubcharacterOrbit.conj_smul_mk]) q := rfl

/-- Evaluating `FiberedGSet.orbitSubcharacter` on the orbit of $x \in X$. -/
@[simp, grind =]
lemma orbitSubcharacter_mk {X : FiberedGSet.{u, v, w} G A} (x : X.carrier) :
    orbitSubcharacter (Quotient.mk (MulAction.orbitRel (G × A) X.carrier) x) =
      SubcharacterOrbit.mk (pointSubcharacter x) := rfl

end OrbitStabilizerComm

end FiberedGSet

end RepresentationTheory
