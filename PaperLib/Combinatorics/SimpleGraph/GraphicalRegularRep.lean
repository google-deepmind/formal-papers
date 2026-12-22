module

public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
public import PaperLib.GroupTheory.GroupAction.DoubleOrbit.Schreier
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Graphical Regular Representations, Sabidussi's Theorem, and Cayley Dichotomies

This module develops **Graphical Regular Representations (GRRs)** on `SimpleGraph V` and
`SimpleGraph.mulCayley S` over arbitrary (not necessarily finite) groups `Γ`:

1. **Definitions, invariance, and cardinality**: `SimpleGraph.IsGRR`, isomorphism invariance
   (`SimpleGraph.Iso.isGRR_iff`, `SimpleGraph.IsGRR.congr_group`, `SimpleGraph.isGRR_congr_group`),
   and vertex/automorphism cardinalities (`SimpleGraph.IsGRR.natCard_vert_eq`,
   `SimpleGraph.IsGRR.natCard_aut_eq`).
2. **Cayley characterizations and step preservation**: `SimpleGraph.mulCayleyMulLeftHom`, four
   equivalent GRR criteria (`SimpleGraph.isGRR_mulCayley_iff_isSimplyTransitive`,
   `SimpleGraph.isGRR_mulCayley_iff_bijective_mulLeftHom`,
   `SimpleGraph.isGRR_mulCayley_iff_surjective_mulLeftHom`,
   `SimpleGraph.isGRR_mulCayley_iff_stabilizer_one`), and `SimpleGraph.IsGRR.mul_inv_apply_eq`.
3. **Transport and obstructions**: `SimpleGraph.mulCayleyIsoOfMulEquiv`,
   `SimpleGraph.isGRR_mulCayley_image_iff`, `SimpleGraph.mulCayleyAutOfMulAut`, and
   `SimpleGraph.not_isGRR_mulCayley_of_mulAut_ne_one`.
4. **Sabidussi, abelian exponent two, connectedness, and cubic dichotomy**:
   `SimpleGraph.IsGRR.exists_iso_mulCayley`, `SimpleGraph.IsGRR.inv_eq_self_of_commGroup`,
   `SimpleGraph.closure_eq_top_of_isGRR_mulCayley`, `SimpleGraph.connected_of_isGRR_mulCayley`,
   `SimpleGraph.isRegularOfDegree_mulCayley_iff_ncard_eq`, and
   `SimpleGraph.cubic_mulCayley_genSet_dichotomy`.
5. **Witnesses**: positive/sharpness witnesses on `Multiplicative (ZMod 2)`, non-GRR witness on
   `Multiplicative (ZMod 3)`, connected `12`-vertex GRR and obstructed non-GRR witnesses on
   `DihedralGroup 6`, and cubic dichotomy witnesses on `DihedralGroup 3` and `DihedralGroup 6`.

## Main declarations

* `SimpleGraph.IsGRR`, `SimpleGraph.Iso.isGRR_iff`, `SimpleGraph.IsGRR.congr_group`,
  `SimpleGraph.isGRR_congr_group`, `SimpleGraph.IsGRR.natCard_vert_eq`,
  `SimpleGraph.IsGRR.natCard_aut_eq`, `SimpleGraph.mulCayleyMulLeftHom`,
  `SimpleGraph.mulCayleyMulLeftHom_injective`, `SimpleGraph.IsGRR.mul_inv_apply_eq`,
  `SimpleGraph.IsGRR.apply_mul_eq`, `SimpleGraph.mulCayleyIsoOfMulEquiv`,
  `SimpleGraph.isGRR_mulCayley_image_iff`, `SimpleGraph.mulCayleyAutOfMulAut`,
  `SimpleGraph.not_isGRR_mulCayley_of_mulAut_ne_one`, `SimpleGraph.IsGRR.exists_iso_mulCayley`,
  `SimpleGraph.IsGRR.inv_eq_self_of_commGroup`, `SimpleGraph.IsGRR.sq_eq_one_of_commGroup`,
  `SimpleGraph.closure_eq_top_of_isGRR_mulCayley`, `SimpleGraph.connected_of_isGRR_mulCayley`,
  `SimpleGraph.IsGRR.connected`, `SimpleGraph.isRegularOfDegree_mulCayley_iff_ncard_eq`,
  `SimpleGraph.cubic_mulCayley_genSet_dichotomy`, `SimpleGraph.isGRR_mulCayley_zmod_two_singleton`,
  `SimpleGraph.isGRR_mulCayley_zmod_two_empty_not_connected`,
  `SimpleGraph.not_isGRR_mulCayley_zmod_three`, `SimpleGraph.isGRR_mulCayley_dihedralSixGRRSet`.

## References

* Josef Lauri, Jonathan Ebejer, *Using Schur Rings to Produce GRRs for Dihedral Groups*,
  arXiv:2401.02305 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace SimpleGraph

/-! ### 1. Graphical Regular Representations, Isomorphism Invariance, and Cardinality -/

section Basic

/-- A simple graph `G : SimpleGraph V` is a **graphical regular representation (GRR)** of a group
`Γ` if `V` is nonempty, `G ≃g G` is isomorphic to `Γ`, and `G ≃g G` acts simply transitively on
`V`. -/
def IsGRR {V : Type*} (G : SimpleGraph V) (Γ : Type*) [Group Γ] : Prop :=
  Nonempty V ∧ Nonempty ((G ≃g G) ≃* Γ) ∧ MulAction.IsSimplyTransitive (G ≃g G) V

/-- Definitional unfolding of `SimpleGraph.IsGRR`. -/
lemma isGRR_def {V : Type*} (G : SimpleGraph V) (Γ : Type*) [Group Γ] :
    G.IsGRR Γ =
      (Nonempty V ∧ Nonempty ((G ≃g G) ≃* Γ) ∧ MulAction.IsSimplyTransitive (G ≃g G) V) := rfl

/-- Logical characterization of `SimpleGraph.IsGRR`. -/
@[simp, grind =]
theorem isGRR_iff {V : Type*} (G : SimpleGraph V) (Γ : Type*) [Group Γ] :
    G.IsGRR Γ ↔
      Nonempty V ∧ Nonempty ((G ≃g G) ≃* Γ) ∧ MulAction.IsSimplyTransitive (G ≃g G) V := Iff.rfl

private def autMulEquivOfIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : (G₁ ≃g G₁) ≃* (G₂ ≃g G₂) where
  toFun φ := e.symm.trans (φ.trans e)
  invFun ψ := e.trans (ψ.trans e.symm)
  left_inv φ := by ext x; simp
  right_inv ψ := by ext y; simp
  map_mul' φ₁ φ₂ := by ext y; simp [RelIso.mul_apply]

private lemma isGRR_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {Γ : Type*} [Group Γ] (h : G₁.IsGRR Γ) : G₂.IsGRR Γ := by
  obtain ⟨⟨v₀⟩, ⟨α⟩, hST⟩ := h
  refine ⟨⟨e v₀⟩, ⟨(autMulEquivOfIso e).symm.trans α⟩, ?_⟩
  rw [MulAction.isSimplyTransitive_iff_existsUnique] at hST ⊢
  intro w₁ w₂
  obtain ⟨φ, hφ, hunique⟩ := hST (e.symm w₁) (e.symm w₂)
  refine ⟨autMulEquivOfIso e φ, ?_, fun ψ hψ ↦ ?_⟩
  · change e (φ (e.symm w₁)) = w₂
    have hφ' : φ (e.symm w₁) = e.symm w₂ := hφ
    rw [hφ', e.apply_symm_apply]
  · have hψ' : ((autMulEquivOfIso e).symm ψ) • e.symm w₁ = e.symm w₂ := by
      change e.symm (ψ (e (e.symm w₁))) = e.symm w₂
      have hw : ψ w₁ = w₂ := hψ
      rw [e.apply_symm_apply, hw]
    exact (autMulEquivOfIso e).symm_apply_eq.mp (hunique _ hψ')

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsGRR`. -/
theorem Iso.isGRR_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (Γ : Type*) [Group Γ] : G₁.IsGRR Γ ↔ G₂.IsGRR Γ :=
  ⟨isGRR_of_iso e, isGRR_of_iso e.symm⟩

/-- Transport `SimpleGraph.IsGRR` along a group isomorphism `Γ₁ ≃* Γ₂`. -/
theorem IsGRR.congr_group {V : Type*} {G : SimpleGraph V} {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (h : G.IsGRR Γ₁) (e : Γ₁ ≃* Γ₂) : G.IsGRR Γ₂ := ⟨h.1, h.2.1.map fun α ↦ α.trans e, h.2.2⟩

/-- `SimpleGraph.IsGRR` is invariant under group isomorphisms `Γ₁ ≃* Γ₂`. -/
theorem isGRR_congr_group {V : Type*} (G : SimpleGraph V) {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (e : Γ₁ ≃* Γ₂) : G.IsGRR Γ₁ ↔ G.IsGRR Γ₂ :=
  ⟨fun h ↦ h.congr_group e, fun h ↦ h.congr_group e.symm⟩

/-- If `G : SimpleGraph V` is a GRR of `Γ`, then `Nat.card V = Nat.card Γ`. -/
theorem IsGRR.natCard_vert_eq {V : Type*} {G : SimpleGraph V} {Γ : Type*} [Group Γ]
    (h : G.IsGRR Γ) : Nat.card V = Nat.card Γ := by
  obtain ⟨⟨v₀⟩, ⟨e⟩, hST⟩ := h
  let _ : MulAction.IsSimplyTransitive (G ≃g G) V := hST
  exact Nat.card_congr ((MulAction.simplyTransitiveEquiv (G ≃g G) v₀).symm.trans e.toEquiv)

/-- If `G : SimpleGraph V` is a GRR of `Γ`, then `Nat.card (G ≃g G) = Nat.card Γ`. -/
theorem IsGRR.natCard_aut_eq {V : Type*} {G : SimpleGraph V} {Γ : Type*} [Group Γ]
    (h : G.IsGRR Γ) : Nat.card (G ≃g G) = Nat.card Γ := by
  obtain ⟨_, ⟨e⟩, _⟩ := h; exact Nat.card_congr e.toEquiv

end Basic

/-! ### 2. Left-Translation Homomorphism and Cayley GRR Characterizations -/

section CayleyCharacterizations

variable {Γ : Type*} [Group Γ]

/-- Left multiplication as a group homomorphism `Γ →* (mulCayley S ≃g mulCayley S)`. -/
def mulCayleyMulLeftHom (S : Set Γ) : Γ →* (mulCayley S ≃g mulCayley S) where
  toFun := mulCayleyMulLeftIso S
  map_one' := mulCayleyMulLeftIso_one S
  map_mul' := mulCayleyMulLeftIso_mul S

/-- Definitional unfolding of `SimpleGraph.mulCayleyMulLeftHom`. -/
lemma mulCayleyMulLeftHom_def (S : Set Γ) :
    mulCayleyMulLeftHom S =
      { toFun := mulCayleyMulLeftIso S, map_one' := mulCayleyMulLeftIso_one S,
        map_mul' := mulCayleyMulLeftIso_mul S } := rfl

@[simp, grind =]
theorem mulCayleyMulLeftHom_apply (S : Set Γ) (g : Γ) :
    mulCayleyMulLeftHom S g = mulCayleyMulLeftIso S g := rfl

/-- The left-multiplication homomorphism `SimpleGraph.mulCayleyMulLeftHom S` is always injective. -/
theorem mulCayleyMulLeftHom_injective (S : Set Γ) :
    Function.Injective (mulCayleyMulLeftHom S) := fun _ _ h ↦ by simpa using congrArg (· (1 : Γ)) h

private lemma surjective_mulCayleyMulLeftHom_of_stabilizer_one {S : Set Γ}
    (hstab : ∀ φ : mulCayley S ≃g mulCayley S, φ 1 = 1 → φ = 1) :
    Function.Surjective (mulCayleyMulLeftHom S) := fun φ ↦ by
  refine ⟨φ 1, eq_of_inv_mul_eq_one (hstab _ ?_)⟩
  change (mulCayleyMulLeftIso S (φ 1)).symm (φ 1) = 1; simp

private lemma stabilizer_one_of_isSimplyTransitive {S : Set Γ}
    (hST : MulAction.IsSimplyTransitive (mulCayley S ≃g mulCayley S) Γ) :
    ∀ φ : mulCayley S ≃g mulCayley S, φ 1 = 1 → φ = 1 :=
  fun φ hφ ↦ hST.toIsCancelSMul.right_cancel φ 1 (1 : Γ) (by simpa [RelIso.smul_def] using hφ)

private lemma isGRR_mulCayley_of_bijective_mulLeftHom {S : Set Γ}
    (hbij : Function.Bijective (mulCayleyMulLeftHom S)) : (mulCayley S).IsGRR Γ := by
  refine ⟨⟨1⟩, ⟨(MulEquiv.ofBijective (mulCayleyMulLeftHom S) hbij).symm⟩, ?_⟩
  rw [MulAction.isSimplyTransitive_iff_existsUnique]
  refine fun x y ↦ ⟨mulCayleyMulLeftHom S (y * x⁻¹), inv_mul_cancel_right y x, fun φ hφ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hbij.2 φ
  exact congrArg (mulCayleyMulLeftHom S) (eq_mul_inv_of_mul_eq hφ)

/-- `(mulCayley S).IsGRR Γ` iff `mulCayley S ≃g mulCayley S` acts simply transitively on `Γ`. -/
theorem isGRR_mulCayley_iff_isSimplyTransitive {S : Set Γ} :
    (mulCayley S).IsGRR Γ ↔ MulAction.IsSimplyTransitive (mulCayley S ≃g mulCayley S) Γ :=
  ⟨fun h ↦ h.2.2, fun hST ↦ isGRR_mulCayley_of_bijective_mulLeftHom
    ⟨mulCayleyMulLeftHom_injective S,
      surjective_mulCayleyMulLeftHom_of_stabilizer_one (stabilizer_one_of_isSimplyTransitive hST)⟩⟩

/-- `(mulCayley S).IsGRR Γ` iff `SimpleGraph.mulCayleyMulLeftHom S` is bijective. -/
theorem isGRR_mulCayley_iff_bijective_mulLeftHom {S : Set Γ} :
    (mulCayley S).IsGRR Γ ↔ Function.Bijective (mulCayleyMulLeftHom S) :=
  ⟨fun h ↦ ⟨mulCayleyMulLeftHom_injective S,
    surjective_mulCayleyMulLeftHom_of_stabilizer_one (stabilizer_one_of_isSimplyTransitive h.2.2)⟩,
    isGRR_mulCayley_of_bijective_mulLeftHom⟩

/-- `(mulCayley S).IsGRR Γ` iff `SimpleGraph.mulCayleyMulLeftHom S` is surjective. -/
theorem isGRR_mulCayley_iff_surjective_mulLeftHom {S : Set Γ} :
    (mulCayley S).IsGRR Γ ↔ Function.Surjective (mulCayleyMulLeftHom S) :=
  isGRR_mulCayley_iff_bijective_mulLeftHom.trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨mulCayleyMulLeftHom_injective S, h⟩⟩

/-- `(mulCayley S).IsGRR Γ` iff `1 : Γ` has trivial stabilizer in `mulCayley S ≃g mulCayley S`. -/
theorem isGRR_mulCayley_iff_stabilizer_one {S : Set Γ} :
    (mulCayley S).IsGRR Γ ↔ ∀ φ : mulCayley S ≃g mulCayley S, φ 1 = 1 → φ = 1 :=
  ⟨fun h ↦ stabilizer_one_of_isSimplyTransitive h.2.2, fun hstab ↦
    isGRR_mulCayley_iff_surjective_mulLeftHom.mpr
      (surjective_mulCayleyMulLeftHom_of_stabilizer_one hstab)⟩

/-- Automorphisms of a Cayley GRR preserve all relative steps `(φ u)⁻¹ * (φ v) = u⁻¹ * v`. -/
theorem IsGRR.mul_inv_apply_eq {S : Set Γ} (h : (mulCayley S).IsGRR Γ)
    (φ : mulCayley S ≃g mulCayley S) (u v : Γ) : (φ u)⁻¹ * (φ v) = u⁻¹ * v := by
  obtain ⟨g, rfl⟩ := isGRR_mulCayley_iff_surjective_mulLeftHom.mp h φ; simp [mul_assoc]

/-- Every automorphism `φ` of a Cayley GRR is right-equivariant: `φ (u * s) = φ u * s`. -/
theorem IsGRR.apply_mul_eq {S : Set Γ} (h : (mulCayley S).IsGRR Γ)
    (φ : mulCayley S ≃g mulCayley S) (u s : Γ) : φ (u * s) = φ u * s := by
  obtain ⟨g, rfl⟩ := isGRR_mulCayley_iff_surjective_mulLeftHom.mp h φ; simp [mul_assoc]

end CayleyCharacterizations

/-! ### 3. Group-Isomorphism Transport and Automorphism Obstructions -/

section TransportAndObstruction

/-- A group isomorphism `α : Γ₁ ≃* Γ₂` induces `mulCayley S ≃g mulCayley (α '' S)`. -/
def mulCayleyIsoOfMulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] (α : Γ₁ ≃* Γ₂) (S : Set Γ₁) :
    mulCayley S ≃g mulCayley (α '' S) where
  toFun := α
  invFun := α.symm
  left_inv := α.symm_apply_apply
  right_inv := α.apply_symm_apply
  map_rel_iff' {u v} := by
    change (mulCayley (α '' S)).Adj (α u) (α v) ↔ (mulCayley S).Adj u v
    rw [mulCayley_adj, mulCayley_adj, α.injective.ne_iff, ← map_inv, ← map_mul, ← map_inv,
      ← map_mul, α.injective.mem_set_image, α.injective.mem_set_image]

/-- Definitional unfolding of `SimpleGraph.mulCayleyIsoOfMulEquiv` on underlying equivalences. -/
lemma mulCayleyIsoOfMulEquiv_def {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] (α : Γ₁ ≃* Γ₂)
    (S : Set Γ₁) : (mulCayleyIsoOfMulEquiv α S).toEquiv =
      { toFun := α, invFun := α.symm,
        left_inv := α.symm_apply_apply, right_inv := α.apply_symm_apply } := rfl

@[simp, grind =]
theorem mulCayleyIsoOfMulEquiv_apply {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] (α : Γ₁ ≃* Γ₂)
    (S : Set Γ₁) (g : Γ₁) : mulCayleyIsoOfMulEquiv α S g = α g := rfl

@[simp, grind =] theorem mulCayleyIsoOfMulEquiv_symm_apply {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (α : Γ₁ ≃* Γ₂) (S : Set Γ₁) (h : Γ₂) : (mulCayleyIsoOfMulEquiv α S).symm h = α.symm h := rfl

/-- Transporting a Cayley connection set along `α : Γ₁ ≃* Γ₂` preserves and reflects `IsGRR`. -/
theorem isGRR_mulCayley_image_iff {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] (α : Γ₁ ≃* Γ₂)
    (S : Set Γ₁) : (mulCayley (α '' S)).IsGRR Γ₂ ↔ (mulCayley S).IsGRR Γ₁ :=
  ((mulCayleyIsoOfMulEquiv α S).symm.isGRR_iff Γ₂).trans (isGRR_congr_group (mulCayley S) α.symm)

/-- A group automorphism `α : MulAut Γ` stabilizing `S` induces an automorphism of `mulCayley S`. -/
def mulCayleyAutOfMulAut {Γ : Type*} [Group Γ] {S : Set Γ} (α : MulAut Γ)
    (hS : ∀ g, g ∈ S ↔ α g ∈ S) : mulCayley S ≃g mulCayley S where
  toFun := α
  invFun := α.symm
  left_inv := α.symm_apply_apply
  right_inv := α.apply_symm_apply
  map_rel_iff' {u v} := by
    change (mulCayley S).Adj (α u) (α v) ↔ (mulCayley S).Adj u v
    rw [mulCayley_adj, mulCayley_adj, α.injective.ne_iff, ← map_inv, ← map_mul, ← map_inv,
      ← map_mul, ← hS (u⁻¹ * v), ← hS (v⁻¹ * u)]

/-- Definitional unfolding of `SimpleGraph.mulCayleyAutOfMulAut` on underlying equivalences. -/
lemma mulCayleyAutOfMulAut_def {Γ : Type*} [Group Γ] {S : Set Γ} (α : MulAut Γ)
    (hS : ∀ g, g ∈ S ↔ α g ∈ S) : (mulCayleyAutOfMulAut α hS).toEquiv =
      { toFun := α, invFun := α.symm,
        left_inv := α.symm_apply_apply, right_inv := α.apply_symm_apply } := rfl

@[simp, grind =] theorem mulCayleyAutOfMulAut_apply {Γ : Type*} [Group Γ] {S : Set Γ} (α : MulAut Γ)
    (hS : ∀ g, g ∈ S ↔ α g ∈ S) (g : Γ) : mulCayleyAutOfMulAut α hS g = α g := rfl

@[simp, grind =] theorem mulCayleyAutOfMulAut_symm_apply {Γ : Type*} [Group Γ] {S : Set Γ}
    (α : MulAut Γ) (hS : ∀ g, g ∈ S ↔ α g ∈ S) (g : Γ) :
    (mulCayleyAutOfMulAut α hS).symm g = α.symm g := rfl

/-- The Cayley graph automorphism induced by `α : MulAut Γ` fixes the identity vertex `1`. -/
theorem mulCayleyAutOfMulAut_one_apply {Γ : Type*} [Group Γ] {S : Set Γ} (α : MulAut Γ)
    (hS : ∀ g, g ∈ S ↔ α g ∈ S) : mulCayleyAutOfMulAut α hS 1 = 1 := by
  rw [mulCayleyAutOfMulAut_apply]; exact map_one α

/-- **Setwise-Stabilizing Automorphism Obstruction**: if `α : MulAut Γ` satisfies `α ≠ 1` and
`∀ g, g ∈ S ↔ α g ∈ S`, then `mulCayley S` is not a GRR of `Γ`. -/
theorem not_isGRR_mulCayley_of_mulAut_ne_one {Γ : Type*} [Group Γ] {S : Set Γ} {α : MulAut Γ}
    (hα : α ≠ 1) (hS : ∀ g, g ∈ S ↔ α g ∈ S) : ¬ (mulCayley S).IsGRR Γ := by
  intro hGRR
  have hfix := isGRR_mulCayley_iff_stabilizer_one.mp hGRR (mulCayleyAutOfMulAut α hS)
    (mulCayleyAutOfMulAut_one_apply α hS)
  refine hα (MulEquiv.ext fun g ↦ ?_); change α g = g
  simpa only [mulCayleyAutOfMulAut_apply, RelIso.one_apply] using congrArg (· g) hfix
end TransportAndObstruction

/-! ### 4. Sabidussi's Theorem, Abelian Obstruction, Connectedness, and Cubic Dichotomy -/

section SabidussiAndStructure

/-- **Sabidussi's Representation Theorem for GRRs**: every GRR `G` of `Γ` is isomorphic to
`mulCayley S` for a symmetric loop-free `S : Set Γ` with `(mulCayley S).IsGRR Γ`. -/
theorem IsGRR.exists_iso_mulCayley {V : Type*} {G : SimpleGraph V} {Γ : Type*} [Group Γ]
    (h : G.IsGRR Γ) :
    ∃ S : Set Γ, (1 : Γ) ∉ S ∧ S⁻¹ = S ∧ Nonempty (G ≃g mulCayley S) ∧ (mulCayley S).IsGRR Γ := by
  obtain ⟨⟨v₀⟩, ⟨α⟩, hST⟩ := h
  let _ : MulAction.IsSimplyTransitive (G ≃g G) V := hST
  let S : Set Γ := {s : Γ | G.Adj v₀ ((α.symm s) v₀)}
  have h1 : (1 : Γ) ∉ S := fun hmem ↦ by
    change G.Adj v₀ ((α.symm 1) v₀) at hmem; rw [map_one] at hmem; exact G.ne_of_adj hmem rfl
  have hsymm_mem : ∀ {s : Γ}, s ∈ S → s⁻¹ ∈ S := fun {s} hs ↦ by
    have hadj : G.Adj ((α.symm s⁻¹) v₀) ((α.symm s⁻¹) ((α.symm s) v₀)) :=
      (α.symm s⁻¹).map_adj_iff.mpr hs
    have hcancel : (α.symm s⁻¹) ((α.symm s) v₀) = v₀ := by
      change ((α.symm s⁻¹) * (α.symm s)) v₀ = v₀; rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hcancel] at hadj; exact hadj.symm
  have hS : S⁻¹ = S := Set.ext fun s ↦ ⟨fun hs ↦ inv_inv s ▸ hsymm_mem (Set.mem_inv.mp hs),
    fun hs ↦ Set.mem_inv.mpr (hsymm_mem hs)⟩
  let e : mulCayley S ≃g G :=
    { toFun := fun x ↦ (α.symm x) v₀
      invFun := fun v ↦ α ((MulAction.simplyTransitiveEquiv (G ≃g G) v₀).symm v)
      left_inv := fun x ↦ by
        change α ((MulAction.simplyTransitiveEquiv (G ≃g G) v₀).symm ((α.symm x) • v₀)) = x
        rw [MulAction.simplyTransitiveEquiv_symm_smul, α.apply_symm_apply]
      right_inv := fun v ↦ by
        change (α.symm (α ((MulAction.simplyTransitiveEquiv (G ≃g G) v₀).symm v))) • v₀ = v
        rw [α.symm_apply_apply, MulAction.simplyTransitiveEquiv_symm_apply_smul]
      map_rel_iff' := fun {x y} ↦ by
        simp only [Equiv.coe_fn_mk]
        have hshift : G.Adj ((α.symm x) v₀) ((α.symm y) v₀) ↔ x⁻¹ * y ∈ S := by
          rw [← (α.symm x⁻¹).map_adj_iff]
          have hx : (α.symm x⁻¹) ((α.symm x) v₀) = v₀ := by
            change ((α.symm x⁻¹) * (α.symm x)) v₀ = v₀
            rw [← map_mul, inv_mul_cancel, map_one]; rfl
          have hy : (α.symm x⁻¹) ((α.symm y) v₀) = (α.symm (x⁻¹ * y)) v₀ := by
            change ((α.symm x⁻¹) * (α.symm y)) v₀ = (α.symm (x⁻¹ * y)) v₀; rw [← map_mul]
          rw [hx, hy]; rfl
        rw [hshift, mulCayley_adj]
        exact ⟨fun hmem ↦ ⟨fun hxy ↦ h1 (by simpa [hxy] using hmem), Or.inl hmem⟩,
          fun ⟨_, hmem⟩ ↦ hmem.elim id fun hm ↦ by simpa using hsymm_mem hm⟩ }
  exact ⟨S, h1, hS, ⟨e.symm⟩, (e.symm.isGRR_iff Γ).mp ⟨⟨v₀⟩, ⟨α⟩, hST⟩⟩

/-- **Abelian GRR Exponent-Two Theorem** (Chao 1964, Sabidussi 1964): if a commutative group `Γ`
admits a GRR `G`, then every element `g : Γ` satisfies `g⁻¹ = g`. -/
theorem IsGRR.inv_eq_self_of_commGroup {V : Type*} {G : SimpleGraph V} {Γ : Type*} [CommGroup Γ]
    (h : G.IsGRR Γ) (g : Γ) : g⁻¹ = g := by
  obtain ⟨S, _, hS, _, hCay⟩ := h.exists_iso_mulCayley
  by_contra hne
  have hinv_ne : MulEquiv.inv Γ ≠ 1 := fun heq ↦ hne (congrArg (fun α : MulAut Γ ↦ α g) heq)
  have hS_inv : ∀ x : Γ, x ∈ S ↔ MulEquiv.inv Γ x ∈ S := fun x ↦ by
    change x ∈ S ↔ x⁻¹ ∈ S; conv_lhs => rw [← hS]
    exact Set.mem_inv.symm
  exact not_isGRR_mulCayley_of_mulAut_ne_one hinv_ne hS_inv hCay

/-- In any commutative group `Γ` admitting a GRR, every element satisfies `g ^ 2 = 1`. -/
theorem IsGRR.sq_eq_one_of_commGroup {V : Type*} {G : SimpleGraph V} {Γ : Type*} [CommGroup Γ]
    (h : G.IsGRR Γ) (g : Γ) : g ^ 2 = 1 := by
  rw [sq]; nth_rw 1 [← h.inv_eq_self_of_commGroup g]; exact inv_mul_cancel g

/-- No simple graph is a GRR of a commutative group containing an element `g` with `g⁻¹ ≠ g`. -/
theorem not_isGRR_of_commGroup_of_exists_inv_ne_self {V : Type*} (G : SimpleGraph V) {Γ : Type*}
    [CommGroup Γ] (h : ∃ g : Γ, g⁻¹ ≠ g) : ¬ G.IsGRR Γ :=
  let ⟨g, hg⟩ := h; fun hGRR ↦ hg (hGRR.inv_eq_self_of_commGroup g)

private lemma exists_two_ne_one_of_three_distinct {Γ : Type*} [One Γ]
    (hcard : ∃ x y z : Γ, x ≠ y ∧ x ≠ z ∧ y ≠ z) : ∃ a b : Γ, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hcard
  by_cases hx1 : x = 1
  · subst hx1; exact ⟨y, z, Ne.symm hxy, Ne.symm hxz, hyz⟩
  · by_cases hy1 : y = 1
    · subst hy1; exact ⟨x, z, hx1, Ne.symm hyz, hxz⟩
    · exact ⟨x, y, hx1, hy1, hxy⟩

/-- If `(mulCayley S).IsGRR Γ` and `Γ` has at least three distinct elements, then
`Subgroup.closure S = ⊤`. -/
theorem closure_eq_top_of_isGRR_mulCayley {Γ : Type*} [Group Γ] {S : Set Γ}
    (hGRR : (mulCayley S).IsGRR Γ) (hcard : ∃ x y z : Γ, x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    Subgroup.closure S = ⊤ := by
  classical
  let H : Subgroup Γ := Subgroup.closure S
  by_contra htop
  by_cases hbot : H = ⊥
  · obtain ⟨a, b, ha1, hb1, hab⟩ := exists_two_ne_one_of_three_distinct hcard
    have hempty : ∀ u v : Γ, ¬ (mulCayley S).Adj u v := fun u v hadj ↦ by
      rw [mulCayley_adj] at hadj
      have hmem : u⁻¹ * v ∈ H := hadj.2.elim (fun hs ↦ Subgroup.subset_closure hs)
        fun hs ↦ by simpa [mul_inv_rev] using H.inv_mem (Subgroup.subset_closure hs)
      rw [hbot, Subgroup.mem_bot] at hmem; exact hadj.1 (eq_of_inv_mul_eq_one hmem)
    let φ : mulCayley S ≃g mulCayley S :=
      { toEquiv := Equiv.swap a b, map_rel_iff' := by intro u v; simp [hempty] }
    have hφ_eq := isGRR_mulCayley_iff_stabilizer_one.mp hGRR φ
      (Equiv.swap_apply_of_ne_of_ne ha1.symm hb1.symm)
    have hφa : φ a = a := by rw [hφ_eq]; rfl
    exact hab (by simpa [φ] using hφa.symm)
  · have hex_h : ∃ h₀ ∈ H, h₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact hbot ((Subgroup.eq_bot_iff_forall H).mpr hall)
    have hex_g : ∃ g₀ : Γ, g₀ ∉ H := by
      by_contra hall; push Not at hall; exact htop ((Subgroup.eq_top_iff' H).mpr hall)
    obtain ⟨h₀, hh₀H, hh₀1⟩ := hex_h; obtain ⟨g₀, hg₀H⟩ := hex_g
    let c : Γ := g₀ * h₀ * g₀⁻¹
    have hc_mem : ∀ x : Γ, g₀⁻¹ * (c * x) ∈ H ↔ g₀⁻¹ * x ∈ H := fun x ↦ by
      have heq : g₀⁻¹ * (c * x) = h₀ * (g₀⁻¹ * x) := by simp [c, mul_assoc]
      rw [heq]; exact H.mul_mem_cancel_left hh₀H
    have hcinv_mem : ∀ x : Γ, g₀⁻¹ * (c⁻¹ * x) ∈ H ↔ g₀⁻¹ * x ∈ H := fun x ↦ by
      have heq : g₀⁻¹ * (c⁻¹ * x) = h₀⁻¹ * (g₀⁻¹ * x) := by simp [c, mul_assoc]
      rw [heq]; exact H.mul_mem_cancel_left (H.inv_mem hh₀H)
    have hadj_coset : ∀ {u v : Γ}, (mulCayley S).Adj u v → (g₀⁻¹ * u ∈ H ↔ g₀⁻¹ * v ∈ H) :=
      fun {u v} hadj ↦ by
        rw [mulCayley_adj] at hadj
        have huv : u⁻¹ * v ∈ H := hadj.2.elim (fun hs ↦ Subgroup.subset_closure hs)
          fun hs ↦ by simpa [mul_inv_rev] using H.inv_mem (Subgroup.subset_closure hs)
        have hv_eq : g₀⁻¹ * v = (g₀⁻¹ * u) * (u⁻¹ * v) := by simp [mul_assoc]
        rw [hv_eq]; exact (H.mul_mem_cancel_right huv).symm
    let f : Γ → Γ := fun x ↦ if g₀⁻¹ * x ∈ H then c * x else x
    let finv : Γ → Γ := fun x ↦ if g₀⁻¹ * x ∈ H then c⁻¹ * x else x
    let e : Γ ≃ Γ :=
      { toFun := f, invFun := finv
        left_inv := fun x ↦ by
          dsimp only [f, finv]; split_ifs with hx hcx
          exacts [inv_mul_cancel_left c x, False.elim (hcx ((hc_mem x).mpr hx)), rfl]
        right_inv := fun x ↦ by
          dsimp only [f, finv]; split_ifs with hx hcx
          exacts [mul_inv_cancel_left c x, False.elim (hcx ((hcinv_mem x).mpr hx)), rfl] }
    let φ : mulCayley S ≃g mulCayley S :=
      { toEquiv := e
        map_rel_iff' := fun {u v} ↦ by
          change (mulCayley S).Adj (f u) (f v) ↔ (mulCayley S).Adj u v
          refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
          · have hcos := hadj_coset hadj
            have hf_iff : ∀ z : Γ, g₀⁻¹ * f z ∈ H ↔ g₀⁻¹ * z ∈ H := fun z ↦ by
              dsimp only [f]; split_ifs with hz; exacts [hc_mem z, Iff.rfl]
            have huv_cos := (hf_iff u).symm.trans (hcos.trans (hf_iff v))
            by_cases hu : g₀⁻¹ * u ∈ H
            · simpa only [f, hu, huv_cos.mp hu, ↓reduceIte, mulCayley_adj_mul_iff_right] using hadj
            · have hv : g₀⁻¹ * v ∉ H := fun h ↦ hu (huv_cos.mpr h)
              simpa only [f, hu, hv, ↓reduceIte] using hadj
          · have huv_cos := hadj_coset hadj
            by_cases hu : g₀⁻¹ * u ∈ H
            · simpa only [f, hu, huv_cos.mp hu, ↓reduceIte, mulCayley_adj_mul_iff_right] using hadj
            · have hv : g₀⁻¹ * v ∉ H := fun h ↦ hu (huv_cos.mpr h)
              simpa only [f, hu, hv, ↓reduceIte] using hadj }
    have hφ1 : φ 1 = 1 := by
      change f 1 = 1
      have hnot : g₀⁻¹ * (1 : Γ) ∉ H := by
        rw [mul_one]; exact fun hmem ↦ hg₀H (inv_inv g₀ ▸ H.inv_mem hmem)
      simp only [f, hnot, ↓reduceIte]
    have hφ_eq := isGRR_mulCayley_iff_stabilizer_one.mp hGRR φ hφ1
    have hφg : φ g₀ = g₀ := by rw [hφ_eq]; rfl
    have hcalc : φ g₀ = g₀ * h₀ := by
      change f g₀ = g₀ * h₀
      simp only [f, c, mul_assoc, inv_mul_cancel, mul_one, H.one_mem, ↓reduceIte]
    rw [hcalc] at hφg; exact hh₀1 (mul_eq_left.mp hφg)

/-- Every Cayley GRR `mulCayley S` on a group `Γ` with at least three distinct elements is
connected. -/
theorem connected_of_isGRR_mulCayley {Γ : Type*} [Group Γ] {S : Set Γ}
    (hGRR : (mulCayley S).IsGRR Γ) (hcard : ∃ x y z : Γ, x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    (mulCayley S).Connected :=
  (connected_mulCayley_iff_closure_eq_top S).mpr (closure_eq_top_of_isGRR_mulCayley hGRR hcard)

private lemma exists_three_distinct_of_three_le_natCard {α : Type*} (hcard : 3 ≤ Nat.card α) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  classical
  have _ : Finite α := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype α := Fintype.ofFinite α
  have hcard' : 3 ≤ Fintype.card α := by simpa [Nat.card_eq_fintype_card] using hcard
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  refine ⟨e ⟨0, by omega⟩, e ⟨1, by omega⟩, e ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
    intro heq <;> have hidx := congrArg Fin.val (e.injective heq) <;> simp at hidx

/-- If `(mulCayley S).IsGRR Γ` and `3 ≤ Nat.card Γ`, then `Subgroup.closure S = ⊤`. -/
theorem closure_eq_top_of_isGRR_mulCayley_of_three_le_natCard {Γ : Type*} [Group Γ] {S : Set Γ}
    (hGRR : (mulCayley S).IsGRR Γ) (hcard : 3 ≤ Nat.card Γ) : Subgroup.closure S = ⊤ :=
  closure_eq_top_of_isGRR_mulCayley hGRR (exists_three_distinct_of_three_le_natCard hcard)

/-- If `(mulCayley S).IsGRR Γ` and `3 ≤ Nat.card Γ`, then `mulCayley S` is connected. -/
theorem connected_of_isGRR_mulCayley_of_three_le_natCard {Γ : Type*} [Group Γ] {S : Set Γ}
    (hGRR : (mulCayley S).IsGRR Γ) (hcard : 3 ≤ Nat.card Γ) : (mulCayley S).Connected :=
  connected_of_isGRR_mulCayley hGRR (exists_three_distinct_of_three_le_natCard hcard)

/-- Every GRR `G` of a group `Γ` with at least three distinct elements is connected. -/
theorem IsGRR.connected {V : Type*} {G : SimpleGraph V} {Γ : Type*} [Group Γ]
    (hGRR : G.IsGRR Γ) (hcard : ∃ x y z : Γ, x ≠ y ∧ x ≠ z ∧ y ≠ z) : G.Connected := by
  obtain ⟨S, _, _, ⟨e⟩, hCay⟩ := hGRR.exists_iso_mulCayley
  have hconn := connected_of_isGRR_mulCayley hCay hcard
  have _ : Nonempty V := hGRR.1
  exact ⟨fun u v ↦ by simpa using (hconn (e u) (e v)).map e.symm.toHom⟩

/-- Every GRR `G` of a group `Γ` with `3 ≤ Nat.card Γ` is connected. -/
theorem IsGRR.connected_of_three_le_natCard {V : Type*} {G : SimpleGraph V} {Γ : Type*} [Group Γ]
    (hGRR : G.IsGRR Γ) (hcard : 3 ≤ Nat.card Γ) : G.Connected :=
  hGRR.connected (exists_three_distinct_of_three_le_natCard hcard)

/-- When `1 ∉ S` and `S⁻¹ = S`, `(mulCayley S).neighborSet x = (x * ·) '' S`. -/
theorem neighborSet_mulCayley_eq_image {Γ : Type*} [Group Γ] {S : Set Γ}
    (h1 : (1 : Γ) ∉ S) (hS : S⁻¹ = S) (x : Γ) : (mulCayley S).neighborSet x = (x * ·) '' S := by
  ext y; rw [mem_neighborSet, mulCayley_adj, Set.mem_image]
  refine ⟨fun ⟨_, hmem⟩ ↦ hmem.elim (fun h ↦ ⟨x⁻¹ * y, h, mul_inv_cancel_left x y⟩) fun h ↦ ?_, ?_⟩
  · have hinv : x⁻¹ * y ∈ S⁻¹ := by simpa [mul_inv_rev] using Set.inv_mem_inv.mpr h
    exact ⟨x⁻¹ * y, hS ▸ hinv, mul_inv_cancel_left x y⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨fun heq ↦ h1 ?_, Or.inl (by simpa using hs)⟩
    have hs1 : x * 1 = x * s := by simpa using heq
    exact (mul_left_cancel hs1).symm ▸ hs

/-- For any finite subset `S : Set Γ`, the Cayley graph `mulCayley S` is locally finite. -/
@[instance_reducible]
noncomputable def locallyFiniteMulCayleyOfFinite {Γ : Type*} [Group Γ] {S : Set Γ}
    (hfin : S.Finite) : (mulCayley S).LocallyFinite := fun x ↦ by
  have hsub : (mulCayley S).neighborSet x ⊆ (x * ·) '' (S ∪ S⁻¹) := fun y hy ↦ by
    rw [mem_neighborSet, mulCayley_adj] at hy
    refine ⟨x⁻¹ * y, hy.2.elim Or.inl fun hs ↦ ?_, mul_inv_cancel_left x y⟩
    exact Or.inr (by simpa [mul_inv_rev] using Set.inv_mem_inv.mpr hs)
  exact ((hfin.union hfin.inv).image (x * ·)).subset hsub |>.fintype

/-- When `mulCayley S` is locally finite, `1 ∉ S`, and `S⁻¹ = S`, `mulCayley S` is regular of
degree `d` if and only if `S.ncard = d`. -/
theorem isRegularOfDegree_mulCayley_iff_ncard_eq {Γ : Type*} [Group Γ] {S : Set Γ}
    [(mulCayley S).LocallyFinite] (h1 : (1 : Γ) ∉ S) (hS : S⁻¹ = S) (d : ℕ) :
    (mulCayley S).IsRegularOfDegree d ↔ S.ncard = d := by
  have hdeg : ∀ x : Γ, (mulCayley S).degree x = S.ncard := fun x ↦ by
    rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard,
      neighborSet_mulCayley_eq_image h1 hS x,
      Set.ncard_image_of_injective S (mul_right_injective x)]
  exact ⟨fun hreg ↦ (hdeg 1).symm.trans (hreg 1), fun hd x ↦ (hdeg x).trans hd⟩

private lemma orderOf_eq_two_iff_inv_eq_self_of_ne_one {Γ : Type*} [Group Γ] {x : Γ}
    (hx : x ≠ 1) : orderOf x = 2 ↔ x⁻¹ = x := by
  rw [orderOf_eq_prime_iff (hp := Nat.fact_prime_two)]
  refine ⟨fun ⟨hsq, _⟩ ↦ inv_eq_of_mul_eq_one_left (by simpa [sq] using hsq), fun hinv ↦ ⟨?_, hx⟩⟩
  rw [sq]; nth_rw 1 [← hinv]; exact inv_mul_cancel x

/-- **Cubic Cayley Connecting-Set Dichotomy**: for any group `Γ` and `S : Set Γ` satisfying
`1 ∉ S`, `S⁻¹ = S`, and `S.ncard = 3`, either all three elements of `S` have order `2`, or
`S = {a, a⁻¹, b}` with `a⁻¹ ≠ a` and `orderOf b = 2`. -/
theorem cubic_mulCayley_genSet_dichotomy {Γ : Type*} [Group Γ] {S : Set Γ}
    (h1 : (1 : Γ) ∉ S) (hS : S⁻¹ = S) (hcard : S.ncard = 3) :
    (∀ s ∈ S, orderOf s = 2) ∨ (∃ a b : Γ, a⁻¹ ≠ a ∧ orderOf b = 2 ∧ S = {a, a⁻¹, b}) := by
  have hinv_mem : ∀ {s : Γ}, s ∈ S → s⁻¹ ∈ S := fun hs ↦ hS ▸ Set.inv_mem_inv.mpr hs
  by_cases hall : ∀ s ∈ S, s⁻¹ = s
  · exact Or.inl fun s hs ↦
      (orderOf_eq_two_iff_inv_eq_self_of_ne_one (fun heq ↦ h1 (heq ▸ hs))).mpr (hall s hs)
  · push Not at hall; obtain ⟨a, haS, ha_inv⟩ := hall
    have hainvS : a⁻¹ ∈ S := hinv_mem haS
    have hpair_sub : ({a, a⁻¹} : Set Γ) ⊆ S := fun x hx ↦ hx.elim (· ▸ haS) (· ▸ hainvS)
    have hdiff_card : (S \ {a, a⁻¹}).ncard = 1 := by
      rw [Set.ncard_sdiff hpair_sub, hcard, Set.ncard_pair ha_inv.symm]
    obtain ⟨b, hb_eq⟩ := Set.ncard_eq_one.mp hdiff_card
    have hb_mem_diff : b ∈ S \ {a, a⁻¹} := hb_eq ▸ Set.mem_singleton b
    have hbS : b ∈ S := hb_mem_diff.1
    have hS_eq : S = {a, a⁻¹, b} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (· ▸ haS) fun h ↦ h.elim (· ▸ hainvS) (· ▸ hbS)⟩
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxainv : x = a⁻¹
        · exact Or.inr (Or.inl hxainv)
        · have hxdiff : x ∈ S \ {a, a⁻¹} := ⟨hx, fun h ↦ h.elim hxa hxainv⟩
          rw [hb_eq, Set.mem_singleton_iff] at hxdiff; exact Or.inr (Or.inr hxdiff)
    have hbinv_eq : b⁻¹ = b := by
      have hbinvS : b⁻¹ ∈ S := hinv_mem hbS; rw [hS_eq] at hbinvS
      rcases hbinvS with hba | hbainv | hbb
      exacts [False.elim (hb_mem_diff.2 (Or.inr (inv_eq_iff_eq_inv.mp hba))),
        False.elim (hb_mem_diff.2 (Or.inl (inv_injective hbainv))), hbb]
    exact Or.inr ⟨a, b, ha_inv,
      (orderOf_eq_two_iff_inv_eq_self_of_ne_one (fun heq ↦ h1 (heq ▸ hbS))).mpr hbinv_eq, hS_eq⟩

/-- **Cubic Cayley Connecting-Set Dichotomy** (`IsRegularOfDegree 3` form). -/
theorem cubic_mulCayley_genSet_dichotomy_of_isRegularOfDegree {Γ : Type*} [Group Γ] {S : Set Γ}
    [(mulCayley S).LocallyFinite] (h1 : (1 : Γ) ∉ S) (hS : S⁻¹ = S)
    (hreg : (mulCayley S).IsRegularOfDegree 3) :
    (∀ s ∈ S, orderOf s = 2) ∨ (∃ a b : Γ, a⁻¹ ≠ a ∧ orderOf b = 2 ∧ S = {a, a⁻¹, b}) :=
  cubic_mulCayley_genSet_dichotomy h1 hS
    ((isRegularOfDegree_mulCayley_iff_ncard_eq h1 hS 3).mp hreg)

/-- **Cubic Cayley Connecting-Set Dichotomy** for finite symmetric loop-free `S : Set Γ`. -/
theorem cubic_mulCayley_genSet_dichotomy_of_finite {Γ : Type*} [Group Γ] {S : Set Γ}
    (hfin : S.Finite) (h1 : (1 : Γ) ∉ S) (hS : S⁻¹ = S)
    (hreg : @IsRegularOfDegree Γ (mulCayley S) (locallyFiniteMulCayleyOfFinite hfin) 3) :
    (∀ s ∈ S, orderOf s = 2) ∨ (∃ a b : Γ, a⁻¹ ≠ a ∧ orderOf b = 2 ∧ S = {a, a⁻¹, b}) := by
  let _ : (mulCayley S).LocallyFinite := locallyFiniteMulCayleyOfFinite hfin
  exact cubic_mulCayley_genSet_dichotomy_of_isRegularOfDegree h1 hS hreg
end SabidussiAndStructure

/-! ### 5. Concrete Positive, Negative, and Sharpness Witnesses -/

section Witnesses

private lemma multiplicative_zmod_two_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (Multiplicative.toAdd x) with hy0 | hy1
  · exact Or.inl (Multiplicative.toAdd.injective (hy0.trans toAdd_one.symm))
  · exact Or.inr (Multiplicative.toAdd.injective (hy1.trans (toAdd_ofAdd _).symm))

/-- Every Cayley graph `mulCayley S` on `Multiplicative (ZMod 2)` is a GRR. -/
theorem isGRR_mulCayley_zmod_two (S : Set (Multiplicative (ZMod 2))) :
    (mulCayley S).IsGRR (Multiplicative (ZMod 2)) := by
  rw [isGRR_mulCayley_iff_stabilizer_one]; intro φ hφ1; ext x; change φ x = x
  rcases multiplicative_zmod_two_cases x with rfl | rfl
  · exact hφ1
  · rcases multiplicative_zmod_two_cases (φ (Multiplicative.ofAdd (1 : ZMod 2))) with hbad | hok
    exacts [False.elim ((by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)
      (φ.injective (hbad.trans hφ1.symm))), hok]

/-- Positive connected GRR witness on `Multiplicative (ZMod 2)`: `mulCayley {ofAdd 1}`. -/
theorem isGRR_mulCayley_zmod_two_singleton :
    (mulCayley ({Multiplicative.ofAdd (1 : ZMod 2)} :
      Set (Multiplicative (ZMod 2)))).IsGRR (Multiplicative (ZMod 2)) := isGRR_mulCayley_zmod_two _

/-- Disconnected GRR witness on `Multiplicative (ZMod 2)`: `mulCayley ∅`. -/
theorem isGRR_mulCayley_zmod_two_empty :
    (mulCayley (∅ : Set (Multiplicative (ZMod 2)))).IsGRR (Multiplicative (ZMod 2)) :=
  isGRR_mulCayley_zmod_two ∅

/-- Sharpness of `3 ≤ Nat.card Γ` in `closure_eq_top_of_isGRR_mulCayley` and
`connected_of_isGRR_mulCayley` on `Multiplicative (ZMod 2)`. -/
theorem isGRR_mulCayley_zmod_two_empty_not_connected :
    (mulCayley (∅ : Set (Multiplicative (ZMod 2)))).IsGRR (Multiplicative (ZMod 2)) ∧
      Subgroup.closure (∅ : Set (Multiplicative (ZMod 2))) = ⊥ ∧
      Subgroup.closure (∅ : Set (Multiplicative (ZMod 2))) ≠ ⊤ ∧
      ¬ (mulCayley (∅ : Set (Multiplicative (ZMod 2)))).Connected := by
  have hbot : Subgroup.closure (∅ : Set (Multiplicative (ZMod 2))) = ⊥ := Subgroup.closure_empty
  have hne_top : Subgroup.closure (∅ : Set (Multiplicative (ZMod 2))) ≠ ⊤ := fun htop ↦ by
    have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
      hbot ▸ htop ▸ Subgroup.mem_top _
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) (Subgroup.mem_bot.mp hmem)
  exact ⟨isGRR_mulCayley_zmod_two_empty, hbot, hne_top,
    mt (connected_mulCayley_iff_closure_eq_top _).mp hne_top⟩

/-- Negative GRR witness on `Multiplicative (ZMod 3)`: `mulCayley {ofAdd 1, ofAdd 2}`. -/
theorem not_isGRR_mulCayley_zmod_three :
    ¬ (mulCayley ({Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (2 : ZMod 3)} :
        Set (Multiplicative (ZMod 3)))).IsGRR (Multiplicative (ZMod 3)) :=
  not_isGRR_of_commGroup_of_exists_inv_ne_self _ ⟨Multiplicative.ofAdd (1 : ZMod 3), by decide⟩

/-- Asymmetric `5`-element symmetric generating set `{r 1, r 5, sr 0, sr 1, sr 3}` of
`DihedralGroup 6` (order `12`) whose Cayley graph is a non-abelian connected GRR. -/
def dihedralSixGRRSet : Set (DihedralGroup 6) := { .r 1, .r 5, .sr 0, .sr 1, .sr 3 }

/-- Definitional unfolding of `SimpleGraph.dihedralSixGRRSet`. -/
lemma dihedralSixGRRSet_def :
    dihedralSixGRRSet = ({ .r 1, .r 5, .sr 0, .sr 1, .sr 3 } : Set (DihedralGroup 6)) := rfl

@[simp, grind =]
theorem mem_dihedralSixGRRSet_iff (x : DihedralGroup 6) :
    x ∈ dihedralSixGRRSet ↔ x = .r 1 ∨ x = .r 5 ∨ x = .sr 0 ∨ x = .sr 1 ∨ x = .sr 3 := by
  simp [dihedralSixGRRSet]

private instance : DecidablePred (· ∈ dihedralSixGRRSet) :=
  fun x ↦ decidable_of_iff _ (mem_dihedralSixGRRSet_iff x).symm

private def dihedralSixCommonCount (u v : DihedralGroup 6) : ℕ :=
  (Finset.univ.filter fun w : DihedralGroup 6 ↦
    (mulCayley dihedralSixGRRSet).Adj u w ∧ (mulCayley dihedralSixGRRSet).Adj v w).card

private lemma dihedralSixCommonCount_map
    (φ : mulCayley dihedralSixGRRSet ≃g mulCayley dihedralSixGRRSet) (u v : DihedralGroup 6) :
    dihedralSixCommonCount (φ u) (φ v) = dihedralSixCommonCount u v := by
  dsimp only [dihedralSixCommonCount]
  refine Finset.card_bij (fun w _ ↦ φ.symm w) ?_ (fun _ _ _ _ h ↦ φ.symm.injective h) ?_
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨φ.map_adj_iff.mp (by simpa using hw.1), φ.map_adj_iff.mp (by simpa using hw.2)⟩
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨φ w, ?_, φ.symm_apply_apply w⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨φ.map_adj_iff.mpr hw.1, φ.map_adj_iff.mpr hw.2⟩

/-- Non-abelian `12`-vertex positive GRR witness on `DihedralGroup 6`. -/
theorem isGRR_mulCayley_dihedralSixGRRSet :
    (mulCayley dihedralSixGRRSet).IsGRR (DihedralGroup 6) := by
  rw [isGRR_mulCayley_iff_stabilizer_one]; intro φ h1
  let G₆ := mulCayley dihedralSixGRRSet
  let c₆ := dihedralSixCommonCount
  have hadj : ∀ {u : DihedralGroup 6}, φ u = u → ∀ x, G₆.Adj u (φ x) ↔ G₆.Adj u x :=
    fun {u} hu x ↦ by
      conv_lhs => rw [← hu]
      exact φ.map_adj_iff
  have hne : ∀ {u v : DihedralGroup 6}, φ u = u → v ≠ u → φ v ≠ u :=
    fun hu hvu heq ↦ hvu (φ.injective (heq.trans hu.symm))
  have hcc : ∀ {u : DihedralGroup 6}, φ u = u → ∀ x, c₆ u (φ x) = c₆ u x := fun {u} hu x ↦ by
    have hmap := dihedralSixCommonCount_map φ u x; rwa [hu] at hmap
  have hsr3 : φ (.sr 3) = .sr 3 := (by decide : ∀ y, G₆.Adj 1 y → c₆ 1 y = 0 → y = .sr 3)
    (φ (.sr 3)) ((hadj h1 (.sr 3)).mpr (by decide)) ((hcc h1 (.sr 3)).trans (by decide))
  have hr1 : φ (.r 1) = .r 1 :=
    (by decide : ∀ y, G₆.Adj 1 y → c₆ (.sr 3) y = 2 → c₆ 1 y = 1 → y = .r 1) (φ (.r 1))
      ((hadj h1 (.r 1)).mpr (by decide)) ((hcc hsr3 (.r 1)).trans (by decide))
      ((hcc h1 (.r 1)).trans (by decide))
  have hr5 : φ (.r 5) = .r 5 := (by decide : ∀ y, G₆.Adj 1 y → c₆ (.sr 3) y = 4 → y = .r 5)
    (φ (.r 5)) ((hadj h1 (.r 5)).mpr (by decide)) ((hcc hsr3 (.r 5)).trans (by decide))
  have hsr0 : φ (.sr 0) = .sr 0 := (by decide : ∀ y, G₆.Adj 1 y → G₆.Adj (.r 1) y → y = .sr 0)
    (φ (.sr 0)) ((hadj h1 (.sr 0)).mpr (by decide)) ((hadj hr1 (.sr 0)).mpr (by decide))
  have hsr1 : φ (.sr 1) = .sr 1 := (by decide : ∀ y, G₆.Adj 1 y → G₆.Adj (.r 5) y → y = .sr 1)
    (φ (.sr 1)) ((hadj h1 (.sr 1)).mpr (by decide)) ((hadj hr5 (.sr 1)).mpr (by decide))
  have hsr2 : φ (.sr 2) = .sr 2 :=
    (by decide : ∀ y, y ≠ 1 → G₆.Adj (.r 1) y → G₆.Adj (.r 5) y → y = .sr 2) (φ (.sr 2))
      (hne h1 (by decide)) ((hadj hr1 (.sr 2)).mpr (by decide)) ((hadj hr5 (.sr 2)).mpr (by decide))
  have hr3 : φ (.r 3) = .r 3 :=
    (by decide : ∀ y, y ≠ 1 → G₆.Adj (.sr 0) y → G₆.Adj (.sr 3) y → y = .r 3) (φ (.r 3))
      (hne h1 (by decide)) ((hadj hsr0 (.r 3)).mpr (by decide)) ((hadj hsr3 (.r 3)).mpr (by decide))
  have hsr5 : φ (.sr 5) = .sr 5 :=
    (by decide : ∀ y, y ≠ 1 → G₆.Adj (.r 1) y → G₆.Adj (.sr 0) y → y = .sr 5) (φ (.sr 5))
      (hne h1 (by decide)) ((hadj hr1 (.sr 5)).mpr (by decide))
      ((hadj hsr0 (.sr 5)).mpr (by decide))
  have hr2 : φ (.r 2) = .r 2 :=
    (by decide : ∀ y, y ≠ 1 → y ≠ .sr 2 → y ≠ .sr 5 → ¬ G₆.Adj 1 y → G₆.Adj (.r 1) y → y = .r 2)
      (φ (.r 2)) (hne h1 (by decide)) (hne hsr2 (by decide)) (hne hsr5 (by decide))
      (mt (hadj h1 (.r 2)).mp (by decide)) ((hadj hr1 (.r 2)).mpr (by decide))
  have hr4 : φ (.r 4) = .r 4 :=
    (by decide : ∀ y, ¬ G₆.Adj 1 y → G₆.Adj (.r 5) y → G₆.Adj (.sr 2) y → y = .r 4) (φ (.r 4))
      (mt (hadj h1 (.r 4)).mp (by decide)) ((hadj hr5 (.r 4)).mpr (by decide))
      ((hadj hsr2 (.r 4)).mpr (by decide))
  have hsr4 : φ (.sr 4) = .sr 4 :=
    (by decide : ∀ y, y ≠ 1 → y ≠ .sr 2 → y ≠ .r 4 → ¬ G₆.Adj 1 y → G₆.Adj (.r 5) y → y = .sr 4)
      (φ (.sr 4)) (hne h1 (by decide)) (hne hsr2 (by decide)) (hne hr4 (by decide))
      (mt (hadj h1 (.sr 4)).mp (by decide)) ((hadj hr5 (.sr 4)).mpr (by decide))
  have hzmod6 : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  ext x; change φ x = x
  rcases x with i | i <;> rcases hzmod6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, hr1, hr2, hr3, hr4, hr5, hsr0, hsr1, hsr2, hsr3, hsr4, hsr5]

/-- `mulCayley dihedralSixGRRSet` is connected on the `12`-element group `DihedralGroup 6`. -/
theorem connected_mulCayley_dihedralSixGRRSet : (mulCayley dihedralSixGRRSet).Connected :=
  connected_of_isGRR_mulCayley_of_three_le_natCard isGRR_mulCayley_dihedralSixGRRSet
    (by rw [DihedralGroup.nat_card]; omega)

/-- Negative witness on `DihedralGroup 6`: `{r 1, r 5, sr 0}` is stabilized by
`MulAut.conj (sr 0) ≠ 1`, so its Cayley graph is not a GRR of `DihedralGroup 6`. -/
theorem not_isGRR_mulCayley_dihedralSix_standard :
    ¬ (mulCayley ({ .r 1, .r 5, .sr 0 } : Set (DihedralGroup 6))).IsGRR (DihedralGroup 6) := by
  refine not_isGRR_mulCayley_of_mulAut_ne_one (α := MulAut.conj (.sr 0)) (fun heq ↦ ?_) (fun g ↦ ?_)
  · exact (by decide : MulAut.conj (.sr 0 : DihedralGroup 6) (.r 1) ≠ .r 1)
      (congrArg (fun α : MulAut (DihedralGroup 6) ↦ α (.r 1)) heq)
  · change g ∈ ({ .r 1, .r 5, .sr 0 } : Set (DihedralGroup 6)) ↔
      (.sr 0 : DihedralGroup 6) * g * (.sr 0 : DihedralGroup 6)⁻¹ ∈
        ({ .r 1, .r 5, .sr 0 } : Set (DihedralGroup 6))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert g; decide

private lemma ncard_three_of_ne {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ({a, b, c} : Set α).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_insert_of_notMem (by simp [hbc]),
    Set.ncard_singleton]

/-- Left-branch witness for `cubic_mulCayley_genSet_dichotomy` on `DihedralGroup 3`. -/
theorem cubic_dichotomy_left_witness_dihedralThree :
    let S : Set (DihedralGroup 3) := { .sr 0, .sr 1, .sr 2 }
    (1 : DihedralGroup 3) ∉ S ∧ S⁻¹ = S ∧ S.ncard = 3 ∧ ∀ s ∈ S, orderOf s = 2 := by
  intro S
  have hsymm : S⁻¹ = S := by
    ext x; simp only [S, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x; decide
  refine ⟨by simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]; decide, hsymm,
    ncard_three_of_ne (by decide) (by decide) (by decide), ?_⟩
  rintro s (rfl | rfl | rfl) <;> exact DihedralGroup.orderOf_sr _

/-- Right-branch witness for `cubic_mulCayley_genSet_dichotomy` on `DihedralGroup 6`. -/
theorem cubic_dichotomy_right_witness_dihedralSix :
    let S : Set (DihedralGroup 6) := { .r 1, .r 5, .sr 0 }
    (1 : DihedralGroup 6) ∉ S ∧ S⁻¹ = S ∧ S.ncard = 3 ∧
      (.r 1 : DihedralGroup 6)⁻¹ ≠ .r 1 ∧ orderOf (.sr 0 : DihedralGroup 6) = 2 ∧
      S = { .r 1, (.r 1)⁻¹, .sr 0 } := by
  intro S
  have hsymm : S⁻¹ = S := by
    ext x; simp only [S, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x; decide
  have hinv_eq : (.r 1 : DihedralGroup 6)⁻¹ = .r 5 := by decide
  refine ⟨by simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]; decide, hsymm,
    ncard_three_of_ne (by decide) (by decide) (by decide), by decide,
    DihedralGroup.orderOf_sr 0, hinv_eq ▸ rfl⟩

end Witnesses

end SimpleGraph
