module

public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
public import TauCeti.GroupTheory.CSA
public import TauCeti.GroupTheory.LimitGroup.MarkedGroup

import TauCeti.GroupTheory.FreeGroup.CSA

/-!
# Marked Groups, Normal Quotient Lattices, Presentations, and Quasivarieties

Generating families (`Group.IsGeneratingFamily`), marked morphisms (`Group.IsMarkedHom`,
`Group.MarkedHom`), and marked equivalences (`Group.MarkedEquiv`) characterize marked quotients and
isomorphisms via `FreeGroup.lift` kernels (`Group.IsGeneratingFamily.quotientKerEquiv`), alongside
permanence of `Group.IsCommTransitive` and failure on `FreeGroup (Fin 2) × FreeGroup (Fin 2)`.

Under quotient dominance (`H ≤ M ↔ M.ker ≤ H.ker`), `TauCeti.LimitGroup.MarkedGroup n` forms a
`CompleteLattice` order-isomorphic (`MarkedGroup.orderIsoNormalSublatticeDual`) to
`(Subgroup.normalSublattice (FreeGroup (Fin n)))ᵒᵈ`, equipped with carriers (`MarkedGroup.Carrier`,
`MarkedGroup.gen`), quotient and subdirect maps (`MarkedGroup.quotientHom`,
`MarkedGroup.supToProdHom`), presentations (`MarkedGroup.ofRelators`,
`MarkedGroup.IsFinitelyPresented`), residual closures and quasivarieties
(`MarkedGroup.resMarkedGroup`, `MarkedGroup.resClass`, `MarkedGroup.ImpliesRelTo`,
`MarkedGroup.ImpliesRelToFin`, `MarkedGroup.IsQuasivariety`, `MarkedGroup.qvarMarkedGroups`), and
`MarkedGroup.commTransitiveMarkings`.

## Main declarations

- `Group.IsGeneratingFamily`, `Group.IsMarkedHom`, `Group.MarkedHom`, `Group.MarkedEquiv`,
  `Group.IsGeneratingFamily.quotientKerEquiv`,
  `Group.IsGeneratingFamily.existsUnique_isMarkedHom_iff_ker_le`,
  `Group.IsGeneratingFamily.nonempty_markedEquiv_iff_ker_eq`,
  `Group.IsCommTransitive.of_injective`, `MulEquiv.isCommTransitive_iff`,
  `Group.IsCommTransitive.of_commGroup`, `Group.not_isCommTransitive_prod_freeGroup`.
- `MarkedGroup.instCompleteLattice`, `MarkedGroup.orderIsoNormalSublatticeDual`,
  `MarkedGroup.Carrier`, `MarkedGroup.gen`, `MarkedGroup.equivOfGeneratingFamily`,
  `MarkedGroup.quotientHom`, `MarkedGroup.supToProdHom`, `MarkedGroup.ofRelators`,
  `MarkedGroup.IsFinitelyPresented`, `MarkedGroup.resMarkedGroup`, `MarkedGroup.resClass`,
  `MarkedGroup.ImpliesRelTo`, `MarkedGroup.ImpliesRelToFin`, `MarkedGroup.IsQuasivariety`,
  `MarkedGroup.qvarMarkedGroups`, `MarkedGroup.resClass_eq_qvarMarkedGroups_iff`,
  `MarkedGroup.exists_mem_of_mem_qvarMarkedGroups_finset`, `MarkedGroup.commTransitiveMarkings`.
-/

@[expose] public section

namespace Group

section GeneratingFamilyAndMarkedHom
variable {α G H K : Type*} [Group G] [Group H] [Group K]

/-- An `α`-indexed family `S : α → G` generates `G` if `Subgroup.closure (Set.range S) = ⊤`. -/
def IsGeneratingFamily (S : α → G) : Prop := Subgroup.closure (Set.range S) = ⊤

/-- Definitional unfolding of `Group.IsGeneratingFamily`. -/
theorem isGeneratingFamily_def (S : α → G) :
    IsGeneratingFamily S ↔ Subgroup.closure (Set.range S) = ⊤ := Iff.rfl
section
variable {S : α → G}
/-- Simp characterization of `Group.IsGeneratingFamily S` via `Subgroup.closure (Set.range S)`. -/
@[simp, grind =] theorem isGeneratingFamily_iff :
    IsGeneratingFamily S ↔ Subgroup.closure (Set.range S) = ⊤ := Iff.rfl

/-- A family `S : α → G` generates `G` if and only if `FreeGroup.lift S` is surjective. -/
theorem isGeneratingFamily_iff_surjective_lift :
    IsGeneratingFamily S ↔ Function.Surjective (FreeGroup.lift S) := by
  rw [isGeneratingFamily_iff, ← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure]

/-- If `S : α → G` generates `G`, then `FreeGroup.lift S` is surjective. -/
theorem IsGeneratingFamily.surjective_lift (hS : IsGeneratingFamily S) :
    Function.Surjective (FreeGroup.lift S) := isGeneratingFamily_iff_surjective_lift.mp hS

/-- Pushing a generating family along a surjective homomorphism gives a generating family. -/
theorem IsGeneratingFamily.map_surjective (hS : IsGeneratingFamily S)
    {φ : G →* H} (hφ : Function.Surjective φ) : IsGeneratingFamily (φ ∘ S) := by
  rw [isGeneratingFamily_iff_surjective_lift]
  have hcomp : FreeGroup.lift (φ ∘ S) = φ.comp (FreeGroup.lift S) :=
    FreeGroup.ext_hom _ _ fun i ↦ by simp
  rw [hcomp, MonoidHom.coe_comp]; exact hφ.comp hS.surjective_lift

/-- Group isomorphisms preserve and reflect `Group.IsGeneratingFamily`. -/
theorem _root_.MulEquiv.isGeneratingFamily_iff (e : G ≃* H) :
    Group.IsGeneratingFamily (e ∘ S) ↔ Group.IsGeneratingFamily S :=
  ⟨fun h ↦ by
      simpa [Function.comp_def] using h.map_surjective (φ := e.symm.toMonoidHom) e.symm.surjective,
    fun h ↦ h.map_surjective (φ := e.toMonoidHom) e.surjective⟩

/-- Two homomorphisms out of `G` that agree on a generating family `S : α → G` are equal. -/
theorem IsGeneratingFamily.hom_ext (hS : IsGeneratingFamily S)
    {φ ψ : G →* H} (h : ∀ i : α, φ (S i) = ψ (S i)) : φ = ψ := by
  ext x; obtain ⟨w, rfl⟩ := hS.surjective_lift x
  exact DFunLike.congr_fun (FreeGroup.ext_hom (φ.comp (FreeGroup.lift S))
    (ψ.comp (FreeGroup.lift S)) fun i ↦ by simpa using h i) w
end
variable (α) in
/-- The canonical basis `FreeGroup.of : α → FreeGroup α` generates `FreeGroup α`. -/
theorem isGeneratingFamily_freeGroup_of :
    IsGeneratingFamily (FreeGroup.of : α → FreeGroup α) := by
  rw [isGeneratingFamily_iff_surjective_lift]
  have hid : FreeGroup.lift (FreeGroup.of : α → FreeGroup α) = MonoidHom.id (FreeGroup α) :=
    FreeGroup.ext_hom _ _ fun _ ↦ FreeGroup.lift_apply_of
  rw [hid]; exact Function.surjective_id

/-- In a nontrivial group `G`, the constant `1` family is never a generating family. -/
theorem not_isGeneratingFamily_const_one [Nontrivial G] :
    ¬ IsGeneratingFamily (fun _ : α ↦ (1 : G)) := by
  rw [isGeneratingFamily_iff, Subgroup.closure_eq_bot_iff.mpr (by rintro _ ⟨_, rfl⟩; rfl)]
  exact bot_ne_top

/-- Nontrivial positive witness for `Group.IsGeneratingFamily` via `FreeGroup (Fin 1)`. -/
theorem exists_isGeneratingFamily_nontrivial :
    ∃ S : Fin 1 → FreeGroup (Fin 1), Nontrivial (FreeGroup (Fin 1)) ∧ IsGeneratingFamily S :=
  ⟨FreeGroup.of, ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩, isGeneratingFamily_freeGroup_of _⟩

/-- Nontrivial negative witness for `Group.IsGeneratingFamily` via `Multiplicative ℤ`. -/
theorem exists_not_isGeneratingFamily_nontrivial :
    ∃ S : Fin 1 → Multiplicative ℤ, Nontrivial (Multiplicative ℤ) ∧ ¬ IsGeneratingFamily S :=
  ⟨fun _ ↦ 1, inferInstance, not_isGeneratingFamily_const_one⟩

/-- `φ : G →* H` is a marked homomorphism from `(G, S)` to `(H, S')` if `∀ i, φ (S i) = S' i`. -/
def IsMarkedHom (S : α → G) (S' : α → H) (φ : G →* H) : Prop := ∀ i : α, φ (S i) = S' i

/-- Definitional unfolding of `Group.IsMarkedHom`. -/
theorem isMarkedHom_def (S : α → G) (S' : α → H) (φ : G →* H) :
    IsMarkedHom S S' φ ↔ ∀ i : α, φ (S i) = S' i := Iff.rfl

/-- The identity homomorphism on `G` is a marked homomorphism from `(G, S)` to `(G, S)`. -/
theorem isMarkedHom_id (S : α → G) : IsMarkedHom S S (MonoidHom.id G) := fun _ ↦ rfl
section
variable {S : α → G} {S' : α → H} {S'' : α → K}
/-- Simp characterization of `Group.IsMarkedHom S S' φ` as `∀ i, φ (S i) = S' i`. -/
@[simp, grind =] theorem isMarkedHom_iff {φ : G →* H} :
    IsMarkedHom S S' φ ↔ ∀ i : α, φ (S i) = S' i := Iff.rfl

/-- Composition of marked homomorphisms is a marked homomorphism. -/
theorem IsMarkedHom.comp {φ : G →* H} {ψ : H →* K}
    (hφ : IsMarkedHom S S' φ) (hψ : IsMarkedHom S' S'' ψ) : IsMarkedHom S S'' (ψ.comp φ) :=
  fun i ↦ by rw [MonoidHom.comp_apply, hφ i, hψ i]

/-- `IsMarkedHom S S' φ` holds iff `φ.comp (FreeGroup.lift S) = FreeGroup.lift S'`. -/
theorem isMarkedHom_iff_comp_lift {φ : G →* H} :
    IsMarkedHom S S' φ ↔ φ.comp (FreeGroup.lift S) = FreeGroup.lift S' :=
  ⟨fun h ↦ FreeGroup.ext_hom _ _ fun i ↦ by simpa using h i,
    fun h i ↦ by simpa using DFunLike.congr_fun h (FreeGroup.of i)⟩

/-- Every marked homomorphism into a group generated by `S'` is surjective. -/
theorem IsMarkedHom.surjective {φ : G →* H}
    (hφ : IsMarkedHom S S' φ) (hS' : IsGeneratingFamily S') : Function.Surjective φ := by
  have hsurj : Function.Surjective (φ ∘ FreeGroup.lift S) := by
    rw [← MonoidHom.coe_comp, isMarkedHom_iff_comp_lift.mp hφ]; exact hS'.surjective_lift
  exact hsurj.of_comp

/-- Out of a group generated by `S`, at most one marked homomorphism to `(H, S')` exists. -/
theorem IsMarkedHom.unique {φ ψ : G →* H}
    (hS : IsGeneratingFamily S) (hφ : IsMarkedHom S S' φ) (hψ : IsMarkedHom S S' ψ) : φ = ψ :=
  hS.hom_ext fun i ↦ (hφ i).trans (hψ i).symm
end
/-- Nontrivial positive witness for `Group.IsMarkedHom` on `Multiplicative ℤ`. -/
theorem exists_isMarkedHom_nontrivial :
    ∃ (S : Fin 1 → Multiplicative ℤ) (φ : Multiplicative ℤ →* Multiplicative ℤ),
      Nontrivial (Multiplicative ℤ) ∧ S 0 ≠ 1 ∧ IsMarkedHom S S φ :=
  ⟨fun _ ↦ Multiplicative.ofAdd 1, MonoidHom.id _, inferInstance, by decide, isMarkedHom_id _⟩

/-- Nontrivial negative witness for `Group.IsMarkedHom` on `Multiplicative ℤ`. -/
theorem exists_not_isMarkedHom_nontrivial :
    ∃ (S : Fin 1 → Multiplicative ℤ) (φ : Multiplicative ℤ →* Multiplicative ℤ),
      Nontrivial (Multiplicative ℤ) ∧ ¬ IsMarkedHom S S φ :=
  ⟨fun _ ↦ Multiplicative.ofAdd 1, 1, inferInstance, fun h ↦
    (by decide : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd 1) (h 0)⟩

/-- Bundled marked group homomorphism from `(G, S)` to `(H, S')`. -/
@[ext] structure MarkedHom (S : α → G) (S' : α → H) extends G →* H where
  /-- The homomorphism sends each marked element `S i` to `S' i`. -/
  map_gen' : ∀ i : α, toFun (S i) = S' i

/-- Reinterpret a bundled marked group homomorphism as a monoid homomorphism. -/
add_decl_doc MarkedHom.toMonoidHom

namespace MarkedHom
/-- `FunLike` instance for bundled marked group homomorphisms. -/
instance instFunLike (S : α → G) (S' : α → H) : FunLike (MarkedHom S S') G H where
  coe f := f.toFun
  coe_injective _ _ h := by ext x; exact congrFun h x

/-- `MonoidHomClass` instance for bundled marked group homomorphisms. -/
instance instMonoidHomClass (S : α → G) (S' : α → H) : MonoidHomClass (MarkedHom S S') G H where
  map_mul f := f.map_mul'
  map_one f := f.map_one'

/-- Identity bundled marked homomorphism on `(G, S)`. -/
def id (S : α → G) : MarkedHom S S := ⟨MonoidHom.id G, fun _ ↦ rfl⟩

/-- `Inhabited` instance on endomorphisms `MarkedHom S S` via `MarkedHom.id`. -/
instance instInhabited (S : α → G) : Inhabited (MarkedHom S S) := ⟨id S⟩

/-- Applying the identity marked homomorphism `MarkedHom.id S` leaves `x` unchanged. -/
@[simp, grind =] theorem id_apply (S : α → G) (x : G) : id S x = x := rfl

/-- The underlying monoid homomorphism of `MarkedHom.id S` is `MonoidHom.id G`. -/
@[simp, grind =] theorem toMonoidHom_id (S : α → G) : (id S).toMonoidHom = MonoidHom.id G := rfl
section
variable {S : α → G} {S' : α → H} {S'' : α → K}
/-- Evaluating `f.toMonoidHom` agrees with applying the bundled marked homomorphism `f`. -/
@[simp, grind =] theorem toMonoidHom_apply (f : MarkedHom S S') (x : G) :
    f.toMonoidHom x = f x := rfl

/-- A bundled marked homomorphism `f : MarkedHom S S'` sends each `S i` to `S' i`. -/
@[simp] theorem map_gen (f : MarkedHom S S') (i : α) : f (S i) = S' i := f.map_gen' i

/-- The underlying monoid homomorphism of `f : MarkedHom S S'` satisfies `IsMarkedHom S S'`. -/
theorem isMarkedHom (f : MarkedHom S S') : IsMarkedHom S S' f.toMonoidHom := f.map_gen'

/-- Composition of bundled marked group homomorphisms. -/
def comp (g : MarkedHom S' S'') (f : MarkedHom S S') : MarkedHom S S'' :=
  ⟨g.toMonoidHom.comp f.toMonoidHom, fun i ↦ by simp⟩

/-- Applying the composition `g.comp f` evaluates `g (f x)`. -/
@[simp, grind =] theorem comp_apply (g : MarkedHom S' S'') (f : MarkedHom S S') (x : G) :
    g.comp f x = g (f x) := rfl

/-- The underlying monoid homomorphism of `g.comp f` is `g.toMonoidHom.comp f.toMonoidHom`. -/
@[simp, grind =] theorem toMonoidHom_comp (g : MarkedHom S' S'') (f : MarkedHom S S') :
    (g.comp f).toMonoidHom = g.toMonoidHom.comp f.toMonoidHom := rfl

/-- If `S` generates `G`, then `MarkedHom S S'` is a subsingleton. -/
theorem subsingleton_of_isGeneratingFamily (hS : IsGeneratingFamily S) :
    Subsingleton (MarkedHom S S') :=
  ⟨fun f g ↦ by
    have heq := hS.hom_ext (φ := f.toMonoidHom) (ψ := g.toMonoidHom) fun i ↦ by simp
    ext x; exact DFunLike.congr_fun heq x⟩
end
end MarkedHom

/-- Bundled marked group isomorphism between `(G, S)` and `(H, S')`. -/
@[ext] structure MarkedEquiv (S : α → G) (S' : α → H) extends G ≃* H where
  /-- The isomorphism sends each marked element `S i` to `S' i`. -/
  map_gen' : ∀ i : α, toFun (S i) = S' i

/-- Reinterpret a bundled marked group isomorphism as a multiplicative equivalence. -/
add_decl_doc MarkedEquiv.toMulEquiv

namespace MarkedEquiv
/-- `EquivLike` instance for bundled marked group isomorphisms. -/
instance instEquivLike (S : α → G) (S' : α → H) : EquivLike (MarkedEquiv S S') G H where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact MulEquiv.ext (congrFun h)

/-- `MulEquivClass` instance for bundled marked group isomorphisms. -/
instance instMulEquivClass (S : α → G) (S' : α → H) : MulEquivClass (MarkedEquiv S S') G H where
  map_mul e := e.map_mul'

/-- Reflexive marked group isomorphism on `(G, S)`. -/
def refl (S : α → G) : MarkedEquiv S S := ⟨MulEquiv.refl G, fun _ ↦ rfl⟩

/-- `Inhabited` instance on automorphisms `MarkedEquiv S S` via `MarkedEquiv.refl`. -/
instance instInhabited (S : α → G) : Inhabited (MarkedEquiv S S) := ⟨refl S⟩

/-- Applying the reflexive marked isomorphism `MarkedEquiv.refl S` leaves `x` unchanged. -/
@[simp, grind =] theorem refl_apply (S : α → G) (x : G) : refl S x = x := rfl

/-- The underlying multiplicative equivalence of `MarkedEquiv.refl S` is `MulEquiv.refl G`. -/
@[simp, grind =] theorem toMulEquiv_refl (S : α → G) : (refl S).toMulEquiv = MulEquiv.refl G := rfl
section
variable {S : α → G} {S' : α → H} {S'' : α → K}
/-- Evaluating `e.toMulEquiv` agrees with applying the bundled marked isomorphism `e`. -/
@[simp, grind =] theorem toMulEquiv_apply (e : MarkedEquiv S S') (x : G) : e.toMulEquiv x = e x :=
  rfl

/-- A bundled marked isomorphism `e : MarkedEquiv S S'` sends each `S i` to `S' i`. -/
@[simp] theorem map_gen (e : MarkedEquiv S S') (i : α) : e (S i) = S' i := e.map_gen' i

/-- Inverse of a bundled marked group isomorphism. -/
def symm (e : MarkedEquiv S S') : MarkedEquiv S' S :=
  ⟨e.toMulEquiv.symm, fun i ↦ by
    change e.toMulEquiv.symm (S' i) = S i
    rw [← e.map_gen i]; exact e.toMulEquiv.symm_apply_apply (S i)⟩

/-- The underlying multiplicative equivalence of `e.symm` is `e.toMulEquiv.symm`. -/
@[simp, grind =] theorem toMulEquiv_symm (e : MarkedEquiv S S') :
    e.symm.toMulEquiv = e.toMulEquiv.symm := rfl

/-- The inverse equivalence `e.toMulEquiv.symm` sends each marked generator `S' i` to `S i`. -/
@[simp] theorem symm_map_gen (e : MarkedEquiv S S') (i : α) : e.toMulEquiv.symm (S' i) = S i :=
  e.symm.map_gen i

/-- Transitive composition of bundled marked group isomorphisms. -/
def trans (e₁ : MarkedEquiv S S') (e₂ : MarkedEquiv S' S'') : MarkedEquiv S S'' :=
  ⟨e₁.toMulEquiv.trans e₂.toMulEquiv, fun i ↦ by simp⟩

/-- Applying the composite isomorphism `e₁.trans e₂` evaluates `e₂ (e₁ x)`. -/
@[simp, grind =] theorem trans_apply (e₁ : MarkedEquiv S S') (e₂ : MarkedEquiv S' S'') (x : G) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- The underlying multiplicative equivalence of `e₁.trans e₂` is the composite of theirs. -/
@[simp, grind =] theorem toMulEquiv_trans (e₁ : MarkedEquiv S S') (e₂ : MarkedEquiv S' S'') :
    (e₁.trans e₂).toMulEquiv = e₁.toMulEquiv.trans e₂.toMulEquiv := rfl

/-- Forgetful conversion from `MarkedEquiv S S'` to `MarkedHom S S'`. -/
def toMarkedHom (e : MarkedEquiv S S') : MarkedHom S S' := ⟨e.toMulEquiv.toMonoidHom, e.map_gen⟩

/-- Evaluating `e.toMarkedHom` agrees with applying `e`. -/
@[simp, grind =] theorem toMarkedHom_apply (e : MarkedEquiv S S') (x : G) : e.toMarkedHom x = e x :=
  rfl

/-- The monoid homomorphism underlying `e.toMarkedHom` equals `e.toMulEquiv.toMonoidHom`. -/
@[simp, grind =] theorem toMarkedHom_toMonoidHom (e : MarkedEquiv S S') :
    e.toMarkedHom.toMonoidHom = e.toMulEquiv.toMonoidHom := rfl
end
end MarkedEquiv

section QuotientEquiv
variable {S : α → G} {S' : α → H}
/-- Canonical isomorphism `FreeGroup α ⧸ (FreeGroup.lift S).ker ≃* G` for generating `S`. -/
noncomputable def IsGeneratingFamily.quotientKerEquiv (hS : IsGeneratingFamily S) :
    FreeGroup α ⧸ (FreeGroup.lift S).ker ≃* G :=
  QuotientGroup.quotientKerEquivOfSurjective (FreeGroup.lift S) hS.surjective_lift

/-- On a coset `QuotientGroup.mk w`, `hS.quotientKerEquiv` evaluates `FreeGroup.lift S w`. -/
@[simp, grind =] theorem IsGeneratingFamily.quotientKerEquiv_apply_mk
    (hS : IsGeneratingFamily S) (w : FreeGroup α) :
    hS.quotientKerEquiv (QuotientGroup.mk w) = FreeGroup.lift S w := rfl

/-- The inverse `hS.quotientKerEquiv.symm` maps each generator `S i` to the coset of `of i`. -/
@[simp] theorem IsGeneratingFamily.quotientKerEquiv_symm_apply_gen
    (hS : IsGeneratingFamily S) (i : α) :
    hS.quotientKerEquiv.symm (S i) = QuotientGroup.mk (FreeGroup.of i) :=
  hS.quotientKerEquiv.injective (by simp)

/-- Out of `(G, S)` generated by `S`, a unique marked homomorphism to `(H, S')` exists iff
`(FreeGroup.lift S).ker ≤ (FreeGroup.lift S').ker`. -/
theorem IsGeneratingFamily.existsUnique_isMarkedHom_iff_ker_le (hS : IsGeneratingFamily S) :
    (∃! φ : G →* H, IsMarkedHom S S' φ) ↔ (FreeGroup.lift S).ker ≤ (FreeGroup.lift S').ker := by
  constructor
  · rintro ⟨φ, hφ, -⟩ w hw; rw [MonoidHom.mem_ker] at hw ⊢
    rw [← isMarkedHom_iff_comp_lift.mp hφ, MonoidHom.comp_apply, hw, map_one]
  · intro hle
    let φ : G →* H := (QuotientGroup.lift (FreeGroup.lift S).ker (FreeGroup.lift S') hle).comp
      hS.quotientKerEquiv.symm.toMonoidHom
    have hφ : IsMarkedHom S S' φ := fun i ↦ by simp [φ]
    exact ⟨φ, hφ, fun ψ hψ ↦ hψ.unique hS hφ⟩

/-- Generating families `S` and `S'` are `MarkedEquiv` iff their `FreeGroup.lift` kernels agree. -/
theorem IsGeneratingFamily.nonempty_markedEquiv_iff_ker_eq
    (hS : IsGeneratingFamily S) (hS' : IsGeneratingFamily S') :
    Nonempty (MarkedEquiv S S') ↔ (FreeGroup.lift S).ker = (FreeGroup.lift S').ker := by
  constructor
  · rintro ⟨e⟩; ext w
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker,
      ← isMarkedHom_iff_comp_lift.mp e.toMarkedHom.isMarkedHom, MonoidHom.comp_apply]
    exact (map_eq_one_iff e.toMulEquiv e.toMulEquiv.injective).symm
  · intro hker
    exact ⟨MarkedEquiv.mk (hS.quotientKerEquiv.symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker).trans hS'.quotientKerEquiv)) fun i ↦ by simp⟩
end QuotientEquiv
end GeneratingFamilyAndMarkedHom

section CommTransitiveExtensions
variable {G H : Type*} [Group G] [Group H]

/-- Commutative transitivity pulls back along injective group homomorphisms. -/
theorem IsCommTransitive.of_injective (hH : IsCommTransitive H) (f : G →* H)
    (hf : Function.Injective f) : IsCommTransitive G := by
  refine (isCommTransitive_iff G).mpr fun x y z hy hxy hyz ↦ ?_
  have hfy : f y ≠ 1 := fun h ↦ hy ((map_eq_one_iff f hf).mp h)
  have hfxz := (isCommTransitive_iff H).mp hH (f x) (f y) (f z) hfy (hxy.map f) (hyz.map f)
  exact (commute_iff_eq x z).mpr (hf (by simpa only [map_mul] using hfxz.eq))

/-- Group isomorphisms preserve and reflect `Group.IsCommTransitive`. -/
theorem _root_.MulEquiv.isCommTransitive_iff (e : G ≃* H) :
    Group.IsCommTransitive G ↔ Group.IsCommTransitive H :=
  ⟨fun h ↦ h.of_injective e.symm.toMonoidHom e.symm.injective,
    fun h ↦ h.of_injective e.toMonoidHom e.injective⟩

/-- Every commutative group is commutative transitive. -/
theorem IsCommTransitive.of_commGroup [IsMulCommutative G] : IsCommTransitive G :=
  IsCSA.of_commGroup.isCommTransitive

/-- The direct product `FreeGroup (Fin 2) × FreeGroup (Fin 2)` is not commutative transitive. -/
theorem not_isCommTransitive_prod_freeGroup :
    ¬ IsCommTransitive (FreeGroup (Fin 2) × FreeGroup (Fin 2)) := by
  have : Nontrivial (FreeGroup (Fin 2)) := ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩
  apply not_isCommTransitive_prod_of_nontrivial
  exact fun hcomm ↦ not_subsingleton (Fin 2) (FreeGroup.isMulCommutative_iff_subsingleton.mp hcomm)
end CommTransitiveExtensions
end Group

namespace TauCeti.LimitGroup.MarkedGroup

section LatticeAndCarrier
variable {n : ℕ}

/-- Complete lattice structure on `MarkedGroup n` ordered by quotient dominance (`H ≤ M` iff
`M.ker ≤ H.ker`, so `⊤` has `ker = ⊥`, `⊥` has `ker = ⊤`, `sSup S` has kernel
`sInf (MarkedGroup.ker '' S)`, and `sInf S` has kernel `sSup (MarkedGroup.ker '' S)`). -/
instance instCompleteLattice : CompleteLattice (MarkedGroup n) where
  le H M := M.ker ≤ H.ker
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := le_trans h₂ h₁
  le_antisymm _ _ h₁ h₂ := MarkedGroup.ext (le_antisymm h₂ h₁)
  sup M₁ M₂ := ⟨M₁.ker ⊓ M₂.ker⟩
  le_sup_left _ _ _ hw := hw.1
  le_sup_right _ _ _ hw := hw.2
  sup_le _ _ _ h₁ h₂ _ hw := ⟨h₁ hw, h₂ hw⟩
  inf M₁ M₂ := ⟨M₁.ker ⊔ M₂.ker⟩
  inf_le_left _ _ := le_sup_left (α := Subgroup (FreeGroup (Fin n)))
  inf_le_right _ _ := le_sup_right (α := Subgroup (FreeGroup (Fin n)))
  le_inf _ _ _ h₁ h₂ := sup_le (α := Subgroup (FreeGroup (Fin n))) h₁ h₂
  sSup S := @MarkedGroup.mk n (sInf (MarkedGroup.ker '' S))
    (Subgroup.normal_sInf (by rintro _ ⟨H, -, rfl⟩; infer_instance))
  isLUB_sSup S :=
    ⟨fun H hH ↦ sInf_le (α := Subgroup (FreeGroup (Fin n))) (Set.mem_image_of_mem ker hH),
      fun _ hM ↦ le_sInf (α := Subgroup (FreeGroup (Fin n)))
        (by rintro _ ⟨H, hH, rfl⟩; exact hM hH)⟩
  sInf S := @MarkedGroup.mk n (sSup (MarkedGroup.ker '' S))
    (Subgroup.sSup_normal _ (by rintro _ ⟨H, -, rfl⟩; infer_instance))
  isGLB_sInf S :=
    ⟨fun H hH ↦ le_sSup (α := Subgroup (FreeGroup (Fin n))) (Set.mem_image_of_mem ker hH),
      fun _ hM ↦ sSup_le (α := Subgroup (FreeGroup (Fin n)))
        (by rintro _ ⟨H, hH, rfl⟩; exact hM hH)⟩
  top := ⟨⊥⟩
  le_top M _ hw := Subgroup.mem_bot.mp hw ▸ M.ker.one_mem
  bot := ⟨⊤⟩
  bot_le _ _ _ := Subgroup.mem_top _

/-- `Inhabited` instance on `MarkedGroup n` given by the free `n`-marked group `⊤`. -/
instance instInhabited : Inhabited (MarkedGroup n) := ⟨⊤⟩

/-- Definitional characterization of quotient dominance `H ≤ M` as `M.ker ≤ H.ker`. -/
theorem le_def {H M : MarkedGroup n} : H ≤ M ↔ M.ker ≤ H.ker := Iff.rfl

/-- The free `n`-marked group `⊤` has trivial relator kernel `⊥`. -/
@[simp, grind =] theorem ker_top : (⊤ : MarkedGroup n).ker = ⊥ := rfl

/-- The trivial `n`-marked group `⊥` has relator kernel `⊤`. -/
@[simp, grind =] theorem ker_bot : (⊥ : MarkedGroup n).ker = ⊤ := rfl

/-- The relator kernel of `M₁ ⊔ M₂` is the intersection `M₁.ker ⊓ M₂.ker`. -/
@[simp, grind =] theorem ker_sup (M₁ M₂ : MarkedGroup n) : (M₁ ⊔ M₂).ker = M₁.ker ⊓ M₂.ker := rfl

/-- The relator kernel of `M₁ ⊓ M₂` is the join `M₁.ker ⊔ M₂.ker`. -/
@[simp, grind =] theorem ker_inf (M₁ M₂ : MarkedGroup n) : (M₁ ⊓ M₂).ker = M₁.ker ⊔ M₂.ker := rfl

/-- The relator kernel of `sSup S` is `sInf (MarkedGroup.ker '' S)`. -/
@[simp, grind =] theorem ker_sSup (S : Set (MarkedGroup n)) :
    (sSup S).ker = sInf (MarkedGroup.ker '' S) := rfl

/-- The relator kernel of `sInf S` is `sSup (MarkedGroup.ker '' S)`. -/
@[simp, grind =] theorem ker_sInf (S : Set (MarkedGroup n)) :
    (sInf S).ker = sSup (MarkedGroup.ker '' S) := rfl

/-- A word `w` lies in `(sSup S).ker` if and only if it lies in `H.ker` for all `H ∈ S`. -/
@[grind =] theorem mem_ker_sSup {S : Set (MarkedGroup n)} {w : FreeGroup (Fin n)} :
    w ∈ (sSup S).ker ↔ ∀ H ∈ S, w ∈ H.ker := by
  rw [ker_sSup, Subgroup.mem_sInf]
  exact ⟨fun h H hH ↦ h H.ker (Set.mem_image_of_mem MarkedGroup.ker hH),
    fun h K hK ↦ by rcases hK with ⟨H, hH, rfl⟩; exact h H hH⟩

/-- The kernel of an indexed supremum `⨆ i, f i` is `⨅ i, (f i).ker`. -/
theorem ker_iSup {ι : Sort*} (f : ι → MarkedGroup n) : (⨆ i, f i).ker = ⨅ i, (f i).ker := by
  rw [iSup, ker_sSup, ← Set.range_comp, sInf_range]; rfl

/-- The kernel of an indexed infimum `⨅ i, f i` is `⨆ i, (f i).ker`. -/
theorem ker_iInf {ι : Sort*} (f : ι → MarkedGroup n) : (⨅ i, f i).ker = ⨆ i, (f i).ker := by
  rw [iInf, ker_sInf, ← Set.range_comp, sSup_range]; rfl

/-- For every `n : ℕ`, the free `(n + 1)`-marked group `⊤` is distinct from `⊥`. -/
theorem top_ne_bot_succ (n : ℕ) : (⊤ : MarkedGroup (n + 1)) ≠ ⊥ := by
  have : Nontrivial (FreeGroup (Fin (n + 1))) := ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩
  exact fun h ↦ bot_ne_top (α := Subgroup (FreeGroup (Fin (n + 1)))) (by simpa using congrArg ker h)

/-- Canonical order isomorphism between `MarkedGroup n` and
`(Subgroup.normalSublattice (FreeGroup (Fin n)))ᵒᵈ`. -/
def orderIsoNormalSublatticeDual (n : ℕ) :
    MarkedGroup n ≃o (Subgroup.normalSublattice (FreeGroup (Fin n)))ᵒᵈ where
  toFun M := OrderDual.toDual ⟨M.ker, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩
  invFun N := ⟨((OrderDual.ofDual N : Subgroup.normalSublattice (FreeGroup (Fin n))) :
    Subgroup (FreeGroup (Fin n)))⟩
  left_inv _ := MarkedGroup.ext rfl
  right_inv _ := OrderDual.toDual.injective (Subtype.ext rfl)
  map_rel_iff' := Iff.rfl

/-- Unwrapping `orderIsoNormalSublatticeDual n M` recovers the relator kernel `M.ker`. -/
@[simp, grind =] theorem coe_ofDual_orderIsoNormalSublatticeDual_apply (M : MarkedGroup n) :
    ((OrderDual.ofDual (orderIsoNormalSublatticeDual n M) :
      Subgroup.normalSublattice (FreeGroup (Fin n))) : Subgroup (FreeGroup (Fin n))) = M.ker := rfl

/-- The kernel of `(orderIsoNormalSublatticeDual n).symm N` is the subgroup underlying `N`. -/
@[simp, grind =] theorem ker_orderIsoNormalSublatticeDual_symm_apply
    (N : (Subgroup.normalSublattice (FreeGroup (Fin n)))ᵒᵈ) :
    ((orderIsoNormalSublatticeDual n).symm N).ker =
      ((OrderDual.ofDual N : Subgroup.normalSublattice (FreeGroup (Fin n))) :
        Subgroup (FreeGroup (Fin n))) := rfl

/-- Canonical quotient group carrier `FreeGroup (Fin n) ⧸ M.ker` of `M : MarkedGroup n`. -/
abbrev Carrier (M : MarkedGroup n) : Type := FreeGroup (Fin n) ⧸ M.ker

/-- The `i`-th marked generator `QuotientGroup.mk (FreeGroup.of i)` in `M.Carrier`. -/
def gen (M : MarkedGroup n) (i : Fin n) : M.Carrier := QuotientGroup.mk (FreeGroup.of i)

/-- Definitional unfolding of `MarkedGroup.gen`. -/
theorem gen_def (M : MarkedGroup n) (i : Fin n) : M.gen i = QuotientGroup.mk (FreeGroup.of i) := rfl

/-- A marked generator `M.gen i` equals `1` if and only if `FreeGroup.of i ∈ M.ker`. -/
@[simp, grind =] theorem gen_eq_one_iff (M : MarkedGroup n) (i : Fin n) :
    M.gen i = 1 ↔ FreeGroup.of i ∈ M.ker := QuotientGroup.eq_one_iff (FreeGroup.of i)

/-- A power `M.gen i ^ k` equals `1` if and only if `FreeGroup.of i ^ k ∈ M.ker`. -/
@[simp, grind =] theorem gen_pow_eq_one_iff (M : MarkedGroup n) (i : Fin n) (k : ℕ) :
    M.gen i ^ k = 1 ↔ FreeGroup.of i ^ k ∈ M.ker := by
  rw [gen_def, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]

/-- Every canonical generator of the free `n`-marked group `⊤` is non-identity. -/
theorem gen_top_ne_one (i : Fin n) : (⊤ : MarkedGroup n).gen i ≠ 1 := by
  rw [ne_eq, gen_eq_one_iff, ker_top, Subgroup.mem_bot]; exact FreeGroup.of_ne_one i

/-- For every `n : ℕ`, the carrier of the free `(n + 1)`-marked group `⊤` is nontrivial. -/
theorem nontrivial_carrier_top_succ (n : ℕ) : Nontrivial (⊤ : MarkedGroup (n + 1)).Carrier :=
  ⟨(⊤ : MarkedGroup (n + 1)).gen 0, 1, gen_top_ne_one 0⟩

/-- Lifting `M.gen` from `FreeGroup (Fin n)` equals the canonical quotient map `mk' M.ker`. -/
@[simp, grind =] theorem lift_gen_eq_mk' (M : MarkedGroup n) :
    FreeGroup.lift M.gen = QuotientGroup.mk' M.ker := FreeGroup.ext_hom _ _ fun _ ↦ rfl

/-- The canonical generator tuple `M.gen` generates `M.Carrier`. -/
theorem isGeneratingFamily_gen (M : MarkedGroup n) : Group.IsGeneratingFamily M.gen := by
  rw [Group.isGeneratingFamily_iff_surjective_lift, lift_gen_eq_mk']
  exact QuotientGroup.mk'_surjective M.ker

/-- The kernel of `FreeGroup.lift M.gen` equals the relator kernel `M.ker`. -/
@[grind =] theorem ker_lift_gen (M : MarkedGroup n) : (FreeGroup.lift M.gen).ker = M.ker := by
  rw [lift_gen_eq_mk', QuotientGroup.ker_mk']

/-- Marking `M.Carrier` by its canonical generators `M.gen` recovers `M`. -/
@[simp, grind =] theorem ofMarking_gen (M : MarkedGroup n) : ofMarking M.gen = M :=
  ofMarking_mk_of M

/-- Canonical `Group.MarkedEquiv` from `((ofMarking S).Carrier, (ofMarking S).gen)` to `(Γ, S)`. -/
noncomputable def equivOfGeneratingFamily {Γ : Type*} [Group Γ] {S : Fin n → Γ}
    (hS : Group.IsGeneratingFamily S) : Group.MarkedEquiv (ofMarking S).gen S where
  toMulEquiv := (QuotientGroup.quotientMulEquivOfEq (ker_ofMarking S)).trans hS.quotientKerEquiv
  map_gen' i := by
    change hS.quotientKerEquiv (QuotientGroup.quotientMulEquivOfEq (ker_ofMarking S)
      (QuotientGroup.mk (FreeGroup.of i))) = S i
    simp

/-- On a coset `QuotientGroup.mk w`, `equivOfGeneratingFamily hS` evaluates `FreeGroup.lift S w`. -/
@[simp, grind =] theorem equivOfGeneratingFamily_apply_mk {Γ : Type*} [Group Γ] {S : Fin n → Γ}
    (hS : Group.IsGeneratingFamily S) (w : FreeGroup (Fin n)) :
    equivOfGeneratingFamily hS (QuotientGroup.mk w) = FreeGroup.lift S w := rfl

/-- The inverse `(equivOfGeneratingFamily hS).symm` sends `S i` to `(ofMarking S).gen i`. -/
theorem equivOfGeneratingFamily_symm_apply_gen {Γ : Type*} [Group Γ] {S : Fin n → Γ}
    (hS : Group.IsGeneratingFamily S) (i : Fin n) :
    (equivOfGeneratingFamily hS).symm (S i) = (ofMarking S).gen i :=
  (equivOfGeneratingFamily hS).symm.map_gen i

section QuotientHom
variable {M H K : MarkedGroup n}
/-- Canonical quotient homomorphism `M.Carrier →* H.Carrier` associated to `H ≤ M`. -/
def quotientHom (h : H ≤ M) : M.Carrier →* H.Carrier :=
  QuotientGroup.map M.ker H.ker (MonoidHom.id _) fun _ hw ↦ h hw

/-- Definitional unfolding of `MarkedGroup.quotientHom`. -/
theorem quotientHom_def (h : H ≤ M) :
    quotientHom h = QuotientGroup.map M.ker H.ker (MonoidHom.id _) fun _ hw ↦ h hw := rfl

/-- Applying `quotientHom h` to `QuotientGroup.mk w` produces the coset `QuotientGroup.mk w`. -/
@[simp, grind =] theorem quotientHom_mk (h : H ≤ M) (w : FreeGroup (Fin n)) :
    quotientHom h (QuotientGroup.mk w) = QuotientGroup.mk w := rfl

/-- `quotientHom h` maps each marked generator `M.gen i` to `H.gen i`. -/
@[simp, grind =] theorem quotientHom_gen (h : H ≤ M) (i : Fin n) :
    quotientHom h (M.gen i) = H.gen i := rfl

/-- The quotient homomorphism associated to `le_refl M` is the identity on `M.Carrier`. -/
@[simp, grind =] theorem quotientHom_refl (M : MarkedGroup n) :
    quotientHom (le_refl M) = MonoidHom.id M.Carrier :=
  MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun _ ↦ rfl

/-- Quotient homomorphisms compose compatibly with transitivity of quotient dominance. -/
@[simp, grind =] theorem quotientHom_comp (hHM : H ≤ M) (hKH : K ≤ H) :
    (quotientHom hKH).comp (quotientHom hHM) = quotientHom (le_trans hKH hHM) :=
  MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun _ ↦ rfl

/-- `quotientHom h` is a marked homomorphism from `(M.Carrier, M.gen)` to `(H.Carrier, H.gen)`. -/
theorem isMarkedHom_quotientHom (h : H ≤ M) :
    Group.IsMarkedHom M.gen H.gen (quotientHom h) := quotientHom_gen h

/-- Every canonical quotient homomorphism `quotientHom h` is surjective. -/
theorem quotientHom_surjective (h : H ≤ M) : Function.Surjective (quotientHom h) :=
  (isMarkedHom_quotientHom h).surjective H.isGeneratingFamily_gen
end QuotientHom

/-- Subdirect diagonal homomorphism `(H₁ ⊔ H₂).Carrier →* H₁.Carrier × H₂.Carrier`. -/
def supToProdHom (H₁ H₂ : MarkedGroup n) : (H₁ ⊔ H₂).Carrier →* H₁.Carrier × H₂.Carrier :=
  QuotientGroup.lift (H₁ ⊔ H₂).ker ((QuotientGroup.mk' H₁.ker).prod (QuotientGroup.mk' H₂.ker))
    fun w hw ↦ Prod.ext ((QuotientGroup.eq_one_iff w).mpr hw.1)
      ((QuotientGroup.eq_one_iff w).mpr hw.2)

/-- Definitional unfolding of `MarkedGroup.supToProdHom`. -/
theorem supToProdHom_def (H₁ H₂ : MarkedGroup n) :
    supToProdHom H₁ H₂ =
      QuotientGroup.lift (H₁ ⊔ H₂).ker ((QuotientGroup.mk' H₁.ker).prod (QuotientGroup.mk' H₂.ker))
        fun w hw ↦ Prod.ext ((QuotientGroup.eq_one_iff w).mpr hw.1)
          ((QuotientGroup.eq_one_iff w).mpr hw.2) := rfl

/-- On a coset `QuotientGroup.mk w`, `supToProdHom H₁ H₂` sends it to the diagonal coset pair. -/
@[simp, grind =] theorem supToProdHom_mk (H₁ H₂ : MarkedGroup n) (w : FreeGroup (Fin n)) :
    supToProdHom H₁ H₂ (QuotientGroup.mk (s := H₁.ker ⊓ H₂.ker) w) =
      (QuotientGroup.mk w, QuotientGroup.mk w) := rfl

/-- The diagonal homomorphism `supToProdHom H₁ H₂` is injective. -/
theorem injective_supToProdHom (H₁ H₂ : MarkedGroup n) :
    Function.Injective (supToProdHom H₁ H₂) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro x hx
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MonoidHom.mem_ker, supToProdHom_mk, Prod.ext_iff, Prod.fst_one, Prod.snd_one,
    QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff] at hx
  exact (QuotientGroup.eq_one_iff w).mpr hx
end LatticeAndCarrier

section Presentations
variable {n : ℕ}

/-- The `n`-marked group presented by `R : Set (FreeGroup (Fin n))` via `normalClosure R`. -/
def ofRelators (R : Set (FreeGroup (Fin n))) : MarkedGroup n := ⟨Subgroup.normalClosure R⟩

/-- Definitional unfolding of `MarkedGroup.ofRelators`. -/
theorem ofRelators_def (R : Set (FreeGroup (Fin n))) :
    ofRelators R = ⟨Subgroup.normalClosure R⟩ := rfl

/-- The relator kernel of `ofRelators R` is `Subgroup.normalClosure R`. -/
@[simp, grind =] theorem ker_ofRelators (R : Set (FreeGroup (Fin n))) :
    (ofRelators R).ker = Subgroup.normalClosure R := rfl

/-- Presenting by the empty relator set yields the free `n`-marked group `⊤`. -/
@[simp, grind =] theorem ofRelators_empty : ofRelators (∅ : Set (FreeGroup (Fin n))) = ⊤ := by
  ext w; simp

/-- `M ≤ ofRelators R` holds if and only if every relator in `R` lies in `M.ker`. -/
@[simp, grind =] theorem le_ofRelators_iff {M : MarkedGroup n} {R : Set (FreeGroup (Fin n))} :
    M ≤ ofRelators R ↔ R ⊆ (M.ker : Set (FreeGroup (Fin n))) := by
  rw [le_def, ker_ofRelators]
  exact ⟨fun h ↦ Set.Subset.trans Subgroup.subset_normalClosure h, Subgroup.normalClosure_le_normal⟩

/-- Enlarging the relator set `R₁ ⊆ R₂` yields a quotient `ofRelators R₂ ≤ ofRelators R₁`. -/
theorem ofRelators_anti {R₁ R₂ : Set (FreeGroup (Fin n))} (h : R₁ ⊆ R₂) :
    ofRelators R₂ ≤ ofRelators R₁ := Subgroup.normalClosure_mono h

/-- Killing any generator `FreeGroup.of i` produces a marked group distinct from `⊤`. -/
theorem ofRelators_singleton_of_ne_top (i : Fin n) :
    ofRelators {(FreeGroup.of i : FreeGroup (Fin n))} ≠ ⊤ := fun h ↦
  gen_top_ne_one i ((gen_eq_one_iff ⊤ i).mpr
    (h ▸ Subgroup.subset_normalClosure (Set.mem_singleton _)))

/-- Killing the `0`-th generator in rank `n + 2` leaves a marked group with nontrivial carrier. -/
theorem nontrivial_carrier_ofRelators_singleton_zero (n : ℕ) :
    Nontrivial (ofRelators {(FreeGroup.of 0 : FreeGroup (Fin (n + 2)))}).Carrier := by
  let G : MarkedGroup (n + 2) := ofRelators {FreeGroup.of 0}
  refine ⟨G.gen 1, 1, fun h ↦ ?_⟩
  let ψ : FreeGroup (Fin (n + 2)) →* Multiplicative ℤ :=
    FreeGroup.lift fun i : Fin (n + 2) ↦ if i = 0 then 1 else Multiplicative.ofAdd 1
  have hle : G.ker ≤ ψ.ker := Subgroup.normalClosure_le_normal (by rintro _ rfl; simp [ψ])
  have h1 : ψ (FreeGroup.of 1) = 1 := hle ((G.gen_eq_one_iff 1).mp h)
  have hne : (1 : Fin (n + 2)) ≠ 0 := fun h0 ↦ by simpa using congrArg Fin.val h0
  simp [ψ, hne, ← ofAdd_zero] at h1

/-- `M : MarkedGroup n` is finitely presented if `M.ker` is the normal closure of a `Finset`. -/
def IsFinitelyPresented (M : MarkedGroup n) : Prop :=
  ∃ R : Finset (FreeGroup (Fin n)), M.ker = Subgroup.normalClosure (R : Set (FreeGroup (Fin n)))

/-- Simp characterization of `MarkedGroup.IsFinitelyPresented` via a finite relator set. -/
@[simp, grind =] theorem isFinitelyPresented_iff {M : MarkedGroup n} :
    M.IsFinitelyPresented ↔ ∃ R : Finset (FreeGroup (Fin n)),
      M.ker = Subgroup.normalClosure (R : Set (FreeGroup (Fin n))) := Iff.rfl

/-- `M` is finitely presented if and only if `M = ofRelators R` for some finite set `R`. -/
theorem isFinitelyPresented_iff_exists_ofRelators {M : MarkedGroup n} :
    M.IsFinitelyPresented ↔
      ∃ R : Finset (FreeGroup (Fin n)), M = ofRelators (R : Set (FreeGroup (Fin n))) :=
  ⟨fun ⟨R, hR⟩ ↦ ⟨R, MarkedGroup.ext hR⟩, fun ⟨R, hM⟩ ↦ ⟨R, hM ▸ rfl⟩⟩

/-- Every marked group `ofRelators R` presented by a `Finset` is finitely presented. -/
theorem isFinitelyPresented_ofRelators_finset (R : Finset (FreeGroup (Fin n))) :
    (ofRelators (R : Set (FreeGroup (Fin n)))).IsFinitelyPresented := ⟨R, rfl⟩

/-- The free `n`-marked group `⊤` is finitely presented. -/
theorem isFinitelyPresented_top : (⊤ : MarkedGroup n).IsFinitelyPresented := ⟨∅, by simp⟩
end Presentations

section ResidualQuotientsAndQuasivarieties
variable {n : ℕ}

/-- Greatest residually-`C` quotient `sSup {H : MarkedGroup n | H ∈ C ∧ H ≤ G}` of `G`. -/
def resMarkedGroup (C : Set (MarkedGroup n)) (G : MarkedGroup n) : MarkedGroup n :=
  sSup {H : MarkedGroup n | H ∈ C ∧ H ≤ G}

/-- Definitional unfolding of `MarkedGroup.resMarkedGroup`. -/
theorem resMarkedGroup_def (C : Set (MarkedGroup n)) (G : MarkedGroup n) :
    resMarkedGroup C G = sSup {H : MarkedGroup n | H ∈ C ∧ H ≤ G} := rfl

/-- The kernel of `resMarkedGroup C G` is the infimum of `H.ker` over `H ∈ C` with `H ≤ G`. -/
@[simp, grind =] theorem ker_resMarkedGroup (C : Set (MarkedGroup n)) (G : MarkedGroup n) :
    (resMarkedGroup C G).ker = sInf (MarkedGroup.ker '' {H : MarkedGroup n | H ∈ C ∧ H ≤ G}) := rfl

/-- `w ∈ (resMarkedGroup C G).ker` iff `w ∈ H.ker` for every `H ∈ C` with `G.ker ≤ H.ker`. -/
@[grind =] theorem mem_ker_resMarkedGroup {C : Set (MarkedGroup n)} {G : MarkedGroup n}
    {w : FreeGroup (Fin n)} :
    w ∈ (resMarkedGroup C G).ker ↔ ∀ H ∈ C, G.ker ≤ H.ker → w ∈ H.ker := by
  rw [resMarkedGroup_def, mem_ker_sSup]; simp only [Set.mem_ofPred_eq, le_def, and_imp]

/-- `resMarkedGroup C G` is a marked quotient of `G`. -/
theorem resMarkedGroup_le (C : Set (MarkedGroup n)) (G : MarkedGroup n) :
    resMarkedGroup C G ≤ G := sSup_le fun _ hH ↦ hH.2

/-- Any `H ∈ C` with `H ≤ G` satisfies `H ≤ resMarkedGroup C G`. -/
theorem le_resMarkedGroup_of_mem {C : Set (MarkedGroup n)} {G H : MarkedGroup n}
    (hHC : H ∈ C) (hHG : H ≤ G) : H ≤ resMarkedGroup C G := le_sSup ⟨hHC, hHG⟩

/-- For fixed `C`, `resMarkedGroup C` is monotone in the marked group argument. -/
theorem resMarkedGroup_mono (C : Set (MarkedGroup n)) : Monotone (resMarkedGroup C) :=
  fun _ _ hG ↦ sSup_le_sSup fun _ hH ↦ ⟨hH.1, le_trans hH.2 hG⟩

/-- Enlarging `C₁ ⊆ C₂` increases the greatest residual quotient `resMarkedGroup`. -/
theorem resMarkedGroup_mono_left {C₁ C₂ : Set (MarkedGroup n)} (hC : C₁ ⊆ C₂)
    (G : MarkedGroup n) : resMarkedGroup C₁ G ≤ resMarkedGroup C₂ G :=
  sSup_le_sSup fun _ hH ↦ ⟨hC hH.1, hH.2⟩

/-- With respect to the empty class `∅`, `resMarkedGroup ∅ G` is `⊥`. -/
@[simp, grind =] theorem resMarkedGroup_empty (G : MarkedGroup n) :
    resMarkedGroup (∅ : Set (MarkedGroup n)) G = ⊥ := by
  rw [resMarkedGroup_def, show {H : MarkedGroup n | H ∈ (∅ : Set _) ∧ H ≤ G} = ∅ by ext; simp]
  exact sSup_empty

/-- The greatest residually-`C` quotient of the trivial marked group `⊥` is `⊥`. -/
@[simp, grind =] theorem resMarkedGroup_bot (C : Set (MarkedGroup n)) :
    resMarkedGroup C (⊥ : MarkedGroup n) = ⊥ := le_bot_iff.mp (resMarkedGroup_le C ⊥)

/-- Any marked group `G ∈ C` is a fixed point of `resMarkedGroup C`. -/
theorem resMarkedGroup_eq_self_of_mem {C : Set (MarkedGroup n)} {G : MarkedGroup n}
    (hG : G ∈ C) : resMarkedGroup C G = G :=
  le_antisymm (resMarkedGroup_le C G) (le_resMarkedGroup_of_mem hG le_rfl)

/-- Idempotence of `resMarkedGroup C`. -/
@[simp, grind =] theorem resMarkedGroup_idem (C : Set (MarkedGroup n)) (G : MarkedGroup n) :
    resMarkedGroup C (resMarkedGroup C G) = resMarkedGroup C G :=
  le_antisymm (resMarkedGroup_le C _)
    (sSup_le fun _ hH ↦ le_resMarkedGroup_of_mem hH.1 (le_resMarkedGroup_of_mem hH.1 hH.2))

/-- The residual closure `Set.range (resMarkedGroup C)` of a class `C : Set (MarkedGroup n)`. -/
def resClass (C : Set (MarkedGroup n)) : Set (MarkedGroup n) := Set.range (resMarkedGroup C)

/-- Definitional unfolding of `MarkedGroup.resClass`. -/
theorem resClass_def (C : Set (MarkedGroup n)) : resClass C = Set.range (resMarkedGroup C) := rfl

/-- Simp characterization of membership in `resClass C` via the range of `resMarkedGroup C`. -/
@[simp, grind =] theorem mem_resClass_iff {C : Set (MarkedGroup n)} {G : MarkedGroup n} :
    G ∈ resClass C ↔ ∃ H : MarkedGroup n, resMarkedGroup C H = G := Iff.rfl

/-- Every class `C` is contained in its residual closure `resClass C`. -/
theorem subset_resClass (C : Set (MarkedGroup n)) : C ⊆ resClass C :=
  fun G hG ↦ ⟨G, resMarkedGroup_eq_self_of_mem hG⟩

/-- Every greatest residual quotient `resMarkedGroup C G` belongs to `resClass C`. -/
theorem resMarkedGroup_mem_resClass (C : Set (MarkedGroup n)) (G : MarkedGroup n) :
    resMarkedGroup C G ∈ resClass C := ⟨G, rfl⟩

/-- `G ∈ resClass C` iff `G` is a fixed point of `resMarkedGroup C`. -/
theorem mem_resClass_iff_resMarkedGroup_eq_self {C : Set (MarkedGroup n)} {G : MarkedGroup n} :
    G ∈ resClass C ↔ resMarkedGroup C G = G :=
  ⟨fun ⟨H, hH⟩ ↦ hH ▸ resMarkedGroup_idem C H, fun h ↦ ⟨G, h⟩⟩

/-- Relative implication: every `H ∈ C` with `R ⊆ H.ker` satisfies `w ∈ H.ker`. -/
def ImpliesRelTo (C : Set (MarkedGroup n)) (R : Set (FreeGroup (Fin n)))
    (w : FreeGroup (Fin n)) : Prop := ∀ H ∈ C, R ⊆ (H.ker : Set (FreeGroup (Fin n))) → w ∈ H.ker

/-- Finitary relative implication: some `R₀ : Finset` in `R` satisfies `ImpliesRelTo C R₀ w`. -/
def ImpliesRelToFin (C : Set (MarkedGroup n)) (R : Set (FreeGroup (Fin n)))
    (w : FreeGroup (Fin n)) : Prop :=
  ∃ R₀ : Finset (FreeGroup (Fin n)),
    (R₀ : Set (FreeGroup (Fin n))) ⊆ R ∧ ImpliesRelTo C (R₀ : Set (FreeGroup (Fin n))) w

/-- `C` is a quasivariety if `C = resClass C` and `ImpliesRelTo C` is compact. -/
def IsQuasivariety (C : Set (MarkedGroup n)) : Prop :=
  C = resClass C ∧
    ∀ (R : Set (FreeGroup (Fin n))) (w : FreeGroup (Fin n)),
      ImpliesRelTo C R w ↔ ImpliesRelToFin C R w

/-- Quasivariety closure `qvarMarkedGroups C`: marked groups closed under `ImpliesRelToFin C`. -/
def qvarMarkedGroups (C : Set (MarkedGroup n)) : Set (MarkedGroup n) :=
  {G | ∀ w : FreeGroup (Fin n), ImpliesRelToFin C (G.ker : Set (FreeGroup (Fin n))) w → w ∈ G.ker}
section
variable {C : Set (MarkedGroup n)} {R R₁ R₂ : Set (FreeGroup (Fin n))} {w : FreeGroup (Fin n)}
/-- Simp unfolding of `MarkedGroup.ImpliesRelTo`. -/
@[simp, grind =] theorem impliesRelTo_iff :
    ImpliesRelTo C R w ↔ ∀ H ∈ C, R ⊆ (H.ker : Set (FreeGroup (Fin n))) → w ∈ H.ker := Iff.rfl

/-- Simp unfolding of `MarkedGroup.ImpliesRelToFin`. -/
@[simp, grind =] theorem impliesRelToFin_iff :
    ImpliesRelToFin C R w ↔ ∃ R₀ : Finset (FreeGroup (Fin n)),
      (R₀ : Set (FreeGroup (Fin n))) ⊆ R ∧ ImpliesRelTo C (R₀ : Set (FreeGroup (Fin n))) w :=
  Iff.rfl

/-- Finitary relative implication `ImpliesRelToFin C R w` implies `ImpliesRelTo C R w`. -/
theorem ImpliesRelToFin.impliesRelTo (h : ImpliesRelToFin C R w) : ImpliesRelTo C R w :=
  let ⟨_, hR₀R, himp⟩ := h; fun H hH hRH ↦ himp H hH (Set.Subset.trans hR₀R hRH)

/-- Finitary relative implication is monotone in the premise set `R`. -/
theorem ImpliesRelToFin.mono_right (hR : R₁ ⊆ R₂) (h : ImpliesRelToFin C R₁ w) :
    ImpliesRelToFin C R₂ w := let ⟨R₀, hR₀, himp⟩ := h; ⟨R₀, Set.Subset.trans hR₀ hR, himp⟩

/-- Any premise word `w ∈ R` is finitarily implied by `R` relative to `C`. -/
theorem impliesRelToFin_of_mem (hw : w ∈ R) : ImpliesRelToFin C R w :=
  ⟨{w}, by simpa using hw, fun _ _ hH ↦ hH (Finset.mem_singleton_self w)⟩

/-- Simp unfolding of `MarkedGroup.IsQuasivariety`. -/
@[simp, grind =] theorem isQuasivariety_iff :
    IsQuasivariety C ↔ C = resClass C ∧
      ∀ (R : Set (FreeGroup (Fin n))) (w : FreeGroup (Fin n)),
        ImpliesRelTo C R w ↔ ImpliesRelToFin C R w := Iff.rfl

/-- Simp characterization of membership in `qvarMarkedGroups C`. -/
@[simp, grind =] theorem mem_qvarMarkedGroups_iff {G : MarkedGroup n} :
    G ∈ qvarMarkedGroups C ↔
      ∀ w : FreeGroup (Fin n),
        ImpliesRelToFin C (G.ker : Set (FreeGroup (Fin n))) w → w ∈ G.ker := Iff.rfl
end
/-- `w ∈ (resMarkedGroup C G).ker` holds if and only if `ImpliesRelTo C G.ker w`. -/
theorem mem_ker_resMarkedGroup_iff_impliesRelTo (C : Set (MarkedGroup n))
    (G : MarkedGroup n) (w : FreeGroup (Fin n)) :
    w ∈ (resMarkedGroup C G).ker ↔ ImpliesRelTo C (G.ker : Set (FreeGroup (Fin n))) w := by
  rw [mem_ker_resMarkedGroup, impliesRelTo_iff]; rfl

/-- `w ∈ (resMarkedGroup C (ofRelators R)).ker` iff `ImpliesRelTo C R w`. -/
theorem mem_ker_resMarkedGroup_ofRelators_iff (C : Set (MarkedGroup n))
    (R : Set (FreeGroup (Fin n))) (w : FreeGroup (Fin n)) :
    w ∈ (resMarkedGroup C (ofRelators R)).ker ↔ ImpliesRelTo C R w := by
  rw [mem_ker_resMarkedGroup, impliesRelTo_iff]
  exact forall₂_congr fun H _ ↦ imp_congr_left (by rw [← le_def, le_ofRelators_iff])

/-- `ImpliesRelTo (resClass C) R w` agrees with `ImpliesRelTo C R w`. -/
theorem impliesRelTo_resClass_iff (C : Set (MarkedGroup n)) (R : Set (FreeGroup (Fin n)))
    (w : FreeGroup (Fin n)) : ImpliesRelTo (resClass C) R w ↔ ImpliesRelTo C R w := by
  refine ⟨fun h H hHC hRH ↦ h H (subset_resClass C hHC) hRH, ?_⟩
  rintro h _ ⟨G, rfl⟩ hR
  exact mem_ker_resMarkedGroup.mpr fun H hHC hGH ↦
    h H hHC (Set.Subset.trans hR (le_resMarkedGroup_of_mem hHC hGH))

/-- Taking `resMarkedGroup` with respect to `resClass C` agrees with `resMarkedGroup C`. -/
@[simp, grind =] theorem resMarkedGroup_resClass (C : Set (MarkedGroup n)) (G : MarkedGroup n) :
    resMarkedGroup (resClass C) G = resMarkedGroup C G := by
  ext w
  rw [mem_ker_resMarkedGroup_iff_impliesRelTo, mem_ker_resMarkedGroup_iff_impliesRelTo,
    impliesRelTo_resClass_iff]

/-- Idempotence of the residual class closure `resClass`. -/
@[simp, grind =] theorem resClass_idem (C : Set (MarkedGroup n)) :
    resClass (resClass C) = resClass C := by
  ext G; simp only [mem_resClass_iff, resMarkedGroup_resClass]

/-- Finitary relative implication is invariant under replacing `C` by `resClass C`. -/
theorem impliesRelToFin_resClass_iff (C : Set (MarkedGroup n)) (R : Set (FreeGroup (Fin n)))
    (w : FreeGroup (Fin n)) : ImpliesRelToFin (resClass C) R w ↔ ImpliesRelToFin C R w := by
  simp only [impliesRelToFin_iff, impliesRelTo_resClass_iff]

/-- Every class `C` is contained in `qvarMarkedGroups C`. -/
theorem subset_qvarMarkedGroups (C : Set (MarkedGroup n)) : C ⊆ qvarMarkedGroups C :=
  fun G hG _ hw ↦ hw.impliesRelTo G hG Set.Subset.rfl

/-- Residual closure is contained in quasivariety closure: `resClass C ⊆ qvarMarkedGroups C`. -/
theorem resClass_subset_qvarMarkedGroups (C : Set (MarkedGroup n)) :
    resClass C ⊆ qvarMarkedGroups C := by
  rintro G ⟨M, rfl⟩ w hw
  exact mem_ker_resMarkedGroup.mpr fun H hH hMH ↦
    hw.impliesRelTo H hH (le_resMarkedGroup_of_mem hH hMH)

/-- `G ∈ qvarMarkedGroups C` iff `G ≤ resMarkedGroup C H` for all finitely presented `H ≥ G`. -/
theorem mem_qvarMarkedGroups_iff_forall_isFinitelyPresented (C : Set (MarkedGroup n))
    (G : MarkedGroup n) :
    G ∈ qvarMarkedGroups C ↔
      ∀ H : MarkedGroup n, H.IsFinitelyPresented → G ≤ H → G ≤ resMarkedGroup C H := by
  rw [mem_qvarMarkedGroups_iff]
  refine ⟨fun hG H hH hGH w hw ↦ ?_, fun h w ⟨R₀, hR₀G, himp⟩ ↦ ?_⟩
  · rcases isFinitelyPresented_iff_exists_ofRelators.mp hH with ⟨R₀, rfl⟩
    exact hG w ⟨R₀, le_ofRelators_iff.mp hGH, (mem_ker_resMarkedGroup_ofRelators_iff C _ w).mp hw⟩
  · exact h (ofRelators (R₀ : Set (FreeGroup (Fin n))))
      (isFinitelyPresented_ofRelators_finset R₀) (le_ofRelators_iff.mpr hR₀G)
      ((mem_ker_resMarkedGroup_ofRelators_iff C _ w).mpr himp)

/-- The `n`-marked group whose kernel is all finitary consequences of `R` relative to `C`. -/
def finitaryConsequenceMarkedGroup (C : Set (MarkedGroup n))
    (R : Set (FreeGroup (Fin n))) : MarkedGroup n :=
  @MarkedGroup.mk n
    { carrier := {u : FreeGroup (Fin n) | ImpliesRelToFin C R u}
      one_mem' := ⟨∅, by simp, fun H _ _ ↦ H.ker.one_mem⟩
      mul_mem' := by
        rintro u v ⟨R₁, hR₁, hu⟩ ⟨R₂, hR₂, hv⟩; classical
        refine ⟨R₁ ∪ R₂, Finset.coe_union R₁ R₂ ▸ Set.union_subset hR₁ hR₂, fun H hH hRH ↦ ?_⟩
        rw [Finset.coe_union, Set.union_subset_iff] at hRH
        exact H.ker.mul_mem (hu H hH hRH.1) (hv H hH hRH.2)
      inv_mem' := fun ⟨R₁, hR₁, hu⟩ ↦ ⟨R₁, hR₁, fun H hH hRH ↦ H.ker.inv_mem (hu H hH hRH)⟩ }
    ⟨fun u ⟨R₁, hR₁, hu⟩ g ↦ ⟨R₁, hR₁, fun H hH hRH ↦ H.normal.conj_mem u (hu H hH hRH) g⟩⟩

/-- A word `w` lies in `(finitaryConsequenceMarkedGroup C R).ker` iff `ImpliesRelToFin C R w`. -/
@[simp, grind =] theorem mem_ker_finitaryConsequenceMarkedGroup {C : Set (MarkedGroup n)}
    {R : Set (FreeGroup (Fin n))} {w : FreeGroup (Fin n)} :
    w ∈ (finitaryConsequenceMarkedGroup C R).ker ↔ ImpliesRelToFin C R w := Iff.rfl

/-- `resClass C = qvarMarkedGroups C` iff relative implication with respect to `C` is compact. -/
theorem resClass_eq_qvarMarkedGroups_iff (C : Set (MarkedGroup n)) :
    resClass C = qvarMarkedGroups C ↔
      ∀ (R : Set (FreeGroup (Fin n))) (w : FreeGroup (Fin n)),
        ImpliesRelTo C R w ↔ ImpliesRelToFin C R w := by
  constructor
  · intro heq R w; refine ⟨fun himp ↦ ?_, ImpliesRelToFin.impliesRelTo⟩
    let G := finitaryConsequenceMarkedGroup C R
    have hR_sub : R ⊆ (G.ker : Set (FreeGroup (Fin n))) := fun _ hr ↦
      mem_ker_finitaryConsequenceMarkedGroup.mpr (impliesRelToFin_of_mem hr)
    have hG_qvar : G ∈ qvarMarkedGroups C := by
      rw [mem_qvarMarkedGroups_iff]; rintro u ⟨R₀, hR₀G, hu⟩
      choose F hFR hFimp using fun r (hr : r ∈ R₀) ↦
        mem_ker_finitaryConsequenceMarkedGroup.mp (hR₀G hr)
      classical
      refine ⟨R₀.attach.biUnion fun x ↦ F x.val x.property, fun x hx ↦ ?_, fun H hH hRH ↦ ?_⟩
      · rcases Finset.mem_biUnion.mp hx with ⟨⟨r, hr⟩, -, hxr⟩; exact hFR r hr hxr
      · exact hu H hH fun r hr ↦ hFimp r hr H hH fun x hx ↦
          hRH (Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, hx⟩)
    rw [← heq, mem_resClass_iff_resMarkedGroup_eq_self] at hG_qvar
    have hw_res : w ∈ (resMarkedGroup C G).ker :=
      mem_ker_resMarkedGroup.mpr fun H hH hGH ↦ himp H hH (Set.Subset.trans hR_sub hGH)
    rwa [hG_qvar, mem_ker_finitaryConsequenceMarkedGroup] at hw_res
  · intro hcompact
    refine Set.Subset.antisymm (resClass_subset_qvarMarkedGroups C) fun G hG ↦ ?_
    rw [mem_resClass_iff_resMarkedGroup_eq_self]
    refine le_antisymm (resMarkedGroup_le C G) fun w hw ↦ ?_
    rw [mem_ker_resMarkedGroup_iff_impliesRelTo, hcompact] at hw; exact hG w hw

/-- `resClass C` is a quasivariety if and only if `resClass C = qvarMarkedGroups C`. -/
theorem isQuasivariety_resClass_iff (C : Set (MarkedGroup n)) :
    IsQuasivariety (resClass C) ↔ resClass C = qvarMarkedGroups C := by
  rw [isQuasivariety_iff, resClass_idem, resClass_eq_qvarMarkedGroups_iff]
  simp only [true_and, impliesRelTo_resClass_iff, impliesRelToFin_resClass_iff]

/-- The empty class `∅ : Set (MarkedGroup n)` is never a quasivariety. -/
theorem not_isQuasivariety_empty : ¬ IsQuasivariety (∅ : Set (MarkedGroup n)) := by
  intro h; have hmem := resMarkedGroup_mem_resClass (∅ : Set (MarkedGroup n)) ⊥
  rw [← h.1] at hmem; exact Set.notMem_empty _ hmem

/-- Finite relator-disjointness separation in `qvarMarkedGroups C` when `⊥ ∈ C` and `⊔`-closed. -/
theorem exists_mem_of_mem_qvarMarkedGroups_finset {C : Set (MarkedGroup n)}
    (hbot : (⊥ : MarkedGroup n) ∈ C)
    (hsup : ∀ {H₁ H₂ : MarkedGroup n}, H₁ ∈ C → H₂ ∈ C → H₁ ⊔ H₂ ∈ C)
    {G : MarkedGroup n} (hG : G ∈ qvarMarkedGroups C) (R₀ D : Finset (FreeGroup (Fin n)))
    (hR₀ : (R₀ : Set (FreeGroup (Fin n))) ⊆ G.ker) (hD : ∀ w ∈ D, w ∉ G.ker) :
    ∃ H ∈ C, (R₀ : Set (FreeGroup (Fin n))) ⊆ H.ker ∧ ∀ w ∈ D, w ∉ H.ker := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨⊥, hbot, fun w _ ↦ Subgroup.mem_top w, by simp⟩
  | @insert w₀ s _ ih =>
    rcases ih (fun w hw ↦ hD w (Finset.mem_insert_of_mem hw)) with ⟨H₁, hH₁C, hR₀₁, hs₁⟩
    have hnot_imp : ¬ ImpliesRelTo C (R₀ : Set (FreeGroup (Fin n))) w₀ :=
      fun himp ↦ hD w₀ (Finset.mem_insert_self w₀ s) (hG w₀ ⟨R₀, hR₀, himp⟩)
    rw [impliesRelTo_iff] at hnot_imp; push Not at hnot_imp
    rcases hnot_imp with ⟨H₂, hH₂C, hR₀₂, hw₀₂⟩
    refine ⟨H₁ ⊔ H₂, hsup hH₁C hH₂C, fun r hr ↦ ⟨hR₀₁ hr, hR₀₂ hr⟩, fun w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hws
    · exact fun h ↦ hw₀₂ h.2
    · exact fun h ↦ hs₁ w hws h.1

/-- The class of `n`-marked groups whose carrier group satisfies `Group.IsCommTransitive`. -/
def commTransitiveMarkings (n : ℕ) : Set (MarkedGroup n) := {M | Group.IsCommTransitive M.Carrier}

/-- Definitional unfolding of `MarkedGroup.commTransitiveMarkings`. -/
theorem commTransitiveMarkings_def (n : ℕ) :
    commTransitiveMarkings n = {M | Group.IsCommTransitive M.Carrier} := rfl

/-- Simp characterization of membership in `commTransitiveMarkings n`. -/
@[simp, grind =] theorem mem_commTransitiveMarkings_iff {M : MarkedGroup n} :
    M ∈ commTransitiveMarkings n ↔ Group.IsCommTransitive M.Carrier := Iff.rfl

/-- The free `n`-marked group `⊤` belongs to `commTransitiveMarkings n`. -/
theorem top_mem_commTransitiveMarkings (n : ℕ) :
    (⊤ : MarkedGroup n) ∈ commTransitiveMarkings n :=
  (((QuotientGroup.quotientMulEquivOfEq (ker_top (n := n))).trans
    QuotientGroup.quotientBot).isCommTransitive_iff).mpr IsFreeGroup.isCommTransitive

/-- The trivial `n`-marked group `⊥` belongs to `commTransitiveMarkings n`. -/
theorem bot_mem_commTransitiveMarkings (n : ℕ) :
    (⊥ : MarkedGroup n) ∈ commTransitiveMarkings n := by
  have : Subsingleton (⊥ : MarkedGroup n).Carrier := ⟨fun x y ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
  have : IsMulCommutative (⊥ : MarkedGroup n).Carrier := ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  exact Group.IsCommTransitive.of_commGroup

/-- When `n < 2`, every `n`-marked group is abelian, so `commTransitiveMarkings n = Set.univ`. -/
theorem commTransitiveMarkings_eq_univ_of_lt_two {n : ℕ} (hn : n < 2) :
    commTransitiveMarkings n = Set.univ := by
  refine Set.eq_univ_of_forall fun M ↦ ?_
  have : Subsingleton (Fin n) := ⟨fun i j ↦ Fin.ext (by omega)⟩
  have hF : IsMulCommutative (FreeGroup (Fin n)) :=
    FreeGroup.isMulCommutative_iff_subsingleton.mpr inferInstance
  have : IsMulCommutative M.Carrier := ⟨⟨fun x y ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hF.is_comm.comm u v]⟩⟩
  exact Group.IsCommTransitive.of_commGroup
end ResidualQuotientsAndQuasivarieties

section NonVacuityWitnesses
/-- Nontrivial positive witness for membership in `MarkedGroup.resClass`. -/
theorem exists_mem_resClass_nontrivial :
    ∃ (C : Set (MarkedGroup 1)) (G : MarkedGroup 1), Nontrivial G.Carrier ∧ G ∈ resClass C :=
  ⟨{⊤}, ⊤, nontrivial_carrier_top_succ 0, subset_resClass {⊤} (Set.mem_singleton ⊤)⟩

/-- Nontrivial negative witness for membership in `MarkedGroup.resClass`. -/
theorem exists_notMem_resClass_nontrivial :
    ∃ (C : Set (MarkedGroup 1)) (G : MarkedGroup 1), Nontrivial G.Carrier ∧ G ∉ resClass C := by
  refine ⟨∅, ⊤, nontrivial_carrier_top_succ 0, fun ⟨H, hH⟩ ↦ ?_⟩
  rw [resMarkedGroup_empty] at hH; exact top_ne_bot_succ 0 hH.symm

/-- Nontrivial positive witness for `MarkedGroup.ImpliesRelTo`. -/
theorem exists_impliesRelTo_nontrivial :
    ∃ (C : Set (MarkedGroup 2)) (G : MarkedGroup 2) (R : Set (FreeGroup (Fin 2)))
      (w : FreeGroup (Fin 2)), G ∈ C ∧ Nontrivial G.Carrier ∧ R.Nonempty ∧
        R ⊆ (G.ker : Set (FreeGroup (Fin 2))) ∧ w ≠ 1 ∧ ImpliesRelTo C R w :=
  let w₀ : FreeGroup (Fin 2) := FreeGroup.of 0
  let G : MarkedGroup 2 := ofRelators {w₀}
  ⟨{G, ⊤}, G, {w₀}, w₀, Or.inl rfl, nontrivial_carrier_ofRelators_singleton_zero 0,
    Set.singleton_nonempty w₀, Set.singleton_subset_iff.mpr
      (Subgroup.subset_normalClosure (Set.mem_singleton w₀)),
    FreeGroup.of_ne_one 0, fun _ _ hRK ↦ hRK (Set.mem_singleton w₀)⟩

/-- Nontrivial negative witness for `MarkedGroup.ImpliesRelTo`. -/
theorem exists_not_impliesRelTo_nontrivial :
    ∃ (C : Set (MarkedGroup 1)) (G : MarkedGroup 1) (R : Set (FreeGroup (Fin 1)))
      (w : FreeGroup (Fin 1)), G ∈ C ∧ Nontrivial G.Carrier ∧
        R ⊆ (G.ker : Set (FreeGroup (Fin 1))) ∧ ¬ ImpliesRelTo C R w :=
  ⟨{⊤}, ⊤, ∅, FreeGroup.of 0, Set.mem_singleton ⊤, nontrivial_carrier_top_succ 0,
    Set.empty_subset _, fun h ↦ gen_top_ne_one 0
      ((gen_eq_one_iff ⊤ 0).mpr (h ⊤ (Set.mem_singleton ⊤) (Set.empty_subset _)))⟩

/-- Nontrivial positive witness for `MarkedGroup.ImpliesRelToFin`. -/
theorem exists_impliesRelToFin_nontrivial :
    ∃ (C : Set (MarkedGroup 2)) (G : MarkedGroup 2) (R : Set (FreeGroup (Fin 2)))
      (w : FreeGroup (Fin 2)), G ∈ C ∧ Nontrivial G.Carrier ∧ R.Nonempty ∧
        R ⊆ (G.ker : Set (FreeGroup (Fin 2))) ∧ w ≠ 1 ∧ ImpliesRelToFin C R w := by
  obtain ⟨C, G, _, w, hGC, hnt, -, hRG, hw, himp⟩ := exists_impliesRelTo_nontrivial
  exact ⟨C, G, {w}, w, hGC, hnt, Set.singleton_nonempty w,
    Set.singleton_subset_iff.mpr (himp G hGC hRG), hw, impliesRelToFin_of_mem (Set.mem_singleton w)⟩

/-- Nontrivial negative witness for `MarkedGroup.ImpliesRelToFin`. -/
theorem exists_not_impliesRelToFin_nontrivial :
    ∃ (C : Set (MarkedGroup 1)) (G : MarkedGroup 1) (R : Set (FreeGroup (Fin 1)))
      (w : FreeGroup (Fin 1)), G ∈ C ∧ Nontrivial G.Carrier ∧
        R ⊆ (G.ker : Set (FreeGroup (Fin 1))) ∧ ¬ ImpliesRelToFin C R w := by
  obtain ⟨C, G, R, w, hGC, hnt, hRG, hnot⟩ := exists_not_impliesRelTo_nontrivial
  exact ⟨C, G, R, w, hGC, hnt, hRG, fun h ↦ hnot h.impliesRelTo⟩

/-- Nontrivial positive witness for `MarkedGroup.IsQuasivariety`. -/
theorem exists_isQuasivariety_nontrivial :
    ∃ (C : Set (MarkedGroup 1)) (G : MarkedGroup 1),
      G ∈ C ∧ Nontrivial G.Carrier ∧ IsQuasivariety C := by
  refine ⟨{⊥, ⊤}, ⊤, Or.inr (Set.mem_singleton ⊤), nontrivial_carrier_top_succ 0, ?_, ?_⟩
  · refine Set.Subset.antisymm (subset_resClass _) ?_; rintro _ ⟨M, rfl⟩
    by_cases hM : (⊤ : MarkedGroup 1) ≤ M
    · rw [top_le_iff.mp hM, resMarkedGroup_eq_self_of_mem (Or.inr (Set.mem_singleton ⊤))]
      exact Or.inr (Set.mem_singleton ⊤)
    · have hbot : resMarkedGroup ({⊥, ⊤} : Set (MarkedGroup 1)) M = ⊥ :=
        le_bot_iff.mp <| sSup_le fun H hH ↦ by
          rcases hH.1 with rfl | htop
          · exact le_rfl
          · exact False.elim (hM (Set.mem_singleton_iff.mp htop ▸ hH.2))
      rw [Set.mem_insert_iff]; exact Or.inl hbot
  · refine fun R w ↦ ⟨fun himp ↦ ?_, ImpliesRelToFin.impliesRelTo⟩
    by_cases hR : ∃ r ∈ R, r ≠ 1
    · rcases hR with ⟨r, hrR, hr1⟩; refine ⟨{r}, by simpa using hrR, fun H hH hsub ↦ ?_⟩
      rcases hH with rfl | htop
      · exact Subgroup.mem_top w
      · rw [Set.mem_singleton_iff.mp htop, ker_top] at hsub
        exact False.elim (hr1 (Subgroup.mem_bot.mp (hsub (Finset.mem_singleton_self r))))
    · push Not at hR
      have hsub : R ⊆ ((⊤ : MarkedGroup 1).ker : Set (FreeGroup (Fin 1))) :=
        fun r hr ↦ Subgroup.mem_bot.mpr (hR r hr)
      have hw1 : w = 1 := Subgroup.mem_bot.mp (himp ⊤ (Or.inr (Set.mem_singleton ⊤)) hsub)
      exact ⟨∅, by simp, fun H _ _ ↦ hw1 ▸ H.ker.one_mem⟩

/-- Nontrivial negative witness for `MarkedGroup.IsQuasivariety`. -/
theorem exists_not_isQuasivariety_nontrivial :
    ∃ (C : Set (MarkedGroup 1)) (G : MarkedGroup 1),
      G ∈ C ∧ Nontrivial G.Carrier ∧ ¬ IsQuasivariety C := by
  refine ⟨{⊤}, ⊤, Set.mem_singleton ⊤, nontrivial_carrier_top_succ 0, fun h ↦ ?_⟩
  have hmem : (⊥ : MarkedGroup 1) ∈ resClass ({⊤} : Set (MarkedGroup 1)) :=
    resMarkedGroup_bot ({⊤} : Set (MarkedGroup 1)) ▸ resMarkedGroup_mem_resClass {⊤} ⊥
  rw [← h.1, Set.mem_singleton_iff] at hmem; exact top_ne_bot_succ 0 hmem.symm

/-- Nontrivial positive witness for membership in `MarkedGroup.commTransitiveMarkings`. -/
theorem exists_mem_commTransitiveMarkings_nontrivial :
    ∃ M : MarkedGroup 2, Nontrivial M.Carrier ∧ M ∈ commTransitiveMarkings 2 :=
  ⟨⊤, nontrivial_carrier_top_succ 1, top_mem_commTransitiveMarkings 2⟩

/-- Nontrivial negative witness for membership in `MarkedGroup.commTransitiveMarkings`. -/
theorem exists_notMem_commTransitiveMarkings_nontrivial :
    ∃ M : MarkedGroup 4, Nontrivial M.Carrier ∧ M ∉ commTransitiveMarkings 4 := by
  let S : Fin 4 → FreeGroup (Fin 2) × FreeGroup (Fin 2)
    | 0 => (FreeGroup.of 0, 1) | 1 => (FreeGroup.of 1, 1)
    | 2 => (1, FreeGroup.of 0) | 3 => (1, FreeGroup.of 1)
  have hS : Group.IsGeneratingFamily S := by
    rw [Group.isGeneratingFamily_iff, eq_top_iff]
    have hsub (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2) × FreeGroup (Fin 2))
        (hf : ∀ i, f (FreeGroup.of i) ∈ Subgroup.closure (Set.range S)) :
        ⊤ ≤ (Subgroup.closure (Set.range S)).comap f := by
      rw [← Group.isGeneratingFamily_freeGroup_of (Fin 2), Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩; exact hf i
    have hinl := hsub (.inl _ _) fun i ↦ by
      fin_cases i <;> [exact Subgroup.subset_closure ⟨0, rfl⟩;
        exact Subgroup.subset_closure ⟨1, rfl⟩]
    have hinr := hsub (.inr _ _) fun i ↦ by
      fin_cases i <;> [exact Subgroup.subset_closure ⟨2, rfl⟩;
        exact Subgroup.subset_closure ⟨3, rfl⟩]
    rintro ⟨u, v⟩ -
    simpa using mul_mem (Subgroup.mem_comap.mp (hinl (Subgroup.mem_top u)))
      (Subgroup.mem_comap.mp (hinr (Subgroup.mem_top v)))
  have : Nontrivial (FreeGroup (Fin 2)) := ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩
  let e := (equivOfGeneratingFamily hS).toMulEquiv
  exact ⟨ofMarking S, e.symm.injective.nontrivial, fun hct ↦
    Group.not_isCommTransitive_prod_freeGroup (e.isCommTransitive_iff.mp hct)⟩
end NonVacuityWitnesses
end TauCeti.LimitGroup.MarkedGroup
