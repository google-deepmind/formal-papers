module

public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProC

import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Extension-Closed Varieties, Pro-$\mathcal{C}$ Groups, and Profinite Wreath Products

This module develops foundational Layer 3 infrastructure for pro-$\mathcal{C}$ groups in Mathlib's
`ProfiniteGrp` category, bridged to `TauCeti.FiniteGroupClass` and `TauCeti.IsProC`, together with
topological and profinite regular wreath products (Ribes–Zalesskii, *Profinite Groups*, 2nd ed.,
Springer, 2010, Chapter 2; Wilson, *Profinite Groups*, 1998):

1. **Topological and profinite regular wreath products**:
   Product topology `RegularWreathProduct.instTopologicalSpace` along `D ≀ᵣ Q ≃ (Q → D) × Q`,
   homeomorphism `RegularWreathProduct.homeomorphProd`, topological group structure when `Q` is
   discrete, compactness, total disconnectedness, and functorial base map
   `RegularWreathProduct.mapLeft`.
2. **Extension-closed varieties of finite groups**:
   `ProfiniteGrp.IsExtensionClosedVariety` (closed under isomorphisms, subgroups, quotients, and
   extensions), equivalence with `TauCeti.FiniteGroupClass`, closure under injective/surjective
   maps, finite products, and finite regular wreath products, plus canonical positive examples (all
   finite groups, finite `p`-groups, finite solvable groups, trivial groups) and negative witness
   (finite abelian groups fail extension closure via `S₃` and `A₃`).
3. **Pro-$\mathcal{C}$ groups, kernels, and closure theorems**:
   `ProfiniteGrp.IsProC`, compatibility `ProfiniteGrp.isProC_iff_tauCeti`, kernels
   `ProfiniteGrp.kerClosedSubgroup` / `ProfiniteGrp.kerProfiniteGrp` / `ProfiniteGrp.kerInclusion`,
   and closure of pro-$\mathcal{C}$ groups under closed subgroups, continuous quotients, profinite
   group extensions (Ribes–Zalesskii, Proposition 2.2.1), arbitrary and binary products, and
   profinite regular wreath products `ProfiniteGrp.wreath`.

## Main declarations

* `RegularWreathProduct.instTopologicalSpace`, `RegularWreathProduct.homeomorphProd`,
  `RegularWreathProduct.continuous_mk`, `RegularWreathProduct.continuous_left`,
  `RegularWreathProduct.continuous_right`, `RegularWreathProduct.instIsTopologicalGroup`,
  `RegularWreathProduct.instCompactSpace`, `RegularWreathProduct.instTotallyDisconnectedSpace`,
  `RegularWreathProduct.mapLeft`, `RegularWreathProduct.continuous_mapLeft`
* `ProfiniteGrp.IsExtensionClosedVariety`,
  `ProfiniteGrp.IsExtensionClosedVariety.toFiniteGroupClass`,
  `ProfiniteGrp.isExtensionClosedVariety_finiteGroupClass`,
  `ProfiniteGrp.IsExtensionClosedVariety.of_iff`,
  `ProfiniteGrp.IsExtensionClosedVariety.of_mulEquiv`,
  `ProfiniteGrp.IsExtensionClosedVariety.of_injective`,
  `ProfiniteGrp.IsExtensionClosedVariety.of_surjective`,
  `ProfiniteGrp.IsExtensionClosedVariety.of_surjective_ker`,
  `ProfiniteGrp.IsExtensionClosedVariety.quotient_of_ker_le`,
  `ProfiniteGrp.IsExtensionClosedVariety.punit`, `ProfiniteGrp.IsExtensionClosedVariety.prod`,
  `ProfiniteGrp.IsExtensionClosedVariety.pi`,
  `ProfiniteGrp.IsExtensionClosedVariety.regularWreathProduct`,
  `ProfiniteGrp.isExtensionClosedVariety_all`, `ProfiniteGrp.isExtensionClosedVariety_isPGroup`,
  `ProfiniteGrp.isExtensionClosedVariety_isSolvable`,
  `ProfiniteGrp.isExtensionClosedVariety_subsingleton`,
  `ProfiniteGrp.not_isExtensionClosedVariety_comm`
* `ProfiniteGrp.IsProC`, `ProfiniteGrp.isProC_def`, `ProfiniteGrp.isProC_iff`,
  `ProfiniteGrp.isProC_congr`, `ProfiniteGrp.isProC_iff_tauCeti`,
  `ProfiniteGrp.isProC_ofFiniteGrp_iff`, `ProfiniteGrp.trivialHom`,
  `ProfiniteGrp.kerClosedSubgroup`, `ProfiniteGrp.kerProfiniteGrp`, `ProfiniteGrp.kerInclusion`,
  `ProfiniteGrp.isProC_ofClosedSubgroup`, `ProfiniteGrp.isProC_kerProfiniteGrp`,
  `ProfiniteGrp.IsProC.of_surjective`, `ProfiniteGrp.isProC_of_surjective_of_isProC_ker`,
  `ProfiniteGrp.isProC_pi`, `ProfiniteGrp.isProC_prod`
* `ProfiniteGrp.wreath`, `ProfiniteGrp.wreathRightHom`, `ProfiniteGrp.wreathRightHom_surjective`,
  `ProfiniteGrp.wreathInl`, `ProfiniteGrp.kerWreathRightHomIso`, `ProfiniteGrp.wreathMapLeft`,
  `ProfiniteGrp.isProC_wreath`
-/

@[expose] public section

open CategoryTheory
open scoped Pointwise

universe u v

/-! ### 1. Topological and Profinite Structure on Regular Wreath Products -/

namespace RegularWreathProduct

section Topology

variable {D : Type u} {Q : Type v}

/-- The product topology on `RegularWreathProduct D Q` induced along
`equivProd D Q : D ≀ᵣ Q ≃ (Q → D) × Q`. -/
instance instTopologicalSpace [TopologicalSpace D] [TopologicalSpace Q] :
    TopologicalSpace (D ≀ᵣ Q) :=
  TopologicalSpace.induced (equivProd D Q) inferInstance

/-- Canonical homeomorphism `D ≀ᵣ Q ≃ₜ (Q → D) × Q`. -/
def homeomorphProd (D : Type u) (Q : Type v) [TopologicalSpace D] [TopologicalSpace Q] :
    D ≀ᵣ Q ≃ₜ (Q → D) × Q where
  toEquiv := equivProd D Q
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

theorem homeomorphProd_def (D : Type u) (Q : Type v) [TopologicalSpace D] [TopologicalSpace Q] :
    (homeomorphProd D Q).toEquiv = equivProd D Q := rfl

@[simp, grind =]
theorem homeomorphProd_apply [TopologicalSpace D] [TopologicalSpace Q] (x : D ≀ᵣ Q) :
    homeomorphProd D Q x = (x.left, x.right) := rfl

@[simp, grind =]
theorem homeomorphProd_symm_apply [TopologicalSpace D] [TopologicalSpace Q] (p : (Q → D) × Q) :
    (homeomorphProd D Q).symm p = ⟨p.1, p.2⟩ := rfl

/-- Assembling a regular wreath product element from continuous coordinates is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk {X : Type*} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Q]
    {f : X → Q → D} {g : X → Q} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (⟨f x, g x⟩ : D ≀ᵣ Q)) :=
  continuous_induced_rng.mpr (hf.prodMk hg)

/-- The base-function projection `RegularWreathProduct.left : D ≀ᵣ Q → (Q → D)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_left [TopologicalSpace D] [TopologicalSpace Q] :
    Continuous (RegularWreathProduct.left : D ≀ᵣ Q → Q → D) :=
  continuous_fst.comp (homeomorphProd D Q).continuous

/-- The top-group projection `RegularWreathProduct.right : D ≀ᵣ Q → Q` is continuous. -/
@[continuity, fun_prop]
theorem continuous_right [TopologicalSpace D] [TopologicalSpace Q] :
    Continuous (RegularWreathProduct.right : D ≀ᵣ Q → Q) :=
  continuous_snd.comp (homeomorphProd D Q).continuous

private theorem continuous_eval_of_discrete [TopologicalSpace D] [TopologicalSpace Q]
    [DiscreteTopology Q] :
    Continuous (fun p : Q × (Q → D) ↦ p.2 p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨q, f⟩
  refine (((continuous_apply q).comp continuous_snd).continuousAt).congr ?_
  filter_upwards [prod_mem_nhds ((isOpen_discrete ({q} : Set Q)).mem_nhds_iff.mpr rfl)
    Filter.univ_mem] with ⟨q', g⟩ ⟨hq, _⟩
  rw [Set.mem_singleton_iff] at hq
  subst hq
  rfl

/-- For a topological group `D` and a discrete group `Q`, the regular wreath product `D ≀ᵣ Q` is a
topological group under the product topology. -/
instance instIsTopologicalGroup [Group D] [Group Q] [TopologicalSpace D] [TopologicalSpace Q]
    [IsTopologicalGroup D] [DiscreteTopology Q] :
    IsTopologicalGroup (D ≀ᵣ Q) where
  continuous_mul := by
    refine continuous_mk (continuous_pi fun q ↦ ?_)
      ((continuous_right.comp continuous_fst).mul (continuous_right.comp continuous_snd))
    have h1 : Continuous (fun p : (D ≀ᵣ Q) × (D ≀ᵣ Q) ↦ p.1.left q) :=
      (continuous_apply q).comp (continuous_left.comp continuous_fst)
    have h2 : Continuous (fun p : (D ≀ᵣ Q) × (D ≀ᵣ Q) ↦ p.2.left (p.1.right⁻¹ * q)) :=
      continuous_eval_of_discrete.comp
        (((continuous_right.comp continuous_fst).inv.mul continuous_const).prodMk
          (continuous_left.comp continuous_snd))
    exact h1.mul h2
  continuous_inv := by
    refine continuous_mk (continuous_pi fun q ↦ ?_) continuous_right.inv
    exact (continuous_eval_of_discrete.comp
      ((continuous_right.mul continuous_const).prodMk continuous_left)).inv

/-- `D ≀ᵣ Q` is compact whenever `D` and `Q` are compact. -/
instance instCompactSpace [TopologicalSpace D] [TopologicalSpace Q]
    [CompactSpace D] [CompactSpace Q] : CompactSpace (D ≀ᵣ Q) :=
  (homeomorphProd D Q).symm.compactSpace

/-- `D ≀ᵣ Q` is totally disconnected whenever `D` and `Q` are totally disconnected. -/
instance instTotallyDisconnectedSpace [TopologicalSpace D] [TopologicalSpace Q]
    [TotallyDisconnectedSpace D] [TotallyDisconnectedSpace Q] :
    TotallyDisconnectedSpace (D ≀ᵣ Q) :=
  (homeomorphProd D Q).symm.totallyDisconnectedSpace

/-- Functorial base-group map `D₁ ≀ᵣ Q →* D₂ ≀ᵣ Q` induced by `f : D₁ →* D₂`. -/
def mapLeft {D₁ D₂ Q : Type*} [Group D₁] [Group D₂] [Group Q] (f : D₁ →* D₂) :
    D₁ ≀ᵣ Q →* D₂ ≀ᵣ Q where
  toFun x := ⟨fun q ↦ f (x.left q), x.right⟩
  map_one' := by
    ext q
    · exact f.map_one
    · rfl
  map_mul' x y := by
    ext q
    · exact f.map_mul _ _
    · rfl

theorem mapLeft_def {D₁ D₂ Q : Type*} [Group D₁] [Group D₂] [Group Q] (f : D₁ →* D₂)
    (x : D₁ ≀ᵣ Q) : mapLeft f x = ⟨fun q ↦ f (x.left q), x.right⟩ := rfl

@[simp, grind =]
theorem mapLeft_left {D₁ D₂ Q : Type*} [Group D₁] [Group D₂] [Group Q] (f : D₁ →* D₂)
    (x : D₁ ≀ᵣ Q) (q : Q) : (mapLeft f x).left q = f (x.left q) := rfl

@[simp, grind =]
theorem mapLeft_right {D₁ D₂ Q : Type*} [Group D₁] [Group D₂] [Group Q] (f : D₁ →* D₂)
    (x : D₁ ≀ᵣ Q) : (mapLeft f x).right = x.right := rfl

/-- `mapLeft f` is continuous whenever `f : D₁ →* D₂` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mapLeft {D₁ D₂ Q : Type*} [Group D₁] [Group D₂] [Group Q]
    [TopologicalSpace D₁] [TopologicalSpace D₂] [TopologicalSpace Q]
    {f : D₁ →* D₂} (hf : Continuous f) : Continuous (mapLeft (Q := Q) f) :=
  continuous_mk (continuous_pi fun q ↦ hf.comp ((continuous_apply q).comp continuous_left))
    continuous_right

end Topology

end RegularWreathProduct

/-! ### 2. Extension-Closed Varieties of Finite Groups -/

namespace ProfiniteGrp

/-- A class `C` of finite groups is an **extension-closed variety** (a formation closed under
subgroups, quotients, and extensions) if it is closed under isomorphisms, subgroups, quotients, and
group extensions. -/
structure IsExtensionClosedVariety (C : FiniteGrp.{u} → Prop) : Prop where
  /-- Closure under isomorphism in `FiniteGrp`. -/
  iso_closed : ∀ {G H : FiniteGrp.{u}}, (G ≅ H) → C G → C H
  /-- Closure under taking subgroups. -/
  subgroup_closed : ∀ (G : FiniteGrp.{u}) (H : Subgroup G), C G → C (FiniteGrp.of H)
  /-- Closure under taking quotients by normal subgroups. -/
  quotient_closed : ∀ (G : FiniteGrp.{u}) (N : Subgroup G) [N.Normal],
    C G → C (FiniteGrp.of (G ⧸ N))
  /-- Closure under group extensions. -/
  extension_closed : ∀ (G : FiniteGrp.{u}) (N : Subgroup G) [N.Normal],
    C (FiniteGrp.of N) → C (FiniteGrp.of (G ⧸ N)) → C G

section VarietyAPI

private def mulEquivToFiniteGrpIso {X Y : Type u} [Group X] [Finite X] [Group Y] [Finite Y]
    (e : X ≃* Y) : FiniteGrp.of X ≅ FiniteGrp.of Y where
  hom := FiniteGrp.ofHom e.toMonoidHom
  inv := FiniteGrp.ofHom e.symm.toMonoidHom
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

variable {C : FiniteGrp.{u} → Prop}

/-- An extension-closed variety is invariant under group isomorphisms `X ≃* Y`. -/
theorem IsExtensionClosedVariety.of_mulEquiv (hC : IsExtensionClosedVariety C)
    {X Y : Type u} [Group X] [Finite X] [Group Y] [Finite Y]
    (e : X ≃* Y) (hX : C (FiniteGrp.of X)) : C (FiniteGrp.of Y) :=
  hC.iso_closed (mulEquivToFiniteGrpIso e) hX

/-- An extension-closed variety is closed under injective homomorphisms. -/
theorem IsExtensionClosedVariety.of_injective (hC : IsExtensionClosedVariety C)
    {X Y : Type u} [Group X] [Finite X] [Group Y] [Finite Y]
    (f : X →* Y) (hf : Function.Injective f) (hY : C (FiniteGrp.of Y)) :
    C (FiniteGrp.of X) :=
  hC.of_mulEquiv (MonoidHom.ofInjective hf).symm
    (hC.subgroup_closed (FiniteGrp.of Y) (f.range : Subgroup (FiniteGrp.of Y)) hY)

/-- An extension-closed variety is closed under surjective homomorphisms. -/
theorem IsExtensionClosedVariety.of_surjective (hC : IsExtensionClosedVariety C)
    {X Y : Type u} [Group X] [Finite X] [Group Y] [Finite Y]
    (f : X →* Y) (hf : Function.Surjective f) (hX : C (FiniteGrp.of X)) :
    C (FiniteGrp.of Y) := by
  let K : Subgroup (FiniteGrp.of X) := f.ker
  have : K.Normal := f.normal_ker
  exact hC.of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)
    (hC.quotient_closed (FiniteGrp.of X) K hX)

/-- An extension-closed variety is closed under extensions presented by a surjective
homomorphism. -/
theorem IsExtensionClosedVariety.of_surjective_ker (hC : IsExtensionClosedVariety C)
    {X Y : Type u} [Group X] [Finite X] [Group Y] [Finite Y]
    (f : X →* Y) (hf : Function.Surjective f)
    (hker : C (FiniteGrp.of f.ker)) (hY : C (FiniteGrp.of Y)) :
    C (FiniteGrp.of X) := by
  let K : Subgroup (FiniteGrp.of X) := f.ker
  have : K.Normal := f.normal_ker
  exact hC.extension_closed (FiniteGrp.of X) K hker
    (hC.of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf).symm hY)

/-- If a homomorphism `f : X →* Q` into a finite group `Q ∈ C` has `f.ker ≤ M`, then
`X ⧸ M ∈ C`. -/
theorem IsExtensionClosedVariety.quotient_of_ker_le (hC : IsExtensionClosedVariety C)
    {X Q : Type u} [Group X] [Group Q] [Finite Q]
    (M : Subgroup X) [M.Normal] [Finite (X ⧸ M)]
    (f : X →* Q) (hle : f.ker ≤ M) (hQ : C (FiniteGrp.of Q)) :
    C (FiniteGrp.of (X ⧸ M)) := by
  have : Finite (X ⧸ f.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective f)
  have hXker : C (FiniteGrp.of (X ⧸ f.ker)) :=
    hC.of_injective (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f) hQ
  have hsurj : Function.Surjective (QuotientGroup.map f.ker M (MonoidHom.id X) hle) := by
    rintro ⟨x⟩
    exact ⟨QuotientGroup.mk x, rfl⟩
  exact hC.of_surjective (QuotientGroup.map f.ker M (MonoidHom.id X) hle) hsurj hXker

/-- Any nonempty extension-closed variety contains the trivial group `PUnit`. -/
theorem IsExtensionClosedVariety.punit (hC : IsExtensionClosedVariety C)
    {X : Type u} [Group X] [Finite X] (hX : C (FiniteGrp.of X)) :
    C (FiniteGrp.of PUnit.{u + 1}) :=
  hC.of_surjective (1 : X →* PUnit.{u + 1}) (fun u ↦ ⟨(1 : X), Subsingleton.elim _ u⟩) hX

/-- Transfer `IsExtensionClosedVariety` along pointwise equivalence of predicates. -/
theorem IsExtensionClosedVariety.of_iff {C₁ C₂ : FiniteGrp.{u} → Prop}
    (hC₁ : IsExtensionClosedVariety C₁) (heq : ∀ G, C₁ G ↔ C₂ G) :
    IsExtensionClosedVariety C₂ where
  iso_closed e hG := (heq _).mp (hC₁.iso_closed e ((heq _).mpr hG))
  subgroup_closed G H hG := (heq _).mp (hC₁.subgroup_closed G H ((heq _).mpr hG))
  quotient_closed G N _ hG := (heq _).mp (hC₁.quotient_closed G N ((heq _).mpr hG))
  extension_closed G N _ hN hQ :=
    (heq _).mp (hC₁.extension_closed G N ((heq _).mpr hN) ((heq _).mpr hQ))

/-- Convert a nonempty extension-closed variety to a `TauCeti.FiniteGroupClass`. -/
def IsExtensionClosedVariety.toFiniteGroupClass (hC : IsExtensionClosedVariety C)
    (h1 : C (FiniteGrp.of PUnit.{u + 1})) : TauCeti.FiniteGroupClass.{u} where
  mem H _ _ := C (FiniteGrp.of H)
  mem_congr e := ⟨hC.of_mulEquiv e, hC.of_mulEquiv e.symm⟩
  mem_trivial := h1
  mem_subgroup h K := hC.subgroup_closed (FiniteGrp.of _) K h
  mem_quotient h N hN := by
    let N' : Subgroup (FiniteGrp.of _) := N
    have : N'.Normal := hN
    exact hC.quotient_closed (FiniteGrp.of _) N' h
  mem_extension N hN hNs hQ := by
    let N' : Subgroup (FiniteGrp.of _) := N
    have : N'.Normal := hN
    exact hC.extension_closed (FiniteGrp.of _) N' hNs hQ

@[simp, grind =]
theorem IsExtensionClosedVariety.toFiniteGroupClass_mem (hC : IsExtensionClosedVariety C)
    (h1 : C (FiniteGrp.of PUnit.{u + 1})) (H : Type u) [Group H] [Finite H] :
    (hC.toFiniteGroupClass h1).mem H ↔ C (FiniteGrp.of H) := Iff.rfl

/-- Every `TauCeti.FiniteGroupClass` defines an extension-closed variety on `FiniteGrp`. -/
theorem isExtensionClosedVariety_finiteGroupClass (𝒞 : TauCeti.FiniteGroupClass.{u}) :
    IsExtensionClosedVariety (fun G : FiniteGrp.{u} ↦ 𝒞.mem G) where
  iso_closed {G H} e hG := by
    let me : G ≃* H :=
      { toFun := e.hom
        invFun := e.inv
        left_inv := fun x ↦ by
          change (e.hom ≫ e.inv) x = x
          rw [e.hom_inv_id]
          rfl
        right_inv := fun y ↦ by
          change (e.inv ≫ e.hom) y = y
          rw [e.inv_hom_id]
          rfl
        map_mul' := e.hom.hom.hom.map_mul }
    exact (𝒞.mem_congr me).mp hG
  subgroup_closed _ H hG := 𝒞.mem_subgroup hG H
  quotient_closed _ N _ hG := 𝒞.mem_quotient hG N
  extension_closed _ N _ hN hQ := 𝒞.mem_extension N hN hQ

/-- An extension-closed variety is closed under binary products. -/
theorem IsExtensionClosedVariety.prod (hC : IsExtensionClosedVariety C)
    {X Y : Type u} [Group X] [Finite X] [Group Y] [Finite Y]
    (hX : C (FiniteGrp.of X)) (hY : C (FiniteGrp.of Y)) :
    C (FiniteGrp.of (X × Y)) := by
  let 𝒞 := hC.toFiniteGroupClass (hC.punit hX)
  exact (TauCeti.FiniteGroupClass.memFinite_iff (C := 𝒞)).mp
    (((TauCeti.FiniteGroupClass.memFinite_iff (C := 𝒞)).mpr hX).prod
      ((TauCeti.FiniteGroupClass.memFinite_iff (C := 𝒞)).mpr hY))

/-- An extension-closed variety containing `PUnit` is closed under finite dependent products. -/
theorem IsExtensionClosedVariety.pi (hC : IsExtensionClosedVariety C)
    {ι : Type u} [Finite ι] {X : ι → Type u} [∀ i, Group (X i)] [∀ i, Finite (X i)]
    (h1 : C (FiniteGrp.of PUnit.{u + 1})) (hX : ∀ i, C (FiniteGrp.of (X i))) :
    C (FiniteGrp.of (∀ i, X i)) := by
  let 𝒞 := hC.toFiniteGroupClass h1
  exact (TauCeti.FiniteGroupClass.memFinite_iff (C := 𝒞)).mp
    (TauCeti.FiniteGroupClass.MemFinite.pi (C := 𝒞) fun i ↦
      (TauCeti.FiniteGroupClass.memFinite_iff (C := 𝒞)).mpr (hX i))

/-- An extension-closed variety is closed under regular wreath products of finite groups. -/
theorem IsExtensionClosedVariety.regularWreathProduct (hC : IsExtensionClosedVariety C)
    {H A : Type u} [Group H] [Finite H] [Group A] [Finite A]
    (hA : C (FiniteGrp.of A)) (hH : C (FiniteGrp.of H)) :
    C (FiniteGrp.of (H ≀ᵣ A)) := by
  have hsurj : Function.Surjective (RegularWreathProduct.rightHom (D := H) (Q := A)) :=
    fun a ↦ ⟨RegularWreathProduct.inl a, rfl⟩
  let e : (A → H) ≃* (RegularWreathProduct.rightHom (D := H) (Q := A)).ker :=
    { toFun := fun u ↦ ⟨⟨u, 1⟩, rfl⟩
      invFun := fun k ↦ k.val.left
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, a⟩, ha⟩ ↦ by
        change a = 1 at ha
        subst ha
        rfl
      map_mul' := fun u v ↦ by
        apply Subtype.ext
        ext a
        · simp [RegularWreathProduct.mul_left]
        · simp }
  exact hC.of_surjective_ker (RegularWreathProduct.rightHom (D := H) (Q := A)) hsurj
    (hC.of_mulEquiv e (hC.pi (hC.punit hA) fun _ ↦ hH)) hA

/-- The class of all finite groups is an extension-closed variety. -/
theorem isExtensionClosedVariety_all :
    IsExtensionClosedVariety (fun _ : FiniteGrp.{u} ↦ True) :=
  (isExtensionClosedVariety_finiteGroupClass TauCeti.finiteGroupClassAll.{u}).of_iff
    fun G ↦ iff_true_intro (TauCeti.finiteGroupClassAll_mem G)

/-- For any natural number `p`, the class of finite `p`-groups is an extension-closed variety. -/
theorem isExtensionClosedVariety_isPGroup (p : ℕ) :
    IsExtensionClosedVariety (fun G : FiniteGrp.{u} ↦ IsPGroup p G) :=
  (isExtensionClosedVariety_finiteGroupClass (TauCeti.finiteGroupClassP.{u} p)).of_iff
    fun G ↦ TauCeti.finiteGroupClassP_mem_iff p G

/-- The class of finite solvable groups is an extension-closed variety. -/
theorem isExtensionClosedVariety_isSolvable :
    IsExtensionClosedVariety (fun G : FiniteGrp.{u} ↦ Group.IsSolvable G) :=
  (isExtensionClosedVariety_finiteGroupClass TauCeti.finiteGroupClassSolvable.{u}).of_iff
    fun G ↦ TauCeti.finiteGroupClassSolvable_mem_iff G

/-- The class of trivial finite groups is an extension-closed variety. -/
theorem isExtensionClosedVariety_subsingleton :
    IsExtensionClosedVariety (fun G : FiniteGrp.{u} ↦ Subsingleton G) :=
  (isExtensionClosedVariety_finiteGroupClass TauCeti.finiteGroupClassTrivial.{u}).of_iff
    fun G ↦ TauCeti.finiteGroupClassTrivial_mem_iff G

/-- Negative witness: the class of finite abelian groups is not extension-closed, as witnessed by
the symmetric group `S₃` extended by `A₃` with quotient `S₃ ⧸ A₃ ≃ ℤ/2ℤ`. -/
theorem not_isExtensionClosedVariety_comm :
    ¬ IsExtensionClosedVariety (fun G : FiniteGrp.{0} ↦ ∀ a b : G, a * b = b * a) := by
  intro hC
  let G := FiniteGrp.of (Equiv.Perm (Fin 3))
  let N : Subgroup G := alternatingGroup (Fin 3)
  have : N.Normal := inferInstanceAs (alternatingGroup (Fin 3)).Normal
  have hN3 : Nat.card N = 3 := by
    change Nat.card (alternatingGroup (Fin 3)) = 3
    rw [Nat.card_eq_fintype_card]
    decide
  have hNcomm : ∀ a b : FiniteGrp.of N, a * b = b * a := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hcyc : IsCyclic N := isCyclic_of_prime_card (p := 3) hN3
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    intro a b
    let a' : N := a
    let b' : N := b
    obtain ⟨m, hm⟩ := hg a'
    obtain ⟨n, hn⟩ := hg b'
    change g ^ m = a' at hm
    change g ^ n = b' at hn
    change a' * b' = b' * a'
    rw [← hm, ← hn, ← zpow_add, add_comm, zpow_add]
  have hQcomm : ∀ a b : FiniteGrp.of (G ⧸ N), a * b = b * a := by
    have hcard : Nat.card (G ⧸ N) = 2 := by
      have hmul : Nat.card (G ⧸ N) * Nat.card N = Nat.card G := by
        rw [← Subgroup.index_eq_card]
        exact Subgroup.index_mul_card N
      have hG6 : Nat.card G = 6 := by
        change Nat.card (Equiv.Perm (Fin 3)) = 6
        rw [Nat.card_eq_fintype_card]
        decide
      rw [hN3, hG6] at hmul
      omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcyc : IsCyclic (G ⧸ N) := isCyclic_of_prime_card (p := 2) hcard
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    intro a b
    let a' : G ⧸ N := a
    let b' : G ⧸ N := b
    obtain ⟨m, hm⟩ := hg a'
    obtain ⟨n, hn⟩ := hg b'
    change g ^ m = a' at hm
    change g ^ n = b' at hn
    change a' * b' = b' * a'
    rw [← hm, ← hn, ← zpow_add, add_comm, zpow_add]
  have hGcomm : ∀ a b : G, a * b = b * a := hC.extension_closed G N hNcomm hQcomm
  have hne : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : G) ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by decide
  exact hne (hGcomm (Equiv.swap 0 1) (Equiv.swap 1 2))

end VarietyAPI

/-! ### 3. Pro-$\mathcal{C}$ Groups, Kernels, and Closure Theorems -/

/-- A profinite group `G` is a **pro-`C`-group** if every quotient of `G` by an open normal
subgroup belongs to `C`. -/
def IsProC (C : FiniteGrp.{u} → Prop) (G : ProfiniteGrp.{u}) : Prop :=
  ∀ N : OpenNormalSubgroup G, C (FiniteGrp.of (G ⧸ N.toSubgroup))

theorem isProC_def (C : FiniteGrp.{u} → Prop) (G : ProfiniteGrp.{u}) :
    IsProC C G = ∀ N : OpenNormalSubgroup G, C (FiniteGrp.of (G ⧸ N.toSubgroup)) := rfl

@[simp, grind =]
theorem isProC_iff (C : FiniteGrp.{u} → Prop) (G : ProfiniteGrp.{u}) :
    IsProC C G ↔ ∀ N : OpenNormalSubgroup G, C (FiniteGrp.of (G ⧸ N.toSubgroup)) := Iff.rfl

/-- Compatibility with `TauCeti.IsProC`: for any `TauCeti.FiniteGroupClass 𝒞`,
`ProfiniteGrp.IsProC` coincides with `TauCeti.IsProC`. -/
theorem isProC_iff_tauCeti (𝒞 : TauCeti.FiniteGroupClass.{u}) (G : ProfiniteGrp.{u}) :
    IsProC (fun H : FiniteGrp.{u} ↦ 𝒞.mem H) G ↔ TauCeti.IsProC 𝒞 G := by
  simp only [isProC_iff, TauCeti.isProC_iff]
  exact forall_congr' fun N ↦ (TauCeti.FiniteGroupClass.memFinite_iff (C := 𝒞)).symm

/-- The trivial continuous homomorphism between two profinite groups. -/
def trivialHom (A B : ProfiniteGrp.{u}) : A ⟶ B :=
  ProfiniteGrp.ofHom ⟨1, continuous_const⟩

theorem trivialHom_def (A B : ProfiniteGrp.{u}) :
    trivialHom A B = ProfiniteGrp.ofHom ⟨1, continuous_const⟩ := rfl

@[simp, grind =]
theorem trivialHom_apply (A B : ProfiniteGrp.{u}) (a : A) : trivialHom A B a = 1 := rfl

@[simp]
theorem comp_trivialHom {A B D : ProfiniteGrp.{u}} (f : A ⟶ B) :
    f ≫ trivialHom B D = trivialHom A D := by
  ext x
  rfl

@[simp]
theorem trivialHom_comp {A B D : ProfiniteGrp.{u}} (g : B ⟶ D) :
    trivialHom A B ≫ g = trivialHom A D := by
  ext x
  exact map_one g.hom

/-- The kernel of a morphism of profinite groups as a closed subgroup. -/
def kerClosedSubgroup {G H : ProfiniteGrp.{u}} (f : G ⟶ H) : ClosedSubgroup G where
  toSubgroup := f.hom.toMonoidHom.ker
  isClosed' := isClosed_singleton.preimage f.hom.continuous_toFun

theorem kerClosedSubgroup_toSubgroup {G H : ProfiniteGrp.{u}} (f : G ⟶ H) :
    (kerClosedSubgroup f).toSubgroup = f.hom.toMonoidHom.ker := rfl

@[simp, grind =]
theorem mem_kerClosedSubgroup_iff {G H : ProfiniteGrp.{u}} (f : G ⟶ H) (x : G) :
    x ∈ kerClosedSubgroup f ↔ f x = 1 := Iff.rfl

/-- The kernel of a morphism of profinite groups viewed as an object of `ProfiniteGrp`. -/
def kerProfiniteGrp {G H : ProfiniteGrp.{u}} (f : G ⟶ H) : ProfiniteGrp.{u} :=
  ProfiniteGrp.ofClosedSubgroup (kerClosedSubgroup f)

theorem kerProfiniteGrp_def {G H : ProfiniteGrp.{u}} (f : G ⟶ H) :
    kerProfiniteGrp f = ProfiniteGrp.ofClosedSubgroup (kerClosedSubgroup f) := rfl

/-- The canonical continuous inclusion `kerProfiniteGrp f ⟶ G`. -/
def kerInclusion {G H : ProfiniteGrp.{u}} (f : G ⟶ H) : kerProfiniteGrp f ⟶ G :=
  ProfiniteGrp.ofHom (X := kerProfiniteGrp f) (Y := G)
    ⟨(kerClosedSubgroup f).toSubgroup.subtype, continuous_subtypeVal⟩

@[simp, grind =]
theorem kerInclusion_apply {G H : ProfiniteGrp.{u}} (f : G ⟶ H) (k : kerProfiniteGrp f) :
    kerInclusion f k = k.val := rfl

@[simp]
theorem kerInclusion_comp_self {G H : ProfiniteGrp.{u}} (f : G ⟶ H) :
    kerInclusion f ≫ f = trivialHom (kerProfiniteGrp f) H := by
  ext k
  exact k.property

section ProCClosure

variable {C : FiniteGrp.{u} → Prop}

/-- Any pro-`C` group implies that the trivial group `PUnit` lies in `C`. -/
theorem IsProC.punit (hC : IsExtensionClosedVariety C) {G : ProfiniteGrp.{u}} (hG : IsProC C G) :
    C (FiniteGrp.of PUnit.{u + 1}) :=
  hC.punit (hG ⊤)

/-- A continuous surjective image of a pro-`C` group is pro-`C`. -/
theorem IsProC.of_surjective (hC : IsExtensionClosedVariety C) {G H : ProfiniteGrp.{u}}
    (hG : IsProC C G) (f : G ⟶ H) (hf : Function.Surjective f) : IsProC C H := by
  intro U
  let V : OpenNormalSubgroup G :=
    OpenNormalSubgroup.comap U f.hom.toMonoidHom f.hom.continuous_toFun
  have hle : V.toSubgroup ≤ U.toSubgroup.comap f.hom.toMonoidHom := le_rfl
  exact hC.of_surjective (QuotientGroup.map V.toSubgroup U.toSubgroup f.hom.toMonoidHom hle)
    (QuotientGroup.map_surjective_of_surjective V.toSubgroup U.toSubgroup f.hom.toMonoidHom
      ((QuotientGroup.mk'_surjective U.toSubgroup).comp hf) hle) (hG V)

/-- `IsProC` is invariant under isomorphisms in `ProfiniteGrp`. -/
theorem isProC_congr (hC : IsExtensionClosedVariety C) {G H : ProfiniteGrp.{u}} (e : G ≅ H) :
    IsProC C G ↔ IsProC C H :=
  ⟨fun hG ↦ hG.of_surjective hC e.hom fun y ↦ ⟨e.inv y, hom_inv_apply e y⟩,
   fun hH ↦ hH.of_surjective hC e.inv fun x ↦ ⟨e.hom x, inv_hom_apply e x⟩⟩

/-- A finite group viewed as a discrete profinite group is pro-`C` if and only if it belongs to
`C`. -/
theorem isProC_ofFiniteGrp_iff (hC : IsExtensionClosedVariety C) (G : FiniteGrp.{u}) :
    IsProC C (ProfiniteGrp.ofFiniteGrp G) ↔ C G := by
  have : Finite (ProfiniteGrp.ofFiniteGrp G) := show Finite G from inferInstance
  constructor
  · intro hG
    have hbotOpen : IsOpen
        ((⊥ : Subgroup (ProfiniteGrp.ofFiniteGrp G)) : Set (ProfiniteGrp.ofFiniteGrp G)) :=
      isOpen_discrete _
    let botON : OpenNormalSubgroup (ProfiniteGrp.ofFiniteGrp G) :=
      { toSubgroup := ⊥
        isOpen' := hbotOpen }
    exact hC.of_mulEquiv (QuotientGroup.quotientBot (G := G)) (hG botON)
  · intro hG N
    exact hC.of_surjective (QuotientGroup.mk' N.toSubgroup)
      (QuotientGroup.mk'_surjective N.toSubgroup) hG

/-- Every closed subgroup of a pro-`C` group is pro-`C`. -/
theorem isProC_ofClosedSubgroup (hC : IsExtensionClosedVariety C)
    {G : ProfiniteGrp.{u}} (hG : IsProC C G) (K : ClosedSubgroup G) :
    IsProC C (ProfiniteGrp.ofClosedSubgroup K) := by
  intro M
  rcases isOpen_induced_iff.mp M.isOpen with ⟨U, hUopen, hUeq⟩
  have h1U : (1 : G) ∈ U := (Set.ext_iff.mp hUeq 1).mpr M.one_mem
  rcases ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUopen h1U with ⟨N, hNU⟩
  let f : (ProfiniteGrp.ofClosedSubgroup K) →* (G ⧸ N.toSubgroup) :=
    (QuotientGroup.mk' N.toSubgroup).comp K.toSubgroup.subtype
  have hle : f.ker ≤ M.toSubgroup := by
    intro k hk
    change QuotientGroup.mk (s := N.toSubgroup) k.val = 1 at hk
    rw [QuotientGroup.eq_one_iff] at hk
    exact (Set.ext_iff.mp hUeq k).mp (hNU hk)
  exact hC.quotient_of_ker_le M.toSubgroup f hle (hG N)

/-- The kernel of any morphism out of a pro-`C` group is pro-`C`. -/
theorem isProC_kerProfiniteGrp (hC : IsExtensionClosedVariety C)
    {G H : ProfiniteGrp.{u}} (hG : IsProC C G) (f : G ⟶ H) :
    IsProC C (kerProfiniteGrp f) :=
  isProC_ofClosedSubgroup hC hG (kerClosedSubgroup f)

/-- **Extension closure of pro-`C` groups** (Ribes–Zalesskii, Proposition 2.2.1): if `f : E ⟶ Q`
is a surjective morphism of profinite groups whose kernel and quotient are both pro-`C`, then `E`
is pro-`C`. -/
theorem isProC_of_surjective_of_isProC_ker (hC : IsExtensionClosedVariety C)
    {E Q : ProfiniteGrp.{u}} (f : E ⟶ Q) (hf : Function.Surjective f)
    (hK : IsProC C (kerProfiniteGrp f)) (hQ : IsProC C Q) : IsProC C E := by
  intro U
  let K : Subgroup E := (kerClosedSubgroup f).toSubgroup
  let V : Subgroup Q := U.toSubgroup.map f.hom.toMonoidHom
  have hVnorm : V.Normal := U.isNormal'.map f.hom.toMonoidHom hf
  have hVopen : IsOpen (V : Set Q) := by
    rw [← isClosed_compl_iff]
    let KU : Subgroup E := K ⊔ U.toSubgroup
    have hKUopen : IsOpen (KU : Set E) :=
      Subgroup.isOpen_mono le_sup_right U.toOpenSubgroup.isOpen
    have hpre : (V : Set Q)ᶜ = f '' (KU : Set E)ᶜ := by
      ext q
      constructor
      · intro hq
        obtain ⟨e, rfl⟩ := hf q
        refine ⟨e, fun he ↦ hq ?_, rfl⟩
        have hmul : (KU : Set E) = (K : Set E) * (U.toSubgroup : Set E) := by
          simpa [KU] using Subgroup.mul_normal K U.toSubgroup
        rw [hmul, Set.mem_mul] at he
        rcases he with ⟨k, hk, u, hu, rfl⟩
        refine ⟨u, hu, ?_⟩
        symm
        change f (k * u) = f u
        rw [map_mul, (mem_kerClosedSubgroup_iff f k).mp hk, one_mul]
      · rintro ⟨e, he, rfl⟩ ⟨u, hu, hfu⟩
        apply he
        change f u = f e at hfu
        have hker : e * u⁻¹ ∈ K := by
          change f (e * u⁻¹) = 1
          rw [map_mul, map_inv, hfu, mul_inv_cancel]
        have hprod : e = (e * u⁻¹) * u := by group
        rw [hprod]
        exact KU.mul_mem ((le_sup_left : K ≤ KU) hker) ((le_sup_right : U.toSubgroup ≤ KU) hu)
    rw [hpre]
    exact hKUopen.isClosed_compl.isCompact.image f.hom.continuous_toFun |>.isClosed
  let V_on : OpenNormalSubgroup Q :=
    { toSubgroup := V
      isOpen' := hVopen
      isNormal' := hVnorm }
  have hle : U.toSubgroup ≤ V_on.toSubgroup.comap f.hom.toMonoidHom :=
    Subgroup.le_comap_map f.hom.toMonoidHom U.toSubgroup
  let q : (E ⧸ U.toSubgroup) →* (Q ⧸ V_on.toSubgroup) :=
    QuotientGroup.map U.toSubgroup V_on.toSubgroup f.hom.toMonoidHom hle
  have hqsurj : Function.Surjective q :=
    QuotientGroup.map_surjective_of_surjective U.toSubgroup V_on.toSubgroup f.hom.toMonoidHom
      ((QuotientGroup.mk'_surjective V_on.toSubgroup).comp hf) hle
  have : Finite (Q ⧸ V_on.toSubgroup) := Finite.of_surjective q hqsurj
  let UK : OpenNormalSubgroup (kerProfiniteGrp f) :=
    OpenNormalSubgroup.comap U (kerInclusion f).hom.toMonoidHom
      (kerInclusion f).hom.continuous_toFun
  let g : kerProfiniteGrp f →* q.ker :=
    ((QuotientGroup.mk' U.toSubgroup).comp (kerInclusion f).hom.toMonoidHom).codRestrict q.ker
      fun k ↦ by
        rw [MonoidHom.mem_ker]
        simp only [q, MonoidHom.comp_apply, QuotientGroup.map_mk']
        have hk : f k.val = 1 := k.property
        change QuotientGroup.mk (s := V_on.toSubgroup) (f k.val) = 1
        rw [hk]
        rfl
  have hgsurj : Function.Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup z
    rw [MonoidHom.mem_ker] at hz
    simp only [q, QuotientGroup.map_mk'] at hz
    change QuotientGroup.mk (s := V_on.toSubgroup) (f e) = 1 at hz
    rw [QuotientGroup.eq_one_iff] at hz
    rcases hz with ⟨u, hu, hfu⟩
    change f u = f e at hfu
    refine ⟨⟨e * u⁻¹, by
      change f (e * u⁻¹) = 1
      rw [map_mul, map_inv, hfu, mul_inv_cancel]⟩, Subtype.ext ?_⟩
    change QuotientGroup.mk (s := U.toSubgroup) (e * u⁻¹) = QuotientGroup.mk e
    rw [QuotientGroup.eq]
    have hinv : (e * u⁻¹)⁻¹ * e = u := by group
    rw [hinv]
    exact hu
  have hgker : UK.toSubgroup ≤ g.ker := by
    intro k hk
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    simp only [g, MonoidHom.codRestrict_apply, MonoidHom.comp_apply, Subgroup.coe_one]
    exact (QuotientGroup.eq_one_iff k.val).mpr hk
  have hqkerC : C (FiniteGrp.of q.ker) :=
    hC.of_surjective (QuotientGroup.lift UK.toSubgroup g hgker)
      (QuotientGroup.lift_surjective_of_surjective UK.toSubgroup g hgsurj hgker) (hK UK)
  exact hC.of_surjective_ker q hqsurj hqkerC (hQ V_on)

/-- Arbitrary Cartesian products of pro-`C` groups are pro-`C`. -/
theorem isProC_pi (hC : IsExtensionClosedVariety C) {ι : Type u}
    (β : ι → ProfiniteGrp.{u}) (h1 : C (FiniteGrp.of PUnit.{u + 1}))
    (hβ : ∀ i, IsProC C (β i)) : IsProC C (ProfiniteGrp.pi β) := by
  intro M
  let MS : Set (∀ i, β i) := (M.toSubgroup : Set (ProfiniteGrp.pi β))
  have hMopen : IsOpen MS := M.isOpen
  rw [isOpen_pi_iff] at hMopen
  rcases hMopen 1 M.one_mem with ⟨I, u, hu, huM⟩
  have hN : ∀ i : I, ∃ N : OpenNormalSubgroup (β i.val), (N : Set (β i.val)) ⊆ u i.val :=
    fun i ↦ ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (hu i.val i.property).1 (hu i.val i.property).2
  choose N hNU using hN
  let f : (ProfiniteGrp.pi β) →* (∀ i : I, β i.val ⧸ (N i).toSubgroup) :=
    { toFun := fun x i ↦ QuotientGroup.mk (x i.val)
      map_one' := funext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ funext fun _ ↦ rfl }
  have hle : f.ker ≤ M.toSubgroup := by
    intro x hx
    apply huM
    intro i hi
    have hq : QuotientGroup.mk (s := (N ⟨i, hi⟩).toSubgroup) (x i) = 1 := congrFun hx ⟨i, hi⟩
    exact hNU ⟨i, hi⟩ ((QuotientGroup.eq_one_iff (x i)).mp hq)
  exact hC.quotient_of_ker_le M.toSubgroup f hle (hC.pi h1 fun i ↦ hβ i.val (N i))

/-- Binary Cartesian products of pro-`C` groups are pro-`C`. -/
theorem isProC_prod (hC : IsExtensionClosedVariety C) {G H : ProfiniteGrp.{u}}
    (hG : IsProC C G) (hH : IsProC C H) :
    IsProC C (ProfiniteGrp.of (G × H)) := by
  let sndHom : ProfiniteGrp.of (G × H) ⟶ H :=
    ProfiniteGrp.ofHom ⟨MonoidHom.snd G H, continuous_snd⟩
  have hkerIso : G ≅ kerProfiniteGrp sndHom :=
    ContinuousMulEquiv.toProfiniteGrpIso
      { toFun := fun g ↦ ⟨(g, 1), rfl⟩
        invFun := fun k ↦ k.val.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, h⟩, hh⟩ ↦ by
          change h = 1 at hh
          subst hh
          rfl
        map_mul' := fun g₁ g₂ ↦ by
          apply Subtype.ext
          change (g₁ * g₂, (1 : H)) = (g₁ * g₂, 1 * 1)
          simp only [mul_one]
        continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
        continuous_invFun := continuous_fst.comp continuous_subtypeVal }
  exact isProC_of_surjective_of_isProC_ker hC sndHom Prod.snd_surjective
    ((isProC_congr hC hkerIso).mp hG) hH

end ProCClosure

/-! ### 4. Profinite Regular Wreath Products -/

section Wreath

/-- The profinite regular wreath product `H ≀ᵣ A = (A → H) ⋊ A` of a profinite group `H` with a
discrete (hence finite) profinite group `A`. -/
def wreath (H A : ProfiniteGrp.{u}) [DiscreteTopology A] : ProfiniteGrp.{u} :=
  ProfiniteGrp.of (H ≀ᵣ A)

theorem wreath_def (H A : ProfiniteGrp.{u}) [DiscreteTopology A] :
    wreath H A = ProfiniteGrp.of (H ≀ᵣ A) := rfl

/-- The canonical continuous projection `wreath H A ⟶ A`. -/
def wreathRightHom (H A : ProfiniteGrp.{u}) [DiscreteTopology A] : wreath H A ⟶ A :=
  ProfiniteGrp.ofHom (X := H ≀ᵣ A) (Y := A)
    ⟨RegularWreathProduct.rightHom, RegularWreathProduct.continuous_right⟩

@[simp, grind =]
theorem wreathRightHom_apply (H A : ProfiniteGrp.{u}) [DiscreteTopology A] (x : wreath H A) :
    wreathRightHom H A x = x.right := rfl

/-- The canonical continuous section `A ⟶ wreath H A` sending `a ↦ ⟨1, a⟩`. -/
def wreathInl (H A : ProfiniteGrp.{u}) [DiscreteTopology A] : A ⟶ wreath H A :=
  ProfiniteGrp.ofHom (X := A) (Y := H ≀ᵣ A)
    ⟨RegularWreathProduct.inl, continuous_of_discreteTopology⟩

@[simp, grind =]
theorem wreathInl_apply (H A : ProfiniteGrp.{u}) [DiscreteTopology A] (a : A) :
    wreathInl H A a = RegularWreathProduct.inl a := rfl

@[simp]
theorem wreathInl_comp_wreathRightHom (H A : ProfiniteGrp.{u}) [DiscreteTopology A] :
    wreathInl H A ≫ wreathRightHom H A = 𝟙 A := by
  ext a
  rfl

/-- The canonical projection `wreathRightHom H A : wreath H A ⟶ A` is surjective. -/
theorem wreathRightHom_surjective (H A : ProfiniteGrp.{u}) [DiscreteTopology A] :
    Function.Surjective (wreathRightHom H A) :=
  fun a ↦ ⟨wreathInl H A a, rfl⟩

/-- Canonical profinite group isomorphism `kerProfiniteGrp (wreathRightHom H A) ≅ ∏ _ : A, H`
identifying the kernel of the top projection `wreath H A ⟶ A` with the base product `A → H`. -/
def kerWreathRightHomIso (H A : ProfiniteGrp.{u}) [DiscreteTopology A] :
    kerProfiniteGrp (wreathRightHom H A) ≅ ProfiniteGrp.pi (fun _ : A ↦ H) :=
  ContinuousMulEquiv.toProfiniteGrpIso
    { toFun := fun k ↦ k.val.left
      invFun := fun f ↦ ⟨⟨f, 1⟩, rfl⟩
      left_inv := fun ⟨⟨_, a⟩, ha⟩ ↦ by
        change a = 1 at ha
        subst ha
        rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun ⟨⟨f₁, a₁⟩, ha₁⟩ ⟨⟨f₂, _⟩, _⟩ ↦ by
        change a₁ = 1 at ha₁
        subst ha₁
        funext a
        change f₁ a * f₂ ((1 : A)⁻¹ * a) = f₁ a * f₂ a
        rw [inv_one, one_mul]
      continuous_toFun := RegularWreathProduct.continuous_left.comp continuous_subtypeVal
      continuous_invFun :=
        (RegularWreathProduct.continuous_mk continuous_id continuous_const).subtype_mk _ }

@[simp, grind =]
theorem kerWreathRightHomIso_hom_apply (H A : ProfiniteGrp.{u}) [DiscreteTopology A]
    (k : kerProfiniteGrp (wreathRightHom H A)) (a : A) :
    (kerWreathRightHomIso H A).hom k a = k.val.left a := rfl

@[simp, grind =]
theorem kerWreathRightHomIso_inv_apply (H A : ProfiniteGrp.{u}) [DiscreteTopology A]
    (f : ProfiniteGrp.pi (fun _ : A ↦ H)) :
    ((kerWreathRightHomIso H A).inv f).val = ⟨f, 1⟩ := rfl

/-- Functorial profinite morphism `wreath H₁ A ⟶ wreath H₂ A` induced by `ψ : H₁ ⟶ H₂`. -/
def wreathMapLeft {H₁ H₂ : ProfiniteGrp.{u}} (A : ProfiniteGrp.{u}) [DiscreteTopology A]
    (ψ : H₁ ⟶ H₂) : wreath H₁ A ⟶ wreath H₂ A :=
  ProfiniteGrp.ofHom (X := H₁ ≀ᵣ A) (Y := H₂ ≀ᵣ A)
    ⟨RegularWreathProduct.mapLeft ψ.hom.toMonoidHom,
      RegularWreathProduct.continuous_mapLeft ψ.hom.continuous⟩

theorem wreathMapLeft_def {H₁ H₂ : ProfiniteGrp.{u}} (A : ProfiniteGrp.{u}) [DiscreteTopology A]
    (ψ : H₁ ⟶ H₂) :
    wreathMapLeft A ψ = ProfiniteGrp.ofHom (X := H₁ ≀ᵣ A) (Y := H₂ ≀ᵣ A)
      ⟨RegularWreathProduct.mapLeft ψ.hom.toMonoidHom,
        RegularWreathProduct.continuous_mapLeft ψ.hom.continuous⟩ := rfl

@[simp, grind =]
theorem wreathMapLeft_apply {H₁ H₂ : ProfiniteGrp.{u}} (A : ProfiniteGrp.{u}) [DiscreteTopology A]
    (ψ : H₁ ⟶ H₂) (x : wreath H₁ A) :
    wreathMapLeft A ψ x = ⟨fun a ↦ ψ (x.left a), x.right⟩ := rfl

theorem wreathMapLeft_left {H₁ H₂ : ProfiniteGrp.{u}} (A : ProfiniteGrp.{u}) [DiscreteTopology A]
    (ψ : H₁ ⟶ H₂) (x : wreath H₁ A) (a : A) :
    (wreathMapLeft A ψ x).left a = ψ (x.left a) := rfl

theorem wreathMapLeft_right {H₁ H₂ : ProfiniteGrp.{u}} (A : ProfiniteGrp.{u}) [DiscreteTopology A]
    (ψ : H₁ ⟶ H₂) (x : wreath H₁ A) :
    (wreathMapLeft A ψ x).right = x.right := rfl

/-- If `A` is a finite group in an extension-closed variety `C` and `H` is a pro-`C` group, then
the profinite regular wreath product `wreath H A` is a pro-`C` group. -/
theorem isProC_wreath {C : FiniteGrp.{u} → Prop} (hC : IsExtensionClosedVariety C)
    (H A : ProfiniteGrp.{u}) [Finite A]
    (hA : C (FiniteGrp.of A)) (hH : IsProC C H) :
    IsProC C (wreath H A) := by
  intro M
  let MS : Set (H ≀ᵣ A) := (M.toSubgroup : Set (wreath H A))
  have hMopen : IsOpen ((RegularWreathProduct.equivProd H A).symm ⁻¹' MS) :=
    (RegularWreathProduct.homeomorphProd H A).symm.isOpen_preimage.mpr M.isOpen
  have h1mem : ((1 : A → H), (1 : A)) ∈
      (RegularWreathProduct.equivProd H A).symm ⁻¹' MS := M.one_mem
  rw [isOpen_prod_iff] at hMopen
  rcases hMopen _ _ h1mem with ⟨V, W, hVopen, _, h1V, h1W, hVW⟩
  rw [isOpen_pi_iff] at hVopen
  rcases hVopen _ h1V with ⟨I, u, huOpen, huV⟩
  let U : Set H := ⋂ a ∈ I, u a
  have hUopen : IsOpen U := isOpen_biInter_finset fun a ha ↦ (huOpen a ha).1
  have h1U : (1 : H) ∈ U := Set.mem_iInter₂.mpr fun a ha ↦ (huOpen a ha).2
  rcases ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUopen h1U with ⟨N, hNU⟩
  let πN : (H ≀ᵣ A) →* ((H ⧸ N.toSubgroup) ≀ᵣ A) :=
    RegularWreathProduct.mapLeft (QuotientGroup.mk' N.toSubgroup)
  have hle : πN.ker ≤ M.toSubgroup := by
    intro x hx
    have hxright : x.right = 1 := congrArg RegularWreathProduct.right hx
    have hxleft : ∀ a : A, x.left a ∈ (N : Set H) := fun a ↦
      (QuotientGroup.eq_one_iff (x.left a)).mp (congrFun (congrArg RegularWreathProduct.left hx) a)
    have hleftV : x.left ∈ V := huV fun a ha ↦ Set.mem_iInter₂.mp (hNU (hxleft a)) a ha
    have hxmem : (x.left, x.right) ∈ V ×ˢ W := ⟨hleftV, hxright ▸ h1W⟩
    exact hVW hxmem
  exact hC.quotient_of_ker_le M.toSubgroup πN hle (hC.regularWreathProduct hA (hH N))

end Wreath

end ProfiniteGrp
