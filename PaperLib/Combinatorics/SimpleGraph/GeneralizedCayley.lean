module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.FixedSubgroup

/-!
# Generalized Cayley Graphs

This module develops generalized Cayley graphs `SimpleGraph.genCayley` and their admissible
connection sets (`MulAut.IsGenCayleySubset`) over arbitrary groups:

1. **Automorphism subsets**: obstruction set `MulAut.omegaSet` ($\omega_\alpha(G)$), anti-fixed
   set `MulAut.antiFixedSet` ($K_\alpha(G)$), involutive generator set
   `MulAut.genCayleyInvolutiveSet` ($\Omega_\alpha(G)$), and non-involutive set
   `MulAut.genCayleyNonInvolutiveSet` ($\mho_\alpha(G)$).
2. **Admissible connection sets (`MulAut.IsGenCayleySubset`)**: subsets disjoint from `omegaSet α`
   satisfying `α '' s = s⁻¹`, singleton/pair characterizations, Boolean closure, fixed-subgroup
   conjugation invariance, and product/axis constructions.
3. **Generalized Cayley graphs (`SimpleGraph.genCayley`)**: specialization to `mulCayley` at
   `α = 1`, one-sided adjacency for involutive `α`, automorphism transport `genCayleyAutIso`,
   fixed-subgroup translations `genCayleyMulLeftIso`, `genCayleyMulRightIso`, and
   `genCayleyCommMulRightIso`, 1-factors from `Ω_α(G)`, and `s.ncard`-regularity.
4. **Walk parity, connectivity, and bipartiteness**: even/odd walk criteria, reachability,
   connectedness, `(Subgroup.closure (s⁻¹ * s)).index ∣ 2`, and bipartiteness characterization.
5. **Witnesses and sharpness counterexamples**: inversion on `Multiplicative (ZMod 4)`,
   inner conjugation on `DihedralGroup 4`, order-4 automorphism sharpness, and a connected
   `3`-regular non-vertex-transitive generalized Cayley graph on `Multiplicative (ZMod 4 × ZMod 2)`.

## Main declarations

* `MulAut.omegaSet`, `MulAut.antiFixedSet`, `MulAut.genCayleyInvolutiveSet`,
  `MulAut.genCayleyNonInvolutiveSet`, `MulAut.IsGenCayleySubset`.
* `MulAut.isGenCayleySubset_singleton_iff`, `MulAut.isGenCayleySubset_pair`,
  `MulAut.isGenCayleySubset_mulEquivInv_iff`, `MulAut.IsGenCayleySubset.prod`,
  `MulAut.IsGenCayleySubset.prod_union_axes`.
* `SimpleGraph.genCayley`, `SimpleGraph.genCayley_one_eq_mulCayley`,
  `SimpleGraph.genCayley_adj_of_isGenCayleySubset`, `SimpleGraph.genCayleyAutIso`,
  `SimpleGraph.genCayleyAlphaIso`, `SimpleGraph.genCayleyMulLeftIso`,
  `SimpleGraph.genCayleyMulRightIso`, `SimpleGraph.genCayleyCommMulRightIso`.
* `SimpleGraph.genCayley_singleton_adj_iff`, `SimpleGraph.genCayleyNeighborSetEquiv`,
  `SimpleGraph.degree_genCayley_eq_ncard`, `SimpleGraph.isRegularOfDegree_genCayley_ncard`.
* `SimpleGraph.exists_even_walk_genCayley_iff`, `SimpleGraph.exists_odd_walk_genCayley_iff`,
  `SimpleGraph.reachable_genCayley_iff`, `SimpleGraph.connected_genCayley_iff`,
  `SimpleGraph.index_closure_inv_mul_dvd_two_of_connected`,
  `SimpleGraph.Connected.isBipartite_genCayley_iff_notMem`.
* `SimpleGraph.isGenCayleySubset_zmodFour_inv_witness`,
  `SimpleGraph.not_isRegularOfDegree_zmodFour_omega_witness`,
  `SimpleGraph.dihedralFour_disconnected_genCayley_witness`,
  `SimpleGraph.dihedralFour_nonInvolutive_sharpness_witness`,
  `SimpleGraph.zmodFourProdTwo_nonVertexTransitive_witness`.

## References

* Liao Qianfen, Liu Weijun, *Generalized Cayley graphs and perfect code*, arXiv:2401.11180
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Pointwise

namespace MulAut

/-! ### 1. Omega Sets, Anti-Fixed Sets, and Generalized Cayley Subsets -/

section Subsets

variable {G : Type*} [Group G]

/-- Characterization of an involutive group automorphism `α ^ 2 = 1`. -/
theorem sq_eq_one_iff_forall {α : MulAut G} :
    α ^ 2 = 1 ↔ ∀ x : G, α (α x) = x := by
  rw [sq, DFunLike.ext_iff]
  simp

/-- Applying an involutive automorphism `α` (`α ^ 2 = 1`) twice returns the input element. -/
theorem apply_apply_of_sq_eq_one {α : MulAut G} (hα : α ^ 2 = 1) (x : G) :
    α (α x) = x :=
  sq_eq_one_iff_forall.mp hα x

/-- For an involutive automorphism `α ^ 2 = 1`, `α` equals its own inverse. -/
theorem inv_eq_self_of_sq_eq_one {α : MulAut G} (hα : α ^ 2 = 1) : α⁻¹ = α :=
  inv_eq_iff_mul_eq_one.mpr (by rwa [← sq])

/-- The omega set `ω_α(G) = {(α g)⁻¹ * g | g : G}` associated with `α : MulAut G`. -/
def omegaSet (α : MulAut G) : Set G :=
  {x | ∃ g : G, (α g)⁻¹ * g = x}

/-- Definitional unfolding of `MulAut.omegaSet`. -/
theorem omegaSet_def (α : MulAut G) :
    omegaSet α = {x | ∃ g : G, (α g)⁻¹ * g = x} :=
  rfl

@[simp, grind =]
theorem mem_omegaSet_iff {α : MulAut G} {x : G} :
    x ∈ omegaSet α ↔ ∃ g : G, (α g)⁻¹ * g = x :=
  Iff.rfl

/-- Alternative form of membership in `MulAut.omegaSet` using `α (g⁻¹) * g`. -/
theorem mem_omegaSet_iff_map_inv {α : MulAut G} {x : G} :
    x ∈ omegaSet α ↔ ∃ g : G, α (g⁻¹) * g = x := by
  simp only [mem_omegaSet_iff, map_inv]

/-- The identity element always belongs to `MulAut.omegaSet α`. -/
theorem one_mem_omegaSet (α : MulAut G) : (1 : G) ∈ omegaSet α :=
  ⟨1, by simp⟩

/-- The omega set of the identity automorphism `1` is `{1}`. -/
@[simp]
theorem omegaSet_one : omegaSet (1 : MulAut G) = {1} := by
  ext x
  simp [eq_comm]

/-- On a commutative group, the omega set of inversion `MulEquiv.inv A` is the set of squares. -/
theorem omegaSet_mulEquivInv {A : Type*} [CommGroup A] :
    omegaSet (MulEquiv.inv A : MulAut A) = {x : A | ∃ g : A, g ^ 2 = x} := by
  ext x
  simp only [mem_omegaSet_iff, Set.mem_ofPred_eq]
  exact exists_congr fun g ↦ by change (g⁻¹)⁻¹ * g = x ↔ g ^ 2 = x; rw [inv_inv, sq]

/-- Membership in the omega set of `MulEquiv.inv A` characterizes squares in `A`. -/
theorem mem_omegaSet_mulEquivInv_iff {A : Type*} [CommGroup A] {x : A} :
    x ∈ omegaSet (MulEquiv.inv A : MulAut A) ↔ ∃ g : A, g ^ 2 = x := by
  rw [omegaSet_mulEquivInv, Set.mem_ofPred_eq]

/-- When `α ^ 2 = 1`, `MulAut.omegaSet α` is closed under inversion. -/
theorem omegaSet_inv_of_sq_eq_one {α : MulAut G} (hα : α ^ 2 = 1) :
    (omegaSet α)⁻¹ = omegaSet α := by
  ext x
  rw [Set.mem_inv, mem_omegaSet_iff, mem_omegaSet_iff]
  constructor <;> rintro ⟨g, hg⟩ <;> refine ⟨α g, ?_⟩
  · calc
      (α (α g))⁻¹ * α g = g⁻¹ * α g := by rw [apply_apply_of_sq_eq_one hα]
      _ = ((α g)⁻¹ * g)⁻¹ := by rw [mul_inv_rev, inv_inv]
      _ = x := by rw [hg, inv_inv]
  · calc
      (α (α g))⁻¹ * α g = g⁻¹ * α g := by rw [apply_apply_of_sq_eq_one hα]
      _ = ((α g)⁻¹ * g)⁻¹ := by rw [mul_inv_rev, inv_inv]
      _ = x⁻¹ := by rw [hg]

/-- When `α ^ 2 = 1`, `x⁻¹ ∈ MulAut.omegaSet α ↔ x ∈ MulAut.omegaSet α`. -/
theorem inv_mem_omegaSet_iff_of_sq_eq_one {α : MulAut G} (hα : α ^ 2 = 1) {x : G} :
    x⁻¹ ∈ omegaSet α ↔ x ∈ omegaSet α := by
  rw [← Set.mem_inv, omegaSet_inv_of_sq_eq_one hα]

/-- When `α ^ 2 = 1`, `α` maps `MulAut.omegaSet α` onto itself. -/
theorem image_omegaSet_of_sq_eq_one {α : MulAut G} (hα : α ^ 2 = 1) :
    (α : G → G) '' omegaSet α = omegaSet α := by
  ext x
  rw [Set.mem_image]
  constructor
  · rintro ⟨y, ⟨g, rfl⟩, rfl⟩
    exact ⟨α g, by rw [map_mul, map_inv, apply_apply_of_sq_eq_one hα]⟩
  · rintro ⟨g, rfl⟩
    refine ⟨α ((α g)⁻¹ * g), ⟨α g, ?_⟩, apply_apply_of_sq_eq_one hα _⟩
    rw [map_mul, map_inv, apply_apply_of_sq_eq_one hα]

/-- When `α ^ 2 = 1`, `α x ∈ MulAut.omegaSet α ↔ x ∈ MulAut.omegaSet α`. -/
theorem apply_mem_omegaSet_iff_of_sq_eq_one {α : MulAut G} (hα : α ^ 2 = 1) {x : G} :
    α x ∈ omegaSet α ↔ x ∈ omegaSet α := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ (image_omegaSet_of_sq_eq_one hα).subset ⟨x, hx, rfl⟩⟩
  have h := (image_omegaSet_of_sq_eq_one hα).subset ⟨α x, hx, rfl⟩
  rwa [apply_apply_of_sq_eq_one hα] at h

/-- Transport of `MulAut.omegaSet` under conjugation of `α` by `β : MulAut G`. -/
theorem image_omegaSet_conj (α β : MulAut G) :
    (β : G → G) '' omegaSet α = omegaSet (β * α * β⁻¹) := by
  ext x
  rw [Set.mem_image]
  constructor
  · rintro ⟨y, ⟨g, rfl⟩, rfl⟩
    exact ⟨β g, by simp only [mul_apply, inv_apply, MulEquiv.symm_apply_apply, map_mul, map_inv]⟩
  · rintro ⟨h, hh⟩
    refine ⟨(α (β⁻¹ h))⁻¹ * β⁻¹ h, ⟨β⁻¹ h, rfl⟩, ?_⟩
    rw [map_mul, map_inv, ← hh]
    simp only [mul_apply, inv_apply, MulEquiv.apply_symm_apply]

/-- Conjugating `α` by `MulAut.conj g` preserves `α` whenever `g ∈ TauCeti.fixedSubgroup α`. -/
theorem conj_mul_self_mul_conj_inv_of_mem_fixedSubgroup {α : MulAut G} {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    MulAut.conj g * α * (MulAut.conj g)⁻¹ = α := by
  have hαg : α g = g := hg
  ext x
  simp only [mul_apply, conj_apply, inv_apply, conj_symm_apply, map_mul, map_inv, hαg, mul_assoc]
  simp [inv_mul_cancel_left]

/-- Conjugation by an element fixed by `α` maps `MulAut.omegaSet α` onto itself. -/
theorem image_conj_omegaSet_of_mem_fixedSubgroup {α : MulAut G} {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    (MulAut.conj g : G → G) '' omegaSet α = omegaSet α := by
  rw [image_omegaSet_conj, conj_mul_self_mul_conj_inv_of_mem_fixedSubgroup hg]

/-- Conjugation by an element fixed by `α` preserves membership in `MulAut.omegaSet α`. -/
theorem conj_mem_omegaSet_iff_of_mem_fixedSubgroup {α : MulAut G} {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) {x : G} :
    g⁻¹ * x * g ∈ omegaSet α ↔ x ∈ omegaSet α := by
  have hmem := image_conj_omegaSet_of_mem_fixedSubgroup
    ((TauCeti.fixedSubgroup (α : G →* G)).inv_mem hg)
  have hset : (MulAut.conj g⁻¹ : G → G) x = g⁻¹ * x * g := by simp
  rw [← hset]
  constructor
  · intro hx
    rw [← hmem] at hx
    rcases hx with ⟨y, hy, hyx⟩
    exact (MulAut.conj g⁻¹).injective hyx ▸ hy
  · intro hx
    rw [← hmem]
    exact ⟨x, hx, rfl⟩

/-- The omega set of `α₁.prodCongr α₂` equals `omegaSet α₁ ×ˢ omegaSet α₂`. -/
theorem omegaSet_prodCongr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (α₁ : MulAut G₁) (α₂ : MulAut G₂) :
    omegaSet (α₁.prodCongr α₂) = omegaSet α₁ ×ˢ omegaSet α₂ := by
  ext ⟨x₁, x₂⟩
  simp only [mem_omegaSet_iff, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨g₁, g₂, hg⟩
    change ((α₁ g₁)⁻¹ * g₁, (α₂ g₂)⁻¹ * g₂) = (x₁, x₂) at hg
    rw [Prod.mk.injEq] at hg; exact ⟨⟨g₁, hg.1⟩, ⟨g₂, hg.2⟩⟩
  · rintro ⟨⟨g₁, h₁⟩, ⟨g₂, h₂⟩⟩; exact ⟨g₁, g₂, Prod.ext h₁ h₂⟩

/-- The anti-fixed set `K_α(G) = {g : G | α g = g⁻¹}` of a group automorphism `α : MulAut G`. -/
def antiFixedSet (α : MulAut G) : Set G := {g | α g = g⁻¹}

/-- Definitional unfolding of `MulAut.antiFixedSet`. -/
theorem antiFixedSet_def (α : MulAut G) : antiFixedSet α = {g | α g = g⁻¹} := rfl

@[simp, grind =]
theorem mem_antiFixedSet_iff {α : MulAut G} {g : G} : g ∈ antiFixedSet α ↔ α g = g⁻¹ := Iff.rfl

/-- The identity element always lies in `MulAut.antiFixedSet α`. -/
theorem one_mem_antiFixedSet (α : MulAut G) : (1 : G) ∈ antiFixedSet α := by simp

/-- `MulAut.antiFixedSet α` is closed under inversion. -/
theorem antiFixedSet_inv (α : MulAut G) : (antiFixedSet α)⁻¹ = antiFixedSet α := by
  ext g; rw [Set.mem_inv, mem_antiFixedSet_iff, mem_antiFixedSet_iff, map_inv, inv_inv]
  exact ⟨fun h ↦ by rw [← inv_inv (α g), h], fun h ↦ by rw [h, inv_inv]⟩

/-- The anti-fixed set of the identity automorphism `1` consists of involutions `g = g⁻¹`. -/
theorem antiFixedSet_one : antiFixedSet (1 : MulAut G) = {g : G | g = g⁻¹} := rfl

/-- On a commutative group, every element is anti-fixed by inversion `MulEquiv.inv A`. -/
@[simp]
theorem antiFixedSet_mulEquivInv {A : Type*} [CommGroup A] :
    antiFixedSet (MulEquiv.inv A : MulAut A) = Set.univ := by
  ext g; simp [MulEquiv.inv_apply]

/-- Transport of `MulAut.antiFixedSet` under conjugation of `α` by `β : MulAut G`. -/
theorem image_antiFixedSet_conj (α β : MulAut G) :
    (β : G → G) '' antiFixedSet α = antiFixedSet (β * α * β⁻¹) := by
  ext x; rw [Set.mem_image]; constructor
  · rintro ⟨g, hg, rfl⟩
    simp only [mem_antiFixedSet_iff, mul_apply, inv_apply, MulEquiv.symm_apply_apply]
    rw [mem_antiFixedSet_iff.mp hg, map_inv]
  · intro hx; refine ⟨β⁻¹ x, ?_, MulEquiv.apply_symm_apply β x⟩
    apply β.injective
    calc
      β (α (β⁻¹ x)) = (β * α * β⁻¹) x := by simp [mul_apply, inv_apply]
      _ = x⁻¹ := hx
      _ = β (β⁻¹ x)⁻¹ := by rw [map_inv, inv_apply, MulEquiv.apply_symm_apply]

/-- The anti-fixed set of `α₁.prodCongr α₂` equals `antiFixedSet α₁ ×ˢ antiFixedSet α₂`. -/
theorem antiFixedSet_prodCongr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (α₁ : MulAut G₁) (α₂ : MulAut G₂) :
    antiFixedSet (α₁.prodCongr α₂) = antiFixedSet α₁ ×ˢ antiFixedSet α₂ := by
  ext ⟨g₁, g₂⟩
  change (α₁ g₁, α₂ g₂) = (g₁⁻¹, g₂⁻¹) ↔ α₁ g₁ = g₁⁻¹ ∧ α₂ g₂ = g₂⁻¹
  rw [Prod.mk.injEq]

/-- The involutive generalized Cayley generator set `Ω_α(G) = K_α(G) \ ω_α(G)`. -/
def genCayleyInvolutiveSet (α : MulAut G) : Set G := antiFixedSet α \ omegaSet α

/-- Definitional unfolding of `MulAut.genCayleyInvolutiveSet`. -/
theorem genCayleyInvolutiveSet_def (α : MulAut G) :
    genCayleyInvolutiveSet α = antiFixedSet α \ omegaSet α := rfl

@[simp, grind =]
theorem mem_genCayleyInvolutiveSet_iff {α : MulAut G} {g : G} :
    g ∈ genCayleyInvolutiveSet α ↔ α g = g⁻¹ ∧ g ∉ omegaSet α := Iff.rfl

/-- The identity `1` never belongs to `MulAut.genCayleyInvolutiveSet α`. -/
theorem one_notMem_genCayleyInvolutiveSet (α : MulAut G) : (1 : G) ∉ genCayleyInvolutiveSet α :=
  fun h ↦ h.2 (one_mem_omegaSet α)

/-- When `α ^ 2 = 1`, `MulAut.genCayleyInvolutiveSet α` is closed under inversion. -/
theorem genCayleyInvolutiveSet_inv_of_sq_eq_one {α : MulAut G} (hα : α ^ 2 = 1) :
    (genCayleyInvolutiveSet α)⁻¹ = genCayleyInvolutiveSet α := by
  ext x; simp only [Set.mem_inv, Set.mem_sdiff, genCayleyInvolutiveSet_def]
  rw [← Set.mem_inv (s := antiFixedSet α), antiFixedSet_inv,
    ← Set.mem_inv (s := omegaSet α), omegaSet_inv_of_sq_eq_one hα]

/-- Transport of `MulAut.genCayleyInvolutiveSet` under conjugation of `α` by `β`. -/
theorem image_genCayleyInvolutiveSet_conj (α β : MulAut G) :
    (β : G → G) '' genCayleyInvolutiveSet α = genCayleyInvolutiveSet (β * α * β⁻¹) := by
  rw [genCayleyInvolutiveSet_def, Set.image_sdiff β.injective, image_antiFixedSet_conj,
    image_omegaSet_conj, genCayleyInvolutiveSet_def]

/-- On a commutative group, `genCayleyInvolutiveSet (MulEquiv.inv A)` is the set of
non-squares in `A`. -/
theorem genCayleyInvolutiveSet_mulEquivInv {A : Type*} [CommGroup A] :
    genCayleyInvolutiveSet (MulEquiv.inv A : MulAut A) = {g : A | ¬ ∃ h : A, h ^ 2 = g} := by
  ext g; simp [omegaSet_mulEquivInv]

/-- The non-involutive set `℧_α(G) = (K_α(G))ᶜ = {g : G | α g ≠ g⁻¹}`. -/
def genCayleyNonInvolutiveSet (α : MulAut G) : Set G := (antiFixedSet α)ᶜ

/-- Definitional unfolding of `MulAut.genCayleyNonInvolutiveSet`. -/
theorem genCayleyNonInvolutiveSet_def (α : MulAut G) :
    genCayleyNonInvolutiveSet α = (antiFixedSet α)ᶜ := rfl

@[simp, grind =]
theorem mem_genCayleyNonInvolutiveSet_iff {α : MulAut G} {g : G} :
    g ∈ genCayleyNonInvolutiveSet α ↔ α g ≠ g⁻¹ := Iff.rfl

/-- The identity `1` never belongs to `MulAut.genCayleyNonInvolutiveSet α`. -/
theorem one_notMem_genCayleyNonInvolutiveSet (α : MulAut G) :
    (1 : G) ∉ genCayleyNonInvolutiveSet α := by simp

/-- `MulAut.genCayleyInvolutiveSet α` and `MulAut.genCayleyNonInvolutiveSet α` are disjoint. -/
theorem genCayleyInvolutiveSet_disjoint_genCayleyNonInvolutiveSet (α : MulAut G) :
    Disjoint (genCayleyInvolutiveSet α) (genCayleyNonInvolutiveSet α) :=
  Set.disjoint_left.mpr fun _ hg hne ↦ hne hg.1

/-- The complement of `MulAut.omegaSet α` decomposes into involutive and non-involutive parts. -/
theorem compl_omegaSet_eq_union (α : MulAut G) :
    (omegaSet α)ᶜ = genCayleyInvolutiveSet α ∪ (genCayleyNonInvolutiveSet α \ omegaSet α) := by
  ext g; simp only [Set.mem_compl_iff, Set.mem_union, mem_genCayleyInvolutiveSet_iff,
    Set.mem_sdiff, mem_genCayleyNonInvolutiveSet_iff]; tauto

/-- A subset `s : Set G` is an `α`-generalized Cayley subset (`MulAut.IsGenCayleySubset α s`) if
`s` is disjoint from `MulAut.omegaSet α` and `α '' s = s⁻¹`. -/
def IsGenCayleySubset (α : MulAut G) (s : Set G) : Prop :=
  Disjoint s (omegaSet α) ∧ (α : G → G) '' s = s⁻¹

/-- Definitional unfolding of `MulAut.IsGenCayleySubset`. -/
theorem isGenCayleySubset_def (α : MulAut G) (s : Set G) :
    IsGenCayleySubset α s = (Disjoint s (omegaSet α) ∧ (α : G → G) '' s = s⁻¹) := rfl

@[grind =]
theorem isGenCayleySubset_iff (α : MulAut G) (s : Set G) :
    IsGenCayleySubset α s ↔ Disjoint s (omegaSet α) ∧ (α : G → G) '' s = s⁻¹ := Iff.rfl

theorem IsGenCayleySubset.disjoint_omegaSet {α : MulAut G} {s : Set G}
    (hs : IsGenCayleySubset α s) : Disjoint s (omegaSet α) := hs.1

theorem IsGenCayleySubset.image_eq_inv {α : MulAut G} {s : Set G}
    (hs : IsGenCayleySubset α s) : (α : G → G) '' s = s⁻¹ := hs.2

theorem IsGenCayleySubset.notMem_omegaSet {α : MulAut G} {s : Set G}
    (hs : IsGenCayleySubset α s) {x : G} (hx : x ∈ s) : x ∉ omegaSet α :=
  Set.disjoint_left.mp hs.1 hx

theorem IsGenCayleySubset.one_notMem {α : MulAut G} {s : Set G}
    (hs : IsGenCayleySubset α s) : (1 : G) ∉ s :=
  fun h1 ↦ hs.notMem_omegaSet h1 (one_mem_omegaSet α)

theorem IsGenCayleySubset.inv_apply_mem {α : MulAut G} {s : Set G}
    (hs : IsGenCayleySubset α s) {x : G} (hx : x ∈ s) : (α x)⁻¹ ∈ s := by
  have himg : α x ∈ (α : G → G) '' s := ⟨x, hx, rfl⟩
  rwa [hs.2, Set.mem_inv] at himg

theorem IsGenCayleySubset.apply_inv_mem_iff_of_sq_eq_one {α : MulAut G} (hα : α ^ 2 = 1)
    {s : Set G} (hs : IsGenCayleySubset α s) {x : G} : (α x)⁻¹ ∈ s ↔ x ∈ s := by
  refine ⟨fun hx ↦ ?_, hs.inv_apply_mem⟩
  have hx' := hs.inv_apply_mem hx
  rwa [map_inv, apply_apply_of_sq_eq_one hα, inv_inv] at hx'

theorem IsGenCayleySubset.inv_apply_mem_iff_of_sq_eq_one {α : MulAut G} (hα : α ^ 2 = 1)
    {s : Set G} (hs : IsGenCayleySubset α s) {x : G} : α x⁻¹ ∈ s ↔ x ∈ s := by
  rw [map_inv]; exact hs.apply_inv_mem_iff_of_sq_eq_one hα

/-- For `α ^ 2 = 1`, `IsGenCayleySubset α s` holds iff `s` is disjoint from `omegaSet α` and
closed under `x ↦ (α x)⁻¹`. -/
theorem isGenCayleySubset_iff_of_sq_eq_one {α : MulAut G} (hα : α ^ 2 = 1) (s : Set G) :
    IsGenCayleySubset α s ↔ Disjoint s (omegaSet α) ∧ ∀ x ∈ s, (α x)⁻¹ ∈ s := by
  refine ⟨fun hs ↦ ⟨hs.1, fun _ hx ↦ hs.inv_apply_mem hx⟩, fun ⟨hdisj, hcl⟩ ↦ ⟨hdisj, ?_⟩⟩
  ext y; rw [Set.mem_image, Set.mem_inv]; constructor
  · rintro ⟨x, hx, rfl⟩; exact hcl x hx
  · intro hy; refine ⟨α y, ?_, apply_apply_of_sq_eq_one hα y⟩
    have hmem := hcl y⁻¹ hy; rwa [map_inv, inv_inv] at hmem

/-- The empty set is an `α`-generalized Cayley subset for every automorphism `α`. -/
theorem isGenCayleySubset_empty (α : MulAut G) : IsGenCayleySubset α ∅ :=
  ⟨disjoint_bot_left, by simp⟩

/-- `{g}` is an `α`-generalized Cayley subset iff `g ∈ MulAut.genCayleyInvolutiveSet α`. -/
theorem isGenCayleySubset_singleton_iff {α : MulAut G} {g : G} :
    IsGenCayleySubset α {g} ↔ g ∈ genCayleyInvolutiveSet α := by
  rw [isGenCayleySubset_iff, Set.disjoint_singleton_left, Set.image_singleton, Set.inv_singleton,
    Set.singleton_eq_singleton_iff, mem_genCayleyInvolutiveSet_iff, and_comm]

/-- For `α ^ 2 = 1`, any `g ∉ omegaSet α` generates a generalized Cayley subset `{g, (α g)⁻¹}`. -/
theorem isGenCayleySubset_pair {α : MulAut G} (hα : α ^ 2 = 1) {g : G} (hg : g ∉ omegaSet α) :
    IsGenCayleySubset α {g, (α g)⁻¹} := by
  rw [isGenCayleySubset_iff_of_sq_eq_one hα]; refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
  · rintro x (rfl | rfl) hω
    · exact hg hω
    · rw [inv_mem_omegaSet_iff_of_sq_eq_one hα, apply_mem_omegaSet_iff_of_sq_eq_one hα] at hω
      exact hg hω
  · rintro x (rfl | rfl)
    · exact Or.inr rfl
    · rw [map_inv, apply_apply_of_sq_eq_one hα, inv_inv]; exact Or.inl rfl

/-- When `α = 1`, `IsGenCayleySubset 1 s` reduces to `1 ∉ s` and `s⁻¹ = s`. -/
theorem isGenCayleySubset_one_iff {s : Set G} :
    IsGenCayleySubset (1 : MulAut G) s ↔ (1 : G) ∉ s ∧ s⁻¹ = s := by
  rw [isGenCayleySubset_iff, omegaSet_one, Set.disjoint_singleton_right]; simp [eq_comm]

/-- On a commutative group, `s` is a `MulEquiv.inv A`-generalized Cayley subset iff `s` contains
no squares. -/
theorem isGenCayleySubset_mulEquivInv_iff {A : Type*} [CommGroup A] {s : Set A} :
    IsGenCayleySubset (MulEquiv.inv A : MulAut A) s ↔
      Disjoint s {x : A | ∃ g : A, g ^ 2 = x} := by
  rw [isGenCayleySubset_iff, omegaSet_mulEquivInv, and_iff_left_iff_imp]
  intro _; exact Set.image_inv_eq_inv

theorem IsGenCayleySubset.union {α : MulAut G} {s₁ s₂ : Set G}
    (hs₁ : IsGenCayleySubset α s₁) (hs₂ : IsGenCayleySubset α s₂) :
    IsGenCayleySubset α (s₁ ∪ s₂) := by
  refine ⟨Disjoint.union_left hs₁.1 hs₂.1, ?_⟩
  rw [Set.image_union, hs₁.2, hs₂.2]; ext x; simp

theorem IsGenCayleySubset.inter {α : MulAut G} {s₁ s₂ : Set G}
    (hs₁ : IsGenCayleySubset α s₁) (hs₂ : IsGenCayleySubset α s₂) :
    IsGenCayleySubset α (s₁ ∩ s₂) := by
  refine ⟨hs₁.1.mono_left Set.inter_subset_left, ?_⟩
  rw [Set.image_inter α.injective, hs₁.2, hs₂.2]; ext x; simp

theorem IsGenCayleySubset.sdiff {α : MulAut G} {s₁ s₂ : Set G}
    (hs₁ : IsGenCayleySubset α s₁) (hs₂ : IsGenCayleySubset α s₂) :
    IsGenCayleySubset α (s₁ \ s₂) := by
  refine ⟨hs₁.1.mono_left Set.sdiff_subset, ?_⟩
  rw [Set.image_sdiff α.injective, hs₁.2, hs₂.2]; ext x; simp

/-- Transport of `MulAut.IsGenCayleySubset` along conjugation of `α` by `β : MulAut G`. -/
theorem IsGenCayleySubset.image_conj {α : MulAut G} {s : Set G}
    (hs : IsGenCayleySubset α s) (β : MulAut G) :
    IsGenCayleySubset (β * α * β⁻¹) ((β : G → G) '' s) := by
  refine ⟨?_, ?_⟩
  · rw [← image_omegaSet_conj]; exact Set.disjoint_image_of_injective β.injective hs.1
  · calc
      ((β * α * β⁻¹ : MulAut G) : G → G) '' ((β : G → G) '' s)
          = (β : G → G) '' ((α : G → G) '' s) := by
        rw [← Set.image_comp, ← Set.image_comp]; exact Set.image_congr fun x _ ↦ by simp
      _ = (β : G → G) '' s⁻¹ := by rw [hs.2]
      _ = ((β : G → G) '' s)⁻¹ := by
        ext x; simp only [Set.mem_image, Set.mem_inv]; constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y⁻¹, hy, map_inv β y⟩
        · rintro ⟨y, hy, hyx⟩
          exact ⟨y⁻¹, Set.mem_inv.mpr (by simpa using hy), by rw [map_inv, hyx, inv_inv]⟩

/-- Conjugation by an element fixed by `α` preserves `MulAut.IsGenCayleySubset α`. -/
theorem IsGenCayleySubset.conj_of_mem_fixedSubgroup {α : MulAut G} {s : Set G}
    (hs : IsGenCayleySubset α s) {g : G} (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    IsGenCayleySubset α ((MulAut.conj g : G → G) '' s) := by
  have himg := hs.image_conj (MulAut.conj g)
  rwa [conj_mul_self_mul_conj_inv_of_mem_fixedSubgroup hg] at himg

/-- Inverse conjugation `x ↦ g⁻¹ * x * g` by `g ∈ fixedSubgroup α` preserves
`MulAut.IsGenCayleySubset α`. -/
theorem IsGenCayleySubset.inv_conj_of_mem_fixedSubgroup {α : MulAut G} {s : Set G}
    (hs : IsGenCayleySubset α s) {g : G} (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    IsGenCayleySubset α ((fun x ↦ g⁻¹ * x * g) '' s) := by
  have himg := hs.conj_of_mem_fixedSubgroup ((TauCeti.fixedSubgroup (α : G →* G)).inv_mem hg)
  have hfn : (MulAut.conj g⁻¹ : G → G) = fun x ↦ g⁻¹ * x * g := by ext x; simp
  rwa [hfn] at himg

private lemma image_prodCongr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (α₁ : MulAut G₁) (α₂ : MulAut G₂) (s₁ : Set G₁) (s₂ : Set G₂) :
    ((α₁.prodCongr α₂ : MulAut (G₁ × G₂)) : G₁ × G₂ → G₁ × G₂) '' (s₁ ×ˢ s₂) =
      ((α₁ : G₁ → G₁) '' s₁) ×ˢ ((α₂ : G₂ → G₂) '' s₂) := by
  ext ⟨y₁, y₂⟩; simp only [Set.mem_image, Set.mem_prod, Prod.exists]; constructor
  · rintro ⟨x₁, x₂, ⟨h₁, h₂⟩, hxy⟩; change (α₁ x₁, α₂ x₂) = (y₁, y₂) at hxy
    rw [Prod.mk.injEq] at hxy; exact ⟨⟨x₁, h₁, hxy.1⟩, ⟨x₂, h₂, hxy.2⟩⟩
  · rintro ⟨⟨x₁, h₁, rfl⟩, ⟨x₂, h₂, rfl⟩⟩; exact ⟨x₁, x₂, ⟨h₁, h₂⟩, rfl⟩

private lemma prod_inv_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂] (s₁ : Set G₁) (s₂ : Set G₂) :
    (s₁ ×ˢ s₂)⁻¹ = s₁⁻¹ ×ˢ s₂⁻¹ := by ext ⟨x₁, x₂⟩; simp

/-- Product of generalized Cayley subsets for `α₁.prodCongr α₂`. -/
theorem IsGenCayleySubset.prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {α₁ : MulAut G₁} {α₂ : MulAut G₂} {s₁ : Set G₁} {s₂ : Set G₂}
    (hs₁ : IsGenCayleySubset α₁ s₁) (hs₂ : IsGenCayleySubset α₂ s₂) :
    IsGenCayleySubset (α₁.prodCongr α₂) (s₁ ×ˢ s₂) := by
  refine ⟨?_, by rw [image_prodCongr, hs₁.2, hs₂.2, prod_inv_eq]⟩
  rw [omegaSet_prodCongr, Set.disjoint_left]; rintro ⟨x₁, x₂⟩ ⟨hx₁, _⟩ ⟨hω₁, _⟩
  exact hs₁.notMem_omegaSet hx₁ hω₁

/-- Axis-product subset `{1} ×ˢ s₂` is an `(α₁.prodCongr α₂)`-generalized Cayley subset whenever
`s₂` is an `α₂`-generalized Cayley subset. -/
theorem IsGenCayleySubset.singleton_one_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (α₁ : MulAut G₁) {α₂ : MulAut G₂} {s₂ : Set G₂} (hs₂ : IsGenCayleySubset α₂ s₂) :
    IsGenCayleySubset (α₁.prodCongr α₂) ({1} ×ˢ s₂) := by
  refine ⟨?_, ?_⟩
  · rw [omegaSet_prodCongr, Set.disjoint_left]; rintro ⟨x₁, x₂⟩ ⟨_, hx₂⟩ ⟨_, hω₂⟩
    exact hs₂.notMem_omegaSet hx₂ hω₂
  · rw [image_prodCongr, Set.image_singleton, map_one, hs₂.2, prod_inv_eq, Set.inv_singleton,
      inv_one]

/-- Axis-product subset `s₁ ×ˢ {1}` is an `(α₁.prodCongr α₂)`-generalized Cayley subset whenever
`s₁` is an `α₁`-generalized Cayley subset. -/
theorem IsGenCayleySubset.prod_singleton_one {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {α₁ : MulAut G₁} (α₂ : MulAut G₂) {s₁ : Set G₁} (hs₁ : IsGenCayleySubset α₁ s₁) :
    IsGenCayleySubset (α₁.prodCongr α₂) (s₁ ×ˢ {1}) := by
  refine ⟨?_, ?_⟩
  · rw [omegaSet_prodCongr, Set.disjoint_left]; rintro ⟨x₁, x₂⟩ ⟨hx₁, _⟩ ⟨hω₁, _⟩
    exact hs₁.notMem_omegaSet hx₁ hω₁
  · rw [image_prodCongr, Set.image_singleton, map_one, hs₁.2, prod_inv_eq, Set.inv_singleton,
      inv_one]

/-- The strong-product union `(s₁ ×ˢ s₂) ∪ ({1} ×ˢ s₂) ∪ (s₁ ×ˢ {1})` is an
`(α₁.prodCongr α₂)`-generalized Cayley subset. -/
theorem IsGenCayleySubset.prod_union_axes {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {α₁ : MulAut G₁} {α₂ : MulAut G₂} {s₁ : Set G₁} {s₂ : Set G₂}
    (hs₁ : IsGenCayleySubset α₁ s₁) (hs₂ : IsGenCayleySubset α₂ s₂) :
    IsGenCayleySubset (α₁.prodCongr α₂) ((s₁ ×ˢ s₂) ∪ ({1} ×ˢ s₂) ∪ (s₁ ×ˢ {1})) :=
  ((hs₁.prod hs₂).union (hs₂.singleton_one_prod α₁)).union (hs₁.prod_singleton_one α₂)

/-- The axis union `({1} ×ˢ s₂) ∪ (s₁ ×ˢ {1})` is an `(α₁.prodCongr α₂)`-generalized Cayley
subset. -/
theorem IsGenCayleySubset.axes_union {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {α₁ : MulAut G₁} {α₂ : MulAut G₂} {s₁ : Set G₁} {s₂ : Set G₂}
    (hs₁ : IsGenCayleySubset α₁ s₁) (hs₂ : IsGenCayleySubset α₂ s₂) :
    IsGenCayleySubset (α₁.prodCongr α₂) (({1} ×ˢ s₂) ∪ (s₁ ×ˢ {1})) :=
  (hs₂.singleton_one_prod α₁).union (hs₁.prod_singleton_one α₂)

end Subsets

end MulAut

namespace SimpleGraph

/-! ### 2. Generalized Cayley Graphs, Symmetries, and Regularity -/

section Definition

variable {G : Type*} [Group G]

/-- The generalized Cayley graph `GC(G, s, α)` on vertex set `G`, in which distinct vertices
`u` and `v` are adjacent when `(α u)⁻¹ * v ∈ s` or `(α v)⁻¹ * u ∈ s`. -/
def genCayley (s : Set G) (α : MulAut G) : SimpleGraph G :=
  fromRel fun u v ↦ (α u)⁻¹ * v ∈ s

/-- Definitional unfolding of `SimpleGraph.genCayley`. -/
theorem genCayley_def (s : Set G) (α : MulAut G) :
    genCayley s α = fromRel fun u v ↦ (α u)⁻¹ * v ∈ s :=
  rfl

/-- Characterization of adjacency in `SimpleGraph.genCayley s α`. -/
theorem genCayley_adj (s : Set G) (α : MulAut G) (u v : G) :
    (genCayley s α).Adj u v ↔ u ≠ v ∧ ((α u)⁻¹ * v ∈ s ∨ (α v)⁻¹ * u ∈ s) :=
  fromRel_adj _ u v

instance instDecidableRelGenCayleyAdj (s : Set G) (α : MulAut G)
    [DecidableEq G] [DecidablePred (· ∈ s)] :
    DecidableRel (genCayley s α).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ ((α u)⁻¹ * v ∈ s ∨ (α v)⁻¹ * u ∈ s)) (genCayley_adj s α u v).symm

/-- `SimpleGraph.genCayley · α` is monotone in the connection set `s`. -/
theorem genCayley_monotone (α : MulAut G) :
    Monotone (genCayley (G := G) · α) := by
  intro s t hst u v huv
  rw [genCayley_adj] at huv ⊢
  exact ⟨huv.1, huv.2.elim (fun h ↦ Or.inl (hst h)) (fun h ↦ Or.inr (hst h))⟩

@[gcongr]
theorem genCayley_mono {s t : Set G} (α : MulAut G) (hst : s ⊆ t) :
    genCayley s α ≤ genCayley t α :=
  genCayley_monotone α hst

@[simp]
theorem genCayley_empty (α : MulAut G) :
    genCayley (∅ : Set G) α = ⊥ := by ext u v; simp [genCayley_adj]

@[simp]
theorem genCayley_union (s₁ s₂ : Set G) (α : MulAut G) :
    genCayley (s₁ ∪ s₂) α = genCayley s₁ α ⊔ genCayley s₂ α := by
  ext u v; simp only [genCayley_adj, Set.mem_union, sup_adj]; tauto

/-- Specializing `α = 1` recovers the ordinary Cayley graph `SimpleGraph.mulCayley s`. -/
@[simp]
theorem genCayley_one_eq_mulCayley (s : Set G) :
    genCayley s (1 : MulAut G) = mulCayley s := by ext u v; simp [genCayley_adj, mulCayley_adj]

/-- For an involutive automorphism `α ^ 2 = 1` and a generalized Cayley subset `s`, adjacency in
`genCayley s α` simplifies to `(α u)⁻¹ * v ∈ s`. -/
theorem genCayley_adj_of_isGenCayleySubset {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) (u v : G) :
    (genCayley s α).Adj u v ↔ (α u)⁻¹ * v ∈ s := by
  rw [genCayley_adj]; constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have himg := hs.inv_apply_mem h
      rwa [map_mul, map_inv, MulAut.apply_apply_of_sq_eq_one hα, mul_inv_rev, inv_inv] at himg
  · intro huv; refine ⟨?_, Or.inl huv⟩
    rintro rfl; exact hs.notMem_omegaSet huv ⟨u, rfl⟩

/-- Equivalent characterization of adjacency using `α (u⁻¹) * v ∈ s`. -/
theorem genCayley_adj_map_inv_of_isGenCayleySubset {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) (u v : G) :
    (genCayley s α).Adj u v ↔ α u⁻¹ * v ∈ s := by
  rw [genCayley_adj_of_isGenCayleySubset hα hs, map_inv]

/-- Equivalent characterization of adjacency as `∃ x ∈ s, v = α u * x`. -/
theorem genCayley_adj_iff_exists_mul_of_isGenCayleySubset {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) (u v : G) :
    (genCayley s α).Adj u v ↔ ∃ x ∈ s, v = α u * x := by
  rw [genCayley_adj_of_isGenCayleySubset hα hs]
  exact ⟨fun h ↦ ⟨(α u)⁻¹ * v, h, (mul_inv_cancel_left (α u) v).symm⟩,
    fun ⟨x, hx, h⟩ ↦ by subst h; simpa using hx⟩

end Definition

section Isomorphisms

variable {G : Type*} [Group G]

/-- Automorphism conjugation `β` preserves and reflects adjacency between `genCayley s α` and
`genCayley (β '' s) (β * α * β⁻¹)`. -/
theorem genCayley_adj_aut_iff (s : Set G) (α β : MulAut G) (u v : G) :
    (genCayley ((β : G → G) '' s) (β * α * β⁻¹)).Adj (β u) (β v) ↔
      (genCayley s α).Adj u v := by
  have hcalc (x y : G) : ((β * α * β⁻¹) (β x))⁻¹ * β y = β ((α x)⁻¹ * y) := by
    simp only [MulAut.mul_apply, MulAut.inv_apply, MulEquiv.symm_apply_apply, map_mul, map_inv]
  simp only [genCayley_adj, ne_eq, hcalc u v, hcalc v u, Set.mem_image, β.injective.eq_iff,
    exists_eq_right]

/-- Any automorphism `β : MulAut G` induces a graph isomorphism from `genCayley s α` onto
`genCayley (β '' s) (β * α * β⁻¹)`. -/
def genCayleyAutIso (s : Set G) (α β : MulAut G) :
    genCayley s α ≃g genCayley ((β : G → G) '' s) (β * α * β⁻¹) where
  toEquiv := β.toEquiv; map_rel_iff' := @fun u v ↦ genCayley_adj_aut_iff s α β u v

/-- Definitional unfolding of `SimpleGraph.genCayleyAutIso`. -/
theorem genCayleyAutIso_def (s : Set G) (α β : MulAut G) :
    genCayleyAutIso s α β =
      { toEquiv := β.toEquiv, map_rel_iff' := @fun u v ↦ genCayley_adj_aut_iff s α β u v } := rfl

@[simp, grind =]
theorem genCayleyAutIso_apply (s : Set G) (α β : MulAut G) (u : G) :
    genCayleyAutIso s α β u = β u := rfl

@[simp, grind =]
theorem genCayleyAutIso_symm_apply (s : Set G) (α β : MulAut G) (u : G) :
    (genCayleyAutIso s α β).symm u = β.symm u := rfl

/-- Applying `α` preserves and reflects adjacency between `genCayley s α` and `genCayley s⁻¹ α`
whenever `MulAut.IsGenCayleySubset α s`. -/
theorem genCayley_adj_alpha_iff (s : Set G) (α : MulAut G)
    (hs : MulAut.IsGenCayleySubset α s) (u v : G) :
    (genCayley s⁻¹ α).Adj (α u) (α v) ↔ (genCayley s α).Adj u v := by
  have h1 := genCayley_adj_aut_iff s α α u v
  have hαconj : α * α * α⁻¹ = α := mul_inv_cancel_right α α
  simpa [hs.image_eq_inv, hαconj] using h1

/-- Applying `α` itself yields a graph isomorphism `genCayley s α ≃g genCayley s⁻¹ α` whenever
`MulAut.IsGenCayleySubset α s`. -/
def genCayleyAlphaIso (s : Set G) (α : MulAut G) (hs : MulAut.IsGenCayleySubset α s) :
    genCayley s α ≃g genCayley s⁻¹ α where
  toEquiv := α.toEquiv
  map_rel_iff' := @fun u v ↦ genCayley_adj_alpha_iff s α hs u v

@[simp, grind =]
theorem genCayleyAlphaIso_apply (s : Set G) (α : MulAut G) (hs : MulAut.IsGenCayleySubset α s)
    (u : G) : genCayleyAlphaIso s α hs u = α u := rfl

@[simp, grind =]
theorem genCayleyAlphaIso_symm_apply (s : Set G) (α : MulAut G) (hs : MulAut.IsGenCayleySubset α s)
    (u : G) : (genCayleyAlphaIso s α hs).symm u = α.symm u := rfl

/-- Left multiplication by `g ∈ TauCeti.fixedSubgroup α` preserves adjacency in `genCayley s α`. -/
theorem genCayley_adj_mul_left_iff (s : Set G) (α : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) (u v : G) :
    (genCayley s α).Adj (g * u) (g * v) ↔ (genCayley s α).Adj u v := by
  have hαg : α g = g := hg
  have hcalc (x y : G) : (α (g * x))⁻¹ * (g * y) = (α x)⁻¹ * y := by
    rw [map_mul, hαg, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  simp only [genCayley_adj, ne_eq, mul_right_inj, hcalc u v, hcalc v u]

/-- Left multiplication by `g ∈ TauCeti.fixedSubgroup α` defines a graph automorphism of
`genCayley s α`. -/
def genCayleyMulLeftIso (s : Set G) (α : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) : genCayley s α ≃g genCayley s α where
  toFun x := g * x; invFun x := g⁻¹ * x
  left_inv := inv_mul_cancel_left g; right_inv := mul_inv_cancel_left g
  map_rel_iff' := @fun u v ↦ genCayley_adj_mul_left_iff s α hg u v

/-- Definitional unfolding of `SimpleGraph.genCayleyMulLeftIso`. -/
theorem genCayleyMulLeftIso_def (s : Set G) (α : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    genCayleyMulLeftIso s α hg =
      { toFun := fun x ↦ g * x, invFun := fun x ↦ g⁻¹ * x
        left_inv := inv_mul_cancel_left g, right_inv := mul_inv_cancel_left g
        map_rel_iff' := @fun u v ↦ genCayley_adj_mul_left_iff s α hg u v } := rfl

@[simp, grind =]
theorem genCayleyMulLeftIso_apply (s : Set G) (α : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) (x : G) :
    genCayleyMulLeftIso s α hg x = g * x := rfl

@[simp, grind =]
theorem genCayleyMulLeftIso_symm_apply (s : Set G) (α : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) (x : G) :
    (genCayleyMulLeftIso s α hg).symm x = g⁻¹ * x := rfl

/-- Left multiplication by `1` induces the identity automorphism of `genCayley s α`. -/
@[simp]
theorem genCayleyMulLeftIso_one (s : Set G) (α : MulAut G) :
    genCayleyMulLeftIso s α (Subgroup.one_mem _) = Iso.refl := by ext x; simp

/-- Left-multiplication automorphisms of `genCayley s α` compose via `g₁ * g₂ ↦ L_{g₁} ∘ L_{g₂}`. -/
theorem genCayleyMulLeftIso_mul (s : Set G) (α : MulAut G) {g₁ g₂ : G}
    (hg₁ : g₁ ∈ TauCeti.fixedSubgroup (α : G →* G))
    (hg₂ : g₂ ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    genCayleyMulLeftIso s α (Subgroup.mul_mem _ hg₁ hg₂) =
      (genCayleyMulLeftIso s α hg₁).comp (genCayleyMulLeftIso s α hg₂) := by
  ext x; simp [mul_assoc]

/-- Right multiplication by an element fixed by `α` conjugates the connection set by `g⁻¹`. -/
theorem genCayley_adj_mul_right_iff (s : Set G) (α : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) (u v : G) :
    (genCayley ((MulAut.conj g⁻¹ : G → G) '' s) α).Adj (u * g) (v * g) ↔
      (genCayley s α).Adj u v := by
  have hαg : α g = g := hg
  have hcalc (x y : G) : (α (x * g))⁻¹ * (y * g) = (MulAut.conj g⁻¹ : G → G) ((α x)⁻¹ * y) := by
    rw [map_mul, hαg, mul_inv_rev]; simp [mul_assoc]
  simp only [genCayley_adj, ne_eq, mul_left_inj, hcalc u v, hcalc v u, Set.mem_image]; simp

/-- Right multiplication by `g ∈ TauCeti.fixedSubgroup α` defines a graph isomorphism
`genCayley s α ≃g genCayley ((MulAut.conj g⁻¹ : G → G) '' s) α`. -/
def genCayleyMulRightIso (s : Set G) (α : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    genCayley s α ≃g genCayley ((MulAut.conj g⁻¹ : G → G) '' s) α where
  toFun x := x * g; invFun x := x * g⁻¹
  left_inv x := mul_inv_cancel_right x g; right_inv x := inv_mul_cancel_right x g
  map_rel_iff' := @fun u v ↦ genCayley_adj_mul_right_iff s α hg u v

/-- Definitional unfolding of `SimpleGraph.genCayleyMulRightIso`. -/
theorem genCayleyMulRightIso_def (s : Set G) (α : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    genCayleyMulRightIso s α hg =
      { toFun := fun x ↦ x * g, invFun := fun x ↦ x * g⁻¹
        left_inv := fun x ↦ mul_inv_cancel_right x g
        right_inv := fun x ↦ inv_mul_cancel_right x g
        map_rel_iff' := @fun u v ↦ genCayley_adj_mul_right_iff s α hg u v } := rfl

@[simp, grind =]
theorem genCayleyMulRightIso_apply (s : Set G) (α : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) (x : G) :
    genCayleyMulRightIso s α hg x = x * g := rfl

@[simp, grind =]
theorem genCayleyMulRightIso_symm_apply (s : Set G) (α : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) (x : G) :
    (genCayleyMulRightIso s α hg).symm x = x * g⁻¹ := rfl

section CommGroup

variable {A : Type*} [CommGroup A]

/-- In a commutative group, right multiplication by `g ∈ fixedSubgroup α` preserves adjacency in
`genCayley s α`. -/
theorem genCayley_adj_mul_right_comm_iff (s : Set A) (α : MulAut A) {g : A}
    (hg : g ∈ TauCeti.fixedSubgroup (α : A →* A)) (u v : A) :
    (genCayley s α).Adj (u * g) (v * g) ↔ (genCayley s α).Adj u v := by
  have h := genCayley_adj_mul_right_iff s α hg u v
  have himg : (MulAut.conj g⁻¹ : A → A) '' s = s := by ext x; simp [mul_comm]
  rwa [himg] at h

/-- In a commutative group, right multiplication by `g ∈ TauCeti.fixedSubgroup α` defines a graph
automorphism of `genCayley s α`. -/
def genCayleyCommMulRightIso (s : Set A) (α : MulAut A) {g : A}
    (hg : g ∈ TauCeti.fixedSubgroup (α : A →* A)) : genCayley s α ≃g genCayley s α where
  toFun x := x * g; invFun x := x * g⁻¹
  left_inv x := mul_inv_cancel_right x g; right_inv x := inv_mul_cancel_right x g
  map_rel_iff' := @fun u v ↦ genCayley_adj_mul_right_comm_iff s α hg u v

@[simp, grind =]
theorem genCayleyCommMulRightIso_apply (s : Set A) (α : MulAut A) {g : A}
    (hg : g ∈ TauCeti.fixedSubgroup (α : A →* A)) (x : A) :
    genCayleyCommMulRightIso s α hg x = x * g := rfl

@[simp, grind =]
theorem genCayleyCommMulRightIso_symm_apply (s : Set A) (α : MulAut A) {g : A}
    (hg : g ∈ TauCeti.fixedSubgroup (α : A →* A)) (x : A) :
    (genCayleyCommMulRightIso s α hg).symm x = x * g⁻¹ := rfl

@[simp]
theorem genCayleyCommMulRightIso_one (s : Set A) (α : MulAut A) :
    genCayleyCommMulRightIso s α (Subgroup.one_mem _) = Iso.refl := by ext x; simp

theorem genCayleyCommMulRightIso_mul (s : Set A) (α : MulAut A) {g₁ g₂ : A}
    (hg₁ : g₁ ∈ TauCeti.fixedSubgroup (α : A →* A))
    (hg₂ : g₂ ∈ TauCeti.fixedSubgroup (α : A →* A)) :
    genCayleyCommMulRightIso s α (Subgroup.mul_mem _ hg₁ hg₂) =
      (genCayleyCommMulRightIso s α hg₂).comp (genCayleyCommMulRightIso s α hg₁) := by
  ext x; simp [mul_assoc]

end CommGroup

end Isomorphisms

section InvolutiveAndRegularity

variable {G : Type*} [Group G]

/-- Every `g ∈ MulAut.genCayleyInvolutiveSet α` (with `α ^ 2 = 1`) induces a 1-factor
`genCayley {g} α` in which each vertex `u` has the unique neighbor `α u * g`. -/
theorem genCayley_singleton_adj_iff {α : MulAut G} (hα : α ^ 2 = 1)
    {g : G} (hg : g ∈ MulAut.genCayleyInvolutiveSet α) (u v : G) :
    (genCayley {g} α).Adj u v ↔ v = α u * g := by
  rw [genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα
    (MulAut.isGenCayleySubset_singleton_iff.mpr hg)]
  simp [eq_comm]

/-- For `α ^ 2 = 1` and `g ∈ MulAut.genCayleyInvolutiveSet α`, `u ↦ α u * g` is a
fixed-point-free involution on `G`. -/
theorem involutive_fixedPointFree_of_mem_genCayleyInvolutiveSet {α : MulAut G} (hα : α ^ 2 = 1)
    {g : G} (hg : g ∈ MulAut.genCayleyInvolutiveSet α) :
    (∀ u : G, α (α u * g) * g = u) ∧ (∀ u : G, α u * g ≠ u) := by
  refine ⟨fun u ↦ ?_, fun u heq ↦ hg.2 ⟨u, ?_⟩⟩
  · rw [map_mul, MulAut.apply_apply_of_sq_eq_one hα, mul_assoc, hg.1, inv_mul_cancel, mul_one]
  · calc (α u)⁻¹ * u = (α u)⁻¹ * (α u * g) := congrArg ((α u)⁻¹ * ·) heq.symm
      _ = g := inv_mul_cancel_left (α u) g

/-- Explicit bijection between `(genCayley s α).neighborSet u` and `s`, assuming `α ^ 2 = 1` and
`MulAut.IsGenCayleySubset α s`. -/
def genCayleyNeighborSetEquiv {s : Set G} {α : MulAut G} (hα : α ^ 2 = 1)
    (hs : MulAut.IsGenCayleySubset α s) (u : G) : (genCayley s α).neighborSet u ≃ s where
  toFun v := ⟨(α u)⁻¹ * v.val, (genCayley_adj_of_isGenCayleySubset hα hs u v.val).mp v.property⟩
  invFun x := ⟨α u * x.val, (genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα hs u
    (α u * x.val)).mpr ⟨x.val, x.property, rfl⟩⟩
  left_inv v := by ext; simp [mul_inv_cancel_left]
  right_inv x := by ext; simp [inv_mul_cancel_left]

@[simp, grind =]
theorem genCayleyNeighborSetEquiv_apply {s : Set G} {α : MulAut G} (hα : α ^ 2 = 1)
    (hs : MulAut.IsGenCayleySubset α s) (u : G) (v : (genCayley s α).neighborSet u) :
    ((genCayleyNeighborSetEquiv hα hs u v : s) : G) = (α u)⁻¹ * v.val := rfl

@[simp, grind =]
theorem genCayleyNeighborSetEquiv_symm_apply {s : Set G} {α : MulAut G} (hα : α ^ 2 = 1)
    (hs : MulAut.IsGenCayleySubset α s) (u : G) (x : s) :
    (((genCayleyNeighborSetEquiv hα hs u).symm x : (genCayley s α).neighborSet u) : G) =
      α u * x.val := rfl

/-- In any group, `((genCayley s α).neighborSet u).ncard = s.ncard` whenever `α ^ 2 = 1` and
`MulAut.IsGenCayleySubset α s`. -/
theorem ncard_neighborSet_genCayley {s : Set G} {α : MulAut G} (hα : α ^ 2 = 1)
    (hs : MulAut.IsGenCayleySubset α s) (u : G) :
    ((genCayley s α).neighborSet u).ncard = s.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (genCayleyNeighborSetEquiv hα hs u)

/-- In a finite group `G`, `(genCayley s α).degree u = s.ncard` whenever `α ^ 2 = 1` and
`MulAut.IsGenCayleySubset α s`. -/
theorem degree_genCayley_eq_ncard [Fintype G] {s : Set G} {α : MulAut G}
    [DecidableRel (genCayley s α).Adj] (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s)
    (u : G) : (genCayley s α).degree u = s.ncard := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact ncard_neighborSet_genCayley hα hs u

/-- In a finite group `G`, `genCayley s α` is `s.ncard`-regular whenever `α ^ 2 = 1` and
`MulAut.IsGenCayleySubset α s`. -/
theorem isRegularOfDegree_genCayley_ncard [Fintype G] {s : Set G} {α : MulAut G}
    [DecidableRel (genCayley s α).Adj] (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) :
    (genCayley s α).IsRegularOfDegree s.ncard := degree_genCayley_eq_ncard hα hs

/-- Finset-cardinality form of `degree_genCayley_eq_ncard`. -/
theorem degree_genCayley_eq_card [Fintype G] [DecidableEq G] {s : Set G} {α : MulAut G}
    [DecidablePred (· ∈ s)] (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) (u : G) :
    (genCayley s α).degree u = (Finset.univ.filter (· ∈ s)).card := by
  rw [degree_genCayley_eq_ncard hα hs u, Set.ncard_eq_toFinset_card']; congr 1; ext g; simp

/-- Finset-cardinality regularity of `genCayley s α`. -/
theorem isRegularOfDegree_genCayley [Fintype G] [DecidableEq G] {s : Set G} {α : MulAut G}
    [DecidablePred (· ∈ s)] (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) :
    (genCayley s α).IsRegularOfDegree (Finset.univ.filter (· ∈ s)).card :=
  degree_genCayley_eq_card hα hs

end InvolutiveAndRegularity

/-! ### 3. Walk Parity, Two-Step Subgroup Closure, Connectivity, and Bipartiteness -/

section Connectivity

variable {G : Type*} [Group G]

private lemma mem_closure_inv_mul_of_walk {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) :
    ∀ {u v : G} (p : (genCayley s α).Walk u v),
      (Even p.length → u⁻¹ * v ∈ Subgroup.closure (s⁻¹ * s)) ∧
        (Odd p.length → ∃ a ∈ s, (α u * a)⁻¹ * v ∈ Subgroup.closure (s⁻¹ * s))
  | u, _, .nil => ⟨fun _ ↦ by simp, fun hodd ↦ by simp at hodd⟩
  | u, v, .cons (v := w) hadj q => by
    have huw : (α u)⁻¹ * w ∈ s := (genCayley_adj_of_isGenCayleySubset hα hs u w).mp hadj
    have hw : w = α u * ((α u)⁻¹ * w) := (mul_inv_cancel_left (α u) w).symm
    have ih := mem_closure_inv_mul_of_walk hα hs q
    refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · rw [Walk.length_cons, Nat.even_add_one] at heven
      obtain ⟨b, hb, hmem⟩ := ih.2 (Nat.not_even_iff_odd.mp heven)
      have hαw : α w * b = u * (α ((α u)⁻¹ * w) * b) := by
        calc α w * b = α (α u * ((α u)⁻¹ * w)) * b := by rw [← hw]
          _ = u * (α ((α u)⁻¹ * w) * b) := by
            rw [map_mul, MulAut.apply_apply_of_sq_eq_one hα, mul_assoc]
      have hpair : α ((α u)⁻¹ * w) * b ∈ Subgroup.closure (s⁻¹ * s) := by
        refine Subgroup.subset_closure (Set.mul_mem_mul ?_ hb)
        rw [← hs.image_eq_inv]; exact ⟨(α u)⁻¹ * w, huw, rfl⟩
      have hmul := Subgroup.mul_mem _ hpair hmem
      rwa [hαw, mul_inv_rev, ← mul_assoc, mul_inv_cancel_left] at hmul
    · rw [Walk.length_cons, Nat.odd_add_one] at hodd
      exact ⟨(α u)⁻¹ * w, huw, by simpa [← hw] using ih.1 (Nat.not_odd_iff_even.mp hodd)⟩

private lemma exists_even_walk_of_mem_closure {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) {g : G}
    (hg : g ∈ Subgroup.closure (s⁻¹ * s)) :
    ∀ u : G, ∃ p : (genCayley s α).Walk u (u * g), Even p.length := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    intro u; rcases Set.mem_mul.mp hx with ⟨y, hy, b, hb, rfl⟩
    rw [← hs.image_eq_inv] at hy; rcases hy with ⟨a, ha, rfl⟩
    have hadj1 : (genCayley s α).Adj u (α u * a) :=
      (genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα hs u (α u * a)).mpr ⟨a, ha, rfl⟩
    have hadj2 : (genCayley s α).Adj (α u * a) (u * (α a * b)) := by
      rw [genCayley_adj_of_isGenCayleySubset hα hs]
      have heq : (α (α u * a))⁻¹ * (u * (α a * b)) = b := by
        rw [map_mul, MulAut.apply_apply_of_sq_eq_one hα, mul_inv_rev, mul_assoc,
          inv_mul_cancel_left, inv_mul_cancel_left]
      rwa [heq]
    exact ⟨Walk.cons hadj1 (Walk.cons hadj2 Walk.nil), by simp⟩
  | one => intro u; exact ⟨Walk.copy Walk.nil rfl (mul_one u).symm, by simp⟩
  | mul x y _ _ ihx ihy =>
    intro u; obtain ⟨p, hp⟩ := ihx u; obtain ⟨q, hq⟩ := ihy (u * x)
    exact ⟨(p.append q).copy rfl (mul_assoc u x y), by simpa [Walk.length_append] using hp.add hq⟩
  | inv x _ ihx =>
    intro u; obtain ⟨p, hp⟩ := ihx (u * x⁻¹)
    exact ⟨p.reverse.copy (by simp) rfl, by simpa using hp⟩

/-- Two vertices `u` and `v` are joined by an even-length walk in `genCayley s α` iff
`u⁻¹ * v ∈ Subgroup.closure (s⁻¹ * s)`. -/
theorem exists_even_walk_genCayley_iff {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) (u v : G) :
    (∃ p : (genCayley s α).Walk u v, Even p.length) ↔
      u⁻¹ * v ∈ Subgroup.closure (s⁻¹ * s) := by
  refine ⟨fun ⟨p, hp⟩ ↦ (mem_closure_inv_mul_of_walk hα hs p).1 hp, fun hmem ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_even_walk_of_mem_closure hα hs hmem u
  exact ⟨p.copy rfl (mul_inv_cancel_left u v), by simpa using hp⟩

/-- Two vertices `u` and `v` are joined by an odd-length walk in `genCayley s α` iff
`∃ a ∈ s, (α u * a)⁻¹ * v ∈ Subgroup.closure (s⁻¹ * s)`. -/
theorem exists_odd_walk_genCayley_iff {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) (u v : G) :
    (∃ p : (genCayley s α).Walk u v, Odd p.length) ↔
      ∃ a ∈ s, (α u * a)⁻¹ * v ∈ Subgroup.closure (s⁻¹ * s) := by
  refine ⟨fun ⟨p, hp⟩ ↦ (mem_closure_inv_mul_of_walk hα hs p).2 hp, ?_⟩
  rintro ⟨a, ha, hmem⟩
  obtain ⟨q, hq⟩ := (exists_even_walk_genCayley_iff hα hs (α u * a) v).mpr hmem
  have hadj : (genCayley s α).Adj u (α u * a) :=
    (genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα hs u (α u * a)).mpr ⟨a, ha, rfl⟩
  exact ⟨Walk.cons hadj q, by simpa [Walk.length_cons, Nat.odd_add_one] using hq⟩

/-- Characterization of reachability in `genCayley s α` via `Subgroup.closure (s⁻¹ * s)`. -/
theorem reachable_genCayley_iff {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) (u v : G) :
    (genCayley s α).Reachable u v ↔
      u⁻¹ * v ∈ Subgroup.closure (s⁻¹ * s) ∨
        ∃ a ∈ s, (α u * a)⁻¹ * v ∈ Subgroup.closure (s⁻¹ * s) := by
  constructor
  · rintro ⟨p⟩; rcases Nat.even_or_odd p.length with heven | hodd
    · exact Or.inl ((exists_even_walk_genCayley_iff hα hs u v).mp ⟨p, heven⟩)
    · exact Or.inr ((exists_odd_walk_genCayley_iff hα hs u v).mp ⟨p, hodd⟩)
  · rintro (h | h)
    · obtain ⟨p, _⟩ := (exists_even_walk_genCayley_iff hα hs u v).mpr h; exact ⟨p⟩
    · obtain ⟨p, _⟩ := (exists_odd_walk_genCayley_iff hα hs u v).mpr h; exact ⟨p⟩

/-- For a nonempty generalized Cayley subset containing `a ∈ s`, `genCayley s α` is connected iff
`G` is covered by `H` and `a • H`, where `H = Subgroup.closure (s⁻¹ * s)`. -/
theorem connected_genCayley_iff_of_mem {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) {a : G} (ha : a ∈ s) :
    (genCayley s α).Connected ↔
      ∀ v : G, v ∈ Subgroup.closure (s⁻¹ * s) ∨ a⁻¹ * v ∈ Subgroup.closure (s⁻¹ * s) := by
  constructor
  · intro hconn v
    have hreach := (reachable_genCayley_iff hα hs 1 v).mp (hconn 1 v)
    simp only [inv_one, one_mul, map_one] at hreach
    rcases hreach with hv | ⟨b, hb, hbv⟩
    · exact Or.inl hv
    · have hab : a⁻¹ * b ∈ Subgroup.closure (s⁻¹ * s) :=
        Subgroup.subset_closure (Set.mul_mem_mul (Set.mem_inv.mpr (by simpa using ha)) hb)
      exact Or.inr (by simpa [mul_assoc] using Subgroup.mul_mem _ hab hbv)
  · intro hcov; refine ⟨fun u v ↦ ?_⟩
    have h1u : (genCayley s α).Reachable 1 u := by
      rw [reachable_genCayley_iff hα hs 1 u]
      simpa using (hcov u).elim Or.inl (fun h ↦ Or.inr ⟨a, ha, h⟩)
    have h1v : (genCayley s α).Reachable 1 v := by
      rw [reachable_genCayley_iff hα hs 1 v]
      simpa using (hcov v).elim Or.inl (fun h ↦ Or.inr ⟨a, ha, h⟩)
    exact h1u.symm.trans h1v

/-- Full connectedness criterion for `genCayley s α`. -/
theorem connected_genCayley_iff {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) :
    (genCayley s α).Connected ↔
      (s = ∅ ∧ Subsingleton G) ∨
        ∃ a ∈ s, ∀ v : G,
          v ∈ Subgroup.closure (s⁻¹ * s) ∨ a⁻¹ * v ∈ Subgroup.closure (s⁻¹ * s) := by
  by_cases hne : s.Nonempty
  · obtain ⟨a, ha⟩ := hne; rw [connected_genCayley_iff_of_mem hα hs ha]
    refine ⟨fun h ↦ Or.inr ⟨a, ha, h⟩, ?_⟩
    rintro (⟨rfl, _⟩ | ⟨b, hb, hcov⟩)
    · exact False.elim ha
    · intro v; rcases hcov v with hv | hbv
      · exact Or.inl hv
      · have hab : a⁻¹ * b ∈ Subgroup.closure (s⁻¹ * s) :=
          Subgroup.subset_closure (Set.mul_mem_mul (Set.mem_inv.mpr (by simpa using ha)) hb)
        exact Or.inr (by simpa [mul_assoc] using Subgroup.mul_mem _ hab hbv)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; constructor
    · intro hconn; refine Or.inl ⟨rfl, ⟨fun u v ↦ ?_⟩⟩
      have hreach := (reachable_genCayley_iff hα hs u v).mp (hconn u v)
      simp only [Set.mem_empty_iff_false, false_and, exists_false, or_false] at hreach
      have hbot : Subgroup.closure ((∅ : Set G)⁻¹ * ∅) = ⊥ := by simp
      rwa [hbot, Subgroup.mem_bot, inv_mul_eq_one] at hreach
    · rintro (⟨_, _⟩ | ⟨a, ha, _⟩)
      · exact ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩
      · exact False.elim ha

/-- Whenever `genCayley s α` is connected for a nonempty generalized Cayley subset `s`, the
two-step subgroup `Subgroup.closure (s⁻¹ * s)` has index dividing `2` in `G`. -/
theorem index_closure_inv_mul_dvd_two_of_connected {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) (hne : s.Nonempty)
    (hconn : (genCayley s α).Connected) :
    (Subgroup.closure (s⁻¹ * s)).index ∣ 2 := by
  obtain ⟨a, ha⟩ := hne
  have hcov := (connected_genCayley_iff_of_mem hα hs ha).mp hconn
  rw [Subgroup.index_dvd_two_iff]; refine ⟨a, fun b ↦ ?_⟩
  rcases hcov b⁻¹ with hb | hab
  · exact Or.inr ((Subgroup.inv_mem_iff _).mp hb)
  · exact Or.inl (by simpa [mul_inv_rev] using (Subgroup.inv_mem_iff _).mpr hab)

private lemma eq_of_even_walk_of_colorable_two {V : Type*} {H : SimpleGraph V}
    (c : H.Coloring (Fin 2)) :
    ∀ {u v : V} (p : H.Walk u v),
      (Even p.length → c u = c v) ∧ (Odd p.length → c u ≠ c v)
  | u, _, .nil => ⟨fun _ ↦ rfl, fun hodd ↦ by simp at hodd⟩
  | u, v, .cons (v := w) hadj q => by
    have hcuw : c u ≠ c w := c.valid hadj
    have ih := eq_of_even_walk_of_colorable_two c q
    refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · rw [Walk.length_cons, Nat.even_add_one] at heven
      have hcwv : c w ≠ c v := ih.2 (Nat.not_even_iff_odd.mp heven)
      have h0 : (c u).val < 2 := (c u).isLt; have h1 : (c w).val < 2 := (c w).isLt
      have h2 : (c v).val < 2 := (c v).isLt
      have hne1 : (c u).val ≠ (c w).val := Fin.val_ne_of_ne hcuw
      have hne2 : (c w).val ≠ (c v).val := Fin.val_ne_of_ne hcwv
      exact Fin.ext (by omega)
    · rw [Walk.length_cons, Nat.odd_add_one] at hodd
      have hcwv : c w = c v := ih.1 (Nat.not_odd_iff_even.mp hodd)
      rwa [← hcwv]

/-- A connected generalized Cayley graph `genCayley s α` (with `a ∈ s`) is bipartite iff
`a ∉ Subgroup.closure (s⁻¹ * s)`. -/
theorem Connected.isBipartite_genCayley_iff_notMem {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) {a : G} (ha : a ∈ s)
    (hconn : (genCayley s α).Connected) :
    (genCayley s α).IsBipartite ↔ a ∉ Subgroup.closure (s⁻¹ * s) := by
  let H := Subgroup.closure (s⁻¹ * s)
  constructor
  · rintro ⟨c⟩ haH
    obtain ⟨p, hp⟩ := (exists_even_walk_genCayley_iff hα hs 1 a).mpr (by simpa using haH)
    have hceq : c 1 = c a := (eq_of_even_walk_of_colorable_two c p).1 hp
    exact c.valid ((genCayley_adj_of_isGenCayleySubset hα hs 1 a).mpr (by simpa using ha)) hceq
  · intro haH
    have hdisj : Disjoint (H : Set G) {v : G | a⁻¹ * v ∈ H} := by
      rw [Set.disjoint_left]; intro v hv1 hv2
      exact haH (by simpa [mul_inv_rev] using Subgroup.mul_mem _ hv1 (Subgroup.inv_mem _ hv2))
    refine IsBipartiteWith.isBipartite (s := (H : Set G)) (t := {v : G | a⁻¹ * v ∈ H})
      ⟨hdisj, fun {u v} hadj ↦ ?_⟩
    rcases (connected_genCayley_iff_of_mem hα hs ha).mp hconn u with huH | hauH
    · refine Or.inl ⟨huH, ?_⟩
      obtain ⟨p, hp⟩ := (exists_even_walk_genCayley_iff hα hs 1 u).mpr (by simpa using huH)
      obtain ⟨b, hb, hbv⟩ := (exists_odd_walk_genCayley_iff hα hs 1 v).mp
        ⟨p.concat hadj, by simpa [Walk.length_concat, Nat.odd_add_one] using hp⟩
      simp only [map_one, one_mul] at hbv
      have hab : a⁻¹ * b ∈ H :=
        Subgroup.subset_closure (Set.mul_mem_mul (Set.mem_inv.mpr (by simpa using ha)) hb)
      simpa [mul_assoc] using Subgroup.mul_mem _ hab hbv
    · refine Or.inr ⟨hauH, ?_⟩
      obtain ⟨p, hp⟩ := (exists_odd_walk_genCayley_iff hα hs 1 u).mpr ⟨a, ha, by simpa using hauH⟩
      have heven : ∃ q : (genCayley s α).Walk 1 v, Even q.length :=
        ⟨p.concat hadj, by
          rw [Walk.length_concat, Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr hp⟩
      simpa using (exists_even_walk_genCayley_iff hα hs 1 v).mp heven

/-- For a connected generalized Cayley graph with `s.Nonempty`, bipartiteness is equivalent to
`Subgroup.closure (s⁻¹ * s)` having index `2`. -/
theorem Connected.isBipartite_genCayley_iff_index_eq_two {s : Set G} {α : MulAut G}
    (hα : α ^ 2 = 1) (hs : MulAut.IsGenCayleySubset α s) (hne : s.Nonempty)
    (hconn : (genCayley s α).Connected) :
    (genCayley s α).IsBipartite ↔ (Subgroup.closure (s⁻¹ * s)).index = 2 := by
  obtain ⟨a, ha⟩ := hne
  rw [Connected.isBipartite_genCayley_iff_notMem hα hs ha hconn]
  have hdvd := index_closure_inv_mul_dvd_two_of_connected hα hs ⟨a, ha⟩ hconn
  have hcov := (connected_genCayley_iff_of_mem hα hs ha).mp hconn
  constructor
  · intro haH
    have hne_one : (Subgroup.closure (s⁻¹ * s)).index ≠ 1 := by
      rw [ne_eq, Subgroup.index_eq_one]; exact fun htop ↦ haH (htop ▸ Subgroup.mem_top a)
    have hle : (Subgroup.closure (s⁻¹ * s)).index ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < (Subgroup.closure (s⁻¹ * s)).index :=
      Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hdvd)
    omega
  · intro hidx haH
    have htop : Subgroup.closure (s⁻¹ * s) = ⊤ := by
      rw [Subgroup.eq_top_iff']; intro v
      rcases hcov v with hv | hav
      · exact hv
      · simpa using Subgroup.mul_mem _ haH hav
    rw [Subgroup.index_eq_one.mpr htop] at hidx; omega

end Connectivity

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Automorphism of order `4` on `DihedralGroup 4` fixing rotations and shifting reflections by
`1`, used as a sharpness counterexample for `α ^ 2 = 1`. -/
def dihedralFourShiftAut : MulAut (DihedralGroup 4) where
  toFun
    | .r i => .r i
    | .sr j => .sr (j + 1)
  invFun
    | .r i => .r i
    | .sr j => .sr (j - 1)
  left_inv x := by cases x with | r i => rfl | sr j => simp
  right_inv x := by cases x with | r i => rfl | sr j => simp
  map_mul' x y := by cases x <;> cases y <;> simp <;> ring_nf

/-- Definitional unfolding of `SimpleGraph.dihedralFourShiftAut`. -/
theorem dihedralFourShiftAut_def :
    dihedralFourShiftAut =
      { toFun := fun x ↦ match x with | .r i => .r i | .sr j => .sr (j + 1)
        invFun := fun x ↦ match x with | .r i => .r i | .sr j => .sr (j - 1)
        left_inv := dihedralFourShiftAut.left_inv
        right_inv := dihedralFourShiftAut.right_inv
        map_mul' := dihedralFourShiftAut.map_mul' } :=
  rfl

@[simp, grind =]
theorem dihedralFourShiftAut_r (i : ZMod 4) : dihedralFourShiftAut (.r i) = .r i := rfl

@[simp, grind =]
theorem dihedralFourShiftAut_sr (j : ZMod 4) : dihedralFourShiftAut (.sr j) = .sr (j + 1) := rfl

private lemma zmodFourProdTwo_cast_neg_add (x : ZMod 4) :
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x +
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (-x) = 0 := by
  rw [map_neg, add_neg_cancel]

/-- Involutive automorphism `(x, y) ↦ (-x, y + (x mod 2))` on `Multiplicative (ZMod 4 × ZMod 2)`,
yielding a connected, `3`-regular, non-vertex-transitive generalized Cayley graph. -/
def zmodFourProdTwoInvAut : MulAut (Multiplicative (ZMod 4 × ZMod 2)) where
  toFun g := Multiplicative.ofAdd (- (Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2 +
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd g).1)
  invFun g := Multiplicative.ofAdd (- (Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2 +
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd g).1)
  left_inv g := by
    apply Multiplicative.toAdd.injective; ext
    · simp
    · simp only [toAdd_ofAdd, add_assoc]; rw [zmodFourProdTwo_cast_neg_add, add_zero]
  right_inv g := by
    apply Multiplicative.toAdd.injective; ext
    · simp
    · simp only [toAdd_ofAdd, add_assoc]; rw [zmodFourProdTwo_cast_neg_add, add_zero]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective; ext
    · simp [add_comm]
    · simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, map_add]; ring_nf

/-- Definitional unfolding of `SimpleGraph.zmodFourProdTwoInvAut`. -/
theorem zmodFourProdTwoInvAut_def :
    zmodFourProdTwoInvAut =
      { toFun := fun g ↦ Multiplicative.ofAdd (- (Multiplicative.toAdd g).1,
          (Multiplicative.toAdd g).2 +
            ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd g).1)
        invFun := fun g ↦ Multiplicative.ofAdd (- (Multiplicative.toAdd g).1,
          (Multiplicative.toAdd g).2 +
            ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd g).1)
        left_inv := zmodFourProdTwoInvAut.left_inv
        right_inv := zmodFourProdTwoInvAut.right_inv
        map_mul' := zmodFourProdTwoInvAut.map_mul' } :=
  rfl

@[simp, grind =]
theorem zmodFourProdTwoInvAut_apply (x : ZMod 4) (y : ZMod 2) :
    zmodFourProdTwoInvAut (Multiplicative.ofAdd (x, y)) =
      Multiplicative.ofAdd (-x, y + ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x) :=
  rfl

/-- Positive witness on `Multiplicative (ZMod 4)` under inversion: `s = {ofAdd 1}` is a
generalized Cayley subset that is not closed under inversion (`s⁻¹ ≠ s`), and produces a
`1`-regular generalized Cayley graph. -/
theorem isGenCayleySubset_zmodFour_inv_witness :
    let α : MulAut (Multiplicative (ZMod 4)) := MulEquiv.inv _
    let s : Set (Multiplicative (ZMod 4)) := {Multiplicative.ofAdd 1}
    α ^ 2 = 1 ∧ MulAut.IsGenCayleySubset α s ∧ s⁻¹ ≠ s ∧ (genCayley s α).IsRegularOfDegree 1 := by
  intro α s
  have hα : α ^ 2 = 1 := MulAut.sq_eq_one_iff_forall.mpr fun x ↦ inv_inv x
  have hs : MulAut.IsGenCayleySubset α s := by
    rw [MulAut.isGenCayleySubset_mulEquivInv_iff, Set.disjoint_singleton_left]
    rintro ⟨g, hg⟩
    have hg' : 2 * Multiplicative.toAdd g = 1 := by
      simpa [sq, two_mul] using congrArg Multiplicative.toAdd hg
    generalize Multiplicative.toAdd g = a at hg'; fin_cases a <;> revert hg' <;> decide
  have hne : s⁻¹ ≠ s := by
    intro h; have hmem : (Multiplicative.ofAdd 3 : Multiplicative (ZMod 4)) ∈ s⁻¹ := by
      rw [Set.mem_inv]; change Multiplicative.ofAdd (-3 : ZMod 4) = Multiplicative.ofAdd 1; decide
    rw [h] at hmem; exact (by decide : (3 : ZMod 4) ≠ 1) (congrArg Multiplicative.toAdd hmem)
  exact ⟨hα, hs, hne, by simpa [s] using isRegularOfDegree_genCayley_ncard hα hs⟩

/-- Sharpness witness for `Disjoint s (MulAut.omegaSet α)`: on `Multiplicative (ZMod 4)` under
inversion, `s = {ofAdd 2}` meets `omegaSet α`, fails `IsGenCayleySubset`, and fails regularity
(`degree (ofAdd 0) = 1 ≠ 0 = degree (ofAdd 1)`). -/
theorem not_isRegularOfDegree_zmodFour_omega_witness :
    let α : MulAut (Multiplicative (ZMod 4)) := MulEquiv.inv _
    let s : Set (Multiplicative (ZMod 4)) := {Multiplicative.ofAdd 2}
    Multiplicative.ofAdd 2 ∈ MulAut.omegaSet α ∧ ¬ MulAut.IsGenCayleySubset α s ∧
      (genCayley s α).degree (Multiplicative.ofAdd 0) = 1 ∧
      (genCayley s α).degree (Multiplicative.ofAdd 1) = 0 := by
  intro α s
  have hω : Multiplicative.ofAdd 2 ∈ MulAut.omegaSet α :=
    MulAut.mem_omegaSet_mulEquivInv_iff.mpr ⟨Multiplicative.ofAdd 1, by decide⟩
  have hdeg0 : (genCayley s α).degree (Multiplicative.ofAdd 0) = 1 := by
    have hnbr : (genCayley s α).neighborFinset (Multiplicative.ofAdd 0) =
        {Multiplicative.ofAdd 2} := by
      ext v; rw [mem_neighborFinset, Finset.mem_singleton, genCayley_adj]
      obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective v; fin_cases x <;> decide
    rw [degree, hnbr, Finset.card_singleton]
  have hdeg1 : (genCayley s α).degree (Multiplicative.ofAdd 1) = 0 := by
    have hnbr : (genCayley s α).neighborFinset (Multiplicative.ofAdd 1) = ∅ := by
      ext v; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false, genCayley_adj]
      obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective v; fin_cases x <;> decide
    rw [degree, hnbr, Finset.card_empty]
  exact ⟨hω, fun hs ↦ hs.notMem_omegaSet rfl hω, hdeg0, hdeg1⟩

/-- Non-abelian witness on `DihedralGroup 4` with `α = MulAut.conj (DihedralGroup.sr 0)`:
`α ^ 2 = 1`, `omegaSet α = {r 0, r 2}`, and `s = {r 1, sr 0}` is a generalized Cayley subset with
`s⁻¹ ≠ s` that generates `DihedralGroup 4` (`Subgroup.closure s = ⊤`), yet `genCayley s α` is
`2`-regular and disconnected. -/
theorem dihedralFour_disconnected_genCayley_witness :
    let α : MulAut (DihedralGroup 4) := MulAut.conj (.sr 0)
    let s : Set (DihedralGroup 4) := {.r 1, .sr 0}
    α ^ 2 = 1 ∧ MulAut.omegaSet α = {.r 0, .r 2} ∧ MulAut.IsGenCayleySubset α s ∧ s⁻¹ ≠ s ∧
      Subgroup.closure s = ⊤ ∧ (genCayley s α).IsRegularOfDegree 2 ∧
      ¬ (genCayley s α).Connected := by
  intro α s
  have hα : α ^ 2 = 1 := MulAut.sq_eq_one_iff_forall.mpr fun x ↦ by
    cases x <;> simp [α, MulAut.conj_apply]
  have hω : MulAut.omegaSet α = {.r 0, .r 2} := by
    ext x; rw [MulAut.mem_omegaSet_iff]; constructor
    · rintro ⟨g, rfl⟩; rcases g with i | i <;> fin_cases i <;> decide
    · rintro (rfl | rfl) <;> [exact ⟨.r 0, by decide⟩; exact ⟨.r 1, by decide⟩]
  have hs : MulAut.IsGenCayleySubset α s := by
    rw [MulAut.isGenCayleySubset_iff_of_sq_eq_one hα]; refine ⟨?_, ?_⟩
    · rw [hω, Set.disjoint_left]; rintro x (rfl | rfl) (h | h) <;> cases h
    · rintro x (rfl | rfl) <;> [exact Or.inl (by decide); exact Or.inr (by decide)]
  have hne : s⁻¹ ≠ s := by
    intro h
    have hmem : (DihedralGroup.r 3 : DihedralGroup 4) ∈ s⁻¹ := by
      rw [Set.mem_inv]; exact Or.inl (by decide)
    rw [h] at hmem; rcases hmem with hmem | hmem <;> revert hmem <;> decide
  have hgen : Subgroup.closure s = ⊤ := by
    rw [Subgroup.eq_top_iff']
    have hr1 : (.r 1 : DihedralGroup 4) ∈ Subgroup.closure s :=
      Subgroup.subset_closure (Or.inl rfl)
    have hsr0 : (.sr 0 : DihedralGroup 4) ∈ Subgroup.closure s :=
      Subgroup.subset_closure (Or.inr rfl)
    have hr2 : (.r 2 : DihedralGroup 4) ∈ Subgroup.closure s := Subgroup.mul_mem _ hr1 hr1
    have hr3 : (.r 3 : DihedralGroup 4) ∈ Subgroup.closure s := Subgroup.inv_mem _ hr1
    rintro (i | j)
    · fin_cases i <;> first | exact Subgroup.one_mem _ | exact hr1 | exact hr2 | exact hr3
    · fin_cases j <;> first | exact hsr0 | exact Subgroup.mul_mem _ hsr0 hr1 |
        exact Subgroup.mul_mem _ hsr0 hr2 | exact Subgroup.mul_mem _ hsr0 hr3
  have hreg : (genCayley s α).IsRegularOfDegree 2 := by
    have hcard : s.ncard = 2 := by dsimp [s]; exact Set.ncard_pair (by decide)
    simpa [hcard] using isRegularOfDegree_genCayley_ncard hα hs
  have hnot_conn : ¬ (genCayley s α).Connected := by
    intro hconn
    have hdvd := index_closure_inv_mul_dvd_two_of_connected hα hs ⟨.r 1, Or.inl rfl⟩ hconn
    have hsub : s⁻¹ * s = {DihedralGroup.r 0, DihedralGroup.sr 1} := by
      ext x; simp only [Set.mem_mul, Set.mem_inv, s, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rcases a with i | i <;> fin_cases i <;> rcases b with j | j <;> fin_cases j <;>
          revert ha hb <;> decide
      · rintro (rfl | rfl) <;>
          [exact ⟨.sr 0, by decide, .sr 0, Or.inr rfl, by decide⟩;
           exact ⟨.r 3, by decide, .sr 0, Or.inr rfl, by decide⟩]
    let K : Subgroup (DihedralGroup 4) :=
      { carrier := {DihedralGroup.r 0, DihedralGroup.sr 1}, one_mem' := Or.inl rfl
        mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide
        inv_mem' := by rintro a (rfl | rfl) <;> decide }
    have hcl : Subgroup.closure (s⁻¹ * s) ≤ K := by
      rw [Subgroup.closure_le, hsub]; intro _ hx; exact hx
    have hcard_cl : Nat.card (Subgroup.closure (s⁻¹ * s)) ≤ 2 := by
      have hK : Nat.card K = 2 := by
        change Nat.card ({DihedralGroup.r 0, DihedralGroup.sr 1} : Set (DihedralGroup 4)) = 2
        rw [Nat.card_coe_set_eq]; exact Set.ncard_pair (by decide)
      exact hK ▸ Nat.card_le_card_of_injective (Subgroup.inclusion hcl)
        (Subgroup.inclusion_injective hcl)
    have hmul := (Subgroup.closure (s⁻¹ * s)).index_mul_card
    have hcardG : Nat.card (DihedralGroup 4) = 8 := by rw [Nat.card_eq_fintype_card]; decide
    have hidx_le : (Subgroup.closure (s⁻¹ * s)).index ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hprod : (Subgroup.closure (s⁻¹ * s)).index *
        Nat.card (Subgroup.closure (s⁻¹ * s)) ≤ 2 * 2 := Nat.mul_le_mul hidx_le hcard_cl
    omega
  exact ⟨hα, hω, hs, hne, hgen, hreg, hnot_conn⟩

/-- Sharpness witness for `α ^ 2 = 1`: on `DihedralGroup 4`, `dihedralFourShiftAut` satisfies
`IsGenCayleySubset dihedralFourShiftAut {r 2}` yet `dihedralFourShiftAut ^ 2 ≠ 1`, adjacency fails
the one-sided characterization (`Adj (sr 0) (sr 1)` while `(α (sr 0))⁻¹ * sr 1 ∉ {r 2}`), and the
graph is not regular (`degree (sr 0) = 2 ≠ 1 = degree (r 0)`). -/
theorem dihedralFour_nonInvolutive_sharpness_witness :
    let α := dihedralFourShiftAut
    let s : Set (DihedralGroup 4) := {.r 2}
    α ^ 2 ≠ 1 ∧ MulAut.IsGenCayleySubset α s ∧ (genCayley s α).Adj (.sr 0) (.sr 1) ∧
      (α (.sr 0))⁻¹ * (.sr 1) ∉ s ∧ (genCayley s α).degree (.r 0) = 1 ∧
      (genCayley s α).degree (.sr 0) = 2 := by
  intro α s
  have hα : α ^ 2 ≠ 1 := fun h ↦
    (by decide : α (α (.sr 0)) ≠ .sr 0) (MulAut.apply_apply_of_sq_eq_one h (.sr 0))
  have hs : MulAut.IsGenCayleySubset α s := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · intro x hx ⟨g, hg⟩; rw [Set.mem_singleton_iff] at hx; subst hx
      rcases g with i | i <;> fin_cases i <;> revert hg <;> decide
    · ext x; simp only [Set.mem_image, Set.mem_inv, s, Set.mem_singleton_iff]; constructor
      · rintro ⟨y, rfl, rfl⟩; decide
      · intro hx; exact ⟨.r 2, rfl, by rw [← inv_inv x, hx]; decide⟩
  have hadj : (genCayley s α).Adj (.sr 0) (.sr 1) := by
    rw [genCayley_adj]; exact ⟨by decide, Or.inr (by decide)⟩
  have hdeg_r : (genCayley s α).degree (.r 0) = 1 := by
    have hnbr : (genCayley s α).neighborFinset (.r 0) = {.r 2} := by
      ext v; rw [mem_neighborFinset, Finset.mem_singleton, genCayley_adj]
      rcases v with i | i <;> fin_cases i <;> decide
    rw [degree, hnbr, Finset.card_singleton]
  have hdeg_sr : (genCayley s α).degree (.sr 0) = 2 := by
    have hnbr : (genCayley s α).neighborFinset (.sr 0) = {.sr 1, .sr 3} := by
      ext v; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, genCayley_adj]
      rcases v with i | i <;> fin_cases i <;> decide
    rw [degree, hnbr, Finset.card_pair (by decide)]
  exact ⟨hα, hs, hadj, by decide, hdeg_r, hdeg_sr⟩

/-- Positive non-Cayley witness on `Multiplicative (ZMod 4 × ZMod 2)`: with
`α = zmodFourProdTwoInvAut` and `s = {ofAdd (1, 0), ofAdd (1, 1), ofAdd (2, 0)}`, the graph
`genCayley (s : Set _) α` is `3`-regular and connected, yet not vertex-transitive (`ofAdd (0, 0)`
lies in fewer triangles than `ofAdd (1, 0)`), hence cannot be isomorphic to any Cayley graph. -/
theorem zmodFourProdTwo_nonVertexTransitive_witness :
    let α := zmodFourProdTwoInvAut
    let s : Finset (Multiplicative (ZMod 4 × ZMod 2)) :=
      {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (2, 0)}
    α ^ 2 = 1 ∧ MulAut.IsGenCayleySubset α (s : Set _) ∧
      (s : Set (Multiplicative (ZMod 4 × ZMod 2)))⁻¹ ≠ (s : Set _) ∧
      (genCayley (s : Set _) α).IsRegularOfDegree 3 ∧ (genCayley (s : Set _) α).Connected ∧
      ¬ ∃ φ : genCayley (s : Set _) α ≃g genCayley (s : Set _) α,
        φ (Multiplicative.ofAdd (0, 0)) = Multiplicative.ofAdd (1, 0) := by
  intro α s
  have hα : α ^ 2 = 1 := MulAut.sq_eq_one_iff_forall.mpr fun x ↦ α.left_inv x
  have hω : MulAut.omegaSet α = {Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (2, 1)} := by
    ext x; rw [MulAut.mem_omegaSet_iff]; obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    constructor
    · rintro ⟨g, hg⟩; obtain ⟨⟨c, d⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
      fin_cases c <;> fin_cases d <;> revert a b hg <;> decide
    · rintro (h | h) <;> [exact ⟨Multiplicative.ofAdd (0, 0), by rw [h]; decide⟩;
        exact ⟨Multiplicative.ofAdd (1, 0), by rw [h]; decide⟩]
  have hs : MulAut.IsGenCayleySubset α (s : Set _) := by
    rw [MulAut.isGenCayleySubset_iff_of_sq_eq_one hα]; refine ⟨?_, ?_⟩
    · rw [hω, Set.disjoint_left]; intro x hx hmem
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> rcases hmem with h | h <;>
        have h' := congrArg Multiplicative.toAdd h <;> revert h' <;> decide
    · intro x hx; simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> decide
  have hne : (s : Set (Multiplicative (ZMod 4 × ZMod 2)))⁻¹ ≠ (s : Set _) := by
    intro h
    have hmem : (Multiplicative.ofAdd (3, 0) : Multiplicative (ZMod 4 × ZMod 2)) ∈
        (s : Set (Multiplicative (ZMod 4 × ZMod 2)))⁻¹ := by
      rw [Set.mem_inv]; change Multiplicative.ofAdd (- (3, 0) : ZMod 4 × ZMod 2) ∈ s; decide
    rw [h] at hmem; revert hmem; decide
  have hcard : (s : Set (Multiplicative (ZMod 4 × ZMod 2))).ncard = 3 := by
    rw [Set.ncard_coe_finset]; decide
  have hreg : (genCayley (s : Set _) α).IsRegularOfDegree 3 := by
    simpa [hcard] using isRegularOfDegree_genCayley_ncard hα hs
  have hconn : (genCayley (s : Set _) α).Connected := by
    have ha : (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 4 × ZMod 2)) ∈
        (s : Set _) := by simp [s]
    rw [connected_genCayley_iff_of_mem hα hs ha]
    have h01 : Multiplicative.ofAdd (0, 1) ∈
        Subgroup.closure ((s : Set (Multiplicative (ZMod 4 × ZMod 2)))⁻¹ * (s : Set _)) :=
      (by decide : (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 4 × ZMod 2))⁻¹ *
        Multiplicative.ofAdd (1, 1) = Multiplicative.ofAdd (0, 1)) ▸ Subgroup.subset_closure
          (Set.mul_mem_mul (Set.mem_inv.mpr (by simp [s])) (by simp [s]))
    have h10 : Multiplicative.ofAdd (1, 0) ∈
        Subgroup.closure ((s : Set (Multiplicative (ZMod 4 × ZMod 2)))⁻¹ * (s : Set _)) :=
      (by decide : (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 4 × ZMod 2))⁻¹ *
        Multiplicative.ofAdd (2, 0) = Multiplicative.ofAdd (1, 0)) ▸ Subgroup.subset_closure
          (Set.mul_mem_mul (Set.mem_inv.mpr (by simp [s])) (by simp [s]))
    have h20 : Multiplicative.ofAdd (2, 0) ∈
        Subgroup.closure ((s : Set (Multiplicative (ZMod 4 × ZMod 2)))⁻¹ * (s : Set _)) :=
      (by decide : (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 4 × ZMod 2)) *
        Multiplicative.ofAdd (1, 0) = Multiplicative.ofAdd (2, 0)) ▸ Subgroup.mul_mem _ h10 h10
    have h30 : Multiplicative.ofAdd (3, 0) ∈
        Subgroup.closure ((s : Set (Multiplicative (ZMod 4 × ZMod 2)))⁻¹ * (s : Set _)) :=
      (by decide : (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 4 × ZMod 2))⁻¹ =
        Multiplicative.ofAdd (3, 0)) ▸ Subgroup.inv_mem _ h10
    intro v; refine Or.inl ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective v; fin_cases a <;> fin_cases b <;> first
      | exact Subgroup.one_mem _ | exact h01 | exact h10 | exact h20 | exact h30
      | exact (by decide : (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 4 × ZMod 2)) *
          Multiplicative.ofAdd (0, 1) = Multiplicative.ofAdd (1, 1)) ▸ Subgroup.mul_mem _ h10 h01
      | exact (by decide : (Multiplicative.ofAdd (2, 0) : Multiplicative (ZMod 4 × ZMod 2)) *
          Multiplicative.ofAdd (0, 1) = Multiplicative.ofAdd (2, 1)) ▸ Subgroup.mul_mem _ h20 h01
      | exact (by decide : (Multiplicative.ofAdd (3, 0) : Multiplicative (ZMod 4 × ZMod 2)) *
          Multiplicative.ofAdd (0, 1) = Multiplicative.ofAdd (3, 1)) ▸ Subgroup.mul_mem _ h30 h01
  have hnot_vt : ¬ ∃ φ : genCayley (s : Set _) α ≃g genCayley (s : Set _) α,
      φ (Multiplicative.ofAdd (0, 0)) = Multiplicative.ofAdd (1, 0) := by
    rintro ⟨φ, hφ⟩
    let G0 := genCayley (s : Set _) α
    let adjPairs (u : Multiplicative (ZMod 4 × ZMod 2)) : Finset
        (Multiplicative (ZMod 4 × ZMod 2) × Multiplicative (ZMod 4 × ZMod 2)) :=
      (G0.neighborFinset u ×ˢ G0.neighborFinset u).filter fun p ↦ G0.Adj p.1 p.2
    have hcard_eq : (adjPairs (Multiplicative.ofAdd (0, 0))).card =
        (adjPairs (Multiplicative.ofAdd (1, 0))).card := by
      rw [← hφ]; refine Finset.card_bij (fun p _ ↦ (φ p.1, φ p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [adjPairs, Finset.mem_filter, Finset.mem_product, mem_neighborFinset] at hp ⊢
        exact ⟨⟨φ.map_rel_iff.mpr hp.1.1, φ.map_rel_iff.mpr hp.1.2⟩, φ.map_rel_iff.mpr hp.2⟩
      · intro _ _ _ _ hp
        exact Prod.ext (φ.injective (congrArg Prod.fst hp)) (φ.injective (congrArg Prod.snd hp))
      · intro q hq
        simp only [adjPairs, Finset.mem_filter, Finset.mem_product, mem_neighborFinset] at hq ⊢
        exact ⟨(φ.symm q.1, φ.symm q.2), ⟨⟨by simpa using φ.symm.map_rel_iff.mpr hq.1.1,
          by simpa using φ.symm.map_rel_iff.mpr hq.1.2⟩, φ.symm.map_rel_iff.mpr hq.2⟩, by simp⟩
    have hc0 : (adjPairs (Multiplicative.ofAdd (0, 0))).card = 2 := by decide
    have hc1 : (adjPairs (Multiplicative.ofAdd (1, 0))).card = 4 := by decide
    omega
  exact ⟨hα, hs, hne, hreg, hconn, hnot_vt⟩

end Witnesses

end SimpleGraph
