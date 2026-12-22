/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.SchurRing.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Order.Setoid.Partition

/-!
# Schur Rings over Finite Groups

This module develops the foundational algebraic theory of **Schur rings** (or **S-rings**) over a
finite group `Γ`, specialized from `Algebra.SchurRing ℤ Γ` in `PaperLib.Algebra.SchurRing.Defs`.

## Main declarations

* `SchurRing.simpleQuantity`, `SchurRing.groupInv`, `SchurRing.levelSet`: simple quantities,
  group-ring inversion, and Schur–Wielandt level-set elements.
* `SchurRing`, `SchurRing.toAlgebra`, `SchurRing.ofAlgebra`, `SchurRing.basicSets`,
  `SchurRing.basicElements`, `SchurRing.rank`: Schur rings, bridge to `Algebra.SchurRing ℤ Γ`,
  intrinsic canonical basic partition, basis elements `𝓑[S]`, and rank.
* `SchurRing.mem_iff_const_on_basicSets`, `SchurRing.simpleQuantity_mem_iff`,
  `SchurRing.linearIndependent_simpleQuantity_basicSets`, `SchurRing.existsUnique_zsmul_basicSets`:
  blockwise constancy, simple-quantity union decomposition, and unique integer coordinates.
* `SchurRing.IsIsolated`, `SchurRing.isolatedSubgroup`, `SchurRing.IsTrivial`,
  `SchurRing.isTrivial_of_closure_eq_top`, `SchurRing.mem_basicElements_or_isolated_of_pair`,
  `SchurRing.isolated_or_pair_mem_basicElements_of_triple`: isolated elements and pair/triple basis
  dichotomies.
* `SchurRing.structConst`, `SchurRing.coeff_mul_simpleQuantity`,
  `SchurRing.mul_simpleQuantity_eq_finsum`: structure constants and convolution product expansion.
* `SchurRing.levelSet_mem`, `SchurRing.ofLevelSetClosed`: the Schur–Wielandt principle and
  level-set subring constructor.
* `SchurRing.instCompleteLattice`, `SchurRing.le_iff_basicSets_refines`,
  `SchurRing.isTrivial_iff_eq_top`, `SchurRing.closure`, `SchurRing.ofElement`, `SchurRing.ofSet`:
  complete lattice structure, partition-refinement duality, and generated Schur rings `⟨⟨C⟩⟩`.
* `SchurRing.ofMulAutSubgroup`, `SchurRing.conjClasses`,
  `SchurRing.bot_lt_conjClasses_dihedralGroup_three`,
  `SchurRing.conjClasses_lt_top_dihedralGroup_three`: automorphism-orbit and conjugacy-class Schur
  rings and strict lattice separation on `DihedralGroup 3`.

## References

* Josef Lauri, Jonathan Ebejer, *Using Schur Rings to Produce GRRs for Dihedral Groups*,
  arXiv:2401.02305 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open scoped Pointwise

namespace SchurRing

private theorem eq_pair_of_subset_triple {α : Type*} {B : Set α} {a b c : α} (hsub : B ⊆ {a, b, c})
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∉ B) : B = {a, b} := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · have hw' := hsub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw' ⊢
    rcases hw' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hw hc
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> assumption

/-! ### 1. Simple Quantities, Group-Ring Inversion, and Schur–Wielandt Level Sets -/

section SimpleQuantity
variable {Γ : Type*} [Finite Γ]

/-- The **simple quantity** `B̄ = ∑_{g ∈ B} g` in `MonoidAlgebra ℤ Γ` associated to `B : Set Γ`. -/
@[expose]
def simpleQuantity (B : Set Γ) : MonoidAlgebra ℤ Γ :=
  Algebra.SchurRing.simpleQuantity ℤ (Set.toFinite B).toFinset

/-- Definitional unfolding of `SchurRing.simpleQuantity`. -/
theorem simpleQuantity_def (B : Set Γ) :
    simpleQuantity B =
      MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (Set.indicator B 1)) := by
  ext g; classical
  change (Algebra.SchurRing.simpleQuantity ℤ (Set.toFinite B).toFinset).coeff g =
    (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (Set.indicator B 1))).coeff g
  rw [Algebra.SchurRing.coeff_simpleQuantity]
  by_cases hg : g ∈ B
  · simp [hg]
  · simp [hg]

/-- Coefficient evaluation of `SchurRing.simpleQuantity`. -/
@[simp, grind =] theorem coeff_simpleQuantity (B : Set Γ) (g : Γ) :
    (simpleQuantity B).coeff g = Set.indicator B (1 : Γ → ℤ) g := by
  classical
  simp only [simpleQuantity, Algebra.SchurRing.coeff_simpleQuantity, Set.Finite.mem_toFinset,
    Set.indicator_apply, Pi.one_apply]

/-- For `g ∈ B`, the coefficient of `g` in `simpleQuantity B` is `1`. -/
theorem coeff_simpleQuantity_of_mem {B : Set Γ} {g : Γ} (hg : g ∈ B) :
    (simpleQuantity B).coeff g = 1 :=
  Algebra.SchurRing.coeff_simpleQuantity_of_mem ((Set.toFinite B).mem_toFinset.mpr hg)

/-- For `g ∉ B`, the coefficient of `g` in `simpleQuantity B` is `0`. -/
theorem coeff_simpleQuantity_of_notMem {B : Set Γ} {g : Γ} (hg : g ∉ B) :
    (simpleQuantity B).coeff g = 0 :=
  Algebra.SchurRing.coeff_simpleQuantity_of_notMem
    (mt (Set.toFinite B).mem_toFinset.mp hg)

/-- The simple quantity of the empty set is `0`. -/
@[simp] theorem simpleQuantity_empty : simpleQuantity (∅ : Set Γ) = 0 := by
  simp [simpleQuantity]

/-- The simple quantity of a singleton `{g}` is `MonoidAlgebra.single g 1`. -/
@[simp] theorem simpleQuantity_singleton (g : Γ) :
    simpleQuantity ({g} : Set Γ) = MonoidAlgebra.single g 1 := by
  have hfin : (Set.toFinite ({g} : Set Γ)).toFinset = {g} := by ext x; simp
  rw [simpleQuantity, hfin, Algebra.SchurRing.simpleQuantity_singleton]

/-- Disjoint subsets have additive simple quantities. -/
theorem simpleQuantity_union_of_disjoint {A B : Set Γ} (h : Disjoint A B) :
    simpleQuantity (A ∪ B) = simpleQuantity A + simpleQuantity B := by
  classical
  have hfin : (Set.toFinite (A ∪ B)).toFinset =
      (Set.toFinite A).toFinset ∪ (Set.toFinite B).toFinset := by ext x; simp
  have hdisj : Disjoint (Set.toFinite A).toFinset (Set.toFinite B).toFinset :=
    Finset.disjoint_iff_ne.mpr fun a ha b hb ↦
      h.ne_of_mem ((Set.toFinite A).mem_toFinset.mp ha) ((Set.toFinite B).mem_toFinset.mp hb)
  rw [simpleQuantity, hfin, Algebra.SchurRing.simpleQuantity_union_of_disjoint hdisj]; rfl

/-- For `x ≠ y`, the simple quantity of `{x, y}` is `single x 1 + single y 1`. -/
theorem simpleQuantity_pair {x y : Γ} (hxy : x ≠ y) :
    simpleQuantity ({x, y} : Set Γ) = MonoidAlgebra.single x 1 + MonoidAlgebra.single y 1 := by
  rw [Set.insert_eq, simpleQuantity_union_of_disjoint (Set.disjoint_singleton.mpr hxy),
    simpleQuantity_singleton, simpleQuantity_singleton]

/-- For pairwise distinct `x, y, z`, the simple quantity of `{x, y, z}` is the sum of their three
basis elements. -/
theorem simpleQuantity_triple {x y z : Γ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    simpleQuantity ({x, y, z} : Set Γ) =
      MonoidAlgebra.single x 1 + MonoidAlgebra.single y 1 + MonoidAlgebra.single z 1 := by
  have heq : ({x, y, z} : Set Γ) = {x, y} ∪ {z} := by
    ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto
  have hdisj : Disjoint ({x, y} : Set Γ) {z} := by
    rw [Set.disjoint_singleton_right, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hxz.symm, hyz.symm⟩
  rw [heq, simpleQuantity_union_of_disjoint hdisj, simpleQuantity_pair hxy,
    simpleQuantity_singleton]

/-- Indexed finite disjoint union law for simple quantities. -/
theorem simpleQuantity_biUnion_of_pairwiseDisjoint {ι : Type*} {s : Finset ι} {f : ι → Set Γ}
    (hs : (s : Set ι).PairwiseDisjoint f) :
    simpleQuantity (⋃ i ∈ s, f i) = ∑ i ∈ s, simpleQuantity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      simpleQuantity_empty, Finset.sum_empty]
  | insert a s ha ih =>
    have hs' : (s : Set ι).PairwiseDisjoint f :=
      hs.subset (by rw [Finset.coe_insert]; exact Set.subset_insert a s)
    have hdisj : Disjoint (f a) (⋃ i ∈ s, f i) := Set.disjoint_iUnion₂_right.mpr fun b hb ↦
      hs (by simp only [Finset.coe_insert, Set.mem_insert_iff, true_or])
        (by simp only [Finset.coe_insert, Set.mem_insert_iff]; exact Or.inr hb)
        (ne_of_mem_of_not_mem hb ha).symm
    rw [Finset.set_biUnion_insert, simpleQuantity_union_of_disjoint hdisj, ih hs',
      Finset.sum_insert ha]

/-- Setwise disjoint union law for simple quantities. -/
theorem simpleQuantity_sUnion_of_pairwiseDisjoint {Q : Set (Set Γ)} (hQ : Q.PairwiseDisjoint id) :
    simpleQuantity (⋃₀ Q) = ∑ᶠ B ∈ Q, simpleQuantity B := by
  have hfin : Q.Finite := Set.toFinite Q
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have heq : ⋃₀ Q = ⋃ B ∈ hfin.toFinset, B := by
    ext x; simp only [Set.mem_sUnion, Set.Finite.mem_toFinset, Set.mem_iUnion, exists_prop]
  rw [heq]
  exact simpleQuantity_biUnion_of_pairwiseDisjoint fun B₁ h₁ B₂ h₂ hne ↦
    hQ (hfin.mem_toFinset.mp h₁) (hfin.mem_toFinset.mp h₂) hne

/-- The simple quantity of `(B : Set Γ)` for `B : Finset Γ` is `∑ g ∈ B, single g 1`. -/
theorem simpleQuantity_coe_finset (B : Finset Γ) :
    simpleQuantity (B : Set Γ) = ∑ g ∈ B, MonoidAlgebra.single g 1 := by
  have hfin : (Set.toFinite (B : Set Γ)).toFinset = B := by ext x; simp
  rw [simpleQuantity, hfin, Algebra.SchurRing.simpleQuantity_def]

/-- Two subsets of `Γ` have equal simple quantities iff they are equal. -/
@[simp] theorem simpleQuantity_inj {A B : Set Γ} : simpleQuantity A = simpleQuantity B ↔ A = B := by
  rw [simpleQuantity, simpleQuantity, Algebra.SchurRing.simpleQuantity_inj]
  exact ⟨fun h ↦ Set.ext fun g ↦ by
    have := Finset.ext_iff.mp h g; simpa using this, fun h ↦ by subst h; rfl⟩

/-- Injectivity of `SchurRing.simpleQuantity`. -/
theorem simpleQuantity_injective : Function.Injective (simpleQuantity (Γ := Γ)) :=
  fun _ _ ↦ simpleQuantity_inj.mp

end SimpleQuantity

section GroupInv
variable {Γ : Type*} [Group Γ]

/-- **Group-ring inversion** on `MonoidAlgebra ℤ Γ`, sending each basis element `g` to `g⁻¹`. -/
@[expose]
def groupInv : MonoidAlgebra ℤ Γ ≃+ MonoidAlgebra ℤ Γ where
  toFun := Algebra.SchurRing.invMap
  invFun := Algebra.SchurRing.invMap
  left_inv := Algebra.SchurRing.invMap_invMap
  right_inv := Algebra.SchurRing.invMap_invMap
  map_add' := Algebra.SchurRing.invMap_add

/-- Definitional unfolding of `SchurRing.groupInv`. -/
theorem groupInv_def :
    (groupInv (Γ := Γ)) = MonoidAlgebra.coeffAddEquiv.trans
      ((Finsupp.domCongr (Equiv.inv Γ)).trans MonoidAlgebra.coeffAddEquiv.symm) := by
  ext r g
  change (Algebra.SchurRing.invMap r).coeff g = _
  rw [Algebra.SchurRing.coeff_invMap]
  simp only [AddEquiv.trans_apply, MonoidAlgebra.coeffAddEquiv_apply,
    MonoidAlgebra.coeffAddEquiv_symm_apply, MonoidAlgebra.coeff_ofCoeff, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain]
  simpa using (Finsupp.mapDomain_apply_of_injective inv_injective r.coeff g⁻¹).symm

/-- Coefficient evaluation of `SchurRing.groupInv`. -/
@[simp, grind =] theorem coeff_groupInv (r : MonoidAlgebra ℤ Γ) (g : Γ) :
    (groupInv r).coeff g = r.coeff g⁻¹ :=
  Algebra.SchurRing.coeff_invMap r g

/-- Action of `SchurRing.groupInv` on `MonoidAlgebra.single`. -/
@[simp] theorem groupInv_single (g : Γ) (z : ℤ) :
    groupInv (MonoidAlgebra.single g z) = MonoidAlgebra.single g⁻¹ z :=
  Algebra.SchurRing.invMap_single g z

/-- `SchurRing.groupInv` fixes `1`. -/
@[simp] theorem groupInv_one : groupInv (1 : MonoidAlgebra ℤ Γ) = 1 :=
  Algebra.SchurRing.invMap_one

/-- `SchurRing.groupInv` is an involution. -/
@[simp] theorem groupInv_groupInv (r : MonoidAlgebra ℤ Γ) : groupInv (groupInv r) = r :=
  Algebra.SchurRing.invMap_invMap r

/-- The inverse equivalence of `SchurRing.groupInv` is `groupInv` itself. -/
@[simp] theorem groupInv_symm : (groupInv (Γ := Γ)).symm = groupInv := rfl

/-- Group-ring inversion is an anti-automorphism for multiplication. -/
theorem groupInv_mul (x y : MonoidAlgebra ℤ Γ) : groupInv (x * y) = groupInv y * groupInv x :=
  Algebra.SchurRing.invMap_mul x y

/-- `SchurRing.groupInv` maps `simpleQuantity B` to `simpleQuantity B⁻¹`. -/
@[simp] theorem groupInv_simpleQuantity [Finite Γ] (B : Set Γ) :
    groupInv (simpleQuantity B) = simpleQuantity B⁻¹ := by
  have hdual : Algebra.SchurRing.dual (Set.toFinite B).toFinset =
      (Set.toFinite B⁻¹).toFinset := by
    ext g; simp
  exact (Algebra.SchurRing.invMap_simpleQuantity (Set.toFinite B).toFinset).trans
    (congrArg (Algebra.SchurRing.simpleQuantity ℤ) hdual)

private theorem coeff_domCongr_apply (φ : MulAut Γ) (r : MonoidAlgebra ℤ Γ) (g : Γ) :
    ((MonoidAlgebra.domCongr ℤ ℤ φ) r).coeff g = r.coeff (φ.symm g) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, MonoidAlgebra.coeff_zero, zero_apply]
  | add x y ihx ihy => simp only [map_add, MonoidAlgebra.coeff_add, add_apply, ihx, ihy]
  | single a z =>
    classical
    simp only [MonoidAlgebra.domCongr_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have heq : (g = φ a) ↔ (φ.symm g = a) := (φ.toEquiv.symm_apply_eq).symm
    simp only [heq]

/-- The **structure constant** `β(B₁, B₂; B₃)` counting factorizations `x * y = g` (`g ∈ B₃`). -/
@[expose]
def structConst (B₁ B₂ B₃ : Set Γ) : ℕ :=
  sSup ((fun g ↦ {p : Γ × Γ | p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ p.1 * p.2 = g}.ncard) '' B₃)

/-- Definitional unfolding of `SchurRing.structConst`. -/
theorem structConst_def (B₁ B₂ B₃ : Set Γ) :
    structConst B₁ B₂ B₃ =
      sSup ((fun g ↦ {p : Γ × Γ | p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ p.1 * p.2 = g}.ncard) '' B₃) := rfl

end GroupInv

section LevelSet
variable {Γ : Type*} [Finite Γ]

/-- The **Schur–Wielandt level set** simple quantity `Λ_k(r) = ∑_{r_g = k} g` of `r` at `k : ℤ`. -/
@[expose]
def levelSet (r : MonoidAlgebra ℤ Γ) (k : ℤ) : MonoidAlgebra ℤ Γ :=
  simpleQuantity {g : Γ | r.coeff g = k}

/-- Definitional unfolding of `SchurRing.levelSet`. -/
theorem levelSet_def (r : MonoidAlgebra ℤ Γ) (k : ℤ) :
    levelSet r k = simpleQuantity {g : Γ | r.coeff g = k} := rfl

/-- Coefficient evaluation of `SchurRing.levelSet`. -/
@[simp, grind =] theorem coeff_levelSet (r : MonoidAlgebra ℤ Γ) (k : ℤ) (g : Γ) :
    (levelSet r k).coeff g = Set.indicator {x : Γ | r.coeff x = k} (1 : Γ → ℤ) g :=
  coeff_simpleQuantity _ g

/-- Rewrite `levelSet r k` as `simpleQuantity A` when `{g : Γ | r.coeff g = k} = A`. -/
theorem levelSet_eq_simpleQuantity {r : MonoidAlgebra ℤ Γ} {k : ℤ} {A : Set Γ}
    (hA : {g : Γ | r.coeff g = k} = A) : levelSet r k = simpleQuantity A := by rw [levelSet_def, hA]

end LevelSet
end SchurRing

/-! ### 2. Definition of `SchurRing Γ`, Canonical Basic Partition, and Isolated Subgroup -/

/-- A **Schur ring** (or **S-ring**) over a finite group `Γ` is a specialization of
`Algebra.SchurRing ℤ Γ`, realizing a unital `ℤ`-subring of `MonoidAlgebra ℤ Γ` spanned over `ℤ` by
the simple quantities of an inversion-closed partition of `Γ` containing `{1}`. -/
@[expose]
def SchurRing (Γ : Type*) [Group Γ] [inst : Finite Γ] : Type _ :=
  let _ := inst
  Algebra.SchurRing ℤ Γ

namespace SchurRing
section BasicAPI
variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- View a finite-group integral Schur ring `S : SchurRing Γ` as `Algebra.SchurRing ℤ Γ`. -/
@[expose]
def toAlgebra (S : SchurRing Γ) : Algebra.SchurRing ℤ Γ := S

/-- View an `Algebra.SchurRing ℤ Γ` as `SchurRing Γ`. -/
@[expose]
def ofAlgebra (A : Algebra.SchurRing ℤ Γ) : SchurRing Γ := A

@[simp] theorem toAlgebra_ofAlgebra (A : Algebra.SchurRing ℤ Γ) :
    toAlgebra (ofAlgebra A) = A := rfl

@[simp] theorem ofAlgebra_toAlgebra (S : SchurRing Γ) :
    ofAlgebra (toAlgebra S) = S := rfl

/-- The underlying `ℤ`-subring of `MonoidAlgebra ℤ Γ` associated to `S`. -/
@[expose]
def toSubring (S : SchurRing Γ) : Subring (MonoidAlgebra ℤ Γ) :=
  (toAlgebra S).toSubalgebra.toSubring

/-- `SetLike` instance identifying a Schur ring with its carrier in `MonoidAlgebra ℤ Γ`. -/
instance instSetLike : SetLike (SchurRing Γ) (MonoidAlgebra ℤ Γ) where
  coe S := S.toSubring
  coe_injective _ _ h :=
    Algebra.SchurRing.toSubalgebra_injective
      (Subalgebra.toSubring_injective (SetLike.coe_injective h))

/-- Extensionality for `SchurRing Γ` via underlying subrings. -/
@[ext]
theorem ext {S₁ S₂ : SchurRing Γ} (h : S₁.toSubring = S₂.toSubring) : S₁ = S₂ :=
  Algebra.SchurRing.toSubalgebra_injective (Subalgebra.toSubring_injective h)

/-- Partial order on `SchurRing Γ` given by set inclusion. -/
instance instPartialOrder : PartialOrder (SchurRing Γ) := .ofSetLike (SchurRing Γ)

/-- Membership in `S.toSubring` coincides with membership in `S`. -/
@[simp, grind =] theorem mem_toSubring {S : SchurRing Γ} {r : MonoidAlgebra ℤ Γ} :
    r ∈ S.toSubring ↔ r ∈ S := Iff.rfl

/-- Membership in `S : SchurRing Γ` coincides with membership in `S.toAlgebra`. -/
theorem mem_toAlgebra_iff {S : SchurRing Γ} {r : MonoidAlgebra ℤ Γ} :
    r ∈ S.toAlgebra ↔ r ∈ S := Iff.rfl

/-- Coercion of `S.toSubring` to `Set` coincides with coercion of `S`. -/
@[simp] theorem coe_toSubring (S : SchurRing Γ) :
    (S.toSubring : Set (MonoidAlgebra ℤ Γ)) = (S : Set (MonoidAlgebra ℤ Γ)) := rfl

/-- Injectivity of `SchurRing.toSubring`. -/
theorem toSubring_injective :
    Function.Injective (SchurRing.toSubring : SchurRing Γ → Subring (MonoidAlgebra ℤ Γ)) :=
  fun _ _ ↦ SchurRing.ext

/-- Zero belongs to every Schur ring. -/
theorem zero_mem (S : SchurRing Γ) : (0 : MonoidAlgebra ℤ Γ) ∈ S := S.toSubring.zero_mem

/-- The multiplicative identity `1` belongs to every Schur ring. -/
theorem one_mem (S : SchurRing Γ) : (1 : MonoidAlgebra ℤ Γ) ∈ S := S.toSubring.one_mem

/-- Closure of a Schur ring under addition. -/
theorem add_mem (S : SchurRing Γ) {x y : MonoidAlgebra ℤ Γ} (hx : x ∈ S) (hy : y ∈ S) :
    x + y ∈ S := S.toSubring.add_mem hx hy

/-- Closure of a Schur ring under negation. -/
theorem neg_mem (S : SchurRing Γ) {x : MonoidAlgebra ℤ Γ} (hx : x ∈ S) : -x ∈ S :=
  S.toSubring.neg_mem hx

/-- Closure of a Schur ring under subtraction. -/
theorem sub_mem (S : SchurRing Γ) {x y : MonoidAlgebra ℤ Γ} (hx : x ∈ S) (hy : y ∈ S) :
    x - y ∈ S := S.toSubring.sub_mem hx hy

/-- Closure of a Schur ring under group-ring multiplication. -/
theorem mul_mem (S : SchurRing Γ) {x y : MonoidAlgebra ℤ Γ} (hx : x ∈ S) (hy : y ∈ S) :
    x * y ∈ S := S.toSubring.mul_mem hx hy

/-- Closure of a Schur ring under natural-number powers. -/
theorem pow_mem (S : SchurRing Γ) {x : MonoidAlgebra ℤ Γ} (hx : x ∈ S) (n : ℕ) :
    x ^ n ∈ S := S.toSubring.pow_mem hx n

/-- Closure of a Schur ring under `ℤ`-scalar multiplication. -/
theorem zsmul_mem (S : SchurRing Γ) {x : MonoidAlgebra ℤ Γ} (hx : x ∈ S) (n : ℤ) :
    n • x ∈ S := S.toSubring.zsmul_mem hx n

/-- Closure of a Schur ring under list sums. -/
theorem list_sum_mem (S : SchurRing Γ) {l : List (MonoidAlgebra ℤ Γ)} (hl : ∀ x ∈ l, x ∈ S) :
    l.sum ∈ S := S.toSubring.list_sum_mem hl

/-- Closure of a Schur ring under `Finset` sums. -/
theorem finset_sum_mem (S : SchurRing Γ) {ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℤ Γ)
    (hf : ∀ i ∈ s, f i ∈ S) : ∑ i ∈ s, f i ∈ S := S.toSubring.sum_mem hf

/-- The canonical family of **basic sets** of a Schur ring `S`, lifted from
`S.toAlgebra.basicSets`. -/
@[expose]
def basicSets (S : SchurRing Γ) : Set (Set Γ) :=
  (fun D : Finset Γ ↦ (D : Set Γ)) '' S.toAlgebra.basicSets

omit [Group Γ] in
private theorem simpleQuantity_coe_eq (D : Finset Γ) :
    simpleQuantity (D : Set Γ) = Algebra.SchurRing.simpleQuantity ℤ D := by
  have hfin : (Set.toFinite (D : Set Γ)).toFinset = D := by ext x; simp
  rw [simpleQuantity, hfin]

omit [Group Γ] in
private theorem mem_span_simpleQuantity_set_iff_const {P : Set (Set Γ)} (hP : Setoid.IsPartition P)
    {r : MonoidAlgebra ℤ Γ} :
    r ∈ Submodule.span ℤ (simpleQuantity '' P) ↔
      ∀ B ∈ P, ∀ x ∈ B, ∀ y ∈ B, r.coeff x = r.coeff y := by
  let P' : Set (Finset Γ) := (fun B : Set Γ ↦ (Set.toFinite B).toFinset) '' P
  have hnonempty : ∀ D ∈ P', D.Nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    have hne : B.Nonempty := Set.ne_empty_iff_nonempty.mp fun h ↦ hP.1 (h ▸ hB)
    exact (Set.toFinite B).toFinset_nonempty.mpr hne
  have hdisj : P'.PairwiseDisjoint (fun D ↦ (D : Set Γ)) := by
    rintro _ ⟨B₁, h₁, rfl⟩ _ ⟨B₂, h₂, rfl⟩ hne
    have hBne : B₁ ≠ B₂ := fun h ↦ hne (by subst h; rfl)
    change Disjoint ((Set.toFinite B₁).toFinset : Set Γ) ((Set.toFinite B₂).toFinset : Set Γ)
    rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    exact hP.pairwiseDisjoint h₁ h₂ hBne
  have hcover : ∀ g : Γ, ∃ D ∈ P', g ∈ D := fun g ↦ by
    obtain ⟨B, ⟨hB, hgB⟩, _⟩ := hP.2 g
    exact ⟨(Set.toFinite B).toFinset, ⟨B, hB, rfl⟩, (Set.toFinite B).mem_toFinset.mpr hgB⟩
  have himg : simpleQuantity '' P = Algebra.SchurRing.simpleQuantity ℤ '' P' := by
    ext x; constructor
    · rintro ⟨B, hB, rfl⟩; exact ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩; exact ⟨B, hB, rfl⟩
  rw [himg, Algebra.SchurRing.mem_span_simpleQuantity_iff_const P' hnonempty hdisj hcover]
  constructor
  · intro h B hBP x hx y hy
    exact h _ ⟨B, hBP, rfl⟩ x ((Set.toFinite B).mem_toFinset.mpr hx)
      y ((Set.toFinite B).mem_toFinset.mpr hy)
  · rintro h _ ⟨B, hBP, rfl⟩ x hx y hy
    exact h B hBP x ((Set.toFinite B).mem_toFinset.mp hx)
      y ((Set.toFinite B).mem_toFinset.mp hy)

/-- If `P` is any partition whose simple quantities span `S`, then `r ∈ S` iff `r` has constant
coefficients on every block `B ∈ P`. -/
theorem mem_iff_const_of_isPartition {S : SchurRing Γ} {P : Set (Set Γ)} (hP : Setoid.IsPartition P)
    (hspan : (S : Set (MonoidAlgebra ℤ Γ)) =
      (Submodule.span ℤ (simpleQuantity '' P) : Set (MonoidAlgebra ℤ Γ)))
    {r : MonoidAlgebra ℤ Γ} : r ∈ S ↔ ∀ B ∈ P, ∀ x ∈ B, ∀ y ∈ B, r.coeff x = r.coeff y := by
  change r ∈ (S : Set (MonoidAlgebra ℤ Γ)) ↔ _
  rw [hspan]; exact mem_span_simpleQuantity_set_iff_const hP

/-- If `P` is any partition whose simple quantities span `S`, then `simpleQuantity A ∈ S` iff `A`
is a union of blocks of `P`. -/
theorem simpleQuantity_mem_iff_of_isPartition {S : SchurRing Γ} {P : Set (Set Γ)}
    (hP : Setoid.IsPartition P)
    (hspan : (S : Set (MonoidAlgebra ℤ Γ)) =
      (Submodule.span ℤ (simpleQuantity '' P) : Set (MonoidAlgebra ℤ Γ)))
    {A : Set Γ} : simpleQuantity A ∈ S ↔ ∃ Q ⊆ P, ⋃₀ Q = A := by
  rw [mem_iff_const_of_isPartition hP hspan]
  refine ⟨fun hconst ↦ ⟨{B ∈ P | B ⊆ A}, fun B hB ↦ hB.1, Set.Subset.antisymm
    (fun x ⟨B, hB, hxB⟩ ↦ hB.2 hxB) fun x hxA ↦ ?_⟩, ?_⟩
  · obtain ⟨B, ⟨hBP, hxB⟩, _⟩ := hP.2 x
    refine ⟨B, ⟨hBP, fun y hyB ↦ ?_⟩, hxB⟩
    have heq := (coeff_simpleQuantity_of_mem hxA).symm.trans (hconst B hBP x hxB y hyB)
    by_contra hyA; exact one_ne_zero (heq.trans (coeff_simpleQuantity_of_notMem hyA))
  · rintro ⟨Q, hQP, rfl⟩ B hBP x hxB y hyB
    by_cases hxQ : x ∈ ⋃₀ Q
    · rcases hxQ with ⟨C, hCQ, hxC⟩
      have hBC : B = C := (hP.2 x).unique ⟨hBP, hxB⟩ ⟨hQP hCQ, hxC⟩
      have hxQ' : x ∈ ⋃₀ Q := ⟨C, hCQ, hxC⟩
      have hyQ : y ∈ ⋃₀ Q := ⟨C, hCQ, hBC ▸ hyB⟩
      rw [coeff_simpleQuantity_of_mem hxQ', coeff_simpleQuantity_of_mem hyQ]
    · have hyQ : y ∉ ⋃₀ Q := fun ⟨C, hCQ, hyC⟩ ↦
        hxQ ⟨C, hCQ, ((hP.2 y).unique ⟨hBP, hyB⟩ ⟨hQP hCQ, hyC⟩) ▸ hxB⟩
      rw [coeff_simpleQuantity_of_notMem hxQ, coeff_simpleQuantity_of_notMem hyQ]

/-- The basic sets of a Schur ring `S` form a partition of `Γ`. -/
theorem isPartition_basicSets (S : SchurRing Γ) : Setoid.IsPartition S.basicSets := by
  refine ⟨?_, fun g ↦ ?_⟩
  · rintro ⟨D, hD, hne⟩
    exact (S.toAlgebra.nonempty_of_mem D hD).ne_empty (Finset.coe_eq_empty.mp hne)
  · refine ⟨(S.toAlgebra.basicSet g : Set Γ),
      ⟨⟨S.toAlgebra.basicSet g, S.toAlgebra.basicSet_mem g, rfl⟩,
        S.toAlgebra.mem_basicSet_self g⟩,
      fun _ ⟨⟨D, hD, hDB⟩, hgD⟩ ↦ ?_⟩
    dsimp only at hDB; subst hDB; rw [S.toAlgebra.basicSet_eq_of_mem hD hgD]

/-- Every basic set of a Schur ring is nonempty. -/
theorem nonempty_of_mem_basicSets {S : SchurRing Γ} {B : Set Γ} (hB : B ∈ S.basicSets) :
    B.Nonempty := by
  obtain ⟨D, hD, rfl⟩ := hB; exact S.toAlgebra.nonempty_of_mem D hD

/-- Every group element `g : Γ` belongs to a unique basic set of `S`. -/
theorem existsUnique_mem_basicSets (S : SchurRing Γ) (g : Γ) : ∃! B ∈ S.basicSets, g ∈ B :=
  S.isPartition_basicSets.2 g

/-- Two basic sets sharing an element are equal. -/
theorem eq_of_mem_basicSets {S : SchurRing Γ} {B₁ B₂ : Set Γ} {g : Γ}
    (h₁ : B₁ ∈ S.basicSets) (h₂ : B₂ ∈ S.basicSets) (hg₁ : g ∈ B₁) (hg₂ : g ∈ B₂) : B₁ = B₂ :=
  (S.existsUnique_mem_basicSets g).unique ⟨h₁, hg₁⟩ ⟨h₂, hg₂⟩

/-- Distinct basic sets of a Schur ring are disjoint. -/
theorem pairwiseDisjoint_basicSets (S : SchurRing Γ) : S.basicSets.PairwiseDisjoint id :=
  S.isPartition_basicSets.pairwiseDisjoint

/-- The basic sets of `S` cover `Γ`. -/
@[simp] theorem sUnion_basicSets (S : SchurRing Γ) : ⋃₀ S.basicSets = Set.univ :=
  S.isPartition_basicSets.sUnion_eq_univ

/-- The identity singleton `{1}` is a basic set of every Schur ring. -/
theorem singleton_one_mem_basicSets (S : SchurRing Γ) : ({1} : Set Γ) ∈ S.basicSets :=
  ⟨{1}, S.toAlgebra.one_mem_basicSets, by simp⟩

/-- The basic sets of a Schur ring are closed under elementwise group inversion. -/
theorem inv_mem_basicSets {S : SchurRing Γ} {B : Set Γ} (hB : B ∈ S.basicSets) :
    B⁻¹ ∈ S.basicSets := by
  obtain ⟨D, hD, rfl⟩ := hB
  refine ⟨Algebra.SchurRing.dual D, S.toAlgebra.dual_mem_basicSets D hD, ?_⟩
  ext g; simp

/-- The simple quantity of every basic set belongs to `S`. -/
theorem simpleQuantity_mem_of_mem_basicSets {S : SchurRing Γ} {B : Set Γ} (hB : B ∈ S.basicSets) :
    simpleQuantity B ∈ S := by
  obtain ⟨D, hD, rfl⟩ := hB
  rw [simpleQuantity_coe_eq]
  exact S.toAlgebra.simpleQuantity_mem_of_mem_basicSets hD

/-- The `ℤ`-linear span of simple quantities of `S.basicSets` equals `S`. -/
theorem coe_eq_span_basicSets (S : SchurRing Γ) :
    (S : Set (MonoidAlgebra ℤ Γ)) =
      (Submodule.span ℤ (simpleQuantity '' S.basicSets) : Set (MonoidAlgebra ℤ Γ)) := by
  have himg : simpleQuantity '' S.basicSets =
      Algebra.SchurRing.simpleQuantity ℤ '' S.toAlgebra.basicSets := by
    ext r; constructor
    · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩; exact ⟨D, hD, (simpleQuantity_coe_eq D).symm⟩
    · rintro ⟨D, hD, rfl⟩; exact ⟨(D : Set Γ), ⟨D, hD, rfl⟩, simpleQuantity_coe_eq D⟩
  rw [himg]; rfl

/-- Existence of a partition of `Γ` containing `{1}` and closed under group inversion whose
simple quantities span `S.toSubring` over `ℤ`. -/
theorem exists_partition' (S : SchurRing Γ) :
    ∃ P : Set (Set Γ), Setoid.IsPartition P ∧ ({1} : Set Γ) ∈ P ∧
      (∀ B ∈ P, B⁻¹ ∈ P) ∧
      (S.toSubring : Set (MonoidAlgebra ℤ Γ)) =
        (Submodule.span ℤ (SchurRing.simpleQuantity '' P) : Set (MonoidAlgebra ℤ Γ)) :=
  ⟨S.basicSets, S.isPartition_basicSets, S.singleton_one_mem_basicSets,
    fun _ ↦ S.inv_mem_basicSets, S.coe_eq_span_basicSets⟩

/-- `r : MonoidAlgebra ℤ Γ` belongs to `S` iff its coefficients are constant on `S.basicSets`. -/
theorem mem_iff_const_on_basicSets {S : SchurRing Γ} {r : MonoidAlgebra ℤ Γ} :
    r ∈ S ↔ ∀ B ∈ S.basicSets, ∀ x ∈ B, ∀ y ∈ B, r.coeff x = r.coeff y := by
  rw [← mem_toAlgebra_iff, S.toAlgebra.mem_iff_const_on_basicSets]
  exact ⟨fun h _ ⟨D, hD, hDB⟩ x hx y hy ↦ by dsimp only at hDB; subst hDB; exact h D hD x hx y hy,
    fun h D hD x hx y hy ↦ h (D : Set Γ) ⟨D, hD, rfl⟩ x hx y hy⟩

/-- A simple quantity `simpleQuantity A` lies in `S` iff `A` is a union of basic sets of `S`. -/
theorem simpleQuantity_mem_iff {S : SchurRing Γ} {A : Set Γ} :
    simpleQuantity A ∈ S ↔ ∃ Q ⊆ S.basicSets, ⋃₀ Q = A :=
  simpleQuantity_mem_iff_of_isPartition S.isPartition_basicSets S.coe_eq_span_basicSets

/-- Definitional unfolding of `SchurRing.basicSets`. -/
theorem basicSets_def (S : SchurRing Γ) :
    S.basicSets = {B : Set Γ | B.Nonempty ∧ simpleQuantity B ∈ S ∧
      ∀ A : Set Γ, A.Nonempty → A ⊆ B → simpleQuantity A ∈ S → A = B} := by
  ext B; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hB ↦ ⟨S.nonempty_of_mem_basicSets hB, S.simpleQuantity_mem_of_mem_basicSets hB,
      ?_⟩, ?_⟩
  · rintro A ⟨x, hxA⟩ hAB hAS
    obtain ⟨Q, hQS, hQA⟩ := simpleQuantity_mem_iff.mp hAS
    rcases (hQA ▸ hxA : x ∈ ⋃₀ Q) with ⟨C, hCQ, hxC⟩
    have hCB : C = B := S.eq_of_mem_basicSets (hQS hCQ) hB hxC (hAB hxA)
    exact Set.Subset.antisymm hAB fun y hyB ↦ hQA ▸ ⟨C, hCQ, hCB.symm ▸ hyB⟩
  · rintro ⟨⟨x, hxB⟩, hBS, hmin⟩
    obtain ⟨Q, hQS, hQB⟩ := simpleQuantity_mem_iff.mp hBS
    rcases (hQB ▸ hxB : x ∈ ⋃₀ Q) with ⟨C, hCQ, hxC⟩
    have hCP : C ∈ S.basicSets := hQS hCQ
    exact hmin C ⟨x, hxC⟩ (fun y hyC ↦ hQB ▸ ⟨C, hCQ, hyC⟩)
      (S.simpleQuantity_mem_of_mem_basicSets hCP) ▸ hCP

/-- Every partition `P` whose simple quantities span `S` equals `S.basicSets`. -/
theorem basicSets_eq_of_isPartition {S : SchurRing Γ} {P : Set (Set Γ)} (hP : Setoid.IsPartition P)
    (hspan : (S : Set (MonoidAlgebra ℤ Γ)) =
      (Submodule.span ℤ (simpleQuantity '' P) : Set (MonoidAlgebra ℤ Γ))) : S.basicSets = P := by
  ext B; rw [basicSets_def]; simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun hBP ↦ ?_⟩
  · rintro ⟨⟨x, hxB⟩, hBS, hmin⟩
    obtain ⟨Q, hQP, hQB⟩ := (simpleQuantity_mem_iff_of_isPartition hP hspan).mp hBS
    rcases (hQB ▸ hxB : x ∈ ⋃₀ Q) with ⟨C, hCQ, hxC⟩
    have hCP : C ∈ P := hQP hCQ
    have hCS : simpleQuantity C ∈ S := (simpleQuantity_mem_iff_of_isPartition hP hspan).mpr
      ⟨{C}, Set.singleton_subset_iff.mpr hCP, Set.sUnion_singleton C⟩
    exact hmin C ⟨x, hxC⟩ (fun y hyC ↦ hQB ▸ ⟨C, hCQ, hyC⟩) hCS ▸ hCP
  · refine ⟨Set.ne_empty_iff_nonempty.mp fun h ↦ hP.1 (h ▸ hBP),
      (simpleQuantity_mem_iff_of_isPartition hP hspan).mpr
        ⟨{B}, Set.singleton_subset_iff.mpr hBP, Set.sUnion_singleton B⟩, ?_⟩
    rintro A ⟨x, hxA⟩ hAB hAS
    obtain ⟨Q, hQP, hQA⟩ := (simpleQuantity_mem_iff_of_isPartition hP hspan).mp hAS
    rcases (hQA ▸ hxA : x ∈ ⋃₀ Q) with ⟨C, hCQ, hxC⟩
    have hCB : C = B := (hP.2 x).unique ⟨hQP hCQ, hxC⟩ ⟨hBP, hAB hxA⟩
    exact Set.Subset.antisymm hAB fun y hyB ↦ hQA ▸ ⟨C, hCQ, hCB.symm ▸ hyB⟩

/-- The all-group simple quantity `simpleQuantity Set.univ` belongs to every Schur ring `S`. -/
theorem univ_mem (S : SchurRing Γ) : simpleQuantity (Set.univ : Set Γ) ∈ S :=
  simpleQuantity_mem_iff.mpr ⟨S.basicSets, Set.Subset.rfl, S.sUnion_basicSets⟩

/-- Every Schur ring is closed under `SchurRing.groupInv`. -/
theorem groupInv_mem (S : SchurRing Γ) {r : MonoidAlgebra ℤ Γ} (hr : r ∈ S) : groupInv r ∈ S :=
  S.toAlgebra.invMap_mem hr

/-- Two Schur rings with the same basic sets are equal. -/
theorem ext_basicSets {S₁ S₂ : SchurRing Γ} (h : S₁.basicSets = S₂.basicSets) : S₁ = S₂ := by
  ext r; simp only [mem_toSubring, mem_iff_const_on_basicSets, h]

/-- Equality of `basicSets` characterizes equality of Schur rings. -/
@[simp] theorem basicSets_inj {S₁ S₂ : SchurRing Γ} : S₁.basicSets = S₂.basicSets ↔ S₁ = S₂ :=
  ⟨ext_basicSets, fun h ↦ h ▸ rfl⟩

/-- The set of **basic elements** (basis `𝓑[S]`) of a Schur ring `S`. -/
@[expose]
def basicElements (S : SchurRing Γ) : Set (MonoidAlgebra ℤ Γ) := simpleQuantity '' S.basicSets

/-- Definitional unfolding of `SchurRing.basicElements`. -/
theorem basicElements_def (S : SchurRing Γ) : S.basicElements = simpleQuantity '' S.basicSets :=
  rfl

/-- Membership characterization for `SchurRing.basicElements`. -/
@[simp, grind =] theorem mem_basicElements_iff {S : SchurRing Γ} {r : MonoidAlgebra ℤ Γ} :
    r ∈ S.basicElements ↔ ∃ B ∈ S.basicSets, simpleQuantity B = r := Iff.rfl

/-- `simpleQuantity B` is a basic element of `S` iff `B ∈ S.basicSets`. -/
theorem simpleQuantity_mem_basicElements_iff {S : SchurRing Γ} {B : Set Γ} :
    simpleQuantity B ∈ S.basicElements ↔ B ∈ S.basicSets := simpleQuantity_injective.mem_set_image

/-- Every basic element of `S` belongs to `S`. -/
theorem basicElements_subset (S : SchurRing Γ) :
    S.basicElements ⊆ (S : Set (MonoidAlgebra ℤ Γ)) := by
  rintro _ ⟨B, hB, rfl⟩; exact simpleQuantity_mem_of_mem_basicSets hB

/-- The **rank** of a Schur ring `S`, defined as `S.basicSets.ncard`. -/
@[expose]
def rank (S : SchurRing Γ) : ℕ := S.basicSets.ncard

/-- Definitional unfolding of `SchurRing.rank`. -/
theorem rank_def (S : SchurRing Γ) : S.rank = S.basicSets.ncard := rfl

/-- Every Schur ring over a finite group has positive rank. -/
theorem rank_pos (S : SchurRing Γ) : 0 < S.rank :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨{1}, S.singleton_one_mem_basicSets⟩

/-- The rank of any Schur ring over `Γ` is at most `Nat.card Γ`. -/
theorem rank_le_card (S : SchurRing Γ) : S.rank ≤ Nat.card Γ := by
  rw [rank_def, ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective
    (fun B : S.basicSets ↦
        (S.nonempty_of_mem_basicSets B.property).some) fun B₁ B₂ h ↦ Subtype.ext ?_
  dsimp only at h
  exact S.eq_of_mem_basicSets B₁.property B₂.property
      (S.nonempty_of_mem_basicSets B₁.property).some_mem
    (h ▸ (S.nonempty_of_mem_basicSets B₂.property).some_mem)

private theorem coeff_finsum_basicSets (S : SchurRing Γ) (α : S.basicSets → ℤ)
    {B₀ : S.basicSets} {g : Γ} (hg : g ∈ B₀.val) :
    (∑ᶠ B : S.basicSets, α B • simpleQuantity B.val).coeff g = α B₀ := by
  classical
  cases nonempty_fintype S.basicSets
  rw [finsum_eq_sum_of_fintype, MonoidAlgebra.coeff_sum, sum_apply, Finset.sum_eq_single B₀]
  · simp only [MonoidAlgebra.coeff_smul, smul_apply, coeff_simpleQuantity_of_mem hg,
      smul_eq_mul, mul_one]
  · intro B _ hne
    have hdisj : Disjoint B.val B₀.val :=
      S.pairwiseDisjoint_basicSets B.property B₀.property (Subtype.coe_ne_coe.mpr hne)
    simp only [MonoidAlgebra.coeff_smul, smul_apply,
      coeff_simpleQuantity_of_notMem (Set.disjoint_right.mp hdisj hg), smul_zero]
  · exact fun habs ↦ absurd (Finset.mem_univ B₀) habs

/-- The family of simple quantities indexed by `S.basicSets` is `ℤ`-linearly independent. -/
theorem linearIndependent_simpleQuantity_basicSets (S : SchurRing Γ) :
    LinearIndependent ℤ (fun B : S.basicSets ↦ simpleQuantity B.val) := by
  rw [linearIndependent_iff']; intro s g hsum B hBs
  obtain ⟨x, hxB⟩ := S.nonempty_of_mem_basicSets B.property
  have hx := congrArg (fun r : MonoidAlgebra ℤ Γ ↦ r.coeff x) hsum
  rw [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.coeff_zero, zero_apply,
    Finset.sum_eq_single B] at hx
  · simpa only [MonoidAlgebra.coeff_smul, smul_apply, coeff_simpleQuantity_of_mem hxB,
      smul_eq_mul, mul_one] using hx
  · intro C _ hCB
    have hdisj : Disjoint C.val B.val :=
      S.pairwiseDisjoint_basicSets C.property B.property (Subtype.coe_ne_coe.mpr hCB)
    rw [MonoidAlgebra.coeff_smul, smul_apply,
      coeff_simpleQuantity_of_notMem (Set.disjoint_right.mp hdisj hxB), smul_zero]
  · exact fun habs ↦ absurd hBs habs

/-- Every `r ∈ S` admits a unique integer coordinate family `α : S.basicSets → ℤ` with
`∑ᶠ B : S.basicSets, α B • simpleQuantity B.1 = r`. -/
theorem existsUnique_zsmul_basicSets (S : SchurRing Γ) {r : MonoidAlgebra ℤ Γ} (hr : r ∈ S) :
    ∃! α : S.basicSets → ℤ, (∑ᶠ B : S.basicSets, α B • simpleQuantity B.val) = r := by
  have hconst := mem_iff_const_on_basicSets.mp hr
  refine ⟨fun B ↦ r.coeff (S.nonempty_of_mem_basicSets B.property).some, ?_, fun α hα ↦ ?_⟩
  · ext g; obtain ⟨B₀, ⟨hB₀, hgB₀⟩, _⟩ := S.existsUnique_mem_basicSets g
    rw [coeff_finsum_basicSets S _ (B₀ := ⟨B₀, hB₀⟩) hgB₀]
    exact hconst B₀ hB₀ _ (S.nonempty_of_mem_basicSets hB₀).some_mem g hgB₀
  · ext B; rw [← hα, coeff_finsum_basicSets S α (S.nonempty_of_mem_basicSets B.property).some_mem]

/-! ### 3. Isolated Elements, Trivial Schur Rings, and Partition Decomposition Helpers -/

/-- If `B ∈ S.basicSets`, `simpleQuantity A ∈ S`, and `B` meets `A`, then `B ⊆ A`. -/
theorem subset_of_mem_basicSets_of_simpleQuantity_mem {S : SchurRing Γ} {B A : Set Γ} {x : Γ}
    (hB : B ∈ S.basicSets) (hA : simpleQuantity A ∈ S) (hx : x ∈ B ∩ A) : B ⊆ A := by
  intro y hyB
  have heq := (coeff_simpleQuantity_of_mem hx.2).symm.trans
    (mem_iff_const_on_basicSets.mp hA B hB x hx.1 y hyB)
  by_contra hyA; exact one_ne_zero (heq.trans (coeff_simpleQuantity_of_notMem hyA))

/-- A group element `γ : Γ` is **isolated** in `S` if `single γ 1 ∈ S.basicElements`. -/
@[expose]
def IsIsolated (S : SchurRing Γ) (γ : Γ) : Prop := MonoidAlgebra.single γ 1 ∈ S.basicElements

/-- Definitional unfolding of `SchurRing.IsIsolated`. -/
theorem isIsolated_def (S : SchurRing Γ) (γ : Γ) :
    S.IsIsolated γ = (MonoidAlgebra.single γ 1 ∈ S.basicElements) := rfl

/-- `γ` is isolated in `S` iff `{γ} ∈ S.basicSets`. -/
@[grind =] theorem isIsolated_iff_singleton_mem_basicSets {S : SchurRing Γ} {γ : Γ} :
    S.IsIsolated γ ↔ ({γ} : Set Γ) ∈ S.basicSets := by
  rw [isIsolated_def, ← simpleQuantity_singleton, simpleQuantity_mem_basicElements_iff]

/-- An element `γ : Γ` is isolated in `S` iff `MonoidAlgebra.single γ 1 ∈ S`. -/
theorem isIsolated_iff_single_mem {S : SchurRing Γ} {γ : Γ} :
    S.IsIsolated γ ↔ MonoidAlgebra.single γ 1 ∈ S := by
  rw [isIsolated_iff_singleton_mem_basicSets, ← simpleQuantity_singleton]
  refine ⟨simpleQuantity_mem_of_mem_basicSets, fun h ↦ ?_⟩
  obtain ⟨B, ⟨hB, hγB⟩, _⟩ := S.existsUnique_mem_basicSets γ
  have hsub := subset_of_mem_basicSets_of_simpleQuantity_mem hB h ⟨hγB, Set.mem_singleton γ⟩
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hγB) ▸ hB

/-- The identity element `1 : Γ` is isolated in every Schur ring. -/
@[simp] theorem isIsolated_one (S : SchurRing Γ) : S.IsIsolated 1 :=
  isIsolated_iff_singleton_mem_basicSets.mpr S.singleton_one_mem_basicSets

/-- Products of isolated elements in a Schur ring are isolated. -/
theorem IsIsolated.mul {S : SchurRing Γ} {x y : Γ} (hx : S.IsIsolated x) (hy : S.IsIsolated y) :
    S.IsIsolated (x * y) := by
  rw [isIsolated_iff_single_mem] at hx hy ⊢
  simpa only [MonoidAlgebra.single_mul_single, mul_one] using S.mul_mem hx hy

/-- Inverses of isolated elements in a Schur ring are isolated. -/
theorem IsIsolated.inv {S : SchurRing Γ} {x : Γ} (hx : S.IsIsolated x) : S.IsIsolated x⁻¹ := by
  rw [isIsolated_iff_single_mem] at hx ⊢; rw [← groupInv_single]; exact S.groupInv_mem hx

/-- The subgroup of `Γ` consisting of all elements isolated in `S`. -/
@[expose]
def isolatedSubgroup (S : SchurRing Γ) : Subgroup Γ where
  carrier := {γ : Γ | S.IsIsolated γ}
  mul_mem' hx hy := hx.mul hy
  one_mem' := S.isIsolated_one
  inv_mem' hx := hx.inv

/-- Membership in `SchurRing.isolatedSubgroup`. -/
@[simp, grind =] theorem mem_isolatedSubgroup_iff {S : SchurRing Γ} {γ : Γ} :
    γ ∈ S.isolatedSubgroup ↔ S.IsIsolated γ := Iff.rfl

/-- Natural-number powers of an isolated element in a Schur ring are isolated. -/
theorem IsIsolated.pow {S : SchurRing Γ} {x : Γ} (hx : S.IsIsolated x) (n : ℕ) :
    S.IsIsolated (x ^ n) := S.isolatedSubgroup.pow_mem hx n

/-- Integer powers of an isolated element in a Schur ring are isolated. -/
theorem IsIsolated.zpow {S : SchurRing Γ} {x : Γ} (hx : S.IsIsolated x) (n : ℤ) :
    S.IsIsolated (x ^ n) := S.isolatedSubgroup.zpow_mem hx n

/-- A Schur ring `S` is **trivial** if every element of `Γ` is isolated in `S`. -/
@[expose]
def IsTrivial (S : SchurRing Γ) : Prop := ∀ γ : Γ, S.IsIsolated γ

/-- Definitional unfolding of `SchurRing.IsTrivial`. -/
theorem isTrivial_def (S : SchurRing Γ) : S.IsTrivial = ∀ γ : Γ, S.IsIsolated γ := rfl

/-- Characterization of `SchurRing.IsTrivial`. -/
@[grind =] theorem isTrivial_iff {S : SchurRing Γ} :
    S.IsTrivial ↔ ∀ γ : Γ, S.IsIsolated γ := Iff.rfl

/-- If `X : Set Γ` generates `Γ` and every `x ∈ X` is isolated in `S`, then `S` is trivial. -/
theorem isTrivial_of_closure_eq_top {S : SchurRing Γ} {X : Set Γ}
    (hgen : Subgroup.closure X = ⊤) (hiso : ∀ x ∈ X, S.IsIsolated x) : S.IsTrivial := by
  have hle : (⊤ : Subgroup Γ) ≤ S.isolatedSubgroup := hgen ▸ (Subgroup.closure_le _).mpr hiso
  exact fun γ ↦ hle (Subgroup.mem_top γ)

/-- Pair dichotomy: if `x ≠ y` and `single x 1 + single y 1 ∈ S`, then either that sum is a basic
element of `S` or both `x` and `y` are isolated in `S`. -/
theorem mem_basicElements_or_isolated_of_pair {S : SchurRing Γ} {x y : Γ} (hxy : x ≠ y)
    (hmem : MonoidAlgebra.single x 1 + MonoidAlgebra.single y 1 ∈ S) :
    MonoidAlgebra.single x 1 + MonoidAlgebra.single y 1 ∈ S.basicElements ∨
      (S.IsIsolated x ∧ S.IsIsolated y) := by
  have hp : simpleQuantity ({x, y} : Set Γ) ∈ S := by rwa [simpleQuantity_pair hxy]
  obtain ⟨B, ⟨hB, hxB⟩, _⟩ := S.existsUnique_mem_basicSets x
  have hBsub := subset_of_mem_basicSets_of_simpleQuantity_mem hB hp
    ⟨hxB, by simp only [Set.mem_insert_iff, true_or]⟩
  by_cases hyB : y ∈ B
  · left
    have hBeq : B = {x, y} := Set.Subset.antisymm hBsub fun w hw ↦ by
      rcases hw with rfl | hwy; · exact hxB
      · exact Set.mem_singleton_iff.mp hwy ▸ hyB
    rw [← simpleQuantity_pair hxy, ← hBeq]; exact simpleQuantity_mem_basicElements_iff.mpr hB
  · right
    have hBeq : B = {x} := Set.Subset.antisymm (fun w hw ↦ by
      rcases hBsub hw with rfl | hwy; · exact Set.mem_singleton w
      · exact absurd (Set.mem_singleton_iff.mp hwy ▸ hw) hyB) (Set.singleton_subset_iff.mpr hxB)
    have hxiso : S.IsIsolated x := isIsolated_iff_singleton_mem_basicSets.mpr (hBeq ▸ hB)
    have hys : MonoidAlgebra.single y 1 ∈ S := by
      simpa only [add_sub_cancel_left] using S.sub_mem hmem (isIsolated_iff_single_mem.mp hxiso)
    exact ⟨hxiso, isIsolated_iff_single_mem.mpr hys⟩

/-- Triple dichotomy: if pairwise distinct `x, y, z` satisfy `single x 1 + single y 1 + single z 1`
in `S` but not in `S.basicElements`, then either all three are isolated or one pair is a basic
element and the remaining element is isolated. -/
theorem isolated_or_pair_mem_basicElements_of_triple {S : SchurRing Γ} {x y z : Γ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hmem : MonoidAlgebra.single x 1 + MonoidAlgebra.single y 1 + MonoidAlgebra.single z 1 ∈ S)
    (hnot : MonoidAlgebra.single x 1 + MonoidAlgebra.single y 1 +
      MonoidAlgebra.single z 1 ∉ S.basicElements) :
    (S.IsIsolated x ∧ S.IsIsolated y ∧ S.IsIsolated z) ∨
      (MonoidAlgebra.single x 1 + MonoidAlgebra.single y 1 ∈ S.basicElements ∧ S.IsIsolated z) ∨
      (MonoidAlgebra.single x 1 + MonoidAlgebra.single z 1 ∈ S.basicElements ∧ S.IsIsolated y) ∨
      (MonoidAlgebra.single y 1 + MonoidAlgebra.single z 1 ∈ S.basicElements ∧ S.IsIsolated x) := by
  have ht : simpleQuantity ({x, y, z} : Set Γ) ∈ S := by rwa [simpleQuantity_triple hxy hxz hyz]
  obtain ⟨B, ⟨hB, hxB⟩, _⟩ := S.existsUnique_mem_basicSets x
  have hBsub := subset_of_mem_basicSets_of_simpleQuantity_mem hB ht
    ⟨hxB, by simp only [Set.mem_insert_iff, true_or]⟩
  by_cases hyB : y ∈ B <;> by_cases hzB : z ∈ B
  · exfalso; apply hnot
    have hBeq : B = {x, y, z} := Set.Subset.antisymm hBsub fun w hw ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    rw [← simpleQuantity_triple hxy hxz hyz, ← hBeq]
    exact simpleQuantity_mem_basicElements_iff.mpr hB
  · right; left
    have hb : MonoidAlgebra.single x 1 + MonoidAlgebra.single y 1 ∈ S.basicElements := by
      rw [← simpleQuantity_pair hxy, ← eq_pair_of_subset_triple hBsub hxB hyB hzB]
      exact simpleQuantity_mem_basicElements_iff.mpr hB
    have hzs : MonoidAlgebra.single z 1 ∈ S := by
      simpa only [add_sub_cancel_left] using S.sub_mem hmem (S.basicElements_subset hb)
    exact ⟨hb, isIsolated_iff_single_mem.mpr hzs⟩
  · right; right; left
    have hsub' : B ⊆ {x, z, y} := fun w hw ↦ by
      have hw' := hBsub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw' ⊢; tauto
    have hb : MonoidAlgebra.single x 1 + MonoidAlgebra.single z 1 ∈ S.basicElements := by
      rw [← simpleQuantity_pair hxz, ← eq_pair_of_subset_triple hsub' hxB hzB hyB]
      exact simpleQuantity_mem_basicElements_iff.mpr hB
    have heq : MonoidAlgebra.single x (1 : ℤ) + MonoidAlgebra.single y 1 +
        MonoidAlgebra.single z 1 - (MonoidAlgebra.single x 1 + MonoidAlgebra.single z 1) =
        MonoidAlgebra.single y 1 := by
      rw [add_right_comm (MonoidAlgebra.single x 1), add_sub_cancel_left]
    exact ⟨hb, isIsolated_iff_single_mem.mpr (heq ▸ S.sub_mem hmem (S.basicElements_subset hb))⟩
  · have hBeq : B = {x} := Set.Subset.antisymm (fun w hw ↦ by
      have hw' := hBsub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw' ⊢
      rcases hw' with rfl | rfl | rfl
      · rfl
      · exact absurd hw hyB
      · exact absurd hw hzB) (Set.singleton_subset_iff.mpr hxB)
    have hxiso : S.IsIsolated x := isIsolated_iff_singleton_mem_basicSets.mpr (hBeq ▸ hB)
    have heq : MonoidAlgebra.single x (1 : ℤ) + MonoidAlgebra.single y 1 +
        MonoidAlgebra.single z 1 - MonoidAlgebra.single x 1 =
        MonoidAlgebra.single y 1 + MonoidAlgebra.single z 1 := by
      rw [add_assoc, add_sub_cancel_left]
    have hyz_mem := heq ▸ S.sub_mem hmem (isIsolated_iff_single_mem.mp hxiso)
    rcases mem_basicElements_or_isolated_of_pair hyz hyz_mem with hyz_basic | ⟨hyiso, hziso⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hyz_basic, hxiso⟩))
    · exact Or.inl ⟨hxiso, hyiso, hziso⟩

/-! ### 4. Structure Constants -/

/-- Convolution coefficient formula for a product of two simple quantities. -/
theorem coeff_mul_simpleQuantity (B₁ B₂ : Set Γ) (g : Γ) :
    (simpleQuantity B₁ * simpleQuantity B₂).coeff g =
      ({p : Γ × Γ | p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ p.1 * p.2 = g}.ncard : ℤ) := by
  classical
  rw [simpleQuantity, simpleQuantity, Algebra.SchurRing.simpleQuantity_mul_coeff]
  congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext p
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, and_assoc]

/-- On any basic set `B₃ ∈ S.basicSets`, `structConst B₁ B₂ B₃` equals the factorization count at
any `g ∈ B₃`. -/
theorem structConst_eq_ncard_of_mem_basicSets {S : SchurRing Γ} {B₁ B₂ B₃ : Set Γ} {g : Γ}
    (h₁ : B₁ ∈ S.basicSets) (h₂ : B₂ ∈ S.basicSets) (h₃ : B₃ ∈ S.basicSets) (hg : g ∈ B₃) :
    structConst B₁ B₂ B₃ = {p : Γ × Γ | p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ p.1 * p.2 = g}.ncard := by
  have hprod := S.mul_mem (simpleQuantity_mem_of_mem_basicSets h₁)
    (simpleQuantity_mem_of_mem_basicSets h₂)
  have himg : ((fun x ↦ {p : Γ × Γ | p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ p.1 * p.2 = x}.ncard) '' B₃) =
      {{p : Γ × Γ | p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ p.1 * p.2 = g}.ncard} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨g, hg, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    have heq := mem_iff_const_on_basicSets.mp hprod B₃ h₃ x hx g hg
    rw [coeff_mul_simpleQuantity, coeff_mul_simpleQuantity] at heq
    exact Set.mem_singleton_iff.mpr (Int.ofNat.inj heq)
  rw [structConst_def, himg, csSup_singleton]

/-- On `g ∈ B₃` (`B₁, B₂, B₃ ∈ S.basicSets`), `(simpleQuantity B₁ * simpleQuantity B₂).coeff g`
equals `structConst B₁ B₂ B₃`. -/
theorem coeff_mul_simpleQuantity_of_mem_basicSets {S : SchurRing Γ} {B₁ B₂ B₃ : Set Γ} {g : Γ}
    (h₁ : B₁ ∈ S.basicSets) (h₂ : B₂ ∈ S.basicSets) (h₃ : B₃ ∈ S.basicSets) (hg : g ∈ B₃) :
    (simpleQuantity B₁ * simpleQuantity B₂).coeff g = (structConst B₁ B₂ B₃ : ℤ) := by
  rw [coeff_mul_simpleQuantity, structConst_eq_ncard_of_mem_basicSets h₁ h₂ h₃ hg]

/-- Structure-constant expansion of the product of two basic elements over `S.basicSets`. -/
theorem mul_simpleQuantity_eq_finsum {S : SchurRing Γ} {B₁ B₂ : Set Γ}
    (h₁ : B₁ ∈ S.basicSets) (h₂ : B₂ ∈ S.basicSets) :
    simpleQuantity B₁ * simpleQuantity B₂ =
      ∑ᶠ B₃ : S.basicSets, structConst B₁ B₂ B₃.val • simpleQuantity B₃.val := by
  ext g; obtain ⟨B₃, ⟨h₃, hg⟩, _⟩ := S.existsUnique_mem_basicSets g
  have hcast : ∀ B : S.basicSets, structConst B₁ B₂ B.val • simpleQuantity B.val =
      (structConst B₁ B₂ B.val : ℤ) • simpleQuantity B.val := fun _ ↦ (natCast_zsmul _ _).symm
  simp_rw [hcast]
  rw [coeff_finsum_basicSets S _ (B₀ := ⟨B₃, h₃⟩) hg,
    coeff_mul_simpleQuantity_of_mem_basicSets h₁ h₂ h₃ hg]

/-! ### 5. The Schur–Wielandt Principle and Level-Set Subring Criterion -/

/-- **Schur–Wielandt Principle**: if `r ∈ S`, then `levelSet r k ∈ S` for every `k : ℤ`. -/
theorem levelSet_mem (S : SchurRing Γ) {r : MonoidAlgebra ℤ Γ} (hr : r ∈ S) (k : ℤ) :
    levelSet r k ∈ S := by
  rw [mem_iff_const_on_basicSets] at hr ⊢; intro B hB x hx y hy
  have hxy := hr B hB x hx y hy
  simp only [coeff_levelSet, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hxy]

private theorem levelSet_add_simpleQuantity_two (A C : Set Γ) :
    levelSet (simpleQuantity A + simpleQuantity C) 2 = simpleQuantity (A ∩ C) := by
  refine levelSet_eq_simpleQuantity (Set.ext fun g ↦ ?_)
  simp only [Set.mem_ofPred_eq, MonoidAlgebra.coeff_add, add_apply, Set.mem_inter_iff]
  by_cases hA : g ∈ A <;> by_cases hC : g ∈ C
  · simp only [coeff_simpleQuantity_of_mem hA, coeff_simpleQuantity_of_mem hC, hA, hC, and_self]
    decide
  · simp only [coeff_simpleQuantity_of_mem hA, coeff_simpleQuantity_of_notMem hC, hC, and_false]
    decide
  · simp only [coeff_simpleQuantity_of_notMem hA, coeff_simpleQuantity_of_mem hC, hA, false_and]
    decide
  · simp only [coeff_simpleQuantity_of_notMem hA, coeff_simpleQuantity_of_notMem hC, hA, false_and]
    decide

private theorem simpleQuantity_biInter_mem_of_levelSetClosed (R : Subring (MonoidAlgebra ℤ Γ))
    (huniv : simpleQuantity (Set.univ : Set Γ) ∈ R)
    (hlevel : ∀ r ∈ R, ∀ k : ℤ, levelSet r k ∈ R)
    {ι : Type*} (s : Finset ι) (f : ι → Set Γ) (hf : ∀ i ∈ s, simpleQuantity (f i) ∈ R) :
    simpleQuantity (Set.univ ∩ ⋂ i ∈ s, f i) ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ,
      Set.inter_univ] using huniv
  | insert a s _ ih =>
    have heq : (Set.univ ∩ ⋂ i ∈ insert a s, f i) = f a ∩ (Set.univ ∩ ⋂ i ∈ s, f i) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_iInter, Finset.mem_insert]
      exact ⟨fun h ↦ ⟨h a (Or.inl rfl), fun i hi ↦ h i (Or.inr hi)⟩,
        fun ⟨ha', hs'⟩ i hi ↦ hi.elim (fun hia ↦ hia ▸ ha') (hs' i)⟩
    rw [heq, ← levelSet_add_simpleQuantity_two]
    exact hlevel _ (R.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))) 2

/-- Existence of a basic partition for any unital subring `R` closed under `simpleQuantity` of
`Set.univ`, `groupInv`, and `levelSet`. -/
theorem exists_partition_ofLevelSetClosed (R : Subring (MonoidAlgebra ℤ Γ))
    (huniv : simpleQuantity (Set.univ : Set Γ) ∈ R) (hinv : ∀ r ∈ R, groupInv r ∈ R)
    (hlevel : ∀ r ∈ R, ∀ k : ℤ, levelSet r k ∈ R) :
    ∃ P : Set (Set Γ), Setoid.IsPartition P ∧ ({1} : Set Γ) ∈ P ∧ (∀ B ∈ P, B⁻¹ ∈ P) ∧
      (R : Set (MonoidAlgebra ℤ Γ)) =
        (Submodule.span ℤ (simpleQuantity '' P) : Set (MonoidAlgebra ℤ Γ)) := by
  let rel : Setoid Γ :=
    { r := fun x y ↦ ∀ r ∈ R, r.coeff x = r.coeff y
      iseqv := ⟨fun _ _ _ ↦ rfl, fun h r hr ↦ (h r hr).symm,
        fun h₁ h₂ r hr ↦ (h₁ r hr).trans (h₂ r hr)⟩ }
  refine ⟨rel.classes, Setoid.isPartition_classes rel, ?_, ?_, ?_⟩
  · refine ⟨1, Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · rw [Set.mem_singleton_iff.mp hx]; exact fun _ _ ↦ rfl
    · have h1 : (1 : MonoidAlgebra ℤ Γ).coeff x = (1 : MonoidAlgebra ℤ Γ).coeff 1 := hx 1 R.one_mem
      classical
      simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ↓reduceIte] at h1
      split_ifs at h1 with heq
      · exact Set.mem_singleton_iff.mpr heq
      · exact absurd h1.symm one_ne_zero
  · rintro B ⟨g₀, rfl⟩; refine ⟨g₀⁻¹, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_inv, Set.mem_ofPred_eq]
    exact ⟨fun h r hr ↦ by simpa only [coeff_groupInv, inv_inv] using h (groupInv r) (hinv r hr),
      fun h r hr ↦ by simpa only [coeff_groupInv, inv_inv] using h (groupInv r) (hinv r hr)⟩
  · have hclass_mem : ∀ B ∈ rel.classes, simpleQuantity B ∈ R := by
      rintro B ⟨g₀, rfl⟩
      classical
      cases nonempty_fintype Γ
      let B₀ : Set Γ := {x : Γ | rel x g₀}
      have hex : ∀ y : Γ, ∃ r ∈ R, y ∉ B₀ → r.coeff y ≠ r.coeff g₀ := fun y ↦ by
        by_cases hy : y ∉ B₀
        · change ¬∀ r ∈ R, r.coeff y = r.coeff g₀ at hy; push Not at hy
          rcases hy with ⟨r, hr, hne⟩; exact ⟨r, hr, fun _ ↦ hne⟩
        · exact ⟨0, R.zero_mem, fun h ↦ absurd h hy⟩
      choose ry hry_mem hry_ne using hex
      let s : Finset Γ := Finset.univ.filter (fun y ↦ y ∉ B₀)
      let L : Γ → Set Γ := fun y ↦ {x : Γ | (ry y).coeff x = (ry y).coeff g₀}
      have hBeq : B₀ = Set.univ ∩ ⋂ y ∈ s, L y := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_iInter, s,
          Finset.mem_filter, Finset.mem_univ, L, Set.mem_ofPred_eq]
        exact ⟨fun hx y _ ↦ hx (ry y) (hry_mem y),
          fun hx ↦ by by_contra hxB; exact hry_ne x hxB (hx x hxB)⟩
      change simpleQuantity B₀ ∈ R; rw [hBeq]
      exact simpleQuantity_biInter_mem_of_levelSetClosed R huniv hlevel s L fun y _ ↦
        hlevel (ry y) (hry_mem y) ((ry y).coeff g₀)
    ext r; simp only [SetLike.mem_coe]
    rw [mem_span_simpleQuantity_set_iff_const (Setoid.isPartition_classes rel)]
    refine ⟨fun hr B hB x hx y hy ↦ ?_, fun hconst ↦ ?_⟩
    · rcases hB with ⟨g₀, rfl⟩; exact (hx r hr).trans (hy r hr).symm
    · refine Submodule.span_induction (fun _ hx ↦ ?_) R.zero_mem
        (fun _ _ _ _ ↦ R.add_mem) (fun z _ _ ha ↦ R.zsmul_mem ha z)
        ((mem_span_simpleQuantity_set_iff_const (Setoid.isPartition_classes rel)).mpr hconst)
      rcases hx with ⟨B, hB, rfl⟩; exact hclass_mem B hB

private def ofExistsPartition (R : Subring (MonoidAlgebra ℤ Γ))
    (hP : ∃ P : Set (Set Γ), Setoid.IsPartition P ∧ ({1} : Set Γ) ∈ P ∧ (∀ B ∈ P, B⁻¹ ∈ P) ∧
      (R : Set (MonoidAlgebra ℤ Γ)) =
        (Submodule.span ℤ (simpleQuantity '' P) : Set (MonoidAlgebra ℤ Γ))) : SchurRing Γ :=
  ofAlgebra
    { basicSets := (fun B : Set Γ ↦ (Set.toFinite B).toFinset) '' hP.choose
      nonempty_of_mem := by
        rintro _ ⟨B, hB, rfl⟩
        exact (Set.toFinite B).toFinset_nonempty.mpr
          (Set.ne_empty_iff_nonempty.mp fun h ↦ hP.choose_spec.1.1 (h ▸ hB))
      pairwiseDisjoint := by
        rintro _ ⟨B₁, h₁, rfl⟩ _ ⟨B₂, h₂, rfl⟩ hne
        have hBne : B₁ ≠ B₂ := fun h ↦ hne (by subst h; rfl)
        change Disjoint ((Set.toFinite B₁).toFinset : Set Γ) ((Set.toFinite B₂).toFinset : Set Γ)
        rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
        exact hP.choose_spec.1.pairwiseDisjoint h₁ h₂ hBne
      exists_mem_basicSets := fun g ↦ by
        obtain ⟨B, ⟨hB, hgB⟩, _⟩ := hP.choose_spec.1.2 g
        exact ⟨(Set.toFinite B).toFinset, ⟨B, hB, rfl⟩, (Set.toFinite B).mem_toFinset.mpr hgB⟩
      one_mem_basicSets := by
        refine ⟨{1}, hP.choose_spec.2.1, ?_⟩
        ext x; simp
      dual_mem_basicSets := by
        rintro _ ⟨B, hB, rfl⟩
        refine ⟨B⁻¹, hP.choose_spec.2.2.1 B hB, ?_⟩
        ext x; simp
      mul_mem_span := by
        have himg : Algebra.SchurRing.simpleQuantity ℤ ''
              ((fun B : Set Γ ↦ (Set.toFinite B).toFinset) '' hP.choose) =
            simpleQuantity '' hP.choose := by
          ext r; constructor
          · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩; exact ⟨B, hB, rfl⟩
          · rintro ⟨B, hB, rfl⟩; exact ⟨_, ⟨B, hB, rfl⟩, rfl⟩
        rw [himg]
        rintro _ ⟨B₁, h₁, rfl⟩ _ ⟨B₂, h₂, rfl⟩
        have hmem₁ : simpleQuantity B₁ ∈ R := by
          change simpleQuantity B₁ ∈ (R : Set (MonoidAlgebra ℤ Γ))
          rw [hP.choose_spec.2.2.2]; exact Submodule.subset_span ⟨B₁, h₁, rfl⟩
        have hmem₂ : simpleQuantity B₂ ∈ R := by
          change simpleQuantity B₂ ∈ (R : Set (MonoidAlgebra ℤ Γ))
          rw [hP.choose_spec.2.2.2]; exact Submodule.subset_span ⟨B₂, h₂, rfl⟩
        change _ ∈ (Submodule.span ℤ (simpleQuantity '' hP.choose) : Set (MonoidAlgebra ℤ Γ))
        rw [← hP.choose_spec.2.2.2]
        exact R.mul_mem hmem₁ hmem₂ }

private theorem toSubring_ofExistsPartition (R : Subring (MonoidAlgebra ℤ Γ))
    (hP : ∃ P : Set (Set Γ), Setoid.IsPartition P ∧ ({1} : Set Γ) ∈ P ∧ (∀ B ∈ P, B⁻¹ ∈ P) ∧
      (R : Set (MonoidAlgebra ℤ Γ)) =
        (Submodule.span ℤ (simpleQuantity '' P) : Set (MonoidAlgebra ℤ Γ))) :
    (ofExistsPartition R hP).toSubring = R := by
  ext r
  change r ∈ Submodule.span ℤ (Algebra.SchurRing.simpleQuantity ℤ ''
    ((fun B : Set Γ ↦ (Set.toFinite B).toFinset) '' hP.choose)) ↔ r ∈ R
  have himg : Algebra.SchurRing.simpleQuantity ℤ ''
        ((fun B : Set Γ ↦ (Set.toFinite B).toFinset) '' hP.choose) =
      simpleQuantity '' hP.choose := by
    ext x; constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩; exact ⟨B, hB, rfl⟩
    · rintro ⟨B, hB, rfl⟩; exact ⟨_, ⟨B, hB, rfl⟩, rfl⟩
  rw [himg]
  exact Set.ext_iff.mp hP.choose_spec.2.2.2.symm r

private theorem mem_ofExistsPartition {R : Subring (MonoidAlgebra ℤ Γ)}
    {hP : ∃ P : Set (Set Γ), Setoid.IsPartition P ∧ ({1} : Set Γ) ∈ P ∧ (∀ B ∈ P, B⁻¹ ∈ P) ∧
      (R : Set (MonoidAlgebra ℤ Γ)) =
        (Submodule.span ℤ (simpleQuantity '' P) : Set (MonoidAlgebra ℤ Γ))}
    {r : MonoidAlgebra ℤ Γ} :
    r ∈ ofExistsPartition R hP ↔ r ∈ R := by
  rw [← mem_toSubring, toSubring_ofExistsPartition]

/-- **Level-set subring criterion**: any unital subring `R` of `MonoidAlgebra ℤ Γ` containing
`simpleQuantity Set.univ` and closed under `groupInv` and `levelSet` is a Schur ring over `Γ`. -/
def ofLevelSetClosed (R : Subring (MonoidAlgebra ℤ Γ))
    (huniv : simpleQuantity (Set.univ : Set Γ) ∈ R) (hinv : ∀ r ∈ R, groupInv r ∈ R)
    (hlevel : ∀ r ∈ R, ∀ k : ℤ, levelSet r k ∈ R) : SchurRing Γ :=
  ofExistsPartition R (exists_partition_ofLevelSetClosed R huniv hinv hlevel)

/-- Underlying subring of `SchurRing.ofLevelSetClosed`. -/
@[simp] theorem toSubring_ofLevelSetClosed (R : Subring (MonoidAlgebra ℤ Γ))
    (huniv : simpleQuantity (Set.univ : Set Γ) ∈ R) (hinv : ∀ r ∈ R, groupInv r ∈ R)
    (hlevel : ∀ r ∈ R, ∀ k : ℤ, levelSet r k ∈ R) :
    (ofLevelSetClosed R huniv hinv hlevel).toSubring = R :=
  toSubring_ofExistsPartition R _

/-- Underlying carrier set of `SchurRing.ofLevelSetClosed`. -/
@[simp] theorem coe_ofLevelSetClosed (R : Subring (MonoidAlgebra ℤ Γ))
    (huniv : simpleQuantity (Set.univ : Set Γ) ∈ R) (hinv : ∀ r ∈ R, groupInv r ∈ R)
    (hlevel : ∀ r ∈ R, ∀ k : ℤ, levelSet r k ∈ R) :
    (ofLevelSetClosed R huniv hinv hlevel : Set (MonoidAlgebra ℤ Γ)) = R := by
  rw [← coe_toSubring, toSubring_ofLevelSetClosed]

/-- Membership in `SchurRing.ofLevelSetClosed`. -/
@[simp, grind =] theorem mem_ofLevelSetClosed {R : Subring (MonoidAlgebra ℤ Γ)}
    {huniv : simpleQuantity (Set.univ : Set Γ) ∈ R} {hinv : ∀ r ∈ R, groupInv r ∈ R}
    {hlevel : ∀ r ∈ R, ∀ k : ℤ, levelSet r k ∈ R} {r : MonoidAlgebra ℤ Γ} :
    r ∈ ofLevelSetClosed R huniv hinv hlevel ↔ r ∈ R :=
  mem_ofExistsPartition

/-! ### 6. Complete Lattice, Finer/Coarser Order, and Generated Schur Rings -/

/-- Partition-refinement characterization of the partial order on Schur rings: `S₁ ≤ S₂` iff every
basic set of `S₂` is contained in a basic set of `S₁`. -/
theorem le_iff_basicSets_refines {S₁ S₂ : SchurRing Γ} :
    S₁ ≤ S₂ ↔ ∀ B₂ ∈ S₂.basicSets, ∃ B₁ ∈ S₁.basicSets, B₂ ⊆ B₁ := by
  refine ⟨fun hle B₂ hB₂ ↦ ?_, fun href r hr ↦ ?_⟩
  · obtain ⟨x, hx₂⟩ := S₂.nonempty_of_mem_basicSets hB₂
    obtain ⟨B₁, ⟨hB₁, hx₁⟩, _⟩ := S₁.existsUnique_mem_basicSets x
    exact ⟨B₁, hB₁, subset_of_mem_basicSets_of_simpleQuantity_mem hB₂
      (hle (S₁.simpleQuantity_mem_of_mem_basicSets hB₁)) ⟨hx₂, hx₁⟩⟩
  · rw [mem_iff_const_on_basicSets] at hr ⊢; intro B₂ hB₂ x hx y hy
    obtain ⟨B₁, hB₁, hsub⟩ := href B₂ hB₂; exact hr B₁ hB₁ x (hsub hx) y (hsub hy)

/-- Top element of `SchurRing Γ`: the full group ring `MonoidAlgebra ℤ Γ`. -/
instance instTop : Top (SchurRing Γ) where
  top := ofLevelSetClosed ⊤ (Subring.mem_top _) (fun _ _ ↦ Subring.mem_top _)
    (fun _ _ _ ↦ Subring.mem_top _)

/-- Every element of `MonoidAlgebra ℤ Γ` belongs to `⊤ : SchurRing Γ`. -/
@[simp] theorem mem_top (r : MonoidAlgebra ℤ Γ) : r ∈ (⊤ : SchurRing Γ) :=
  mem_ofLevelSetClosed.mpr (Subring.mem_top r)

/-- Underlying subring of `⊤ : SchurRing Γ`. -/
@[simp] theorem toSubring_top : (⊤ : SchurRing Γ).toSubring = ⊤ :=
  toSubring_ofLevelSetClosed _ _ _ _

/-- Binary infimum on `SchurRing Γ` given by subring intersection. -/
instance instMin : Min (SchurRing Γ) where
  min S₁ S₂ := ofLevelSetClosed (S₁.toSubring ⊓ S₂.toSubring) ⟨S₁.univ_mem, S₂.univ_mem⟩
    (fun _ hr ↦ ⟨S₁.groupInv_mem hr.1, S₂.groupInv_mem hr.2⟩)
    (fun _ hr k ↦ ⟨S₁.levelSet_mem hr.1 k, S₂.levelSet_mem hr.2 k⟩)

/-- Membership in `S₁ ⊓ S₂`. -/
@[simp, grind =] theorem mem_inf {S₁ S₂ : SchurRing Γ} {r : MonoidAlgebra ℤ Γ} :
    r ∈ S₁ ⊓ S₂ ↔ r ∈ S₁ ∧ r ∈ S₂ :=
  mem_ofLevelSetClosed

/-- Arbitrary infimum on `SchurRing Γ` given by setwise intersection. -/
instance instInfSet : InfSet (SchurRing Γ) where
  sInf 𝒜 := ofLevelSetClosed (sInf (SchurRing.toSubring '' 𝒜))
    (Subring.mem_sInf.mpr fun _ ⟨S, _, hSR⟩ ↦ hSR ▸ S.univ_mem)
    (fun _ hr ↦ Subring.mem_sInf.mpr (by
      rintro _ ⟨S, hS, rfl⟩; exact S.groupInv_mem (Subring.mem_sInf.mp hr _ ⟨S, hS, rfl⟩)))
    (fun _ hr k ↦ Subring.mem_sInf.mpr (by
      rintro _ ⟨S, hS, rfl⟩; exact S.levelSet_mem (Subring.mem_sInf.mp hr _ ⟨S, hS, rfl⟩) k))

/-- Membership in `sInf 𝒜` for a family of Schur rings `𝒜`. -/
@[simp, grind =] theorem mem_sInf {𝒜 : Set (SchurRing Γ)} {r : MonoidAlgebra ℤ Γ} :
    r ∈ sInf 𝒜 ↔ ∀ S ∈ 𝒜, r ∈ S := by
  change r ∈ ofLevelSetClosed (sInf (SchurRing.toSubring '' 𝒜)) _ _ _ ↔ _
  rw [mem_ofLevelSetClosed]
  simp only [Subring.mem_sInf, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, mem_toSubring]

/-- Bottom element of `SchurRing Γ`, equal to the intersection of all Schur rings on `Γ`. -/
instance instBot : Bot (SchurRing Γ) where bot := sInf Set.univ

/-- `sInf 𝒜` is the greatest lower bound of `𝒜` in `SchurRing Γ`. -/
theorem isGLB_sInf (𝒜 : Set (SchurRing Γ)) : IsGLB 𝒜 (sInf 𝒜) :=
  ⟨fun _ hS _ hr ↦ mem_sInf.mp hr _ hS, fun _ hB _ hr ↦ mem_sInf.mpr fun _ hS ↦ hB hS hr⟩

/-- Complete lattice structure on `SchurRing Γ` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (SchurRing Γ) where
  __ := completeLatticeOfInf (SchurRing Γ) isGLB_sInf
  top := ⊤
  le_top _ _ _ := mem_top _
  bot := ⊥
  bot_le S _ hr := mem_sInf.mp hr S (Set.mem_univ S)
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ hr := mem_inf.mpr ⟨h₁ hr, h₂ hr⟩
  inf_le_left _ _ _ hr := (mem_inf.mp hr).1
  inf_le_right _ _ _ hr := (mem_inf.mp hr).2

/-- The basic sets of `⊤ : SchurRing Γ` are all singletons `{g}` (`g : Γ`). -/
@[simp] theorem basicSets_top :
    (⊤ : SchurRing Γ).basicSets = Set.range (fun g : Γ ↦ ({g} : Set Γ)) := by
  have hP : Setoid.IsPartition (Set.range fun g : Γ ↦ ({g} : Set Γ)) :=
    ⟨by rintro ⟨g, hg⟩; exact (Set.singleton_nonempty g).ne_empty hg,
      fun g ↦ ⟨{g}, ⟨⟨g, rfl⟩, Set.mem_singleton g⟩,
        by rintro B ⟨⟨x, rfl⟩, hgx⟩; rw [Set.mem_singleton_iff.mp hgx]⟩⟩
  refine basicSets_eq_of_isPartition hP ?_
  ext r; simp only [SetLike.mem_coe, mem_top, true_iff]
  exact (mem_span_simpleQuantity_set_iff_const hP).mpr fun B ⟨g, hg⟩ x hx y hy ↦ by
    subst hg; rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]

/-- A Schur ring `S` is trivial iff `S = ⊤`. -/
@[simp] theorem isTrivial_iff_eq_top {S : SchurRing Γ} : S.IsTrivial ↔ S = ⊤ := by
  rw [← basicSets_inj, basicSets_top, isTrivial_iff]
  refine ⟨fun h ↦ Set.Subset.antisymm (fun B hB ↦ ?_) ?_, fun h γ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := S.nonempty_of_mem_basicSets hB
    exact ⟨g, (S.eq_of_mem_basicSets hB
      (isIsolated_iff_singleton_mem_basicSets.mp (h g)) hg (Set.mem_singleton g)).symm⟩
  · rintro _ ⟨g, rfl⟩; exact isIsolated_iff_singleton_mem_basicSets.mp (h g)
  · rw [isIsolated_iff_singleton_mem_basicSets, h]; exact ⟨γ, rfl⟩

/-- On a nontrivial finite group `Γ`, the basic sets of `⊥ : SchurRing Γ` are `{1}` and
`Γ \ {1}`. -/
theorem basicSets_bot_of_nontrivial [Nontrivial Γ] :
    (⊥ : SchurRing Γ).basicSets = {{1}, (Set.univ : Set Γ) \ {1}} := by
  let U : MonoidAlgebra ℤ Γ := simpleQuantity Set.univ
  have hUU : U * U = (Nat.card Γ : ℤ) • U := by
    ext g; rw [coeff_mul_simpleQuantity, MonoidAlgebra.coeff_smul, smul_apply,
      coeff_simpleQuantity_of_mem (Set.mem_univ g), smul_eq_mul, mul_one]; congr 1
    have heq : {p : Γ × Γ | p.1 ∈ (Set.univ : Set Γ) ∧ p.2 ∈ (Set.univ : Set Γ) ∧ p.1 * p.2 = g} =
        Set.range (fun x : Γ ↦ (x, x⁻¹ * g)) := by
      ext ⟨a, b⟩
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_range, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨a, rfl, by rw [← h, inv_mul_cancel_left]⟩,
        fun ⟨x, hx, hb⟩ ↦ by rw [← hx, ← hb, mul_inv_cancel_left]⟩
    rw [heq, Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj h).1)]
  let P₀ : Set (Set Γ) := {{1}, (Set.univ : Set Γ) \ {1}}
  obtain ⟨g₁, hg₁⟩ := exists_ne (1 : Γ)
  have hP₀ : Setoid.IsPartition P₀ := by
    refine ⟨?_, fun g ↦ ?_⟩
    · rintro (h | h)
      · exact (Set.singleton_nonempty 1).ne_empty h.symm
      · have hne : ((Set.univ : Set Γ) \ {1}).Nonempty :=
          ⟨g₁, Set.mem_univ g₁, Set.mem_singleton_iff.not.mpr hg₁⟩
        exact hne.ne_empty (Set.mem_singleton_iff.mp h).symm
    · by_cases hg : g = 1
      · subst hg; refine ⟨{1}, ⟨Or.inl rfl, Set.mem_singleton 1⟩, fun B ⟨hBP, h1B⟩ ↦ ?_⟩
        rcases hBP with rfl | rfl; · rfl
        · exact absurd (Set.mem_singleton 1) h1B.2
      · refine ⟨Set.univ \ {1}, ⟨Or.inr rfl, Set.mem_univ g, Set.mem_singleton_iff.not.mpr hg⟩,
          fun B ⟨hBP, hgB⟩ ↦ ?_⟩
        rcases hBP with rfl | rfl; · exact absurd (Set.mem_singleton_iff.mp hgB) hg
        · rfl
  let M₀ : Submodule ℤ (MonoidAlgebra ℤ Γ) := Submodule.span ℤ (simpleQuantity '' P₀)
  have hunion : ({1} : Set Γ) ∪ (Set.univ \ {1}) = Set.univ := Set.ext fun x ↦ by
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ em (x = 1)⟩
  have hUeq : U = 1 + simpleQuantity ((Set.univ : Set Γ) \ {1}) := by
    rw [MonoidAlgebra.one_def, ← simpleQuantity_singleton,
      ← simpleQuantity_union_of_disjoint disjoint_sdiff_self_right, hunion]
  have hspan : M₀ = Submodule.span ℤ ({1, U} : Set (MonoidAlgebra ℤ Γ)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨B, (rfl | rfl), rfl⟩
      · rw [simpleQuantity_singleton, ← MonoidAlgebra.one_def]
        exact Submodule.subset_span (Or.inl rfl)
      · rw [eq_sub_of_add_eq' hUeq.symm]
        exact Submodule.sub_mem _ (Submodule.subset_span (Or.inr rfl))
          (Submodule.subset_span (Or.inl rfl))
    · rintro _ (rfl | rfl)
      · rw [MonoidAlgebra.one_def, ← simpleQuantity_singleton]
        exact Submodule.subset_span ⟨{1}, Or.inl rfl, rfl⟩
      · rw [hUeq, MonoidAlgebra.one_def, ← simpleQuantity_singleton]
        exact M₀.add_mem (Submodule.subset_span ⟨{1}, Or.inl rfl, rfl⟩)
          (Submodule.subset_span ⟨Set.univ \ {1}, Or.inr rfl, rfl⟩)
  let R₀ : Subring (MonoidAlgebra ℤ Γ) :=
    { carrier := M₀, zero_mem' := M₀.zero_mem, add_mem' := M₀.add_mem, neg_mem' := M₀.neg_mem
      one_mem' := hspan ▸ Submodule.subset_span (Or.inl rfl)
      mul_mem' := fun {a b} ha hb ↦ by
        change a ∈ M₀ at ha; change b ∈ M₀ at hb; change a * b ∈ M₀; rw [hspan] at ha hb ⊢
        refine Submodule.span_induction ?_ (by simp only [zero_mul, Submodule.zero_mem])
          (fun _ _ _ _ hx₁ hx₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ hx₁ hx₂)
          (fun z _ _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ z hx) ha
        rintro _ (rfl | rfl); · simpa only [one_mul] using hb
        · refine Submodule.span_induction ?_ (by simp only [mul_zero, Submodule.zero_mem])
            (fun _ _ _ _ hy₁ hy₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ hy₁ hy₂)
            (fun z _ _ hy ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ z hy) hb
          rintro _ (rfl | rfl)
          · rw [mul_one]; exact Submodule.subset_span (Or.inr rfl)
          · rw [hUU]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)) }
  let S₀ : SchurRing Γ := ofExistsPartition R₀ ⟨P₀, hP₀, Or.inl rfl, fun B hB ↦ by
    rcases hB with rfl | rfl; · rw [Set.inv_singleton, inv_one]; exact Or.inl rfl
    · right; ext g
      simp only [Set.mem_inv, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, inv_eq_one],
    rfl⟩
  have hbot : (⊥ : SchurRing Γ) = S₀ := by
    refine le_antisymm bot_le fun r hr ↦ mem_sInf.mpr fun S _ ↦ ?_
    rw [mem_ofExistsPartition] at hr
    change r ∈ M₀ at hr; rw [hspan] at hr
    refine Submodule.span_induction ?_ S.zero_mem (fun _ _ _ _ ↦ S.add_mem)
      (fun z _ _ ha ↦ S.zsmul_mem ha z) hr
    rintro _ (rfl | rfl); · exact S.one_mem
    · exact S.univ_mem
  rw [hbot]
  exact basicSets_eq_of_isPartition hP₀ (by rw [← coe_toSubring, toSubring_ofExistsPartition]; rfl)

/-- The **Schur ring generated by a set of elements** `X : Set (MonoidAlgebra ℤ Γ)`. -/
@[expose]
def closure (X : Set (MonoidAlgebra ℤ Γ)) : SchurRing Γ := sInf {S : SchurRing Γ | X ⊆ S}

/-- Definitional unfolding of `SchurRing.closure`. -/
theorem closure_def (X : Set (MonoidAlgebra ℤ Γ)) :
    closure X = sInf {S : SchurRing Γ | X ⊆ S} := rfl

/-- Every generating set `X` is contained in `SchurRing.closure X`. -/
theorem subset_closure (X : Set (MonoidAlgebra ℤ Γ)) :
    X ⊆ (closure X : Set (MonoidAlgebra ℤ Γ)) := fun _ hx ↦ mem_sInf.mpr fun _ hS ↦ hS hx

/-- Universal property of `SchurRing.closure`. -/
@[simp, grind =] theorem closure_le_iff {X : Set (MonoidAlgebra ℤ Γ)} {S : SchurRing Γ} :
    closure X ≤ S ↔ X ⊆ (S : Set (MonoidAlgebra ℤ Γ)) :=
  ⟨fun h ↦ Set.Subset.trans (subset_closure X) h, fun h ↦ sInf_le h⟩

/-- The **Schur ring generated by a single group-ring element** `r : MonoidAlgebra ℤ Γ`. -/
@[expose]
def ofElement (r : MonoidAlgebra ℤ Γ) : SchurRing Γ := closure {r}

/-- Definitional unfolding of `SchurRing.ofElement`. -/
theorem ofElement_def (r : MonoidAlgebra ℤ Γ) : ofElement r = closure {r} := rfl

/-- `r` belongs to the Schur ring `ofElement r` it generates. -/
theorem mem_ofElement (r : MonoidAlgebra ℤ Γ) : r ∈ ofElement r :=
  subset_closure {r} (Set.mem_singleton r)

/-- Universal property of `SchurRing.ofElement`. -/
@[simp, grind =] theorem ofElement_le_iff {r : MonoidAlgebra ℤ Γ} {S : SchurRing Γ} :
    ofElement r ≤ S ↔ r ∈ S := by rw [ofElement_def, closure_le_iff, Set.singleton_subset_iff]; rfl

/-- The **Schur ring `⟨⟨C⟩⟩` generated by a subset** `C : Set Γ`. -/
@[expose]
def ofSet (C : Set Γ) : SchurRing Γ := closure {simpleQuantity C}

/-- Definitional unfolding of `SchurRing.ofSet`. -/
theorem ofSet_def (C : Set Γ) : ofSet C = closure {simpleQuantity C} := rfl

/-- `ofSet C` coincides with `ofElement (simpleQuantity C)`. -/
theorem ofSet_eq_ofElement (C : Set Γ) : ofSet C = ofElement (simpleQuantity C) := rfl

/-- The simple quantity `simpleQuantity C` belongs to `ofSet C`. -/
theorem simpleQuantity_mem_ofSet (C : Set Γ) : simpleQuantity C ∈ ofSet C :=
  mem_ofElement (simpleQuantity C)

/-- Universal property of `SchurRing.ofSet`: `ofSet C ≤ S ↔ simpleQuantity C ∈ S`. -/
@[simp, grind =] theorem ofSet_le_iff {C : Set Γ} {S : SchurRing Γ} :
    ofSet C ≤ S ↔ simpleQuantity C ∈ S := ofElement_le_iff

/-! ### 7. Automorphism-Orbit (Cyclotomic) and Conjugacy-Class Schur Rings -/

/-- The **automorphism-orbit (cyclotomic) Schur ring** `S(Γ, Δ)` associated to `Δ ≤ MulAut Γ`. -/
@[expose]
def ofMulAutSubgroup (Δ : Subgroup (MulAut Γ)) : SchurRing Γ :=
  ofLevelSetClosed
    (sInf ((fun φ : MulAut Γ ↦
      RingHom.eqLocus (MonoidAlgebra.domCongr ℤ ℤ φ).toRingHom (RingHom.id _)) '' Δ))
    (Subring.mem_sInf.mpr (by
      rintro _ ⟨φ, _, rfl⟩
      change (MonoidAlgebra.domCongr ℤ ℤ φ) (simpleQuantity Set.univ) = simpleQuantity Set.univ
      ext g; rw [coeff_domCongr_apply, coeff_simpleQuantity_of_mem (Set.mem_univ _),
        coeff_simpleQuantity_of_mem (Set.mem_univ _)]))
    (fun r hr ↦ Subring.mem_sInf.mpr (by
      rintro _ ⟨φ, hφ, rfl⟩
      have hfix : MonoidAlgebra.domCongr ℤ ℤ φ r = r := Subring.mem_sInf.mp hr _ ⟨φ, hφ, rfl⟩
      change (MonoidAlgebra.domCongr ℤ ℤ φ) (groupInv r) = groupInv r; ext g
      have hg := congrArg (fun x : MonoidAlgebra ℤ Γ ↦ x.coeff g⁻¹) hfix
      rw [coeff_domCongr_apply] at hg
      rw [coeff_domCongr_apply, coeff_groupInv, coeff_groupInv, ← map_inv]; exact hg))
    (fun r hr k ↦ Subring.mem_sInf.mpr (by
      rintro _ ⟨φ, hφ, rfl⟩
      have hfix : MonoidAlgebra.domCongr ℤ ℤ φ r = r := Subring.mem_sInf.mp hr _ ⟨φ, hφ, rfl⟩
      change (MonoidAlgebra.domCongr ℤ ℤ φ) (levelSet r k) = levelSet r k; ext g
      have hg := congrArg (fun x : MonoidAlgebra ℤ Γ ↦ x.coeff g) hfix
      rw [coeff_domCongr_apply] at hg
      simp only [coeff_domCongr_apply, coeff_levelSet, Set.indicator_apply, Set.mem_ofPred_eq,
        Pi.one_apply, hg]))

/-- An element `r` lies in `ofMulAutSubgroup Δ` iff its coefficients are `Δ`-invariant. -/
@[simp, grind =] theorem mem_ofMulAutSubgroup_iff {Δ : Subgroup (MulAut Γ)}
    {r : MonoidAlgebra ℤ Γ} :
    r ∈ ofMulAutSubgroup Δ ↔ ∀ φ ∈ Δ, ∀ g : Γ, r.coeff (φ g) = r.coeff g := by
  rw [ofMulAutSubgroup, mem_ofLevelSetClosed]
  simp only [Subring.mem_sInf, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  have hel : ∀ φ : MulAut Γ, r ∈ RingHom.eqLocus (MonoidAlgebra.domCongr ℤ ℤ φ).toRingHom
      (RingHom.id _) ↔ MonoidAlgebra.domCongr ℤ ℤ φ r = r := fun _ ↦ Iff.rfl
  simp_rw [hel]; refine ⟨fun h φ hφ g ↦ ?_, fun h φ hφ ↦ ?_⟩
  · have h' := congrArg (fun x : MonoidAlgebra ℤ Γ ↦ x.coeff g) (h φ⁻¹ (Δ.inv_mem hφ))
    rw [coeff_domCongr_apply] at h'; exact h'
  · ext g; rw [coeff_domCongr_apply]; exact h φ⁻¹ (Δ.inv_mem hφ) g

/-- The basic sets of `ofMulAutSubgroup Δ` are the `Δ`-orbits on `Γ`. -/
@[simp] theorem basicSets_ofMulAutSubgroup (Δ : Subgroup (MulAut Γ)) :
    (ofMulAutSubgroup Δ).basicSets = Set.range (fun g : Γ ↦ MulAction.orbit Δ g) := by
  have hP : Setoid.IsPartition (Set.range fun g : Γ ↦ MulAction.orbit Δ g) := by
    have heq : (Set.range fun g : Γ ↦ MulAction.orbit Δ g) = (MulAction.orbitRel Δ Γ).classes := by
      ext B; simp only [Set.mem_range, Setoid.classes, Set.mem_ofPred_eq]
      exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩⟩
    exact heq ▸ Setoid.isPartition_classes (MulAction.orbitRel Δ Γ)
  refine basicSets_eq_of_isPartition hP ?_
  ext r; simp only [SetLike.mem_coe, mem_ofMulAutSubgroup_iff]
  rw [mem_span_simpleQuantity_set_iff_const hP]
  refine ⟨fun h B hB x hx y hy ↦ ?_, fun h φ hφ g ↦ ?_⟩
  · rcases hB with ⟨g, rfl⟩; rcases hx with ⟨⟨φ₁, hφ₁⟩, rfl⟩; rcases hy with ⟨⟨φ₂, hφ₂⟩, rfl⟩
    exact (h φ₁ hφ₁ g).trans (h φ₂ hφ₂ g).symm
  · exact h (MulAction.orbit Δ g) ⟨g, rfl⟩ (φ g) ⟨⟨φ, hφ⟩, rfl⟩ g (MulAction.mem_orbit_self g)

end BasicAPI

/-- The **conjugacy-class Schur ring** over `Γ`, induced by the inner automorphism subgroup. -/
@[expose]
def conjClasses (Γ : Type*) [Group Γ] [Finite Γ] : SchurRing Γ :=
  ofMulAutSubgroup (MulAut.conj (G := Γ)).range

section ConjAndWitnesses
variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- Membership in `SchurRing.conjClasses`: coefficients are invariant under conjugation. -/
@[simp, grind =] theorem mem_conjClasses_iff {r : MonoidAlgebra ℤ Γ} :
    r ∈ conjClasses Γ ↔ ∀ h g : Γ, r.coeff (h * g * h⁻¹) = r.coeff g := by
  simp only [conjClasses, mem_ofMulAutSubgroup_iff, MonoidHom.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, MulAut.conj_apply]

/-- The basic sets of `conjClasses Γ` are the conjugacy classes of `Γ`. -/
@[simp] theorem basicSets_conjClasses :
    (conjClasses Γ).basicSets = Set.range (ConjClasses.carrier (α := Γ)) := by
  rw [conjClasses, basicSets_ofMulAutSubgroup]
  have horb : ∀ g : Γ, MulAction.orbit (MulAut.conj (G := Γ)).range g =
      (ConjClasses.mk g).carrier := fun g ↦ by
    ext x; simp only [MulAction.mem_orbit_iff, Subtype.exists, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff, MonoidHom.mem_range]
    refine ⟨?_, fun ⟨c, hcx⟩ ↦ ⟨MulAut.conj c, ⟨c, rfl⟩, hcx⟩⟩
    rintro ⟨_, ⟨c, rfl⟩, hcx⟩; exact ⟨c, hcx⟩
  ext B; simp only [Set.mem_range, horb]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨ConjClasses.mk g, hg⟩,
    fun ⟨c, hc⟩ ↦ let ⟨g, hg⟩ := ConjClasses.mk_surjective c; ⟨g, hg ▸ hc⟩⟩

/-- The underlying subring of `conjClasses Γ` is the center `Subring.center (MonoidAlgebra ℤ Γ)`. -/
theorem toSubring_conjClasses :
    (conjClasses Γ).toSubring = Subring.center (MonoidAlgebra ℤ Γ) := by
  ext r; rw [mem_toSubring, mem_conjClasses_iff, Subring.mem_center_iff]
  refine ⟨fun h x ↦ ?_, fun h a g ↦ ?_⟩
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [zero_mul, mul_zero]
    | add x₁ x₂ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
    | single a c =>
      ext y; rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
        mul_comm c]; congr 1
      simpa only [← mul_assoc, mul_inv_cancel, one_mul] using (h a (a⁻¹ * y)).symm
  · have ha := congrArg (fun z : MonoidAlgebra ℤ Γ ↦ z.coeff (a * g)) (h (MonoidAlgebra.single a 1))
    simpa only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      one_mul, mul_one, inv_mul_cancel_left] using ha.symm

/-! ### 8. Nontrivial Separation Witnesses on `DihedralGroup 3` -/

/-- Strict separation `⊥ < conjClasses (DihedralGroup 3)` on the dihedral group of order `6`. -/
theorem bot_lt_conjClasses_dihedralGroup_three :
    (⊥ : SchurRing (DihedralGroup 3)) < conjClasses (DihedralGroup 3) := by
  refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
  have : Nontrivial (DihedralGroup 3) := ⟨DihedralGroup.r 0, DihedralGroup.sr 0, by decide⟩
  let C : Set (DihedralGroup 3) := {DihedralGroup.r 1, DihedralGroup.r 2}
  have hC_conj : simpleQuantity C ∈ conjClasses (DihedralGroup 3) := by
    rw [mem_conjClasses_iff]; intro h g
    have hmem : h * g * h⁻¹ ∈ C ↔ g ∈ C := by revert h g; decide
    by_cases hg : g ∈ C
    · rw [coeff_simpleQuantity_of_mem (hmem.mpr hg), coeff_simpleQuantity_of_mem hg]
    · rw [coeff_simpleQuantity_of_notMem (mt hmem.mp hg), coeff_simpleQuantity_of_notMem hg]
  have hC_bot : simpleQuantity C ∈ (⊥ : SchurRing (DihedralGroup 3)) := hEq ▸ hC_conj
  have hdiff_mem : ((Set.univ : Set (DihedralGroup 3)) \ {1}) ∈
      (⊥ : SchurRing (DihedralGroup 3)).basicSets := by
    rw [basicSets_bot_of_nontrivial]; exact Or.inr rfl
  have hr1 : DihedralGroup.r (1 : ZMod 3) ∈ (Set.univ : Set (DihedralGroup 3)) \ {1} :=
    ⟨Set.mem_univ _, by decide⟩
  have hsr0 : DihedralGroup.sr (0 : ZMod 3) ∈ (Set.univ : Set (DihedralGroup 3)) \ {1} :=
    ⟨Set.mem_univ _, by decide⟩
  have heq := mem_iff_const_on_basicSets.mp hC_bot _ hdiff_mem _ hr1 _ hsr0
  have hr1C : DihedralGroup.r (1 : ZMod 3) ∈ C := Or.inl rfl
  have hsr0C : DihedralGroup.sr (0 : ZMod 3) ∉ C := by
    simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  rw [coeff_simpleQuantity_of_mem hr1C, coeff_simpleQuantity_of_notMem hsr0C] at heq
  exact one_ne_zero heq

/-- Strict separation `conjClasses (DihedralGroup 3) < ⊤` on the dihedral group of order `6`. -/
theorem conjClasses_lt_top_dihedralGroup_three :
    conjClasses (DihedralGroup 3) < (⊤ : SchurRing (DihedralGroup 3)) := by
  refine lt_of_le_of_ne le_top fun hEq ↦ ?_
  let r : MonoidAlgebra ℤ (DihedralGroup 3) := MonoidAlgebra.single (DihedralGroup.r 1) 1
  have hr_conj : r ∈ conjClasses (DihedralGroup 3) := hEq.symm ▸ mem_top r
  have hconj := mem_conjClasses_iff.mp hr_conj (DihedralGroup.sr 0) (DihedralGroup.r 1)
  have hprod : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r 1 *
      (DihedralGroup.sr 0)⁻¹ = DihedralGroup.r 2 := by decide
  rw [hprod] at hconj
  have hne : DihedralGroup.r (2 : ZMod 3) ≠ DihedralGroup.r 1 := by decide
  classical
  simp only [r, MonoidAlgebra.coeff_single, Finsupp.single_apply, hne, ↓reduceIte] at hconj
  exact zero_ne_one hconj

end ConjAndWitnesses
end SchurRing
