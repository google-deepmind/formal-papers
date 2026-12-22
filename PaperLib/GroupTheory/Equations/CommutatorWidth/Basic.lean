module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Group

/-!
# Commutator Length, Square Length, and Exact Verbal Widths of Surface Words

This module develops commutator length $\mathrm{cl}_G(g)$ and square length $\mathrm{sq}_G(g)$
in arbitrary groups, the Lyndon–Newman and Dyck three-square identities, and the Culler–Edmunds
exact genus formulas $\mathrm{cl}(W_g) = g$ and $\mathrm{sq}(W_g) = 2 g + 1$ ($g \ge 1$) for
orientable surface words $W_g = [a_1, b_1] \cdots [a_g, b_g]$ in free groups.

## Main declarations

* `Group.IsProdOfCommutators`, `Group.elemCommutatorLength`, `Group.squareSubgroup`,
  `Group.IsProdOfSquares`, `Group.squareLength`, `Group.commutatorElement_eq_mul_three_sq`,
  `Group.commutator_le_squareSubgroup`, `Group.squareLength_commutatorElement_le`,
  `Group.sq_mul_commutatorElement_eq_mul_three_sq`,
  `Group.IsProdOfCommutators.isProdOfSquares_two_mul_add_one`,
  `Group.squareLength_le_two_mul_commutatorLength_add_one`: verbal widths and Dyck's relation.
* `FreeGroup.surfaceCommutatorWord`, `FreeGroup.commutatorLength_surfaceCommutatorWord`,
  `FreeGroup.squareLength_surfaceCommutatorWord`, `FreeGroup.squareLength_commutatorElement_of_ne`:
  Culler's commutator-length and Edmunds' square-length formulas for orientable surface words.

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

namespace Group

section WordWidths

variable {G H : Type*} [Group G] [Group H]

/-- An element $g \in G$ is a product of $k$ commutators if $g = [x_1, y_1] \cdots [x_k, y_k]$. -/
def IsProdOfCommutators (g : G) (k : ℕ) : Prop :=
  ∃ L : List (G × G), L.length = k ∧ (L.map fun p ↦ ⁅p.1, p.2⁆).prod = g

/-- Definitional unfolding of `Group.IsProdOfCommutators`. -/
theorem isProdOfCommutators_def (g : G) (k : ℕ) :
    IsProdOfCommutators g k =
      (∃ L : List (G × G), L.length = k ∧ (L.map fun p ↦ ⁅p.1, p.2⁆).prod = g) := rfl

/-- Equivalence unfolding `Group.IsProdOfCommutators` as a length-`k` list of commutator pairs. -/
@[grind =]
theorem isProdOfCommutators_iff {g : G} {k : ℕ} :
    IsProdOfCommutators g k ↔
      ∃ L : List (G × G), L.length = k ∧ (L.map fun p ↦ ⁅p.1, p.2⁆).prod = g := Iff.rfl

@[simp, grind =]
theorem isProdOfCommutators_zero_iff {g : G} : IsProdOfCommutators g 0 ↔ g = 1 :=
  ⟨fun ⟨L, hlen, hprod⟩ ↦ by rw [← hprod, List.length_eq_zero_iff.mp hlen]; rfl,
   fun h ↦ h ▸ ⟨[], rfl, rfl⟩⟩

@[simp, grind =]
theorem isProdOfCommutators_one_iff {g : G} : IsProdOfCommutators g 1 ↔ ∃ x y : G, ⁅x, y⁆ = g := by
  refine ⟨fun ⟨L, hlen, hprod⟩ ↦ ?_, fun ⟨x, y, hxy⟩ ↦ ⟨[(x, y)], rfl, by simpa⟩⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := List.length_eq_one_iff.mp hlen; exact ⟨x, y, by simpa using hprod⟩

/-- The product of a `k₁`-commutator product and a `k₂`-commutator product is a `(k₁ + k₂)`-fold
commutator product. -/
theorem IsProdOfCommutators.mul {g₁ g₂ : G} {k₁ k₂ : ℕ}
    (h₁ : IsProdOfCommutators g₁ k₁) (h₂ : IsProdOfCommutators g₂ k₂) :
    IsProdOfCommutators (g₁ * g₂) (k₁ + k₂) := by
  obtain ⟨L₁, hl₁, rfl⟩ := h₁; obtain ⟨L₂, hl₂, rfl⟩ := h₂
  exact ⟨L₁ ++ L₂, by simp [hl₁, hl₂], by simp⟩

/-- The inverse of a `k`-fold commutator product is a `k`-fold commutator product. -/
theorem IsProdOfCommutators.inv {g : G} {k : ℕ} (h : IsProdOfCommutators g k) :
    IsProdOfCommutators g⁻¹ k := by
  obtain ⟨L, rfl, rfl⟩ := h
  refine ⟨L.reverse.map Prod.swap, by simp, ?_⟩
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append, ih]
    simp [commutatorElement_inv]

/-- Conjugating a `k`-fold commutator product yields a `k`-fold commutator product. -/
theorem IsProdOfCommutators.conj {g : G} {k : ℕ} (h : IsProdOfCommutators g k) (z : G) :
    IsProdOfCommutators (z * g * z⁻¹) k := by
  obtain ⟨L, rfl, rfl⟩ := h
  refine ⟨L.map fun p ↦ (z * p.1 * z⁻¹, z * p.2 * z⁻¹), by simp, ?_⟩
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, ih, ← conjugate_commutatorElement]; group

/-- Monoid homomorphisms preserve `k`-fold commutator products. -/
theorem IsProdOfCommutators.map {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) {g : G} {k : ℕ} (h : IsProdOfCommutators g k) : IsProdOfCommutators (f g) k := by
  obtain ⟨L, hl, rfl⟩ := h
  exact ⟨L.map fun p ↦ (f p.1, f p.2), by simp [hl], by simp [map_list_prod, Function.comp_def]⟩

/-- $g \in [G, G]$ iff $g$ is a product of $k$ commutators for some $k \in \mathbb{N}$. -/
theorem mem_commutator_iff_exists_isProdOfCommutators {g : G} :
    g ∈ commutator G ↔ ∃ k : ℕ, IsProdOfCommutators g k := by
  rw [commutator_eq_closure]
  refine ⟨fun hg ↦ Subgroup.closure_induction
    (fun _ ⟨a, b, hab⟩ ↦ ⟨1, isProdOfCommutators_one_iff.mpr ⟨a, b, hab⟩⟩)
    ⟨0, isProdOfCommutators_zero_iff.mpr rfl⟩
    (fun _ _ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, hk₁.mul hk₂⟩)
    (fun _ _ ⟨k, hk⟩ ↦ ⟨k, hk.inv⟩) hg, ?_⟩
  rintro ⟨-, L, -, rfl⟩; induction L with
  | nil => simp
  | cons p L ih => exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨p.1, p.2, rfl⟩) ih

/-- The commutator length $\mathrm{cl}_G(g) \in \mathbb{N}$ of $g \in G$, defined as the least
$k \in \mathbb{N}$ such that $g$ is a product of $k$ commutators ($0$ when $g \notin [G, G]$). -/
noncomputable def elemCommutatorLength (g : G) : ℕ := sInf { k : ℕ | IsProdOfCommutators g k }

/-- Definitional unfolding of `Group.elemCommutatorLength`. -/
theorem elemCommutatorLength_def (g : G) :
    elemCommutatorLength g = sInf { k : ℕ | IsProdOfCommutators g k } := rfl

/-- Totalized value outside the derived subgroup: `elemCommutatorLength g = 0` when
$g \notin [G, G]$. -/
theorem elemCommutatorLength_eq_zero_of_not_mem {g : G} (hg : g ∉ commutator G) :
    elemCommutatorLength g = 0 := by
  have hemp : { k : ℕ | IsProdOfCommutators g k } = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun k hk ↦ hg (mem_commutator_iff_exists_isProdOfCommutators.mpr ⟨k, hk⟩)
  rw [elemCommutatorLength_def, hemp, Nat.sInf_empty]

/-- Every element $g \in [G, G]$ is a product of `elemCommutatorLength g` commutators. -/
theorem isProdOfCommutators_elemCommutatorLength {g : G} (hg : g ∈ commutator G) :
    IsProdOfCommutators g (elemCommutatorLength g) :=
  let ⟨k, hk⟩ := mem_commutator_iff_exists_isProdOfCommutators.mp hg
  Nat.sInf_mem (s := { m : ℕ | IsProdOfCommutators g m }) ⟨k, hk⟩

/-- If $g$ is a product of $k$ commutators, then `elemCommutatorLength g ≤ k`. -/
theorem elemCommutatorLength_le_of_isProdOfCommutators {g : G} {k : ℕ}
    (hk : IsProdOfCommutators g k) : elemCommutatorLength g ≤ k := Nat.sInf_le hk

@[simp, grind =]
theorem elemCommutatorLength_one : elemCommutatorLength (1 : G) = 0 :=
  Nat.eq_zero_of_le_zero (elemCommutatorLength_le_of_isProdOfCommutators
    (isProdOfCommutators_zero_iff.mpr rfl))

/-- `elemCommutatorLength g = 0` iff either $g = 1$ or $g \notin [G, G]$. -/
theorem elemCommutatorLength_eq_zero_iff {g : G} :
    elemCommutatorLength g = 0 ↔ g = 1 ∨ g ∉ commutator G := by
  by_cases hg : g ∈ commutator G
  · simp only [hg, not_true_eq_false, or_false]
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ elemCommutatorLength_one⟩
    have hp := isProdOfCommutators_elemCommutatorLength hg
    rwa [h0, isProdOfCommutators_zero_iff] at hp
  · simp [hg, elemCommutatorLength_eq_zero_of_not_mem hg]

/-- Every nontrivial element of $[G, G]$ has commutator length at least $1$. -/
theorem elemCommutatorLength_pos_of_ne_one {g : G} (hg : g ∈ commutator G) (hne : g ≠ 1) :
    1 ≤ elemCommutatorLength g :=
  Nat.pos_of_ne_zero fun h0 ↦ (elemCommutatorLength_eq_zero_iff.mp h0).elim hne fun h ↦ h hg

@[simp, grind =]
theorem elemCommutatorLength_inv (g : G) : elemCommutatorLength g⁻¹ = elemCommutatorLength g := by
  by_cases hg : g ∈ commutator G
  · refine le_antisymm
      (elemCommutatorLength_le_of_isProdOfCommutators
        (isProdOfCommutators_elemCommutatorLength hg).inv) ?_
    simpa only [inv_inv] using elemCommutatorLength_le_of_isProdOfCommutators
      (isProdOfCommutators_elemCommutatorLength (Subgroup.inv_mem _ hg)).inv
  · rw [elemCommutatorLength_eq_zero_of_not_mem hg, elemCommutatorLength_eq_zero_of_not_mem
      (fun h ↦ hg (by simpa using Subgroup.inv_mem _ h))]

@[simp, grind =]
theorem elemCommutatorLength_conj (z g : G) :
    elemCommutatorLength (z * g * z⁻¹) = elemCommutatorLength g := by
  have aux : ∀ a b : G, elemCommutatorLength (a * b * a⁻¹) ≤ elemCommutatorLength b := fun a b ↦ by
    by_cases hb : b ∈ commutator G
    · exact elemCommutatorLength_le_of_isProdOfCommutators
        ((isProdOfCommutators_elemCommutatorLength hb).conj a)
    · have hconj : a * b * a⁻¹ ∉ commutator G := fun hc ↦ hb <|
        (show a⁻¹ * (a * b * a⁻¹) * (a⁻¹)⁻¹ = b by group) ▸
          (inferInstance : (commutator G).Normal).conj_mem _ hc a⁻¹
      rw [elemCommutatorLength_eq_zero_of_not_mem hconj]; exact Nat.zero_le _
  refine le_antisymm (aux z g) ?_
  have hback := aux z⁻¹ (z * g * z⁻¹)
  rwa [show z⁻¹ * (z * g * z⁻¹) * (z⁻¹)⁻¹ = g by group] at hback

/-- Every simple commutator `[x, y]` has commutator length at most $1$. -/
theorem elemCommutatorLength_commutatorElement_le (x y : G) : elemCommutatorLength ⁅x, y⁆ ≤ 1 :=
  elemCommutatorLength_le_of_isProdOfCommutators (isProdOfCommutators_one_iff.mpr ⟨x, y, rfl⟩)

/-- Subadditivity of `Group.elemCommutatorLength` on $[G, G]$. -/
theorem elemCommutatorLength_mul_le {g₁ g₂ : G}
    (hg₁ : g₁ ∈ commutator G) (hg₂ : g₂ ∈ commutator G) :
    elemCommutatorLength (g₁ * g₂) ≤ elemCommutatorLength g₁ + elemCommutatorLength g₂ :=
  elemCommutatorLength_le_of_isProdOfCommutators <|
    (isProdOfCommutators_elemCommutatorLength hg₁).mul
      (isProdOfCommutators_elemCommutatorLength hg₂)

/-- Monotonicity of `Group.elemCommutatorLength` under monoid homomorphisms on $[G, G]$. -/
theorem map_elemCommutatorLength_le {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) {g : G} (hg : g ∈ commutator G) :
    elemCommutatorLength (f g) ≤ elemCommutatorLength g :=
  elemCommutatorLength_le_of_isProdOfCommutators
    ((isProdOfCommutators_elemCommutatorLength hg).map f)

variable (G) in
/-- The normal subgroup $G^2 \trianglelefteq G$ generated by all squares $\{x^2 : x \in G\}$. -/
def squareSubgroup : Subgroup G := Subgroup.closure { g : G | ∃ x : G, x ^ 2 = g }

variable (G) in
/-- Definitional unfolding of `Group.squareSubgroup`. -/
theorem squareSubgroup_def : squareSubgroup G = Subgroup.closure { g : G | ∃ x : G, x ^ 2 = g } :=
  rfl

/-- Every square $x^2$ lies in `Group.squareSubgroup G`. -/
theorem sq_mem_squareSubgroup (x : G) : x ^ 2 ∈ squareSubgroup G :=
  Subgroup.subset_closure ⟨x, rfl⟩

/-- The square subgroup $G^2$ is normal in $G$ since $z x^2 z^{-1} = (z x z^{-1})^2$. -/
instance instNormalSquareSubgroup : (squareSubgroup G).Normal :=
  ⟨fun _ hn z ↦ Subgroup.closure_induction
    (fun _ ⟨x, hx⟩ ↦ by
      subst hx; rw [show z * x ^ 2 * z⁻¹ = (z * x * z⁻¹) ^ 2 by simp [sq, mul_assoc]]
      exact sq_mem_squareSubgroup _)
    (by simp)
    (fun x y _ _ hx hy ↦ by
      rw [show z * (x * y) * z⁻¹ = (z * x * z⁻¹) * (z * y * z⁻¹) by group]
      exact Subgroup.mul_mem _ hx hy)
    (fun x _ hx ↦ by
      rw [show z * x⁻¹ * z⁻¹ = (z * x * z⁻¹)⁻¹ by group]; exact Subgroup.inv_mem _ hx) hn⟩

/-- An element $g \in G$ is a product of $k$ squares if $g = z_1^2 \cdots z_k^2$. -/
def IsProdOfSquares (g : G) (k : ℕ) : Prop :=
  ∃ L : List G, L.length = k ∧ (L.map fun z ↦ z ^ 2).prod = g

/-- Definitional unfolding of `Group.IsProdOfSquares`. -/
theorem isProdOfSquares_def (g : G) (k : ℕ) :
    IsProdOfSquares g k = (∃ L : List G, L.length = k ∧ (L.map fun z ↦ z ^ 2).prod = g) := rfl

/-- Equivalence unfolding `Group.IsProdOfSquares` as a length-`k` list of elements whose squares
multiply to `g`. -/
@[grind =]
theorem isProdOfSquares_iff {g : G} {k : ℕ} :
    IsProdOfSquares g k ↔ ∃ L : List G, L.length = k ∧ (L.map fun z ↦ z ^ 2).prod = g := Iff.rfl

@[simp, grind =]
theorem isProdOfSquares_zero_iff {g : G} : IsProdOfSquares g 0 ↔ g = 1 :=
  ⟨fun ⟨L, hlen, hprod⟩ ↦ by rw [← hprod, List.length_eq_zero_iff.mp hlen]; rfl,
   fun h ↦ h ▸ ⟨[], rfl, rfl⟩⟩

@[simp, grind =]
theorem isProdOfSquares_one_iff {g : G} : IsProdOfSquares g 1 ↔ ∃ z : G, z ^ 2 = g := by
  refine ⟨fun ⟨L, hlen, hprod⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨[z], rfl, by simpa⟩⟩
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hlen; exact ⟨z, by simpa using hprod⟩

/-- The product of a `k₁`-square product and a `k₂`-square product is a `(k₁ + k₂)`-square
product. -/
theorem IsProdOfSquares.mul {g₁ g₂ : G} {k₁ k₂ : ℕ}
    (h₁ : IsProdOfSquares g₁ k₁) (h₂ : IsProdOfSquares g₂ k₂) :
    IsProdOfSquares (g₁ * g₂) (k₁ + k₂) := by
  obtain ⟨L₁, hl₁, rfl⟩ := h₁; obtain ⟨L₂, hl₂, rfl⟩ := h₂
  exact ⟨L₁ ++ L₂, by simp [hl₁, hl₂], by simp⟩

/-- The inverse of a `k`-square product is a `k`-square product. -/
theorem IsProdOfSquares.inv {g : G} {k : ℕ} (h : IsProdOfSquares g k) :
    IsProdOfSquares g⁻¹ k := by
  obtain ⟨L, rfl, rfl⟩ := h
  refine ⟨L.reverse.map Inv.inv, by simp, ?_⟩
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append, ih]; simp [inv_pow]

/-- Conjugating a `k`-square product yields a `k`-square product. -/
theorem IsProdOfSquares.conj {g : G} {k : ℕ} (h : IsProdOfSquares g k) (w : G) :
    IsProdOfSquares (w * g * w⁻¹) k := by
  obtain ⟨L, rfl, rfl⟩ := h
  refine ⟨L.map fun z ↦ w * z * w⁻¹, by simp, ?_⟩
  induction L with
  | nil => simp
  | cons z L ih => simp only [List.map_cons, List.prod_cons]; rw [ih]; simp only [sq]; group

/-- Monoid homomorphisms preserve `k`-square products. -/
theorem IsProdOfSquares.map {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) {g : G} {k : ℕ} (h : IsProdOfSquares g k) : IsProdOfSquares (f g) k := by
  obtain ⟨L, hl, rfl⟩ := h
  exact ⟨L.map f, by simp [hl], by simp [map_list_prod, Function.comp_def]⟩

/-- $g \in G^2$ if and only if $g$ is a product of $k$ squares for some $k \in \mathbb{N}$. -/
theorem mem_squareSubgroup_iff_exists_isProdOfSquares {g : G} :
    g ∈ squareSubgroup G ↔ ∃ k : ℕ, IsProdOfSquares g k := by
  rw [squareSubgroup_def]
  refine ⟨fun hg ↦ Subgroup.closure_induction
    (fun _ ⟨z, hz⟩ ↦ ⟨1, isProdOfSquares_one_iff.mpr ⟨z, hz⟩⟩)
    ⟨0, isProdOfSquares_zero_iff.mpr rfl⟩
    (fun _ _ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, hk₁.mul hk₂⟩)
    (fun _ _ ⟨k, hk⟩ ↦ ⟨k, hk.inv⟩) hg, ?_⟩
  rintro ⟨-, L, -, rfl⟩; induction L with
  | nil => simp
  | cons z L ih => exact Subgroup.mul_mem _ (sq_mem_squareSubgroup z) ih

/-- The square length $\mathrm{sq}_G(g) \in \mathbb{N}$ of $g \in G$, defined as the least
$k \in \mathbb{N}$ such that $g$ is a product of $k$ squares ($0$ when $g \notin G^2$). -/
noncomputable def squareLength (g : G) : ℕ := sInf { k : ℕ | IsProdOfSquares g k }

/-- Definitional unfolding of `Group.squareLength`. -/
theorem squareLength_def (g : G) : squareLength g = sInf { k : ℕ | IsProdOfSquares g k } := rfl

/-- Totalized value outside the square subgroup: `squareLength g = 0` when $g \notin G^2$. -/
theorem squareLength_eq_zero_of_not_mem {g : G} (hg : g ∉ squareSubgroup G) :
    squareLength g = 0 := by
  have hemp : { k : ℕ | IsProdOfSquares g k } = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun k hk ↦ hg (mem_squareSubgroup_iff_exists_isProdOfSquares.mpr ⟨k, hk⟩)
  rw [squareLength_def, hemp, Nat.sInf_empty]

/-- Every element $g \in G^2$ is a product of `squareLength g` squares. -/
theorem isProdOfSquares_squareLength {g : G} (hg : g ∈ squareSubgroup G) :
    IsProdOfSquares g (squareLength g) :=
  let ⟨k, hk⟩ := mem_squareSubgroup_iff_exists_isProdOfSquares.mp hg
  Nat.sInf_mem (s := { m : ℕ | IsProdOfSquares g m }) ⟨k, hk⟩

/-- If $g$ is a product of $k$ squares, then `squareLength g ≤ k`. -/
theorem squareLength_le_of_isProdOfSquares {g : G} {k : ℕ}
    (hk : IsProdOfSquares g k) : squareLength g ≤ k := Nat.sInf_le hk

@[simp, grind =]
theorem squareLength_one : squareLength (1 : G) = 0 :=
  Nat.eq_zero_of_le_zero (squareLength_le_of_isProdOfSquares (isProdOfSquares_zero_iff.mpr rfl))

/-- `squareLength g = 0` iff either $g = 1$ or $g \notin G^2$. -/
theorem squareLength_eq_zero_iff {g : G} :
    squareLength g = 0 ↔ g = 1 ∨ g ∉ squareSubgroup G := by
  by_cases hg : g ∈ squareSubgroup G
  · simp only [hg, not_true_eq_false, or_false]
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ squareLength_one⟩
    have hp := isProdOfSquares_squareLength hg
    rwa [h0, isProdOfSquares_zero_iff] at hp
  · simp [hg, squareLength_eq_zero_of_not_mem hg]

/-- Every nontrivial element of $G^2$ has square length at least $1$. -/
theorem squareLength_pos_of_ne_one {g : G} (hg : g ∈ squareSubgroup G) (hne : g ≠ 1) :
    1 ≤ squareLength g :=
  Nat.pos_of_ne_zero fun h0 ↦ (squareLength_eq_zero_iff.mp h0).elim hne fun h ↦ h hg

@[simp, grind =]
theorem squareLength_inv (g : G) : squareLength g⁻¹ = squareLength g := by
  by_cases hg : g ∈ squareSubgroup G
  · refine le_antisymm
      (squareLength_le_of_isProdOfSquares (isProdOfSquares_squareLength hg).inv) ?_
    simpa only [inv_inv] using
      squareLength_le_of_isProdOfSquares (isProdOfSquares_squareLength (Subgroup.inv_mem _ hg)).inv
  · rw [squareLength_eq_zero_of_not_mem hg, squareLength_eq_zero_of_not_mem
      (fun h ↦ hg (by simpa using Subgroup.inv_mem _ h))]

@[simp, grind =]
theorem squareLength_conj (w g : G) : squareLength (w * g * w⁻¹) = squareLength g := by
  have aux : ∀ a b : G, squareLength (a * b * a⁻¹) ≤ squareLength b := fun a b ↦ by
    by_cases hb : b ∈ squareSubgroup G
    · exact squareLength_le_of_isProdOfSquares ((isProdOfSquares_squareLength hb).conj a)
    · have hconj : a * b * a⁻¹ ∉ squareSubgroup G := fun hc ↦ hb <|
        (show a⁻¹ * (a * b * a⁻¹) * (a⁻¹)⁻¹ = b by group) ▸
          (inferInstance : (squareSubgroup G).Normal).conj_mem _ hc a⁻¹
      rw [squareLength_eq_zero_of_not_mem hconj]; exact Nat.zero_le _
  refine le_antisymm (aux w g) ?_
  have hback := aux w⁻¹ (w * g * w⁻¹)
  rwa [show w⁻¹ * (w * g * w⁻¹) * (w⁻¹)⁻¹ = g by group] at hback

/-- Every square $z^2$ has square length at most $1$. -/
theorem squareLength_sq_le (z : G) : squareLength (z ^ 2) ≤ 1 :=
  squareLength_le_of_isProdOfSquares (isProdOfSquares_one_iff.mpr ⟨z, rfl⟩)

/-- Subadditivity of `Group.squareLength` on $G^2$. -/
theorem squareLength_mul_le {g₁ g₂ : G}
    (hg₁ : g₁ ∈ squareSubgroup G) (hg₂ : g₂ ∈ squareSubgroup G) :
    squareLength (g₁ * g₂) ≤ squareLength g₁ + squareLength g₂ :=
  squareLength_le_of_isProdOfSquares <|
    (isProdOfSquares_squareLength hg₁).mul (isProdOfSquares_squareLength hg₂)

/-- Monotonicity of `Group.squareLength` under monoid homomorphisms on $G^2$. -/
theorem map_squareLength_le {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) {g : G} (hg : g ∈ squareSubgroup G) : squareLength (f g) ≤ squareLength g :=
  squareLength_le_of_isProdOfSquares ((isProdOfSquares_squareLength hg).map f)

/-- `[Nontrivial]` positive and negative witnesses for `IsProdOfSquares` on `Multiplicative ℤ`. -/
theorem isProdOfSquares_and_not_mem_multiplicative_int :
    IsProdOfSquares (Multiplicative.ofAdd (2 : ℤ)) 1 ∧
      Multiplicative.ofAdd (1 : ℤ) ∉ squareSubgroup (Multiplicative ℤ) := by
  refine ⟨isProdOfSquares_one_iff.mpr ⟨Multiplicative.ofAdd 1, by simp [sq, ← ofAdd_add]⟩, ?_⟩
  intro hmem; obtain ⟨k, L, -, heq⟩ := mem_squareSubgroup_iff_exists_isProdOfSquares.mp hmem
  have heven : ∀ M : List (Multiplicative ℤ),
      ∃ m : ℤ, Multiplicative.toAdd (M.map fun z ↦ z ^ 2).prod = 2 * m := fun M ↦ by
    induction M with
    | nil => exact ⟨0, rfl⟩
    | cons z M ih =>
      obtain ⟨m, hm⟩ := ih; rw [List.map_cons, List.prod_cons, toAdd_mul, hm, sq, toAdd_mul]
      exact ⟨Multiplicative.toAdd z + m, by ring⟩
  obtain ⟨m, hm⟩ := heven L; rw [heq, toAdd_ofAdd] at hm; omega

end WordWidths

section LyndonNewmanAndDyck

variable {G : Type*} [Group G]

/-- **Lyndon–Newman three-square identity**: $[x, y] = x^2 (x^{-1} y)^2 (y^{-1})^2$. -/
theorem commutatorElement_eq_mul_three_sq (x y : G) :
    ⁅x, y⁆ = x ^ 2 * (x⁻¹ * y) ^ 2 * (y⁻¹) ^ 2 := by
  simp only [commutatorElement_def, sq]; group

/-- Every commutator $[x, y]$ in a group $G$ is a product of $3$ squares. -/
theorem isProdOfSquares_commutatorElement (x y : G) : IsProdOfSquares ⁅x, y⁆ 3 :=
  ⟨[x, x⁻¹ * y, y⁻¹], rfl, by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    exact (commutatorElement_eq_mul_three_sq x y).symm⟩

/-- In every group $G$, the commutator subgroup $[G, G]$ is contained in $G^2$. -/
theorem commutator_le_squareSubgroup : commutator G ≤ squareSubgroup G := by
  rw [commutator_eq_closure, Subgroup.closure_le]; rintro _ ⟨x, y, rfl⟩
  exact mem_squareSubgroup_iff_exists_isProdOfSquares.mpr ⟨3, isProdOfSquares_commutatorElement x y⟩

/-- In every group $G$, every single commutator has square length at most $3$. -/
theorem squareLength_commutatorElement_le (x y : G) : squareLength ⁅x, y⁆ ≤ 3 :=
  squareLength_le_of_isProdOfSquares (isProdOfSquares_commutatorElement x y)

/-- **Dyck's relation**: $z^2 [x, y]$ is a product of three explicit squares in $G$. -/
theorem sq_mul_commutatorElement_eq_mul_three_sq (z x y : G) :
    z ^ 2 * ⁅x, y⁆ = (z ^ 2 * x * z⁻¹) ^ 2 * (z * y⁻¹) ^ 2 * (y * z⁻¹ * y * x⁻¹ * y⁻¹) ^ 2 := by
  simp only [commutatorElement_def, sq]; group

/-- For $k \ge 1$, every product of $k$ commutators in $G$ is a product of $2 k + 1$ squares. -/
theorem IsProdOfCommutators.isProdOfSquares_two_mul_add_one {g : G} {k : ℕ} (hk : 1 ≤ k)
    (h : IsProdOfCommutators g k) : IsProdOfSquares g (2 * k + 1) := by
  obtain ⟨L, rfl, rfl⟩ := h
  induction L using List.reverseRecOn with
  | nil => simp at hk
  | append_singleton L₀ p ih =>
    rcases L₀ with _ | ⟨q, tl⟩
    · simp only [List.nil_append, List.length_singleton, List.map_singleton, List.prod_singleton]
      exact isProdOfSquares_commutatorElement p.1 p.2
    · obtain ⟨Z, hZ_len, hZ_prod⟩ := ih (by simp)
      have hZ_ne : Z ≠ [] := by rintro rfl; simp at hZ_len
      rcases List.eq_nil_or_concat' Z with rfl | ⟨Z₀, z, rfl⟩; · exact absurd rfl hZ_ne
      refine ⟨Z₀ ++ [z ^ 2 * p.1 * z⁻¹, z * p.2⁻¹, p.2 * z⁻¹ * p.2 * p.1⁻¹ * p.2⁻¹], ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hZ_len ⊢; omega
      · rw [List.map_append, List.prod_append]
        rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton] at hZ_prod
        rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, ← hZ_prod]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [mul_assoc _ (z ^ 2) ⁅p.1, p.2⁆, sq_mul_commutatorElement_eq_mul_three_sq]
        simp only [mul_assoc]

/-- In every group $G$, $\mathrm{sq}_G(u) \le 2\,\mathrm{cl}_G(u) + 1$ for every $u \in [G, G]$. -/
theorem squareLength_le_two_mul_commutatorLength_add_one {u : G} (hu : u ∈ commutator G) :
    squareLength u ≤ 2 * elemCommutatorLength u + 1 := by
  by_cases hu1 : u = 1; · subst hu1; simp
  exact squareLength_le_of_isProdOfSquares <|
    (isProdOfCommutators_elemCommutatorLength hu).isProdOfSquares_two_mul_add_one
      (elemCommutatorLength_pos_of_ne_one hu hu1)

end LyndonNewmanAndDyck

end Group

namespace FreeGroup

/-- The orientable genus-$g$ surface commutator word
$W_g = [a_1, b_1] \cdots [a_g, b_g]$ in `FreeGroup (Fin g × Bool)` (with $W_0 = 1$). -/
def surfaceCommutatorWord (g : ℕ) : FreeGroup (Fin g × Bool) :=
  (List.ofFn fun i : Fin g ↦ ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod

/-- Definitional unfolding of `FreeGroup.surfaceCommutatorWord`. -/
theorem surfaceCommutatorWord_def (g : ℕ) :
    surfaceCommutatorWord g =
      (List.ofFn fun i : Fin g ↦ ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod := rfl

@[simp, grind =]
theorem surfaceCommutatorWord_zero : surfaceCommutatorWord 0 = 1 := rfl

/-- The genus-$g$ surface commutator word $W_g$ is a product of $g$ commutators. -/
theorem isProdOfCommutators_surfaceCommutatorWord (g : ℕ) :
    Group.IsProdOfCommutators (surfaceCommutatorWord g) g :=
  ⟨List.ofFn fun i : Fin g ↦ (FreeGroup.of (i, false), FreeGroup.of (i, true)),
    List.length_ofFn, by rw [List.map_ofFn]; rfl⟩

/-- The genus-$g$ surface commutator word $W_g$ belongs to the derived subgroup of
`FreeGroup (Fin g × Bool)`. -/
theorem surfaceCommutatorWord_mem_commutator (g : ℕ) :
    surfaceCommutatorWord g ∈ commutator (FreeGroup (Fin g × Bool)) :=
  Group.mem_commutator_iff_exists_isProdOfCommutators.mpr
    ⟨g, isProdOfCommutators_surfaceCommutatorWord g⟩

/-- The genus-$g$ surface commutator word $W_g$ belongs to the square subgroup of
`FreeGroup (Fin g × Bool)`. -/
theorem surfaceCommutatorWord_mem_squareSubgroup (g : ℕ) :
    surfaceCommutatorWord g ∈ Group.squareSubgroup (FreeGroup (Fin g × Bool)) :=
  Group.commutator_le_squareSubgroup (surfaceCommutatorWord_mem_commutator g)

end FreeGroup

end

section CullerEdmundsHelpers

open scoped commutatorElement Matrix

private structure NilpotentBilinear (ι R : Type*) where
  vec : ι → R
  mat : Matrix ι ι R

namespace NilpotentBilinear

@[ext]
private lemma ext {ι R : Type*} {a b : NilpotentBilinear ι R}
    (hv : a.vec = b.vec) (hm : a.mat = b.mat) : a = b := by cases a; cases b; simp_all

section CommRing

variable {ι R : Type*} [CommRing R]

private instance : One (NilpotentBilinear ι R) := ⟨⟨0, 0⟩⟩

private instance : Mul (NilpotentBilinear ι R) :=
  ⟨fun a b ↦ ⟨a.vec + b.vec, a.mat + b.mat + Matrix.vecMulVec a.vec b.vec⟩⟩

private instance : Inv (NilpotentBilinear ι R) :=
  ⟨fun a ↦ ⟨-a.vec, -a.mat + Matrix.vecMulVec a.vec a.vec⟩⟩

private lemma mul_vec (a b : NilpotentBilinear ι R) : (a * b).vec = a.vec + b.vec := rfl

private lemma mul_mat (a b : NilpotentBilinear ι R) :
    (a * b).mat = a.mat + b.mat + Matrix.vecMulVec a.vec b.vec := rfl

private lemma one_vec : (1 : NilpotentBilinear ι R).vec = 0 := rfl

private lemma one_mat : (1 : NilpotentBilinear ι R).mat = 0 := rfl

private lemma inv_vec (a : NilpotentBilinear ι R) : a⁻¹.vec = -a.vec := rfl

private lemma inv_mat (a : NilpotentBilinear ι R) :
    a⁻¹.mat = -a.mat + Matrix.vecMulVec a.vec a.vec := rfl

private instance : Group (NilpotentBilinear ι R) where
  mul_assoc a b c := by
    ext i j; · exact add_assoc _ _ _
    · simp only [mul_mat, mul_vec, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply]; ring
  one_mul a := by ext i j <;> simp [one_vec, one_mat, mul_vec, mul_mat]
  mul_one a := by ext i j <;> simp [one_vec, one_mat, mul_vec, mul_mat]
  inv_mul_cancel a := by
    ext i j; · simp [inv_vec, mul_vec, one_vec]
    · simp only [inv_vec, inv_mat, mul_mat, one_mat, Matrix.add_apply, Matrix.neg_apply,
        Matrix.vecMulVec_apply, Pi.neg_apply, Matrix.zero_apply]; ring

private lemma sq_eq (a : NilpotentBilinear ι R) :
    a ^ 2 = ⟨2 • a.vec, 2 • a.mat + Matrix.vecMulVec a.vec a.vec⟩ := by
  rw [sq]; ext i j <;> simp [mul_vec, mul_mat, two_smul]

private lemma commutatorElement_eq (a b : NilpotentBilinear ι R) :
    ⁅a, b⁆ = ⟨0, Matrix.vecMulVec a.vec b.vec - Matrix.vecMulVec b.vec a.vec⟩ := by
  rw [commutatorElement_def]; ext i j
  · simp only [mul_vec, inv_vec, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]; ring
  · simp only [mul_vec, mul_mat, inv_vec, inv_mat, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.neg_apply]; ring

private lemma central_mul_mat (M : Matrix ι ι R) (b : NilpotentBilinear ι R) :
    (⟨0, M⟩ : NilpotentBilinear ι R) * b = ⟨b.vec, M + b.mat⟩ := by
  ext i j <;> simp [mul_vec, mul_mat]

private lemma list_prod_central (L : List (Matrix ι ι R)) :
    (L.map fun M ↦ (⟨0, M⟩ : NilpotentBilinear ι R)).prod = ⟨0, L.sum⟩ := by
  induction L with
  | nil => rfl
  | cons M L ih => simp [ih, central_mul_mat]

private lemma list_prod_sq_exists (L : List (NilpotentBilinear ι R)) :
    ∃ M' : Matrix ι ι R, (L.map fun a ↦ a ^ 2).prod =
      ⟨2 • (L.map NilpotentBilinear.vec).sum,
        2 • M' + (L.map fun a ↦ Matrix.vecMulVec a.vec a.vec).sum⟩ := by
  induction L with
  | nil => exact ⟨0, by ext i j <;> simp [one_vec, one_mat]⟩
  | cons a L ih =>
    obtain ⟨M', hM'⟩ := ih
    let U := (L.map NilpotentBilinear.vec).sum
    refine ⟨a.mat + M' + 2 • Matrix.vecMulVec a.vec U, ?_⟩
    rw [List.map_cons, List.prod_cons, hM', sq_eq]; ext i j
    · simp [mul_vec, smul_add]
    · simp only [mul_mat, Matrix.add_apply, Matrix.vecMulVec_apply, two_smul, Pi.add_apply,
        List.map_cons, List.sum_cons, U]; ring

end CommRing

end NilpotentBilinear

private lemma matrix_list_sum_apply {ι R : Type*} [AddCommMonoid R] (L : List (Matrix ι ι R))
    (i j : ι) : L.sum i j = (L.map fun M ↦ M i j).sum := by
  induction L with | nil => rfl | cons M L ih => simp [ih]

private lemma pi_list_sum_apply {ι R : Type*} [AddCommMonoid R] (L : List (ι → R)) (i : ι) :
    L.sum i = (L.map fun v ↦ v i).sum := by
  induction L with | nil => rfl | cons v L ih => simp [ih]

private lemma matrix_list_sum_mulVec {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R]
    (L : List (Matrix ι ι R)) (w : ι → R) : L.sum *ᵥ w = (L.map fun M ↦ M *ᵥ w).sum := by
  induction L with | nil => simp | cons M L ih => simp [Matrix.add_mulVec, ih]

private lemma mulVec_vecMulVec {ι R : Type*} [Fintype ι] [CommSemiring R] (u v w : ι → R) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma list_sum_mem_span {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {L : List V} {S : Submodule K V} (h : ∀ x ∈ L, x ∈ S) : L.sum ∈ S := by
  induction L with
  | nil => exact S.zero_mem
  | cons a L ih =>
    exact S.add_mem (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma card_le_length_of_top_le_span_list {K ι : Type*} [Field K] [Fintype ι]
    (L : List (ι → K)) (h : (⊤ : Submodule K (ι → K)) ≤ Submodule.span K { v | v ∈ L }) :
    Fintype.card ι ≤ L.length := by
  have hrange : { v | v ∈ L } = Set.range (fun i : Fin L.length ↦ L[i.val]) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun hv ↦ let ⟨i, hi, heq⟩ := List.getElem_of_mem hv; ⟨⟨i, hi⟩, heq⟩,
      fun ⟨⟨i, hi⟩, heq⟩ ↦ heq ▸ List.getElem_mem hi⟩
  have htop : Submodule.span K (Set.range (fun i : Fin L.length ↦ L[i.val])) = ⊤ :=
    top_unique (hrange ▸ h)
  have h1 : Fintype.card ι = Module.finrank K (ι → K) := (Module.finrank_pi K).symm
  have h2 : Module.finrank K (ι → K) = Module.finrank K (⊤ : Submodule K (ι → K)) :=
    (finrank_top K (ι → K)).symm
  have h3 := finrank_range_le_card (R := K) (fun i : Fin L.length ↦ L[i.val])
  change Module.finrank K (Submodule.span K _) ≤ Fintype.card (Fin L.length) at h3
  rw [htop, Fintype.card_fin] at h3; omega

private def symplecticMat (g : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin g × Bool) (Fin g × Bool) R :=
  (List.ofFn fun i : Fin g ↦
    Matrix.vecMulVec (Pi.single (i, false) (1 : R)) (Pi.single (i, true) (1 : R)) -
    Matrix.vecMulVec (Pi.single (i, true) (1 : R)) (Pi.single (i, false) (1 : R))).sum

private lemma symplecticMat_apply (g : ℕ) (R : Type*) [CommRing R] (p q : Fin g × Bool) :
    symplecticMat g R p q =
      if p.1 = q.1 then (if !p.2 && q.2 then 1 else if p.2 && !q.2 then -1 else 0) else 0 := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  rw [symplecticMat, matrix_list_sum_apply, List.map_ofFn, List.sum_ofFn]
  by_cases hpq : p₁ = q₁
  · subst hpq; rw [Finset.sum_eq_single p₁]
    · cases p₂ <;> cases q₂ <;> simp [Matrix.vecMulVec_apply]
    · intro k _ hk; cases p₂ <;> cases q₂ <;> simp [Matrix.vecMulVec_apply, hk.symm]
    · intro hp; exact absurd (Finset.mem_univ p₁) hp
  · simp only [hpq, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkp : k = p₁
    · subst hkp; cases p₂ <;> cases q₂ <;> simp [Matrix.vecMulVec_apply, Ne.symm hpq]
    · cases p₂ <;> cases q₂ <;> simp [Matrix.vecMulVec_apply, Pi.single_apply, Ne.symm hkp]

private lemma mulVec_symplecticMat (g : ℕ) (R : Type*) [CommRing R] (w : Fin g × Bool → R) :
    (symplecticMat g R *ᵥ w) = fun p ↦ if p.2 then -w (p.1, false) else w (p.1, true) := by
  ext ⟨i₀, b₀⟩; rw [Matrix.mulVec, dotProduct]; simp_rw [symplecticMat_apply]
  rw [Finset.sum_eq_single (i₀, !b₀)]
  · cases b₀ <;> simp
  · rintro ⟨j, c⟩ _ hjc
    by_cases hji : i₀ = j
    · subst hji; cases b₀ <;> cases c <;> simp at hjc ⊢
    · simp [hji]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma mulVec_symplecticMat_surjective (g : ℕ) (K : Type*) [Field K] :
    Function.Surjective (fun w : Fin g × Bool → K ↦ symplecticMat g K *ᵥ w) := fun v ↦
  ⟨fun p ↦ if p.2 then v (p.1, false) else -v (p.1, true),
    by dsimp only; rw [mulVec_symplecticMat]; ext ⟨i, b⟩; cases b <;> simp⟩

private def surfaceNilpotentHom (g : ℕ) (R : Type*) [CommRing R] :
    FreeGroup (Fin g × Bool) →* NilpotentBilinear (Fin g × Bool) R :=
  FreeGroup.lift fun p ↦ ⟨Pi.single p 1, 0⟩

private lemma surfaceNilpotentHom_surfaceCommutatorWord (g : ℕ) (R : Type*) [CommRing R] :
    surfaceNilpotentHom g R (FreeGroup.surfaceCommutatorWord g) = ⟨0, symplecticMat g R⟩ := by
  rw [FreeGroup.surfaceCommutatorWord_def, map_list_prod, List.map_ofFn]
  have hfn : ((surfaceNilpotentHom g R : FreeGroup (Fin g × Bool) →
        NilpotentBilinear (Fin g × Bool) R) ∘
      fun i : Fin g ↦ ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆) =
      fun i : Fin g ↦ (⟨0,
        Matrix.vecMulVec (Pi.single (i, false) (1 : R)) (Pi.single (i, true) (1 : R)) -
        Matrix.vecMulVec (Pi.single (i, true) (1 : R)) (Pi.single (i, false) (1 : R))⟩ :
          NilpotentBilinear (Fin g × Bool) R) := by
    funext i
    simp [Function.comp_apply, surfaceNilpotentHom, map_commutatorElement,
      NilpotentBilinear.commutatorElement_eq]
  rw [hfn, show (List.ofFn fun i : Fin g ↦ (⟨0, Matrix.vecMulVec (Pi.single (i, false) (1 : R))
      (Pi.single (i, true) (1 : R)) - Matrix.vecMulVec (Pi.single (i, true) (1 : R))
      (Pi.single (i, false) (1 : R))⟩ : NilpotentBilinear (Fin g × Bool) R)) =
    (List.ofFn fun i : Fin g ↦ Matrix.vecMulVec (Pi.single (i, false) (1 : R))
      (Pi.single (i, true) (1 : R)) - Matrix.vecMulVec (Pi.single (i, true) (1 : R))
      (Pi.single (i, false) (1 : R))).map fun M ↦ ⟨0, M⟩ from List.map_ofFn.symm,
    NilpotentBilinear.list_prod_central]; rfl

private lemma commutatorLength_surfaceCommutatorWord_aux (g : ℕ) :
    Group.elemCommutatorLength (FreeGroup.surfaceCommutatorWord g) = g := by
  refine le_antisymm (Group.elemCommutatorLength_le_of_isProdOfCommutators
    (FreeGroup.isProdOfCommutators_surfaceCommutatorWord g)) ?_
  obtain ⟨L, hL_len, hL_prod⟩ :=
    Group.isProdOfCommutators_elemCommutatorLength
      (FreeGroup.surfaceCommutatorWord_mem_commutator g)
  let Φ := surfaceNilpotentHom g ℚ
  have hmap := congrArg Φ hL_prod
  rw [surfaceNilpotentHom_surfaceCommutatorWord, map_list_prod, List.map_map] at hmap
  have hcomm_list : (L.map ((Φ : FreeGroup (Fin g × Bool) → NilpotentBilinear (Fin g × Bool) ℚ) ∘
      fun p ↦ ⁅p.1, p.2⁆)) = (L.map fun p ↦ Matrix.vecMulVec (Φ p.1).vec (Φ p.2).vec -
        Matrix.vecMulVec (Φ p.2).vec (Φ p.1).vec).map fun M ↦ ⟨0, M⟩ := by
    rw [List.map_map]; exact List.map_congr_left fun ⟨x, y⟩ _ ↦ by
      simp [Function.comp_apply, map_commutatorElement, NilpotentBilinear.commutatorElement_eq]
  rw [hcomm_list, NilpotentBilinear.list_prod_central] at hmap
  have hJ : symplecticMat g ℚ = (L.map fun p ↦ Matrix.vecMulVec (Φ p.1).vec (Φ p.2).vec -
    Matrix.vecMulVec (Φ p.2).vec (Φ p.1).vec).sum := (congrArg NilpotentBilinear.mat hmap).symm
  let gens : List (Fin g × Bool → ℚ) := L.map (fun p ↦ (Φ p.1).vec) ++ L.map (fun p ↦ (Φ p.2).vec)
  have hspan : (⊤ : Submodule ℚ (Fin g × Bool → ℚ)) ≤ Submodule.span ℚ { v | v ∈ gens } := by
    intro v _; obtain ⟨w, rfl⟩ := mulVec_symplecticMat_surjective g ℚ v
    dsimp only; rw [hJ, matrix_list_sum_mulVec, List.map_map]
    refine list_sum_mem_span fun u hu ↦ ?_
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hu
    simp only [Function.comp_apply, Matrix.sub_mulVec, mulVec_vecMulVec]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ <| Submodule.subset_span (List.mem_append_left _
        (List.mem_map_of_mem hxy)))
      (Submodule.smul_mem _ _ <| Submodule.subset_span (List.mem_append_right _
        (List.mem_map_of_mem hxy)))
  have hcard := card_le_length_of_top_le_span_list gens hspan
  have hgens_len : gens.length = 2 * L.length := by simp [gens]; omega
  have hfin_card : Fintype.card (Fin g × Bool) = 2 * g := by simp; omega
  omega

private lemma list_sum_intCast {R : Type*} [AddCommGroupWithOne R] (L : List ℤ) :
    (L.map fun n : ℤ ↦ (n : R)).sum = (L.sum : R) := by
  induction L with
  | nil => exact Int.cast_zero.symm
  | cons n L ih => rw [List.map_cons, List.sum_cons, List.sum_cons, Int.cast_add, ih]

private lemma squareLength_surfaceCommutatorWord_aux {g : ℕ} (hg : 1 ≤ g) :
    Group.squareLength (FreeGroup.surfaceCommutatorWord g) = 2 * g + 1 := by
  have hub := Group.squareLength_le_two_mul_commutatorLength_add_one
    (FreeGroup.surfaceCommutatorWord_mem_commutator g)
  rw [commutatorLength_surfaceCommutatorWord_aux] at hub; refine le_antisymm hub ?_
  obtain ⟨L, hL_len, hL_prod⟩ :=
    Group.isProdOfSquares_squareLength (FreeGroup.surfaceCommutatorWord_mem_squareSubgroup g)
  let Φ := surfaceNilpotentHom g ℤ
  have hmap := congrArg Φ hL_prod
  rw [surfaceNilpotentHom_surfaceCommutatorWord, map_list_prod, List.map_map] at hmap
  have hsq_list : (L.map ((Φ : FreeGroup (Fin g × Bool) → NilpotentBilinear (Fin g × Bool) ℤ) ∘
      fun z ↦ z ^ 2)) = (L.map Φ).map fun a ↦ a ^ 2 := by
    rw [List.map_map]; exact List.map_congr_left fun z _ ↦ by simp [Function.comp_apply, map_pow]
  rw [hsq_list] at hmap
  obtain ⟨M', hM'⟩ := NilpotentBilinear.list_prod_sq_exists (L.map Φ)
  rw [hM'] at hmap
  have hvec_zero : 2 • ((L.map Φ).map NilpotentBilinear.vec).sum = 0 :=
    congrArg NilpotentBilinear.vec hmap
  have hmat_eq : 2 • M' + ((L.map Φ).map fun a ↦ Matrix.vecMulVec a.vec a.vec).sum =
      symplecticMat g ℤ := congrArg NilpotentBilinear.mat hmap
  have hL_ne : L ≠ [] := by
    rintro rfl; have h01 := congrFun (congrFun hmat_eq (⟨0, hg⟩, false)) (⟨0, hg⟩, true)
    simp only [List.map_nil, List.sum_nil, two_smul, Matrix.add_apply, Matrix.zero_apply,
      symplecticMat_apply] at h01
    have h01' : M' (⟨0, hg⟩, false) (⟨0, hg⟩, true) + M' (⟨0, hg⟩, false) (⟨0, hg⟩, true) = 1 :=
      by simpa using h01
    omega
  have hsum_int_zero : ((L.map Φ).map NilpotentBilinear.vec).sum = 0 := by
    ext p; have hp := congrFun hvec_zero p
    simp only [two_smul, Pi.add_apply, Pi.zero_apply] at hp ⊢; omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let redVec (u : Fin g × Bool → ℤ) : Fin g × Bool → ZMod 2 := fun p ↦ (u p : ZMod 2)
  let U_bar : List (Fin g × Bool → ZMod 2) := ((L.map Φ).map NilpotentBilinear.vec).map redVec
  rcases List.eq_nil_or_concat' U_bar with hnil | ⟨U_init, u_last, hU_concat⟩
  · exact absurd hnil (by simp [U_bar, hL_ne])
  have hU_bar_sum : U_bar.sum = 0 := by
    ext p; rw [pi_list_sum_apply, Pi.zero_apply]
    have hp := congrFun hsum_int_zero p; rw [pi_list_sum_apply, Pi.zero_apply] at hp
    rw [show U_bar.map (fun v ↦ v p) =
        (((L.map Φ).map NilpotentBilinear.vec).map fun v ↦ v p).map fun n : ℤ ↦ (n : ZMod 2) by
      simp [U_bar, redVec, List.map_map, Function.comp_def], list_sum_intCast, hp, Int.cast_zero]
  have hu_last_eq : u_last = -U_init.sum := by
    rwa [hU_concat, List.sum_append, List.sum_singleton, add_comm, add_eq_zero_iff_eq_neg]
      at hU_bar_sum
  have hJ_mod2 : symplecticMat g (ZMod 2) = (U_bar.map fun v ↦ Matrix.vecMulVec v v).sum := by
    ext p q
    have hpq := congrArg (Int.cast : ℤ → ZMod 2) (congrFun (congrFun hmat_eq p) q)
    rw [Matrix.add_apply, matrix_list_sum_apply, two_smul, Matrix.add_apply, Int.cast_add,
      Int.cast_add,
      CharTwo.add_self_eq_zero (M' p q : ZMod 2), zero_add, ← list_sum_intCast] at hpq
    rw [show symplecticMat g (ZMod 2) p q = (symplecticMat g ℤ p q : ZMod 2) by
      simp only [symplecticMat_apply]; split_ifs <;> simp, ← hpq, matrix_list_sum_apply]
    congr 1; simp [U_bar, redVec, List.map_map, Function.comp_def, Matrix.vecMulVec_apply]
  have hspan_init : (⊤ : Submodule (ZMod 2) (Fin g × Bool → ZMod 2)) ≤
      Submodule.span (ZMod 2) { v | v ∈ U_init } := by
    have hspan_eq : Submodule.span (ZMod 2) { v | v ∈ U_bar } ≤
        Submodule.span (ZMod 2) { v | v ∈ U_init } := Submodule.span_le.mpr fun v hv ↦ by
      rw [Set.mem_ofPred_eq, hU_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv_init | rfl; · exact Submodule.subset_span hv_init
      rw [hu_last_eq]; exact Submodule.neg_mem _ (list_sum_mem_span fun _ hx ↦
        Submodule.subset_span hx)
    intro v _; obtain ⟨w, rfl⟩ := mulVec_symplecticMat_surjective g (ZMod 2) v
    apply hspan_eq; dsimp only; rw [hJ_mod2, matrix_list_sum_mulVec, List.map_map]
    refine list_sum_mem_span fun x hx ↦ ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, mulVec_vecMulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hu)
  have hcard := card_le_length_of_top_le_span_list U_init hspan_init
  have hlen_U : U_init.length + 1 = L.length := by
    have h1 : U_bar.length = L.length := by simp [U_bar]
    rwa [hU_concat, List.length_append, List.length_singleton] at h1
  have hfin_card : Fintype.card (Fin g × Bool) = 2 * g := by simp; omega
  omega

end CullerEdmundsHelpers

@[expose] public section

open scoped commutatorElement

namespace FreeGroup

/-- **Culler's Commutator-Length Formula**: $\mathrm{cl}(W_g) = g$ in `FreeGroup (Fin g × Bool)`. -/
@[simp, grind =]
theorem commutatorLength_surfaceCommutatorWord (g : ℕ) :
    Group.elemCommutatorLength (surfaceCommutatorWord g) = g :=
  commutatorLength_surfaceCommutatorWord_aux g

/-- **Edmunds' Square-Length Formula**: $\mathrm{sq}(W_g) = 2 g + 1$ for $g \ge 1$. -/
theorem squareLength_surfaceCommutatorWord {g : ℕ} (hg : 1 ≤ g) :
    Group.squareLength (surfaceCommutatorWord g) = 2 * g + 1 :=
  squareLength_surfaceCommutatorWord_aux hg

/-- In `FreeGroup α`, the commutator $[a, b]$ of distinct generators $a \neq b$ satisfies
$\mathrm{sq}([a, b]) = 3$. -/
theorem squareLength_commutatorElement_of_ne {α : Type*} {a b : α} (hab : a ≠ b) :
    Group.squareLength ⁅FreeGroup.of a, FreeGroup.of b⁆ = 3 := by
  classical
  refine le_antisymm (Group.squareLength_commutatorElement_le _ _) ?_
  let φ : FreeGroup α →* FreeGroup (Fin 1 × Bool) :=
    FreeGroup.lift fun c ↦ if c = a then FreeGroup.of (0, false)
      else if c = b then FreeGroup.of (0, true) else 1
  have hφ_comm : φ ⁅FreeGroup.of a, FreeGroup.of b⁆ = surfaceCommutatorWord 1 := by
    simp [φ, surfaceCommutatorWord_def, map_commutatorElement, hab.symm]
  have hle := Group.map_squareLength_le φ (Group.commutator_le_squareSubgroup
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top (of a)) (Subgroup.mem_top (of b))))
  rwa [hφ_comm, squareLength_surfaceCommutatorWord (le_refl 1)] at hle

end FreeGroup

end
