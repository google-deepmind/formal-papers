module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Dynamics.Minimal
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Set-Polynomial Mappings and Set-Polynomial Bergelson--Leibman Recurrence

This module develops set-monomials and set-polynomials `Finset S → G` into commutative monoids
and groups, subset-product / subset-sum normal forms on `Fin N`, disjoint-union degree drop, the
uniform combinatorial set-polynomial Bergelson--Leibman theorem proved under standard Lean axioms
via Walters' color-focusing induction, and topological recurrence on compact metric spaces.

## Main declarations

- `Combinatorics.setMonomialMap`, `Combinatorics.IsSetPolynomialOfDegLe`,
  `Combinatorics.IsSetPolynomial`, `Combinatorics.setPolynomialDegree` (and additive versions).
- `Combinatorics.isSetPolynomialOfDegLe_and_empty_iff_subset_prod`,
  `Combinatorics.isSetPolynomialOfDegLe_union_div_div` (and additive versions).
- `Combinatorics.exists_mono_setPolynomial`, `Combinatorics.exists_mono_addSetPolynomial`,
  `Combinatorics.exists_mono_setPolynomial_of_degLe`,
  `Combinatorics.exists_mono_addSetPolynomial_of_degLe`.
- `Dynamics.exists_setPolynomial_dist_lt`, `Dynamics.exists_mem_open_setPolynomial_dist_lt`,
  `Dynamics.dense_setPolynomial_dist_lt_of_infinite`,
  `Dynamics.dense_setPolynomial_dist_lt_of_isometry` (and additive versions).
- `Combinatorics.cardSqSetPoly`, `Combinatorics.addSetPolynomialDegree_cardSqSetPoly`,
  `Combinatorics.not_exists_mono_addSetPolynomial_const_one`,
  `Combinatorics.not_exists_mono_addSetPolynomial_infinite_palette`.

## References

* Rongzhong Xiao, *Monochromatic quotients, products and polynomial sums in the rationals*,
  arXiv:2212.09244 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### 1. Set-Monomials, Set-Polynomials, and Algebraic Closure -/

section CommMonoid

variable {S S' G H : Type*} [CommMonoid G] [CommMonoid H]

/-- A set-monomial of formal degree `d` associated to `u : (Fin d → S) → G` sends each finite
subset `α : Finset S` to `∏ s ∈ α ^ d, u s`. -/
@[to_additive addSetMonomialMap
  /-- An additive set-monomial of formal degree `d` sends `α : Finset S` to `∑ s ∈ α ^ d, u s`. -/]
def setMonomialMap {d : ℕ} (u : (Fin d → S) → G) (α : Finset S) : G :=
  ∏ s ∈ Fintype.piFinset (fun _ : Fin d ↦ α), u s

lemma addSetMonomialMap_def {S G : Type*} [AddCommMonoid G] {d : ℕ} (u : (Fin d → S) → G) :
    addSetMonomialMap u = fun α ↦ ∑ s ∈ Fintype.piFinset (fun _ : Fin d ↦ α), u s := by rfl

@[to_additive existing addSetMonomialMap_def]
lemma setMonomialMap_def {d : ℕ} (u : (Fin d → S) → G) :
    setMonomialMap u = fun α ↦ ∏ s ∈ Fintype.piFinset (fun _ : Fin d ↦ α), u s := by rfl

@[simp, grind =] lemma addSetMonomialMap_apply {S G : Type*} [AddCommMonoid G] {d : ℕ}
    (u : (Fin d → S) → G) (α : Finset S) :
    addSetMonomialMap u α = ∑ s ∈ Fintype.piFinset (fun _ : Fin d ↦ α), u s := by rfl

@[to_additive existing (attr := simp, grind =) addSetMonomialMap_apply]
lemma setMonomialMap_apply {d : ℕ} (u : (Fin d → S) → G) (α : Finset S) :
    setMonomialMap u α = ∏ s ∈ Fintype.piFinset (fun _ : Fin d ↦ α), u s := by rfl

@[to_additive addSetMonomialMap_zero]
lemma setMonomialMap_zero (u : (Fin 0 → S) → G) (α : Finset S) :
    setMonomialMap u α = u Fin.elim0 := by
  have huniv : (Finset.univ : Finset (Fin 0 → S)) = {Fin.elim0} := by
    ext s
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (funext fun x ↦ x.elim0), fun _ ↦ Finset.mem_univ s⟩
  rw [setMonomialMap_apply, Fintype.piFinset_of_isEmpty, huniv, Finset.prod_singleton]

@[to_additive addSetMonomialMap_empty_of_pos]
lemma setMonomialMap_empty_of_pos {d : ℕ} (hd : 1 ≤ d) (u : (Fin d → S) → G) :
    setMonomialMap u ∅ = 1 := by
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [setMonomialMap_apply, Fintype.piFinset_empty, Finset.prod_empty]

@[to_additive addSetMonomialMap_map]
lemma setMonomialMap_map {d : ℕ} (f : S' ↪ S) (u : (Fin d → S) → G) (α : Finset S') :
    setMonomialMap u (α.map f) = setMonomialMap (fun s ↦ u (f ∘ s)) α := by
  rw [setMonomialMap_apply, setMonomialMap_apply]; symm
  refine Finset.prod_bij (fun s _ ↦ f ∘ s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s hs; rw [Fintype.mem_piFinset] at hs ⊢; exact fun j ↦ Finset.mem_map_of_mem f (hs j)
  · intro s₁ _ s₂ _ h; exact funext fun j ↦ f.injective (congrFun h j)
  · intro t ht; rw [Fintype.mem_piFinset] at ht
    choose s hs_mem hs_eq using fun j ↦ Finset.mem_map.mp (ht j)
    exact ⟨s, Fintype.mem_piFinset.mpr hs_mem, funext hs_eq⟩

/-- A map `p : Finset S → G` is a set-polynomial of degree at most `d` if it is a finite
pointwise product of set-monomials of formal degree at most `d`. -/
@[to_additive IsAddSetPolynomialOfDegLe
  /-- A map `p : Finset S → G` is an additive set-polynomial of degree at most `d` if it is a
  finite pointwise sum of additive set-monomials of formal degree at most `d`. -/]
def IsSetPolynomialOfDegLe (d : ℕ) (p : Finset S → G) : Prop :=
  ∃ (m : ℕ) (deg : Fin m → ℕ) (u : ∀ j : Fin m, (Fin (deg j) → S) → G),
    (∀ j, deg j ≤ d) ∧ ∀ α : Finset S, p α = ∏ j : Fin m, setMonomialMap (u j) α

lemma isAddSetPolynomialOfDegLe_def {S G : Type*} [AddCommMonoid G] (d : ℕ) (p : Finset S → G) :
    IsAddSetPolynomialOfDegLe d p =
      ∃ (m : ℕ) (deg : Fin m → ℕ) (u : ∀ j : Fin m, (Fin (deg j) → S) → G),
        (∀ j, deg j ≤ d) ∧ ∀ α : Finset S, p α = ∑ j : Fin m, addSetMonomialMap (u j) α := by rfl

@[to_additive existing isAddSetPolynomialOfDegLe_def]
lemma isSetPolynomialOfDegLe_def (d : ℕ) (p : Finset S → G) :
    IsSetPolynomialOfDegLe d p =
      ∃ (m : ℕ) (deg : Fin m → ℕ) (u : ∀ j : Fin m, (Fin (deg j) → S) → G),
        (∀ j, deg j ≤ d) ∧ ∀ α : Finset S, p α = ∏ j : Fin m, setMonomialMap (u j) α := by rfl

@[simp, grind =] lemma isAddSetPolynomialOfDegLe_iff {S G : Type*} [AddCommMonoid G] {d : ℕ}
    {p : Finset S → G} :
    IsAddSetPolynomialOfDegLe d p ↔
      ∃ (m : ℕ) (deg : Fin m → ℕ) (u : ∀ j : Fin m, (Fin (deg j) → S) → G),
        (∀ j, deg j ≤ d) ∧ ∀ α : Finset S, p α = ∑ j : Fin m, addSetMonomialMap (u j) α := by rfl

@[to_additive existing (attr := simp, grind =) isAddSetPolynomialOfDegLe_iff]
lemma isSetPolynomialOfDegLe_iff {d : ℕ} {p : Finset S → G} :
    IsSetPolynomialOfDegLe d p ↔
      ∃ (m : ℕ) (deg : Fin m → ℕ) (u : ∀ j : Fin m, (Fin (deg j) → S) → G),
        (∀ j, deg j ≤ d) ∧ ∀ α : Finset S, p α = ∏ j : Fin m, setMonomialMap (u j) α := by rfl

/-- A map `p : Finset S → G` is a set-polynomial if it has bounded set-polynomial degree. -/
@[to_additive IsAddSetPolynomial
  /-- A map `p : Finset S → G` is an additive set-polynomial if it has bounded degree. -/]
def IsSetPolynomial (p : Finset S → G) : Prop := ∃ d : ℕ, IsSetPolynomialOfDegLe d p

lemma isAddSetPolynomial_def {S G : Type*} [AddCommMonoid G] (p : Finset S → G) :
    IsAddSetPolynomial p = ∃ d : ℕ, IsAddSetPolynomialOfDegLe d p := by rfl

@[to_additive existing isAddSetPolynomial_def]
lemma isSetPolynomial_def (p : Finset S → G) :
    IsSetPolynomial p = ∃ d : ℕ, IsSetPolynomialOfDegLe d p := by rfl

@[simp, grind =] lemma isAddSetPolynomial_iff {S G : Type*} [AddCommMonoid G] {p : Finset S → G} :
    IsAddSetPolynomial p ↔ ∃ d : ℕ, IsAddSetPolynomialOfDegLe d p := by rfl

@[to_additive existing (attr := simp, grind =) isAddSetPolynomial_iff]
lemma isSetPolynomial_iff {p : Finset S → G} :
    IsSetPolynomial p ↔ ∃ d : ℕ, IsSetPolynomialOfDegLe d p := by rfl

/-- The minimal degree `d : ℕ` for which `IsSetPolynomialOfDegLe d p` holds (`0` otherwise). -/
@[to_additive addSetPolynomialDegree
  /-- The minimal `d : ℕ` for which `IsAddSetPolynomialOfDegLe d p` holds (`0` otherwise). -/]
noncomputable def setPolynomialDegree (p : Finset S → G) : ℕ :=
  sInf {d : ℕ | IsSetPolynomialOfDegLe d p}

lemma addSetPolynomialDegree_def {S G : Type*} [AddCommMonoid G] (p : Finset S → G) :
    addSetPolynomialDegree p = sInf {d : ℕ | IsAddSetPolynomialOfDegLe d p} := by rfl

@[to_additive existing addSetPolynomialDegree_def]
lemma setPolynomialDegree_def (p : Finset S → G) :
    setPolynomialDegree p = sInf {d : ℕ | IsSetPolynomialOfDegLe d p} := by rfl

@[to_additive addSetPolynomialDegree_of_not_isAddSetPolynomial]
lemma setPolynomialDegree_of_not_isSetPolynomial {p : Finset S → G}
    (hp : ¬ IsSetPolynomial p) : setPolynomialDegree p = 0 := by
  rw [isSetPolynomial_iff] at hp
  have hempty : {d : ℕ | IsSetPolynomialOfDegLe d p} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun d hd ↦ hp ⟨d, hd⟩
  rw [setPolynomialDegree_def, hempty, Nat.sInf_empty]

@[to_additive isAddSetPolynomialOfDegLe_addSetMonomialMap]
lemma isSetPolynomialOfDegLe_setMonomialMap {deg d : ℕ} (hd : deg ≤ d)
    (u : (Fin deg → S) → G) : IsSetPolynomialOfDegLe d (setMonomialMap u) :=
  isSetPolynomialOfDegLe_iff.mpr ⟨1, fun _ ↦ deg, fun _ ↦ u, fun _ ↦ hd, fun _ ↦ by simp⟩

@[to_additive] lemma IsSetPolynomialOfDegLe.mono {d₁ d₂ : ℕ} {p : Finset S → G}
    (hp : IsSetPolynomialOfDegLe d₁ p) (hd : d₁ ≤ d₂) : IsSetPolynomialOfDegLe d₂ p := by
  rcases isSetPolynomialOfDegLe_iff.mp hp with ⟨m, deg, u, hdeg, hval⟩
  exact isSetPolynomialOfDegLe_iff.mpr ⟨m, deg, u, fun j ↦ (hdeg j).trans hd, hval⟩

@[to_additive IsAddSetPolynomialOfDegLe.isAddSetPolynomial]
lemma IsSetPolynomialOfDegLe.isSetPolynomial {d : ℕ} {p : Finset S → G}
    (hp : IsSetPolynomialOfDegLe d p) : IsSetPolynomial p := isSetPolynomial_iff.mpr ⟨d, hp⟩

@[to_additive IsAddSetPolynomial.isAddSetPolynomialOfDegLe_degree]
lemma IsSetPolynomial.isSetPolynomialOfDegLe_degree {p : Finset S → G}
    (hp : IsSetPolynomial p) : IsSetPolynomialOfDegLe (setPolynomialDegree p) p := by
  rcases isSetPolynomial_iff.mp hp with ⟨d, hd⟩
  rw [setPolynomialDegree_def]
  exact Nat.sInf_mem (s := {e : ℕ | IsSetPolynomialOfDegLe e p}) ⟨d, hd⟩

@[to_additive IsAddSetPolynomialOfDegLe.addSetPolynomialDegree_le]
lemma IsSetPolynomialOfDegLe.setPolynomialDegree_le {d : ℕ} {p : Finset S → G}
    (hp : IsSetPolynomialOfDegLe d p) : setPolynomialDegree p ≤ d := by
  rw [setPolynomialDegree_def]; exact Nat.sInf_le (s := {e : ℕ | IsSetPolynomialOfDegLe e p}) hp

@[to_additive IsAddSetPolynomial.addSetPolynomialDegree_le_iff]
lemma IsSetPolynomial.setPolynomialDegree_le_iff {d : ℕ} {p : Finset S → G}
    (hp : IsSetPolynomial p) : setPolynomialDegree p ≤ d ↔ IsSetPolynomialOfDegLe d p :=
  ⟨fun hd ↦ hp.isSetPolynomialOfDegLe_degree.mono hd, fun h ↦ h.setPolynomialDegree_le⟩

@[to_additive isAddSetPolynomial_and_degree_le_iff]
lemma isSetPolynomial_and_degree_le_iff {d : ℕ} {p : Finset S → G} :
    IsSetPolynomial p ∧ setPolynomialDegree p ≤ d ↔ IsSetPolynomialOfDegLe d p :=
  ⟨fun ⟨hp, hd⟩ ↦ hp.isSetPolynomialOfDegLe_degree.mono hd,
    fun h ↦ ⟨h.isSetPolynomial, h.setPolynomialDegree_le⟩⟩

@[to_additive isAddSetPolynomialOfDegLe_zero]
lemma isSetPolynomialOfDegLe_one (d : ℕ) :
    IsSetPolynomialOfDegLe d (fun _ : Finset S ↦ (1 : G)) :=
  isSetPolynomialOfDegLe_iff.mpr ⟨0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun _ ↦ by simp⟩

@[to_additive isAddSetPolynomialOfDegLe_const]
lemma isSetPolynomialOfDegLe_const (d : ℕ) (g : G) :
    IsSetPolynomialOfDegLe d (fun _ : Finset S ↦ g) :=
  isSetPolynomialOfDegLe_iff.mpr ⟨1, fun _ ↦ 0, fun _ _ ↦ g, fun _ ↦ Nat.zero_le d, fun _ ↦ by simp⟩

@[to_additive addSetMonomialMap_eq_empty_of_eq_zero]
private lemma setMonomialMap_eq_empty_of_eq_zero {d : ℕ} (hd : d = 0)
    (u : (Fin d → S) → G) (α : Finset S) :
    setMonomialMap u α = setMonomialMap u ∅ := by subst hd; simp

@[to_additive isAddSetPolynomialOfDegLe_zero_iff]
lemma isSetPolynomialOfDegLe_zero_iff {p : Finset S → G} :
    IsSetPolynomialOfDegLe 0 p ↔ ∃ g : G, ∀ α : Finset S, p α = g := by
  refine ⟨?_, fun ⟨g, hg⟩ ↦ funext hg ▸ isSetPolynomialOfDegLe_const 0 g⟩
  rintro hp; rcases isSetPolynomialOfDegLe_iff.mp hp with ⟨m, deg, u, hdeg, hval⟩
  exact ⟨p ∅, fun α ↦ by
    rw [hval α, hval ∅]
    exact Finset.prod_congr rfl fun j _ ↦
      setMonomialMap_eq_empty_of_eq_zero (Nat.eq_zero_of_le_zero (hdeg j)) (u j) α⟩

@[to_additive addSetMonomialMap_comp_finCast]
private lemma setMonomialMap_comp_finCast {d₁ d₂ : ℕ} (h : d₂ = d₁)
    (u : (Fin d₁ → S) → G) (α : Finset S) :
    setMonomialMap (fun s : Fin d₂ → S ↦ u (s ∘ Fin.cast h.symm)) α = setMonomialMap u α := by
  subst h; rfl

@[to_additive] lemma IsSetPolynomialOfDegLe.mul {d : ℕ} {p q : Finset S → G}
    (hp : IsSetPolynomialOfDegLe d p) (hq : IsSetPolynomialOfDegLe d q) :
    IsSetPolynomialOfDegLe d (fun α ↦ p α * q α) := by
  rcases isSetPolynomialOfDegLe_iff.mp hp with ⟨m₁, deg₁, u₁, hdeg₁, hp_eq⟩
  rcases isSetPolynomialOfDegLe_iff.mp hq with ⟨m₂, deg₂, u₂, hdeg₂, hq_eq⟩
  refine isSetPolynomialOfDegLe_iff.mpr ⟨m₁ + m₂, Fin.addCases deg₁ deg₂,
    Fin.addCases (m := m₁) (n := m₂)
      (motive := fun j ↦ (Fin (Fin.addCases deg₁ deg₂ j) → S) → G)
      (fun j s ↦ u₁ j (s ∘ Fin.cast
        (Fin.addCases_left j : Fin.addCases deg₁ deg₂ (Fin.castAdd m₂ j) = deg₁ j).symm))
      (fun j s ↦ u₂ j (s ∘ Fin.cast
        (Fin.addCases_right j : Fin.addCases deg₁ deg₂ (Fin.natAdd m₁ j) = deg₂ j).symm)),
    fun j ↦ Fin.addCases (m := m₁) (n := m₂) (motive := fun j ↦ Fin.addCases deg₁ deg₂ j ≤ d)
      (fun i ↦ by simpa using hdeg₁ i) (fun i ↦ by simpa using hdeg₂ i) j, fun α ↦ ?_⟩
  rw [hp_eq α, hq_eq α, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Fin.addCases_left]
    exact (setMonomialMap_comp_finCast (Fin.addCases_left j) _ α).symm
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Fin.addCases_right]
    exact (setMonomialMap_comp_finCast (Fin.addCases_right j) _ α).symm

@[to_additive isAddSetPolynomialOfDegLe_finset_sum]
lemma isSetPolynomialOfDegLe_finset_prod {ι : Type*} (I : Finset ι) {d : ℕ}
    {f : ι → Finset S → G} (hf : ∀ i ∈ I, IsSetPolynomialOfDegLe d (f i)) :
    IsSetPolynomialOfDegLe d (fun α ↦ ∏ i ∈ I, f i α) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isSetPolynomialOfDegLe_one (S := S) (G := G) d
  | @insert a s ha ih =>
    simpa [Finset.prod_insert ha] using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

@[to_additive] lemma IsSetPolynomialOfDegLe.pow {d : ℕ} {p : Finset S → G}
    (hp : IsSetPolynomialOfDegLe d p) (n : ℕ) : IsSetPolynomialOfDegLe d (fun α ↦ p α ^ n) := by
  induction n with
  | zero => simpa using isSetPolynomialOfDegLe_one (S := S) (G := G) d
  | succ n ih => simpa [pow_succ] using ih.mul hp

@[to_additive] lemma IsSetPolynomialOfDegLe.comp_monoidHom {d : ℕ} {p : Finset S → G}
    (φ : G →* H) (hp : IsSetPolynomialOfDegLe d p) :
    IsSetPolynomialOfDegLe d (fun α ↦ φ (p α)) := by
  rcases isSetPolynomialOfDegLe_iff.mp hp with ⟨m, deg, u, hdeg, hval⟩
  exact isSetPolynomialOfDegLe_iff.mpr
    ⟨m, deg, fun j s ↦ φ (u j s), hdeg, fun α ↦ by simp [hval α, map_prod]⟩

@[to_additive] lemma IsSetPolynomialOfDegLe.comp_finsetMap {d : ℕ} {p : Finset S → G}
    (f : S' ↪ S) (hp : IsSetPolynomialOfDegLe d p) :
    IsSetPolynomialOfDegLe d (fun α ↦ p (α.map f)) := by
  rcases isSetPolynomialOfDegLe_iff.mp hp with ⟨m, deg, u, hdeg, hval⟩
  refine isSetPolynomialOfDegLe_iff.mpr ⟨m, deg, fun j s ↦ u j (f ∘ s), hdeg, fun α ↦ ?_⟩
  rw [hval (α.map f)]; exact Finset.prod_congr rfl fun j _ ↦ setMonomialMap_map f (u j) α

end CommMonoid

section CommGroup

variable {S G : Type*} [CommGroup G]

@[to_additive] lemma IsSetPolynomialOfDegLe.inv {d : ℕ} {p : Finset S → G}
    (hp : IsSetPolynomialOfDegLe d p) : IsSetPolynomialOfDegLe d (fun α ↦ (p α)⁻¹) := by
  rcases isSetPolynomialOfDegLe_iff.mp hp with ⟨m, deg, u, hdeg, hval⟩
  exact isSetPolynomialOfDegLe_iff.mpr
    ⟨m, deg, fun j s ↦ (u j s)⁻¹, hdeg, fun α ↦ by simp [hval α, Finset.prod_inv_distrib]⟩

@[to_additive] lemma IsSetPolynomialOfDegLe.div {d : ℕ} {p q : Finset S → G}
    (hp : IsSetPolynomialOfDegLe d p) (hq : IsSetPolynomialOfDegLe d q) :
    IsSetPolynomialOfDegLe d (fun α ↦ p α / q α) := by
  simpa only [div_eq_mul_inv] using hp.mul hq.inv

@[to_additive] lemma IsSetPolynomialOfDegLe.zpow {d : ℕ} {p : Finset S → G}
    (hp : IsSetPolynomialOfDegLe d p) (n : ℤ) : IsSetPolynomialOfDegLe d (fun α ↦ p α ^ n) := by
  cases n with
  | ofNat m => simpa using hp.pow m
  | negSucc m => simpa using (hp.pow (m + 1)).inv

end CommGroup

/-! ### 2. Canonical Subset Expansion on `Fin N` and Disjoint-Union Degree Drop -/

section SubsetExpansion

@[to_additive addSurjSubsetSum]
private def surjSubsetProd {N e : ℕ} {G : Type*} [CommMonoid G]
    (u : (Fin e → Fin N) → G) (B : Finset (Fin N)) : G :=
  ∏ s ∈ (Fintype.piFinset (fun _ : Fin e ↦ B)).filter (fun s ↦ Finset.univ.image s = B), u s

@[to_additive]
private lemma setMonomialMap_eq_prod_powerset_surjSubsetProd {N e : ℕ} {G : Type*} [CommMonoid G]
    (u : (Fin e → Fin N) → G) (α : Finset (Fin N)) :
    setMonomialMap u α = ∏ B ∈ α.powerset, surjSubsetProd u B := by
  rw [setMonomialMap_apply, ← Finset.prod_fiberwise_of_maps_to
    (g := fun s : Fin e → Fin N ↦ Finset.univ.image s) (t := α.powerset)]
  · refine Finset.prod_congr rfl fun B hB ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
    have hBsub : B ⊆ α := Finset.mem_powerset.mp hB
    ext s; simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun ⟨_, rfl⟩ ↦ ⟨fun i ↦ Finset.mem_image_of_mem s (Finset.mem_univ i), rfl⟩,
      fun ⟨hsB, rfl⟩ ↦ ⟨fun i ↦ hBsub (hsB i), rfl⟩⟩
  · intro s hs; rw [Fintype.mem_piFinset] at hs
    exact Finset.mem_powerset.mpr (Finset.image_subset_iff.mpr fun i _ ↦ hs i)

@[to_additive]
private lemma surjSubsetProd_eq_one_of_lt_card {N e : ℕ} {G : Type*} [CommMonoid G]
    (u : (Fin e → Fin N) → G) {B : Finset (Fin N)} (hB : e < B.card) :
    surjSubsetProd u B = 1 := by
  refine Finset.prod_eq_one fun s hs ↦ ?_
  have himg : Finset.univ.image s = B := (Finset.mem_filter.mp hs).2
  have hle : B.card ≤ e := by
    calc B.card = (Finset.univ.image s).card := himg.symm ▸ rfl
      _ ≤ (Finset.univ : Finset (Fin e)).card := Finset.card_image_le
      _ = e := by simp
  omega

/-- On `Fin N`, a map `p : Finset (Fin N) → G` has set-polynomial degree at most `d` and
`p ∅ = 1` iff it expands as `∏ B ⊆ α, 1 ≤ |B| ≤ d, coeff B`. -/
@[to_additive isAddSetPolynomialOfDegLe_and_empty_iff_subset_sum
  /-- On `Fin N`, `p : Finset (Fin N) → G` has additive set-polynomial degree at most `d` and
  `p ∅ = 0` iff it expands as `∑ B ⊆ α, 1 ≤ |B| ≤ d, coeff B`. -/]
theorem isSetPolynomialOfDegLe_and_empty_iff_subset_prod {N d : ℕ} {G : Type*} [CommMonoid G]
    {p : Finset (Fin N) → G} :
    (IsSetPolynomialOfDegLe d p ∧ p ∅ = 1) ↔
      ∃ coeff : Finset (Fin N) → G, ∀ α : Finset (Fin N),
        p α = ∏ B ∈ α.powerset.filter (fun B ↦ 1 ≤ B.card ∧ B.card ≤ d), coeff B := by
  constructor
  · rintro ⟨hp, hp0⟩; rcases isSetPolynomialOfDegLe_iff.mp hp with ⟨m, deg, u, hdeg, hval⟩
    let coeff : Finset (Fin N) → G := fun B ↦ ∏ j : Fin m, surjSubsetProd (u j) B
    have hp_all : ∀ α : Finset (Fin N), p α = ∏ B ∈ α.powerset, coeff B := fun α ↦ by
      rw [hval α]; simp_rw [setMonomialMap_eq_prod_powerset_surjSubsetProd]; exact Finset.prod_comm
    have hcoeff_empty : coeff ∅ = 1 := by simpa [hp0] using (hp_all ∅).symm
    refine ⟨coeff, fun α ↦ ?_⟩; rw [hp_all α]; symm
    refine Finset.prod_subset (Finset.filter_subset _ α.powerset) fun B hB hnot ↦ ?_
    have hnot' : ¬ (1 ≤ B.card ∧ B.card ≤ d) := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hB, hc⟩)
    rcases Nat.eq_zero_or_pos B.card with h0 | _
    · exact Finset.card_eq_zero.mp h0 ▸ hcoeff_empty
    · exact Finset.prod_eq_one fun j _ ↦
        surjSubsetProd_eq_one_of_lt_card (u j) (lt_of_le_of_lt (hdeg j) (by omega))
  · rintro ⟨coeff, hcoeff⟩; refine ⟨?_, ?_⟩
    · let u : ∀ e : Fin d, (Fin (e.val + 1) → Fin N) → G :=
        fun e s ↦ if StrictMono s then coeff (Finset.univ.image s) else 1
      have hmon : ∀ (e : Fin d) (α : Finset (Fin N)), setMonomialMap (u e) α =
          ∏ B ∈ α.powerset.filter (fun B ↦ B.card = e.val + 1), coeff B := by
        intro e α; rw [setMonomialMap_apply, ← Finset.prod_filter]
        refine Finset.prod_bij (fun s _ ↦ Finset.univ.image s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro s hs; rcases Finset.mem_filter.mp hs with ⟨hpi, hmono⟩
          rw [Fintype.mem_piFinset] at hpi
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.image_subset_iff.mpr fun i _ ↦ hpi i), ?_⟩
          simpa using Finset.card_image_of_injective Finset.univ hmono.injective
        · intro s₁ hs₁ s₂ hs₂ himg
          have hm₁ : StrictMono s₁ := (Finset.mem_filter.mp hs₁).2
          have hm₂ : StrictMono s₂ := (Finset.mem_filter.mp hs₂).2
          let B := Finset.univ.image s₁
          have hB : B.card = e.val + 1 := by
            simpa [B] using Finset.card_image_of_injective Finset.univ hm₁.injective
          have hs₂B : ∀ i, s₂ i ∈ B := fun i ↦ by
            rw [show B = Finset.univ.image s₂ from himg]
            exact Finset.mem_image_of_mem s₂ (Finset.mem_univ i)
          exact (Finset.orderEmbOfFin_unique hB
              (fun i ↦ Finset.mem_image_of_mem s₁ (Finset.mem_univ i)) hm₁).trans
            (Finset.orderEmbOfFin_unique hB hs₂B hm₂).symm
        · intro B hB; rcases Finset.mem_filter.mp hB with ⟨hBsub, hBcard⟩
          rw [Finset.mem_powerset] at hBsub
          let s : Fin (e.val + 1) → Fin N := ⇑(B.orderEmbOfFin hBcard)
          have hs_mono : StrictMono s := (B.orderEmbOfFin hBcard).strictMono
          have hs_mem : ∀ i, s i ∈ B := fun i ↦ Finset.orderEmbOfFin_mem B hBcard i
          have himg : Finset.univ.image s = B := by
            refine Finset.eq_of_subset_of_card_le
              (Finset.image_subset_iff.mpr fun i _ ↦ hs_mem i) ?_
            rw [Finset.card_image_of_injective Finset.univ hs_mono.injective]; simp [hBcard]
          exact ⟨s, Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun i ↦ hBsub (hs_mem i), hs_mono⟩, himg⟩
      refine isSetPolynomialOfDegLe_iff.mpr
        ⟨d, fun e ↦ e.val + 1, u, fun e ↦ Nat.succ_le_of_lt e.isLt, fun α ↦ ?_⟩
      rw [hcoeff α]; simp_rw [hmon]
      rw [Fin.prod_univ_eq_prod_range
        (fun k ↦ ∏ B ∈ α.powerset.filter (fun B ↦ B.card = k + 1), coeff B) d]; symm
      rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun B : Finset (Fin N) ↦ B.card - 1) (t := Finset.range d)]
      · refine Finset.prod_congr rfl fun k hk ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
        rw [Finset.mem_range] at hk; ext B
        by_cases hsub : B ∈ α.powerset
        · simp only [Finset.mem_filter, hsub, true_and]; omega
        · simp [hsub]
      · intro B hB; rcases (Finset.mem_filter.mp hB).2 with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega)
    · rw [hcoeff ∅]; exact Finset.prod_eq_one fun B hB ↦ by
        rcases Finset.mem_filter.mp hB with ⟨hmem, h1, _⟩
        rw [Finset.powerset_empty, Finset.mem_singleton] at hmem; subst hmem; simp at h1

private lemma disjoint_map_natAddEmb_castAddEmb {N₁ N₂ : ℕ}
    (B₂ : Finset (Fin N₂)) (B₁ : Finset (Fin N₁)) :
    Disjoint (B₂.map (Fin.natAddEmb N₁)) (B₁.map (Fin.castAddEmb N₂)) := by
  refine Finset.disjoint_left.mpr fun x hx₂ hx₁ ↦ ?_
  rcases Finset.mem_map.mp hx₂ with ⟨i, _, rfl⟩; rcases Finset.mem_map.mp hx₁ with ⟨j, _, hEq⟩
  have hval := congrArg Fin.val hEq
  simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.natAddEmb_apply, Fin.val_natAdd] at hval
  omega

@[to_additive]
private lemma prod_powerset_disjoint_union {ι G : Type*} [DecidableEq ι] [CommMonoid G]
    {s t : Finset ι} (hst : Disjoint s t) (f : Finset ι → G) :
    ∏ B ∈ (s ∪ t).powerset, f B = ∏ B₂ ∈ s.powerset, ∏ B₁ ∈ t.powerset, f (B₂ ∪ B₁) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    rcases Finset.disjoint_insert_left.mp hst with ⟨hat, hst'⟩
    have ha_ut : a ∉ s ∪ t := Finset.notMem_union.mpr ⟨ha, hat⟩
    rw [Finset.insert_union, Finset.prod_powerset_insert ha_ut, Finset.prod_powerset_insert ha,
      ih hst' f, ih hst' (fun B ↦ f (insert a B))]
    have hstep : ∀ B₂ ∈ s.powerset,
        (∏ B₁ ∈ t.powerset, f (B₂ ∪ B₁)) * ∏ B₁ ∈ t.powerset, f (insert a (B₂ ∪ B₁)) =
          (∏ B₁ ∈ t.powerset, f (B₂ ∪ B₁)) * ∏ B₁ ∈ t.powerset, f (insert a B₂ ∪ B₁) :=
      fun B₂ _ ↦ congrArg _ (Finset.prod_congr rfl fun B₁ _ ↦ by rw [Finset.insert_union])
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hstep, Finset.prod_mul_distrib]

@[to_additive]
private lemma prod_powerset_map {ι₁ ι₂ G : Type*} [CommMonoid G]
    (emb : ι₁ ↪ ι₂) (s : Finset ι₁) (f : Finset ι₂ → G) :
    ∏ B ∈ (s.map emb).powerset, f B = ∏ B₀ ∈ s.powerset, f (B₀.map emb) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    have ha_map : emb a ∉ s.map emb := by simpa using ha
    rw [Finset.map_insert, Finset.prod_powerset_insert ha_map, Finset.prod_powerset_insert ha,
      ih f, ih (fun t ↦ f (insert (emb a) t))]
    congr 1; exact Finset.prod_congr rfl fun B₀ _ ↦ by rw [Finset.map_insert]

/-- **Disjoint-union degree drop on `Fin (N₁ + N₂)`**: if `p` has degree at most `e + 1` and
`p ∅ = 1`, then `α ↦ p (α' ∪ β') / p β' / p α'` has degree at most `e` and value `1` at `∅`. -/
@[to_additive isAddSetPolynomialOfDegLe_union_sub_sub
  /-- **Additive disjoint-union degree drop on `Fin (N₁ + N₂)`**: if `p` has degree at most `e + 1`
  and `p ∅ = 0`, then `α ↦ p (α' ∪ β') - p β' - p α'` has degree at most `e` and vanishes at
  `∅`. -/]
theorem isSetPolynomialOfDegLe_union_div_div {N₁ N₂ e : ℕ} {G : Type*} [CommGroup G]
    {p : Finset (Fin (N₁ + N₂)) → G} (hp : IsSetPolynomialOfDegLe (e + 1) p) (hp0 : p ∅ = 1)
    (β : Finset (Fin N₁)) :
    IsSetPolynomialOfDegLe e
      (fun α : Finset (Fin N₂) ↦
        p (α.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) /
          p (β.map (Fin.castAddEmb N₂)) / p (α.map (Fin.natAddEmb N₁))) ∧
    p ((∅ : Finset (Fin N₂)).map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) /
      p (β.map (Fin.castAddEmb N₂)) / p ((∅ : Finset (Fin N₂)).map (Fin.natAddEmb N₁)) = 1 := by
  obtain ⟨coeff, hcoeff⟩ := isSetPolynomialOfDegLe_and_empty_iff_subset_prod.mp ⟨hp, hp0⟩
  let f₂ : Fin N₂ ↪ Fin (N₁ + N₂) := Fin.natAddEmb N₁
  let f₁ : Fin N₁ ↪ Fin (N₁ + N₂) := Fin.castAddEmb N₂
  let c0 : Finset (Fin (N₁ + N₂)) → G :=
    fun B ↦ if 1 ≤ B.card ∧ B.card ≤ e + 1 then coeff B else 1
  have hp_c0 : ∀ γ, p γ = ∏ B ∈ γ.powerset, c0 B := fun γ ↦ by rw [hcoeff γ, Finset.prod_filter]
  let coeff' : Finset (Fin N₂) → G :=
    fun B₂ ↦ ∏ B₁ ∈ β.powerset.erase ∅, c0 (B₂.map f₂ ∪ B₁.map f₁)
  refine isSetPolynomialOfDegLe_and_empty_iff_subset_prod.mpr ⟨coeff', fun α ↦ ?_⟩
  have hp_β : p (β.map f₁) = ∏ B₁ ∈ β.powerset, c0 (B₁.map f₁) := by rw [hp_c0, prod_powerset_map]
  have hp_α : p (α.map f₂) = ∏ B₂ ∈ α.powerset.erase ∅, c0 (B₂.map f₂) := by
    rw [hp_c0, prod_powerset_map, ← Finset.mul_prod_erase _ _ (Finset.empty_mem_powerset α),
      Finset.map_empty, show c0 ∅ = 1 by simp [c0], one_mul]
  have hp_union : p (α.map f₂ ∪ β.map f₁) = p (β.map f₁) * (p (α.map f₂) *
      ∏ B₂ ∈ α.powerset.filter (fun B₂ ↦ 1 ≤ B₂.card ∧ B₂.card ≤ e), coeff' B₂) := by
    rw [hp_c0 (α.map f₂ ∪ β.map f₁),
      prod_powerset_disjoint_union (disjoint_map_natAddEmb_castAddEmb α β), prod_powerset_map,
      Finset.prod_congr rfl fun B₂ _ ↦ prod_powerset_map f₁ β (fun B₁ ↦ c0 (B₂.map f₂ ∪ B₁)),
      ← Finset.mul_prod_erase _ _ (Finset.empty_mem_powerset α), Finset.map_empty]
    have hfirst : (∏ B₁ ∈ β.powerset, c0 (∅ ∪ B₁.map f₁)) = p (β.map f₁) := by
      rw [hp_β]; exact Finset.prod_congr rfl fun B₁ _ ↦ by rw [Finset.empty_union]
    rw [hfirst]; congr 1
    have hsplit : ∀ B₂ ∈ α.powerset.erase ∅,
        ∏ B₁ ∈ β.powerset, c0 (B₂.map f₂ ∪ B₁.map f₁) = c0 (B₂.map f₂) * coeff' B₂ := fun B₂ _ ↦ by
      rw [← Finset.mul_prod_erase _ _ (Finset.empty_mem_powerset β), Finset.map_empty,
        Finset.union_empty]
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, ← hp_α]; congr 1
    have hsub : α.powerset.filter (fun B₂ ↦ 1 ≤ B₂.card ∧ B₂.card ≤ e) ⊆ α.powerset.erase ∅ := by
      intro B₂ hB₂; rcases Finset.mem_filter.mp hB₂ with ⟨hmem, h1, _⟩
      exact Finset.mem_erase.mpr ⟨(Finset.card_pos.mp h1).ne_empty, hmem⟩
    symm; refine Finset.prod_subset hsub fun B₂ hB₂ hnot ↦ ?_
    rcases Finset.mem_erase.mp hB₂ with ⟨hB₂_ne, hB₂_pow⟩
    have hB₂_pos : 1 ≤ B₂.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hB₂_ne)
    have hB₂_gt : e < B₂.card := by
      by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hB₂_pow, hB₂_pos, not_lt.mp hle⟩)
    refine Finset.prod_eq_one fun B₁ hB₁ ↦ ?_
    have hB₁_pos : 1 ≤ B₁.card :=
      Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hB₁).1)
    have hcard : (B₂.map f₂ ∪ B₁.map f₁).card = B₂.card + B₁.card := by
      rw [Finset.card_union_of_disjoint (disjoint_map_natAddEmb_castAddEmb B₂ B₁),
        Finset.card_map, Finset.card_map]
    exact ite_eq_right_iff.mpr fun h ↦ (by omega : False).elim
  change p (α.map f₂ ∪ β.map f₁) / p (β.map f₁) / p (α.map f₂) = _
  rw [hp_union, mul_comm (p (β.map f₁)), mul_div_assoc, div_self', mul_one,
    mul_comm (p (α.map f₂)), mul_div_assoc, div_self', mul_one]

private lemma isAddSetPolynomialOfDegLe_union_sub {N₁ N₂ d : ℕ} {G : Type*} [AddCommGroup G]
    {p : Finset (Fin (N₁ + N₂)) → G} (hp : IsAddSetPolynomialOfDegLe d p) (hp0 : p ∅ = 0)
    (β : Finset (Fin N₁)) :
    IsAddSetPolynomialOfDegLe d
      (fun α : Finset (Fin N₂) ↦
        p (α.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
          p (β.map (Fin.castAddEmb N₂))) := by
  cases d with
  | zero =>
    rcases isAddSetPolynomialOfDegLe_zero_iff.mp hp with ⟨g, hg⟩
    simpa [hg, sub_self] using isAddSetPolynomialOfDegLe_zero (S := Fin N₂) (G := G) 0
  | succ e =>
    simpa only [sub_add_cancel] using
      ((isAddSetPolynomialOfDegLe_union_sub_sub hp hp0 β).1.mono (Nat.le_succ e)).add
        (hp.comp_finsetMap (Fin.natAddEmb N₁))

end SubsetExpansion

/-! ### 3. Walters Color-Focusing Induction and Uniform Combinatorial Theorem -/

section ColorFocusing

private lemma isDershowitzMannaLT_of_count_lt {M N : Multiset ℕ} {k₀ : ℕ}
    (hk₀ : M.count k₀ < N.count k₀) (hgt : ∀ k, k₀ < k → M.count k ≤ N.count k) :
    Multiset.IsDershowitzMannaLT M N := by
  refine ⟨M ∩ N, M - N, N - M, ?_, ?_, ?_, ?_⟩
  · intro hZ
    have hmem : k₀ ∈ N - M := Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)
    rw [hZ] at hmem; exact Multiset.notMem_zero k₀ hmem
  · ext k; rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega
  · ext k; rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega
  · intro y hy
    have hpos : 0 < (M - N).count y := Multiset.count_pos.mpr hy
    rw [Multiset.count_sub] at hpos
    have hlt : y < k₀ := by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with h | rfl
      · exact absurd (hgt y h) (by omega)
      · omega
    exact ⟨k₀, Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega), hlt⟩

private lemma finset_map_count_eq_card {α : Type*} (s : Finset α) (f : α → ℕ) (k : ℕ) :
    (s.val.map f).count k = (s.filter (fun x ↦ f x = k)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons,
      Finset.filter_insert]
    by_cases h : f a = k
    · have ha' : a ∉ s.filter (fun x ↦ f x = k) := fun hx ↦ ha (Finset.mem_filter.mp hx).1
      simp [h, Finset.card_insert_of_notMem ha', ih]
    · simp [h, Ne.symm h, ih]

private lemma finite_intBox {ι : Type} [Finite ι] (R : ℕ) :
    Finite {z : ι → ℤ // ∀ x, |z x| ≤ (R : ℤ)} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Finite.of_injective
    (fun (z : {z : ι → ℤ // ∀ x, |z x| ≤ (R : ℤ)}) x ↦
      (⟨z.val x, Finset.mem_Icc.mpr (abs_le.mp (z.property x))⟩ : Finset.Icc (-(R : ℤ)) (R : ℤ))) ?_
  intro z₁ z₂ h; ext x; exact congrArg Subtype.val (congrFun h x)

private lemma fin_snoc_injective {α : Type*} {t : ℕ} {f : Fin t → α} {x : α}
    (hf : Function.Injective f) (hx : ∀ i, f i ≠ x) : Function.Injective (Fin.snoc f x) := by
  intro k₁ k₂; refine Fin.lastCases ?_ ?_ k₁ <;> refine Fin.lastCases ?_ ?_ k₂
  · intro _; rfl
  · intro i h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm (hx i)
  · intro i h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h (hx i)
  · intro i₁ i₂ h; simp only [Fin.snoc_castSucc] at h; exact congrArg Fin.castSucc (hf h)

private def unitVec {α : Type*} [DecidableEq α] (p q : α) : ℤ :=
  if q = p then 1 else 0

private lemma abs_unitVec_le {α : Type*} [DecidableEq α] (p q : α) : |unitVec p q| ≤ 1 := by
  simp only [unitVec]; split_ifs <;> norm_num

private lemma unitVec_ne_zero {α : Type*} [DecidableEq α] (p : α) : unitVec p ≠ 0 := fun h ↦ by
  have := congrFun h p; simp [unitVec] at this

private abbrev SymbTerm (d M : ℕ) : Type := Fin d × {v : Fin M → ℤ // v ≠ 0}

private def symbWeight {d M r : ℕ} (sig : Fin r → SymbTerm d M) : Multiset ℕ :=
  (Finset.univ.image sig).val.map (fun w ↦ w.1.val)

private lemma symbWeight_count_eq_card_vecs {d M r : ℕ} (sig : Fin r → SymbTerm d M) (k : ℕ) :
    (symbWeight sig).count k =
      (((Finset.univ.image sig).filter (fun w ↦ w.1.val = k)).image (fun w ↦ w.2.val)).card := by
  rw [symbWeight, finset_map_count_eq_card, Finset.card_image_of_injOn]
  intro w₁ hw₁ w₂ hw₂ hEq
  exact Prod.ext (Fin.ext ((Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm))
    (Subtype.ext hEq)

private def extendVec {M : ℕ} (R : ℕ) (v : Fin M → ℤ) : Fin (M + R) → ℤ :=
  Fin.addCases (motive := fun _ ↦ ℤ) v (fun _ ↦ 0)

private lemma extendVec_ne_zero {M R : ℕ} {v : Fin M → ℤ} (hv : v ≠ 0) : extendVec R v ≠ 0 :=
  fun h ↦ hv (funext fun j ↦ by
    simpa [extendVec, Fin.addCases_left] using congrFun h (Fin.castAdd R j))

private structure SymbInst {d M r : ℕ} (sig : Fin r → SymbTerm d M) (N : ℕ)
    (G : Type*) [AddCommGroup G] where
  basis : Fin d → Fin M → Finset (Fin N) → G
  basis_deg : ∀ e j, IsAddSetPolynomialOfDegLe (e.val + 1) (basis e j)
  basis_empty : ∀ e j, basis e j ∅ = 0
  tail : Fin r → Finset (Fin N) → G
  tail_deg : ∀ i, IsAddSetPolynomialOfDegLe (sig i).1.val (tail i)
  tail_empty : ∀ i, tail i ∅ = 0

private def SymbInst.eval {d M r N : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*} [AddCommGroup G]
    (inst : SymbInst sig N G) (i : Fin r) (α : Finset (Fin N)) : G :=
  (∑ j : Fin M, (sig i).2.val j • inst.basis (sig i).1 j α) + inst.tail i α

private lemma SymbInst.eval_empty {d M r N : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig N G) (i : Fin r) : inst.eval i ∅ = 0 := by
  simp [SymbInst.eval, inst.basis_empty, inst.tail_empty]

private lemma SymbInst.eval_deg {d M r N : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig N G) (i : Fin r) :
    IsAddSetPolynomialOfDegLe ((sig i).1.val + 1) (inst.eval i) :=
  (isAddSetPolynomialOfDegLe_finset_sum Finset.univ
    fun j _ ↦ (inst.basis_deg (sig i).1 j).zsmul _).add
    ((inst.tail_deg i).mono (Nat.le_succ _))

private def SymbInst.linComb {d M r N : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig N G) : (Fin r × Finset (Fin N) → ℤ) →+ G where
  toFun z := ∑ p : Fin r × Finset (Fin N), z p • inst.eval p.1 p.2
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

private lemma SymbInst.linComb_unitVec {d M r N : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig N G) (p : Fin r × Finset (Fin N)) :
    inst.linComb (unitVec p) = inst.eval p.1 p.2 := by
  simp [SymbInst.linComb, unitVec]

private lemma abs_sum_smul_le {ι κ : Type} [Fintype ι] {c : ι → ℤ} {f : ι → κ → ℤ} {A B : ℕ}
    (hc : ∀ x, |c x| ≤ (A : ℤ)) (hf : ∀ x y, |f x y| ≤ (B : ℤ)) (y : κ) :
    |(∑ x : ι, c x • f x) y| ≤ ((Fintype.card ι * (A * B) : ℕ) : ℤ) := by
  have happ : ∀ s : Finset ι, (∑ x ∈ s, c x • f x) y = ∑ x ∈ s, (c x • f x) y := fun s ↦ by
    classical induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ih]
  rw [happ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ x ∈ (Finset.univ : Finset ι), |(c x • f x) y| ≤ ((A * B : ℕ) : ℤ) := fun x _ ↦ by
    rw [Pi.smul_apply, zsmul_eq_mul, abs_mul, Nat.cast_mul]
    exact mul_le_mul (hc x) (hf x y) (abs_nonneg _) (Nat.cast_nonneg A)
  simpa [Nat.cast_mul] using Finset.sum_le_card_nsmul Finset.univ _ _ hterm

private def SymbInst.pullbackLeft {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) : SymbInst sig N₁ G where
  basis e j α := inst.basis e j (α.map (Fin.castAddEmb N₂))
  basis_deg e j := (inst.basis_deg e j).comp_finsetMap _
  basis_empty e j := by simp [inst.basis_empty]
  tail i α := inst.tail i (α.map (Fin.castAddEmb N₂))
  tail_deg i := (inst.tail_deg i).comp_finsetMap _
  tail_empty i := by simp [inst.tail_empty]

private lemma SymbInst.pullbackLeft_eval {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M}
    {G : Type*} [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i : Fin r)
    (α : Finset (Fin N₁)) :
    inst.pullbackLeft.eval i α = inst.eval i (α.map (Fin.castAddEmb N₂)) := rfl

private def activePairs {d M r : ℕ} (sig : Fin r → SymbTerm d M) (i₀ : Fin r)
    (N₁ : ℕ) : Finset (Fin r × Finset (Fin N₁)) :=
  Finset.univ.filter (fun p ↦ ¬ ((sig i₀).1.val = 0 ∧ sig p.1 = sig i₀))

private noncomputable def shiftSig {d M r : ℕ} (sig : Fin r → SymbTerm d M) (i₀ : Fin r)
    (N₁ : ℕ) (idx : Fin (activePairs sig i₀ N₁).card) :
    SymbTerm d (M + (activePairs sig i₀ N₁).card) :=
  let A := activePairs sig i₀ N₁
  let p := (A.equivFin.symm idx).val
  if hsig : sig p.1 = sig i₀ then
    ⟨⟨(sig i₀).1.val - 1, by have := (sig i₀).1.isLt; omega⟩,
      ⟨unitVec (Fin.natAdd M idx), unitVec_ne_zero _⟩⟩
  else if he : (sig p.1).1 = (sig i₀).1 then
    ⟨(sig i₀).1, ⟨extendVec A.card ((sig p.1).2.val - (sig i₀).2.val),
      extendVec_ne_zero fun hsub ↦
        hsig (Prod.ext he (Subtype.ext (sub_eq_zero.mp hsub)))⟩⟩
  else
    ⟨(sig p.1).1, ⟨extendVec A.card (sig p.1).2.val, extendVec_ne_zero (sig p.1).2.property⟩⟩

private lemma symbWeight_shiftSig_lt {d M r : ℕ} (sig : Fin r → SymbTerm d M) (i₀ : Fin r)
    (N₁ : ℕ) :
    Multiset.IsDershowitzMannaLT (symbWeight (shiftSig sig i₀ N₁)) (symbWeight sig) := by
  let A := activePairs sig i₀ N₁
  let e₀ := (sig i₀).1
  refine isDershowitzMannaLT_of_count_lt (k₀ := e₀.val) ?_ ?_
  · rw [symbWeight_count_eq_card_vecs, symbWeight_count_eq_card_vecs]
    let S₀ := (Finset.univ.image sig).filter (fun w ↦ w.1.val = e₀.val)
    have hi₀_mem : (sig i₀).2.val ∈ S₀.image (fun w ↦ w.2.val) :=
      Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem sig (Finset.mem_univ i₀), rfl⟩)
    have hsub : (((Finset.univ.image (shiftSig sig i₀ N₁)).filter
          (fun w ↦ w.1.val = e₀.val)).image (fun w ↦ w.2.val)) ⊆
        ((S₀.image (fun w ↦ w.2.val)).erase (sig i₀).2.val).image
          (fun v ↦ extendVec A.card (v - (sig i₀).2.val)) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨hw_img, hw_lvl⟩
      rcases Finset.mem_image.mp hw_img with ⟨idx, _, rfl⟩
      let p := (A.equivFin.symm idx).val
      have hp_eq : ((activePairs sig i₀ N₁).equivFin.symm idx).val = p := rfl
      simp only [shiftSig, hp_eq] at hw_lvl ⊢
      split_ifs at hw_lvl with hsig he
      · have hpos : 0 < e₀.val :=
          Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_filter.mp (A.equivFin.symm idx).property).2 ⟨h0,
            hsig⟩
        dsimp only [e₀] at hw_lvl hpos; omega
      · simp only [hsig, he, ↓reduceDIte]
        refine Finset.mem_image.mpr ⟨(sig p.1).2.val, Finset.mem_erase.mpr ⟨fun hv ↦ hsig
          (Prod.ext he (Subtype.ext hv)), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem sig (Finset.mem_univ p.1), congrArg Fin.val he⟩)⟩, rfl⟩
      · exact absurd (Fin.ext hw_lvl) he
    exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans Finset.card_image_le)
      (Finset.card_erase_lt_of_mem hi₀_mem)
  · intro k hk
    rw [symbWeight_count_eq_card_vecs, symbWeight_count_eq_card_vecs]
    have hsub : (((Finset.univ.image (shiftSig sig i₀ N₁)).filter
          (fun w ↦ w.1.val = k)).image (fun w ↦ w.2.val)) ⊆
        (((Finset.univ.image sig).filter (fun w ↦ w.1.val = k)).image (fun w ↦ w.2.val)).image
          (extendVec A.card) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨hw_img, hw_lvl⟩
      rcases Finset.mem_image.mp hw_img with ⟨idx, _, rfl⟩
      let p := (A.equivFin.symm idx).val
      have hp_eq : ((activePairs sig i₀ N₁).equivFin.symm idx).val = p := rfl
      simp only [shiftSig, hp_eq] at hw_lvl ⊢
      split_ifs at hw_lvl with hsig he
      · dsimp only [e₀] at hw_lvl hk; omega
      · dsimp only [e₀] at hw_lvl hk; omega
      · simp only [hsig, he, ↓reduceDIte]
        exact Finset.mem_image.mpr ⟨(sig p.1).2.val, Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem sig (Finset.mem_univ p.1), hw_lvl⟩), rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

private def shiftDelta {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i₀ i : Fin r)
    (β : Finset (Fin N₁)) (γ : Finset (Fin N₂)) : G :=
  inst.eval i (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
    inst.eval i (β.map (Fin.castAddEmb N₂)) - inst.eval i₀ (γ.map (Fin.natAddEmb N₁))

private def shiftRem {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i : Fin r)
    (β : Finset (Fin N₁)) (γ : Finset (Fin N₂)) : G :=
  (∑ j : Fin M, (sig i).2.val j •
    (inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
      inst.basis (sig i).1 j (β.map (Fin.castAddEmb N₂)) -
      inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁)))) +
    (inst.tail i (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
      inst.tail i (β.map (Fin.castAddEmb N₂)))

private lemma shiftRem_deg_and_empty {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i : Fin r) (β : Finset (Fin N₁)) :
    IsAddSetPolynomialOfDegLe (sig i).1.val (shiftRem inst i β) ∧ shiftRem inst i β ∅ = 0 := by
  have hsum : IsAddSetPolynomialOfDegLe (sig i).1.val
      (fun γ ↦ ∑ j : Fin M, (sig i).2.val j •
        (inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
          inst.basis (sig i).1 j (β.map (Fin.castAddEmb N₂)) -
          inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁)))) :=
    isAddSetPolynomialOfDegLe_finset_sum Finset.univ fun j _ ↦
      (isAddSetPolynomialOfDegLe_union_sub_sub
        (inst.basis_deg (sig i).1 j) (inst.basis_empty (sig i).1 j) β).1.zsmul _
  exact ⟨hsum.add (isAddSetPolynomialOfDegLe_union_sub (inst.tail_deg i) (inst.tail_empty i) β),
    by simp [shiftRem, inst.basis_empty]⟩

private lemma shiftDelta_eq_lead_add_rem {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M}
    {G : Type*} [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i₀ i : Fin r)
    (β : Finset (Fin N₁)) (γ : Finset (Fin N₂)) :
    shiftDelta inst i₀ i β γ =
      (∑ j : Fin M, (sig i).2.val j • inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁))) +
        shiftRem inst i β γ - inst.eval i₀ (γ.map (Fin.natAddEmb N₁)) := by
  simp only [shiftDelta, shiftRem, SymbInst.eval]
  have hdist : (∑ j : Fin M, (sig i).2.val j •
      inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂))) -
    (∑ j : Fin M, (sig i).2.val j • inst.basis (sig i).1 j (β.map (Fin.castAddEmb N₂))) =
    (∑ j : Fin M, (sig i).2.val j • inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁))) +
    ∑ j : Fin M, (sig i).2.val j •
      (inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
        inst.basis (sig i).1 j (β.map (Fin.castAddEmb N₂)) -
        inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_sub]; abel
  calc _ = ((∑ j : Fin M, (sig i).2.val j •
          inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂))) -
        (∑ j : Fin M, (sig i).2.val j • inst.basis (sig i).1 j (β.map (Fin.castAddEmb N₂)))) +
        (inst.tail i (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
          inst.tail i (β.map (Fin.castAddEmb N₂))) -
        ((∑ j : Fin M, (sig i₀).2.val j • inst.basis (sig i₀).1 j (γ.map (Fin.natAddEmb N₁))) +
          inst.tail i₀ (γ.map (Fin.natAddEmb N₁))) := by abel
    _ = _ := by rw [hdist]; abel

private lemma shiftDelta_eq_rem_sub_tail_of_sig_eq {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M}
    {G : Type*} [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) {i₀ i : Fin r}
    (hsig : sig i = sig i₀) (β : Finset (Fin N₁)) (γ : Finset (Fin N₂)) :
    shiftDelta inst i₀ i β γ = shiftRem inst i β γ - inst.tail i₀ (γ.map (Fin.natAddEmb N₁)) := by
  rw [shiftDelta_eq_lead_add_rem, SymbInst.eval, hsig]; abel

private lemma shiftDelta_eq_zero_of_notMem_activePairs {d M r N₁ N₂ : ℕ}
    {sig : Fin r → SymbTerm d M} {G : Type*} [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G)
    {i₀ : Fin r} {p : Fin r × Finset (Fin N₁)} (hp : p ∉ activePairs sig i₀ N₁)
    (γ : Finset (Fin N₂)) : shiftDelta inst i₀ p.1 p.2 γ = 0 := by
  have hcond : (sig i₀).1.val = 0 ∧ sig p.1 = sig i₀ := by simpa [activePairs] using hp
  have hr := (shiftRem_deg_and_empty inst p.1 p.2).1; rw [hcond.2, hcond.1] at hr
  have ht := (inst.tail_deg i₀).comp_finsetMap (Fin.natAddEmb N₁); rw [hcond.1] at ht
  rcases isAddSetPolynomialOfDegLe_zero_iff.mp (hr.sub ht) with ⟨g, hg⟩
  have hg0 : g = 0 := by
    simpa [(shiftRem_deg_and_empty inst p.1 p.2).2, inst.tail_empty] using (hg ∅).symm
  rw [shiftDelta_eq_rem_sub_tail_of_sig_eq inst hcond.2, hg γ, hg0]

private noncomputable def SymbInst.shiftRight {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M}
    {G : Type*} [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i₀ : Fin r)
    (hi₀_min : ∀ i : Fin r, (sig i₀).1 ≤ (sig i).1) :
    SymbInst (shiftSig sig i₀ N₁) N₂ G :=
  let A := activePairs sig i₀ N₁
  let bFun : Fin d → Fin (M + A.card) → Finset (Fin N₂) → G := fun e ↦
    Fin.addCases (motive := fun _ ↦ Finset (Fin N₂) → G)
      (fun j γ ↦ inst.basis e j (γ.map (Fin.natAddEmb N₁)))
      (fun idx γ ↦
        if e.val + 1 = (sig i₀).1.val ∧ sig (A.equivFin.symm idx).val.1 = sig i₀ then
          shiftDelta inst i₀ (A.equivFin.symm idx).val.1 (A.equivFin.symm idx).val.2 γ
        else 0)
  { basis := bFun
    basis_deg := fun e k ↦ Fin.addCases (motive := fun k ↦ IsAddSetPolynomialOfDegLe _ (bFun e k))
      (fun j ↦ by simp only [bFun, Fin.addCases_left]; exact (inst.basis_deg e j).comp_finsetMap _)
      (fun idx ↦ by
        simp only [bFun, Fin.addCases_right]
        let p := (A.equivFin.symm idx).val
        have hp_eq : (A.equivFin.symm idx).val = p := rfl
        by_cases hc : e.val + 1 = (sig i₀).1.val ∧ sig p.1 = sig i₀
        · have hfn : (fun γ ↦ if e.val + 1 = (sig i₀).1.val ∧
          sig (A.equivFin.symm idx).val.1 = sig i₀
              then shiftDelta inst i₀ (A.equivFin.symm idx).val.1 (A.equivFin.symm idx).val.2 γ
              else 0) =
              fun γ ↦ shiftRem inst p.1 p.2 γ - inst.tail i₀ (γ.map (Fin.natAddEmb N₁)) := by
            funext γ; simp only [hp_eq, hc, and_self, ↓reduceIte]
            exact shiftDelta_eq_rem_sub_tail_of_sig_eq inst hc.2 p.2 γ
          rw [hfn]
          have hr := (shiftRem_deg_and_empty inst p.1 p.2).1; rw [hc.2, ← hc.1] at hr
          have ht := (inst.tail_deg i₀).comp_finsetMap (Fin.natAddEmb N₁); rw [← hc.1] at ht
          exact hr.sub ht
        · have hfn : (fun γ ↦ if e.val + 1 = (sig i₀).1.val ∧
          sig (A.equivFin.symm idx).val.1 = sig i₀
              then shiftDelta inst i₀ (A.equivFin.symm idx).val.1 (A.equivFin.symm idx).val.2 γ
              else (0 : G)) = fun _ ↦ 0 := by
            funext γ; simp only [hp_eq, hc, ↓reduceIte]
          rw [hfn]; exact isAddSetPolynomialOfDegLe_zero _) k
    basis_empty := fun e k ↦ Fin.addCases (motive := fun k ↦ bFun e k ∅ = 0)
      (fun j ↦ by simp [bFun, Fin.addCases_left, inst.basis_empty])
      (fun idx ↦ by simp [bFun, Fin.addCases_right, shiftDelta, inst.eval_empty]) k
    tail := fun idx γ ↦
      if sig (A.equivFin.symm idx).val.1 = sig i₀ then 0
      else if (sig (A.equivFin.symm idx).val.1).1 = (sig i₀).1 then
        shiftRem inst (A.equivFin.symm idx).val.1 (A.equivFin.symm idx).val.2 γ -
          inst.tail i₀ (γ.map (Fin.natAddEmb N₁))
      else
        shiftRem inst (A.equivFin.symm idx).val.1 (A.equivFin.symm idx).val.2 γ -
          inst.eval i₀ (γ.map (Fin.natAddEmb N₁))
    tail_deg := fun idx ↦ by
      let p := (A.equivFin.symm idx).val
      have hp_eq : ((activePairs sig i₀ N₁).equivFin.symm idx).val = p := rfl
      have hp_eq' : (A.equivFin.symm idx).val = p := rfl
      by_cases hsig : sig p.1 = sig i₀
      · have hfn : (fun γ ↦ if sig (A.equivFin.symm idx).val.1 = sig i₀ then (0 : G)
            else if (sig (A.equivFin.symm idx).val.1).1 = (sig i₀).1 then
              shiftRem inst (A.equivFin.symm idx).val.1 (A.equivFin.symm idx).val.2 γ -
                inst.tail i₀ (γ.map (Fin.natAddEmb N₁))
            else shiftRem inst (A.equivFin.symm idx).val.1 (A.equivFin.symm idx).val.2 γ -
                inst.eval i₀ (γ.map (Fin.natAddEmb N₁))) = fun _ ↦ 0 := by
          funext γ; simp only [hp_eq', hsig, ↓reduceIte]
        rw [hfn]; exact isAddSetPolynomialOfDegLe_zero _
      · by_cases he : (sig p.1).1 = (sig i₀).1
        · simp only [shiftSig, hp_eq, hp_eq', hsig, he, ↓reduceDIte, ↓reduceIte]
          have hr := (shiftRem_deg_and_empty inst p.1 p.2).1; rw [he] at hr
          exact hr.sub ((inst.tail_deg i₀).comp_finsetMap _)
        · simp only [shiftSig, hp_eq, hp_eq', hsig, he, ↓reduceDIte, ↓reduceIte]
          have hne_val : (sig i₀).1.val ≠ (sig p.1).1.val := fun hv ↦ he (Fin.ext hv.symm)
          exact (shiftRem_deg_and_empty inst p.1 p.2).1.sub
            (((inst.eval_deg i₀).comp_finsetMap _).mono
              (Nat.succ_le_of_lt (lt_of_le_of_ne (hi₀_min p.1) hne_val)))
    tail_empty := fun idx ↦ by
      simp [(shiftRem_deg_and_empty inst _ _).2, inst.tail_empty, inst.eval_empty] }

private lemma SymbInst.shiftRight_eval {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M}
    {G : Type*} [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i₀ : Fin r)
    (hi₀_min : ∀ i : Fin r, (sig i₀).1 ≤ (sig i).1)
    (idx : Fin (activePairs sig i₀ N₁).card) (γ : Finset (Fin N₂)) :
    (inst.shiftRight i₀ hi₀_min).eval idx γ =
      shiftDelta inst i₀ ((activePairs sig i₀ N₁).equivFin.symm idx).val.1
        ((activePairs sig i₀ N₁).equivFin.symm idx).val.2 γ := by
  let A := activePairs sig i₀ N₁
  let p := (A.equivFin.symm idx).val
  have hp_eq : ((activePairs sig i₀ N₁).equivFin.symm idx).val = p := rfl
  simp only [SymbInst.eval, SymbInst.shiftRight]
  by_cases hsig : sig p.1 = sig i₀
  · have hlt_d : (sig i₀).1.val - 1 < d := by have := (sig i₀).1.isLt; omega
    have hpos : 0 < (sig i₀).1.val :=
      Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_filter.mp (A.equivFin.symm idx).property).2 ⟨h0, hsig⟩
    simp only [shiftSig, hp_eq, hsig, ↓reduceDIte, ↓reduceIte, add_zero]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    have hleft : ∑ j : Fin M,
        unitVec (Fin.natAdd M idx) (Fin.castAdd (activePairs sig i₀ N₁).card j) •
          inst.basis ⟨(sig i₀).1.val - 1, hlt_d⟩ j (γ.map (Fin.natAddEmb N₁)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hne : Fin.castAdd (activePairs sig i₀ N₁).card j ≠ Fin.natAdd M idx := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv; omega
        simp [unitVec, hne]
    rw [hleft, zero_add, Fintype.sum_eq_single idx]
    · have hcond : ((sig i₀).1.val - 1) + 1 = (sig i₀).1.val ∧ sig p.1 = sig i₀ := ⟨by omega, hsig⟩
      simp [unitVec, hp_eq, hcond]
    · intro idx' hne
      have hne' : Fin.natAdd M idx' ≠ Fin.natAdd M idx :=
        fun h ↦ hne ((Fin.natAddEmb M).injective h)
      simp [unitVec, hne']
  · by_cases he : (sig p.1).1 = (sig i₀).1
    · simp only [shiftSig, hp_eq, hsig, he, ↓reduceDIte, ↓reduceIte]
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      have hright : ∑ k : Fin (activePairs sig i₀ N₁).card,
          extendVec (activePairs sig i₀ N₁).card ((sig p.1).2.val -
            (sig i₀).2.val) (Fin.natAdd M k) •
            (if (sig i₀).1.val + 1 = (sig i₀).1.val ∧
                sig ((activePairs sig i₀ N₁).equivFin.symm k).val.1 = sig i₀
              then shiftDelta inst i₀ ((activePairs sig i₀ N₁).equivFin.symm k).val.1
                ((activePairs sig i₀ N₁).equivFin.symm k).val.2 γ
              else 0) = (0 : G) :=
        Finset.sum_eq_zero fun k _ ↦ by simp [extendVec, Fin.addCases_right]
      have hleft : ∑ j : Fin M,
          extendVec (activePairs sig i₀ N₁).card ((sig p.1).2.val - (sig i₀).2.val)
              (Fin.castAdd (activePairs sig i₀ N₁).card j) •
            inst.basis (sig i₀).1 j (γ.map (Fin.natAddEmb N₁)) =
          (∑ j : Fin M, (sig p.1).2.val j • inst.basis (sig p.1).1 j (γ.map (Fin.natAddEmb N₁))) -
            ∑ j : Fin M, (sig i₀).2.val j • inst.basis (sig i₀).1 j (γ.map (Fin.natAddEmb N₁)) := by
        rw [← Finset.sum_sub_distrib, he]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [extendVec, Fin.addCases_left, sub_smul]
      rw [hright, add_zero, hleft, shiftDelta_eq_lead_add_rem, SymbInst.eval]; abel
    · simp only [shiftSig, hp_eq, hsig, he, ↓reduceDIte, ↓reduceIte]
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      have hright : ∑ k : Fin (activePairs sig i₀ N₁).card,
          extendVec (activePairs sig i₀ N₁).card (sig p.1).2.val (Fin.natAdd M k) •
            (if (sig p.1).1.val + 1 = (sig i₀).1.val ∧
                sig ((activePairs sig i₀ N₁).equivFin.symm k).val.1 = sig i₀
              then shiftDelta inst i₀ ((activePairs sig i₀ N₁).equivFin.symm k).val.1
                ((activePairs sig i₀ N₁).equivFin.symm k).val.2 γ
              else 0) = (0 : G) :=
        Finset.sum_eq_zero fun k _ ↦ by simp [extendVec, Fin.addCases_right]
      have hleft : ∑ j : Fin M,
          extendVec (activePairs sig i₀ N₁).card (sig p.1).2.val
              (Fin.castAdd (activePairs sig i₀ N₁).card j) •
            inst.basis (sig p.1).1 j (γ.map (Fin.natAddEmb N₁)) =
          ∑ j : Fin M, (sig p.1).2.val j • inst.basis (sig p.1).1 j (γ.map (Fin.natAddEmb N₁)) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [extendVec, Fin.addCases_left]
      rw [hright, add_zero, hleft, shiftDelta_eq_lead_add_rem, SymbInst.eval]; abel

private lemma setPoly_color_focusing.{v} {d M r : ℕ} (sig : Fin r → SymbTerm d M)
    (i₀ : Fin r) (hi₀_min : ∀ i : Fin r, (sig i₀).1 ≤ (sig i).1) {κ : Type} [Finite κ]
    (hIH : ∀ {M' r' : ℕ} (sig' : Fin r' → SymbTerm d M'),
      Multiset.IsDershowitzMannaLT (symbWeight sig') (symbWeight sig) →
      ∀ (κ' : Type) [Finite κ'],
        ∃ B N : ℕ, 1 ≤ N ∧ ∀ {G : Type v} [AddCommGroup G] (inst : SymbInst sig' N G) (C : G → κ'),
          ∃ (z : Fin r' × Finset (Fin N) → ℤ) (α : Finset (Fin N)) (col : κ'),
            (∀ x, |z x| ≤ (B : ℤ)) ∧ α.Nonempty ∧
            C (inst.linComb z) = col ∧ ∀ idx, C (inst.eval idx α + inst.linComb z) = col)
    (t : ℕ) :
    ∃ B N : ℕ, 1 ≤ N ∧ ∀ {G : Type v} [AddCommGroup G] (inst : SymbInst sig N G) (c : G → κ),
      (∃ (z : Fin r × Finset (Fin N) → ℤ) (α : Finset (Fin N)) (col : κ),
        (∀ x, |z x| ≤ (B : ℤ)) ∧ α.Nonempty ∧
        c (inst.linComb z) = col ∧ ∀ i, c (inst.eval i α + inst.linComb z) = col) ∨
      (∃ (z : Fin r × Finset (Fin N) → ℤ) (β : Fin t → Finset (Fin N)) (cols : Fin t → κ),
        (∀ x, |z x| ≤ (B : ℤ)) ∧ (∀ m, (β m).Nonempty) ∧ Function.Injective cols ∧
        ∀ m i, c (inst.eval i (β m) + inst.linComb z) = cols m) := by
  classical
  induction t with
  | zero =>
    exact ⟨0, 1, le_rfl, fun _ _ ↦ Or.inr ⟨0, Fin.elim0, Fin.elim0,
      fun _ ↦ by simp, fun m ↦ m.elim0, fun i ↦ i.elim0, fun m _ ↦ m.elim0⟩⟩
  | succ t ih =>
    obtain ⟨B_t, N_t, hN_t, hFocus_t⟩ := ih
    let A := activePairs sig i₀ N_t
    let Box := {z : Fin r × Finset (Fin N_t) → ℤ // ∀ x, |z x| ≤ ((B_t + 1 : ℕ) : ℤ)}
    have _ : Finite Box := finite_intBox (B_t + 1)
    have _ : Finite (Box → κ) := Pi.finite
    obtain ⟨B_G, M_t, hM_t, hRamsey_R⟩ :=
      hIH (shiftSig sig i₀ N_t) (symbWeight_shiftSig_lt sig i₀ N_t) (Box → κ)
    let B_L := Fintype.card (Fin r × Finset (Fin N_t)) * ((B_t + 1) * 1)
    let B_R := Fintype.card (Fin A.card × Finset (Fin M_t)) * (B_G * 3)
    refine ⟨B_R + B_L + 1, N_t + M_t, by omega, fun {G} _ inst c ↦ ?_⟩
    let fL : Fin N_t ↪ Fin (N_t + M_t) := Fin.castAddEmb M_t
    let fR : Fin M_t ↪ Fin (N_t + M_t) := Fin.natAddEmb N_t
    let instL := inst.pullbackLeft
    let instR := inst.shiftRight i₀ hi₀_min
    let liftL : (Fin r × Finset (Fin N_t) → ℤ) → (Fin r × Finset (Fin (N_t + M_t)) → ℤ) :=
      fun zL ↦ ∑ p : Fin r × Finset (Fin N_t), zL p • unitVec (p.1, p.2.map fL)
    have hliftL_eval : ∀ zL, inst.linComb (liftL zL) = instL.linComb zL := fun zL ↦ by
      rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_zsmul, inst.linComb_unitVec]; rfl
    have hliftL_bdd : ∀ zL : Fin r × Finset (Fin N_t) → ℤ,
        (∀ x, |zL x| ≤ (B_t : ℤ)) → ∀ y, |liftL zL y| ≤ (B_L : ℤ) :=
      fun zL hzL y ↦ abs_sum_smul_le (fun x ↦ by have := hzL x; omega)
        (fun p q ↦ abs_unitVec_le _ q) y
    let vecDelta : Fin A.card × Finset (Fin M_t) → (Fin r × Finset (Fin (N_t + M_t)) → ℤ) :=
      fun x ↦
        unitVec ((A.equivFin.symm x.1).val.1, x.2.map fR ∪ (A.equivFin.symm x.1).val.2.map fL) -
          unitVec ((A.equivFin.symm x.1).val.1, (A.equivFin.symm x.1).val.2.map fL) -
          unitVec (i₀, x.2.map fR)
    have hvecDelta_bdd : ∀ x y, |vecDelta x y| ≤ (3 : ℤ) := fun x y ↦ by
      have hc1 :=
        abs_unitVec_le ((A.equivFin.symm x.1).val.1,
          x.2.map fR ∪ (A.equivFin.symm x.1).val.2.map fL) y
      have hc2 := abs_unitVec_le ((A.equivFin.symm x.1).val.1, (A.equivFin.symm x.1).val.2.map fL) y
      have hc3 := abs_unitVec_le (i₀, x.2.map fR) y
      have ha := abs_sub
        (unitVec ((A.equivFin.symm x.1).val.1, x.2.map fR ∪ (A.equivFin.symm x.1).val.2.map fL) y -
          unitVec ((A.equivFin.symm x.1).val.1, (A.equivFin.symm x.1).val.2.map fL) y)
        (unitVec (i₀, x.2.map fR) y)
      have hb := abs_sub
        (unitVec ((A.equivFin.symm x.1).val.1, x.2.map fR ∪ (A.equivFin.symm x.1).val.2.map fL) y)
        (unitVec ((A.equivFin.symm x.1).val.1, (A.equivFin.symm x.1).val.2.map fL) y)
      dsimp only [vecDelta, Pi.sub_apply]; omega
    let liftR : (Fin A.card × Finset (Fin M_t) → ℤ) → (Fin r × Finset (Fin (N_t + M_t)) → ℤ) :=
      fun zR ↦ ∑ x : Fin A.card × Finset (Fin M_t), zR x • vecDelta x
    have hliftR_eval : ∀ zR, inst.linComb (liftR zR) = instR.linComb zR := fun zR ↦ by
      rw [map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_zsmul]; refine congrArg (zR x • ·) ?_
      dsimp only [vecDelta]
      rw [map_sub, map_sub, inst.linComb_unitVec, inst.linComb_unitVec, inst.linComb_unitVec,
        ← shiftDelta, ← inst.shiftRight_eval i₀ hi₀_min x.1 x.2]
    obtain ⟨z_b, α_y, colC, hzb_bdd, hα_y, hCb, hCg⟩ :=
      hRamsey_R instR (fun x (u : Box) ↦ c (x + instL.linComb u.val))
    let b := instR.linComb z_b
    have hShiftEq : ∀ (i : Fin r) (β : Finset (Fin N_t)) (u : Box),
        c (shiftDelta inst i₀ i β α_y + b + instL.linComb u.val) = c (b + instL.linComb u.val) := by
      intro i β u
      by_cases hmem : (i, β) ∈ A
      · let idx := A.equivFin ⟨(i, β), hmem⟩
        have hidx : (A.equivFin.symm idx).val = (i, β) := by simp [idx]
        have hidx1 : ((activePairs sig i₀ N_t).equivFin.symm idx).val.1 = i :=
          congrArg Prod.fst hidx
        have hidx2 : ((activePairs sig i₀ N_t).equivFin.symm idx).val.2 = β :=
          congrArg Prod.snd hidx
        have hev : instR.eval idx α_y = shiftDelta inst i₀ i β α_y := by
          rw [show instR = inst.shiftRight i₀ hi₀_min from rfl,
            inst.shiftRight_eval i₀ hi₀_min idx α_y, hidx1, hidx2]
        simpa [hev, b] using congrFun ((hCg idx).trans hCb.symm) u
      · rw [shiftDelta_eq_zero_of_notMem_activePairs inst hmem α_y, zero_add]
    rcases hFocus_t instL (fun x ↦ c (b + x)) with
      ⟨z', α', col, hz', hα', hca', hcp⟩ | ⟨z', β, cols, hz', hβ, hcols_inj, hcs⟩
    · refine Or.inl ⟨liftR z_b + liftL z', α'.map fL, col, fun y ↦ ?_,
        Finset.map_nonempty.mpr hα', ?_, fun i ↦ ?_⟩
      · have h1 := abs_sum_smul_le hzb_bdd hvecDelta_bdd y
        have h2 := hliftL_bdd z' hz' y
        have h3 := abs_add_le (liftR z_b y) (liftL z' y)
        dsimp only [liftR, B_R, B_L, A, Pi.add_apply] at h1 h3 ⊢; omega
      · simpa [map_add, hliftR_eval, hliftL_eval, b] using hca'
      · have hi := hcp i
        rw [SymbInst.pullbackLeft_eval] at hi
        simpa [fL, map_add, hliftR_eval, hliftL_eval, b, add_left_comm, add_assoc] using hi
    · by_cases hhit : ∃ m : Fin t, cols m = c (b + instL.linComb z')
      · obtain ⟨m, hm⟩ := hhit
        refine Or.inl ⟨liftR z_b + liftL z', (β m).map fL, c (b + instL.linComb z'),
          fun y ↦ ?_, Finset.map_nonempty.mpr (hβ m), ?_, fun i ↦ ?_⟩
        · have h1 := abs_sum_smul_le hzb_bdd hvecDelta_bdd y
          have h2 := hliftL_bdd z' hz' y
          have h3 := abs_add_le (liftR z_b y) (liftL z' y)
          dsimp only [liftR, B_R, B_L, A, Pi.add_apply] at h1 h3 ⊢; omega
        · simp [map_add, hliftR_eval, hliftL_eval, b]
        · have hi := hcs m i
          rw [SymbInst.pullbackLeft_eval] at hi
          simpa [hm, fL, map_add, hliftR_eval, hliftL_eval, b, add_left_comm, add_assoc] using hi
      · push Not at hhit
        let z_new := liftR z_b + liftL z' - unitVec (i₀, α_y.map fR)
        have hz_new_eval : inst.linComb z_new =
            b + instL.linComb z' - inst.eval i₀ (α_y.map fR) := by
          simp [z_new, map_sub, map_add, hliftR_eval, hliftL_eval, inst.linComb_unitVec, b]
        refine Or.inr ⟨z_new, Fin.snoc (fun m ↦ α_y.map fR ∪ (β m).map fL) (α_y.map fR),
          Fin.snoc cols (c (b + instL.linComb z')), fun y ↦ ?_, ?_,
          fin_snoc_injective hcols_inj hhit, ?_⟩
        · have h1 := abs_sum_smul_le hzb_bdd hvecDelta_bdd y
          have h2 := hliftL_bdd z' hz' y
          have h3 := abs_unitVec_le (i₀, α_y.map fR) y
          have ha := abs_sub (liftR z_b y + liftL z' y) (unitVec (i₀, α_y.map fR) y)
          have hb := abs_add_le (liftR z_b y) (liftL z' y)
          dsimp only [z_new, liftR, B_R, B_L, A, Pi.sub_apply, Pi.add_apply] at h1 ha hb ⊢; omega
        · intro k; refine Fin.lastCases (by simp [hα_y])
            (fun m ↦ by simp [Finset.Nonempty.inl (Finset.map_nonempty.mpr hα_y)]) k
        · intro k i; refine Fin.lastCases ?_ ?_ k
          · simp only [Fin.snoc_last, hz_new_eval]
            have hpt : inst.eval i (α_y.map fR) +
                (b + instL.linComb z' - inst.eval i₀ (α_y.map fR)) =
                shiftDelta inst i₀ i ∅ α_y + b + instL.linComb z' := by
              simp only [shiftDelta, Finset.map_empty, Finset.union_empty, inst.eval_empty]; abel
            rw [hpt]; exact hShiftEq i ∅ ⟨z', fun x ↦ by have := hz' x; omega⟩
          · intro m; simp only [Fin.snoc_castSucc, hz_new_eval]
            let u_vec := z' + unitVec (i, β m)
            have hu_bdd : ∀ x, |u_vec x| ≤ ((B_t + 1 : ℕ) : ℤ) := fun x ↦ by
              have h1 := hz' x; have h2 := abs_unitVec_le (i, β m) x
              have h3 := abs_add_le (z' x) (unitVec (i, β m) x)
              dsimp only [u_vec, Pi.add_apply]; omega
            have hu_eval : instL.linComb u_vec =
                inst.eval i ((β m).map fL) + instL.linComb z' := by
              rw [map_add, instL.linComb_unitVec, add_comm]; rfl
            have hpt : inst.eval i (α_y.map fR ∪ (β m).map fL) +
                (b + instL.linComb z' - inst.eval i₀ (α_y.map fR)) =
                shiftDelta inst i₀ i (β m) α_y + b + instL.linComb u_vec := by
              rw [hu_eval]; simp only [shiftDelta]; abel
            rw [hpt, hShiftEq i (β m) ⟨u_vec, hu_bdd⟩, hu_eval]; exact hcs m i

private lemma exists_mono_symbInst.{v} {d M r : ℕ} (sig : Fin r → SymbTerm d M)
    (κ : Type) [Finite κ] :
    ∃ B N : ℕ, 1 ≤ N ∧ ∀ {G : Type v} [AddCommGroup G] (inst : SymbInst sig N G) (c : G → κ),
      ∃ (z : Fin r × Finset (Fin N) → ℤ) (α : Finset (Fin N)) (col : κ),
        (∀ x, |z x| ≤ (B : ℤ)) ∧ α.Nonempty ∧
        c (inst.linComb z) = col ∧ ∀ i, c (inst.eval i α + inst.linComb z) = col := by
  classical
  let P : Multiset ℕ → Prop := fun w ↦
    ∀ {M' r' : ℕ} (sig' : Fin r' → SymbTerm d M'), symbWeight sig' = w →
      ∀ (κ' : Type) [Finite κ'],
        ∃ B N : ℕ, 1 ≤ N ∧ ∀ {G : Type v} [AddCommGroup G] (inst : SymbInst sig' N G) (c : G → κ'),
          ∃ (z : Fin r' × Finset (Fin N) → ℤ) (α : Finset (Fin N)) (col : κ'),
            (∀ x, |z x| ≤ (B : ℤ)) ∧ α.Nonempty ∧
            c (inst.linComb z) = col ∧ ∀ i, c (inst.eval i α + inst.linComb z) = col
  have hmain : ∀ w, P w := fun w ↦
    Multiset.wellFounded_isDershowitzMannaLT.induction (C := P) w
      fun w ih {M' r'} sig' hw κ' _ ↦ by
        rcases Nat.eq_zero_or_pos r' with rfl | hr_pos
        · exact ⟨0, 1, le_rfl, fun inst c ↦ ⟨0, {0}, c 0, fun _ ↦ by simp,
            Finset.singleton_nonempty 0, by simp, fun i ↦ i.elim0⟩⟩
        · have hne : (Finset.univ : Finset (Fin r')).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, hr_pos⟩⟩
          obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i ↦ (sig' i).1) hne
          let _ : Fintype κ' := Fintype.ofFinite κ'
          obtain ⟨B, N, hN, hFocus⟩ :=
            setPoly_color_focusing (κ := κ') sig' i₀ (fun i ↦ hi₀_min i (Finset.mem_univ i))
              (fun {M'' r''} sig'' hlt κ'' hfin ↦
                @ih (symbWeight sig'') (hw ▸ hlt) M'' r'' sig'' rfl κ'' hfin)
              (Fintype.card κ' + 1)
          refine ⟨B, N, hN, fun inst c ↦ ?_⟩
          rcases hFocus inst c with hWin | ⟨_, _, cols, _, _, hcols_inj, _⟩
          · exact hWin
          · have hle := Fintype.card_le_of_injective cols hcols_inj
            rw [Fintype.card_fin] at hle; omega
  exact hmain (symbWeight sig) sig rfl κ

private lemma nonempty_fin_embedding_of_le_enatCard {N : ℕ} {S : Type*}
    (hS : (N : ℕ∞) ≤ ENat.card S) : Nonempty (Fin N ↪ S) := by
  rcases finite_or_infinite S with _ | _
  · let _ : Fintype S := Fintype.ofFinite S
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at hS
    exact ⟨(Fin.castLEEmb hS).trans (Fintype.equivFin S).symm.toEmbedding⟩
  · exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding S)⟩

/-- **Uniform combinatorial Bergelson--Leibman theorem for additive set-polynomials (degree-bound
form)**. -/
theorem exists_mono_addSetPolynomial_of_degLe {κ : Type*} [Finite κ] (k d : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {G : Type*} [AddCommGroup G] (c : G → κ)
      {S : Type*}, (N : ℕ∞) ≤ ENat.card S → ∀ (p : Fin k → Finset S → G),
      (∀ i : Fin k, IsAddSetPolynomialOfDegLe d (p i) ∧ p i ∅ = 0) →
      ∃ (g₀ : G) (α : Finset S) (col : κ),
        α.Nonempty ∧ c g₀ = col ∧ ∀ i : Fin k, c (p i α + g₀) = col := by
  classical
  obtain ⟨n_col, ⟨e_col⟩⟩ := Finite.exists_equiv_fin κ
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine ⟨1, le_rfl, fun {G} _ c {S} hS p hp ↦ ?_⟩
    obtain ⟨f⟩ := nonempty_fin_embedding_of_le_enatCard hS
    refine ⟨0, ({0} : Finset (Fin 1)).map f, c 0, by simp, rfl, fun i ↦ ?_⟩
    rcases isAddSetPolynomialOfDegLe_zero_iff.mp (hp i).1 with ⟨g, hg⟩
    have hg0 : g = 0 := by simpa [(hp i).2] using (hg ∅).symm
    simp [hg, hg0]
  · let e_top : Fin d := ⟨d - 1, by omega⟩
    let sig : Fin k → SymbTerm d k := fun i ↦ ⟨e_top, ⟨unitVec i, unitVec_ne_zero i⟩⟩
    obtain ⟨_, N, hN, hSymb⟩ := exists_mono_symbInst sig (Fin n_col)
    refine ⟨N, hN, fun {G} _ c {S} hS p hp ↦ ?_⟩
    obtain ⟨f⟩ := nonempty_fin_embedding_of_le_enatCard hS
    let inst : SymbInst sig N G :=
      { basis := fun e j α ↦ if e = e_top then p j (α.map f) else 0
        basis_deg := fun e j ↦ by
          by_cases he : e = e_top
          · subst he
            have hd_eq : e_top.val + 1 = d := by simp [e_top]; omega
            rw [hd_eq]; simpa using (hp j).1.comp_finsetMap f
          · simp only [he, ↓reduceIte]; exact isAddSetPolynomialOfDegLe_zero _
        basis_empty := fun e j ↦ by by_cases he : e = e_top <;> simp [he, (hp j).2]
        tail := fun _ _ ↦ 0
        tail_deg := fun _ ↦ isAddSetPolynomialOfDegLe_zero _
        tail_empty := fun _ ↦ rfl }
    obtain ⟨z, α₀, col₀, _, hα₀, hc₀, hmono⟩ := hSymb inst (e_col ∘ c)
    refine ⟨inst.linComb z, α₀.map f, e_col.symm col₀, Finset.map_nonempty.mpr hα₀,
      e_col.injective (by simpa using hc₀), fun i ↦ e_col.injective ?_⟩
    have hev : inst.eval i α₀ = p i (α₀.map f) := by simp [SymbInst.eval, inst, sig, unitVec]
    simpa [hev] using hmono i

private lemma ofMul_prod_eq_sum {ι G : Type*} [CommMonoid G] (s : Finset ι) (f : ι → G) :
    Additive.ofMul (∏ x ∈ s, f x) = ∑ x ∈ s, Additive.ofMul (f x) := by
  classical induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.prod_insert ha, Finset.sum_insert ha, ih]

private lemma isAddSetPolynomialOfDegLe_ofMul_comp {S G : Type*} [CommMonoid G] {d : ℕ}
    {p : Finset S → G} (hp : IsSetPolynomialOfDegLe d p) :
    IsAddSetPolynomialOfDegLe d (fun α ↦ Additive.ofMul (p α)) := by
  rcases isSetPolynomialOfDegLe_iff.mp hp with ⟨m, deg, u, hdeg, hval⟩
  refine isAddSetPolynomialOfDegLe_iff.mpr
    ⟨m, deg, fun j s ↦ Additive.ofMul (u j s), hdeg, fun α ↦ ?_⟩
  rw [hval α, ofMul_prod_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [setMonomialMap_apply, addSetMonomialMap_apply, ofMul_prod_eq_sum]

/-- **Uniform combinatorial Bergelson--Leibman theorem for set-polynomials (degree-bound
form)**. -/
@[to_additive existing exists_mono_addSetPolynomial_of_degLe]
theorem exists_mono_setPolynomial_of_degLe {κ : Type*} [Finite κ] (k d : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {G : Type*} [CommGroup G] (c : G → κ)
      {S : Type*}, (N : ℕ∞) ≤ ENat.card S → ∀ (p : Fin k → Finset S → G),
      (∀ i : Fin k, IsSetPolynomialOfDegLe d (p i) ∧ p i ∅ = 1) →
      ∃ (g₀ : G) (α : Finset S) (col : κ),
        α.Nonempty ∧ c g₀ = col ∧ ∀ i : Fin k, c (p i α * g₀) = col := by
  obtain ⟨N, hN, hAdd⟩ := exists_mono_addSetPolynomial_of_degLe (κ := κ) k d
  refine ⟨N, hN, fun {G} _ c {S} hS p hp ↦ ?_⟩
  obtain ⟨g₀, α, col, hα, hc₀, hmono⟩ := hAdd (G := Additive G) (fun x ↦ c (Additive.toMul x))
    hS (fun i α ↦ Additive.ofMul (p i α))
    (fun i ↦ ⟨isAddSetPolynomialOfDegLe_ofMul_comp (hp i).1, by simp [(hp i).2]⟩)
  exact ⟨Additive.toMul g₀, α, col, hα, hc₀, fun i ↦ hmono i⟩

/-- **Uniform combinatorial Bergelson--Leibman theorem for set-polynomials**: for any finite
palette `κ` and `k, d : ℕ`, there exists `N ≥ 1` such that for every commutative group `G`,
coloring `c : G → κ`, set `S` of cardinality at least `N`, and `k` set-polynomials `Finset S → G`
of degree at most `d` with `p i ∅ = 1`, some `g₀ : G` and nonempty `α : Finset S` make
`{g₀} ∪ {p i α * g₀ | i}` monochromatic. -/
@[to_additive exists_mono_addSetPolynomial
  /-- **Uniform combinatorial Bergelson--Leibman theorem for additive set-polynomials**. -/]
theorem exists_mono_setPolynomial {κ : Type*} [Finite κ] (k d : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {G : Type*} [CommGroup G] (c : G → κ)
      {S : Type*}, (N : ℕ∞) ≤ ENat.card S → ∀ (p : Fin k → Finset S → G),
      (∀ i : Fin k, IsSetPolynomial (p i) ∧ setPolynomialDegree (p i) ≤ d ∧ p i ∅ = 1) →
      ∃ (g₀ : G) (α : Finset S) (col : κ),
        α.Nonempty ∧ c g₀ = col ∧ ∀ i : Fin k, c (p i α * g₀) = col := by
  obtain ⟨N, hN, hDeg⟩ := exists_mono_setPolynomial_of_degLe (κ := κ) k d
  exact ⟨N, hN, fun {G} _ c {S} hS p hp ↦ hDeg c hS p fun i ↦
    ⟨isSetPolynomial_and_degree_le_iff.mp ⟨(hp i).1, (hp i).2.1⟩, (hp i).2.2⟩⟩

end ColorFocusing

end Combinatorics

/-! ### 4. Topological Set-Polynomial Bergelson--Leibman Recurrence -/

namespace Dynamics

/-- **Uniform topological set-polynomial recurrence on compact metric spaces**. -/
@[to_additive exists_addSetPolynomial_dist_lt
  /-- **Uniform topological additive set-polynomial recurrence on compact metric spaces**. -/]
theorem exists_setPolynomial_dist_lt {X G : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [CommGroup G] [MulAction G X] (k d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {S : Type*}, (N : ℕ∞) ≤ ENat.card S → ∀ (p : Fin k → Finset S → G),
      (∀ i : Fin k, Combinatorics.IsSetPolynomial (p i) ∧
        Combinatorics.setPolynomialDegree (p i) ≤ d ∧ p i ∅ = 1) →
      ∃ (x : X) (α : Finset S), α.Nonempty ∧ ∀ i : Fin k, dist x (p i α • x) < ε := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y : X ↦ Metric.ball y (ε / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hε)⟩)
  obtain ⟨N, hN, hRamsey⟩ := Combinatorics.exists_mono_setPolynomial (κ := ↥t) k d
  refine ⟨N, hN, fun {S} hS p hp ↦ ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcov : ∀ z : X, ∃ y : ↥t, dist z y.val < ε / 2 := fun z ↦ by
    rcases Set.mem_iUnion₂.mp (ht (Set.mem_univ z)) with ⟨y, hy, hz⟩
    exact ⟨⟨y, hy⟩, Metric.mem_ball.mp hz⟩
  choose colOf hcolOf using hcov
  obtain ⟨g₀, α, col, hα, hg₀, hmono⟩ := hRamsey (fun g : G ↦ colOf (g • x₀)) hS p hp
  refine ⟨g₀ • x₀, α, hα, fun i ↦ ?_⟩
  have h1 : dist (g₀ • x₀) col.val < ε / 2 := hg₀ ▸ hcolOf (g₀ • x₀)
  have h2 : dist (p i α • (g₀ • x₀)) col.val < ε / 2 := by
    rw [← mul_smul]; exact hmono i ▸ hcolOf ((p i α * g₀) • x₀)
  linarith [dist_triangle_right (g₀ • x₀) (p i α • (g₀ • x₀)) col.val]

/-- **Minimal open-set topological set-polynomial recurrence**. -/
@[to_additive exists_mem_open_addSetPolynomial_dist_lt
  /-- **Minimal open-set topological additive set-polynomial recurrence**. -/]
theorem exists_mem_open_setPolynomial_dist_lt {X G : Type*} [MetricSpace X] [CompactSpace X]
    [CommGroup G] [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (k d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {S : Type*}, (N : ℕ∞) ≤ ENat.card S → ∀ (p : Fin k → Finset S → G),
      (∀ i : Fin k, Combinatorics.IsSetPolynomial (p i) ∧
        Combinatorics.setPolynomialDegree (p i) ≤ d ∧ p i ∅ = 1) →
      ∃ (x : X) (α : Finset S), x ∈ U ∧ α.Nonempty ∧ ∀ i : Fin k, dist x (p i α • x) < ε := by
  have _ : Nonempty X := hUne.nonempty
  obtain ⟨I, hI⟩ := isCompact_univ.exists_finite_cover_smul G hU hUne
  have hUnif : ∀ J : Finset G, ∃ η > 0, ∀ g ∈ J, ∀ y z : X, dist y z < η →
      dist (g⁻¹ • y) (g⁻¹ • z) < ε := by
    intro J; classical
    induction J using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, fun _ hg ↦ False.elim (Finset.notMem_empty _ hg)⟩
    | @insert g₀ s _ ih =>
      obtain ⟨η₁, hη₁, hs⟩ := ih
      have huc := CompactSpace.uniformContinuous_of_continuous
        (continuous_const_smul g₀⁻¹ : Continuous fun x : X ↦ g₀⁻¹ • x)
      obtain ⟨δ, hδ, hg₀⟩ := Metric.uniformContinuous_iff.mp huc ε hε
      refine ⟨min δ η₁, lt_min hδ hη₁, fun g hg y z hdist ↦ ?_⟩
      rcases Finset.mem_insert.mp hg with rfl | hgs
      · exact hg₀ (lt_of_lt_of_le hdist (min_le_left _ _))
      · exact hs g hgs y z (lt_of_lt_of_le hdist (min_le_right _ _))
  obtain ⟨η, hη, hη_dist⟩ := hUnif I
  obtain ⟨N, hN, hRec⟩ := exists_setPolynomial_dist_lt (X := X) (G := G) k d hη
  refine ⟨N, hN, fun {S} hS p hp ↦ ?_⟩
  obtain ⟨y, α, hα, hy⟩ := hRec hS p hp
  rcases Set.mem_iUnion₂.mp (hI (Set.mem_univ y)) with ⟨g, hgI, x, hxU, rfl⟩
  refine ⟨x, α, hxU, hα, fun i ↦ ?_⟩
  have hx_eq : g⁻¹ • (g • x) = x := inv_smul_smul g x
  have hpx_eq : g⁻¹ • (p i α • (g • x)) = p i α • x := by
    rw [smul_smul, smul_smul, mul_comm g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  simpa only [hx_eq, hpx_eq] using hη_dist g hgI (g • x) (p i α • (g • x)) (hy i)

/-- **Dense set-polynomial recurrence over an infinite index set**. -/
@[to_additive dense_addSetPolynomial_dist_lt_of_infinite
  /-- **Dense additive set-polynomial recurrence over an infinite index set**. -/]
theorem dense_setPolynomial_dist_lt_of_infinite {X G : Type*} [MetricSpace X] [CompactSpace X]
    [CommGroup G] [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    {S : Type*} [Infinite S] {k d : ℕ} (p : Fin k → Finset S → G)
    (hp : ∀ i : Fin k, Combinatorics.IsSetPolynomial (p i) ∧
      Combinatorics.setPolynomialDegree (p i) ≤ d ∧ p i ∅ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Dense {x : X | ∃ α : Finset S, α.Nonempty ∧ ∀ i : Fin k, dist x (p i α • x) < ε} := by
  refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
  obtain ⟨N, _, hOpen⟩ := exists_mem_open_setPolynomial_dist_lt (G := G) hU hUne k d hε
  obtain ⟨x, α, hxU, hα, hdist⟩ := hOpen (by simp) p hp
  exact ⟨x, hxU, α, hα, hdist⟩

/-- **Uniform dense set-polynomial recurrence for minimal isometric actions**. -/
@[to_additive dense_addSetPolynomial_dist_lt_of_isometry
  /-- **Uniform dense additive set-polynomial recurrence for minimal isometric actions**. -/]
theorem dense_setPolynomial_dist_lt_of_isometry {X G : Type*} [MetricSpace X] [CompactSpace X]
    [CommGroup G] [MulAction G X] [IsIsometricSMul G X] [MulAction.IsMinimal G X]
    (k d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {S : Type*}, (N : ℕ∞) ≤ ENat.card S → ∀ (p : Fin k → Finset S → G),
      (∀ i : Fin k, Combinatorics.IsSetPolynomial (p i) ∧
        Combinatorics.setPolynomialDegree (p i) ≤ d ∧ p i ∅ = 1) →
      Dense {x : X | ∃ α : Finset S, α.Nonempty ∧ ∀ i : Fin k, dist x (p i α • x) < ε} := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact ⟨1, le_rfl, fun _ _ _ ↦ dense_iff_inter_open.mpr fun _ _ ⟨x, _⟩ ↦ isEmptyElim x⟩
  · obtain ⟨N, hN, hRec⟩ := exists_setPolynomial_dist_lt (X := X) (G := G) k d hε
    refine ⟨N, hN, fun {S} hS p hp ↦ ?_⟩
    obtain ⟨x₀, α₀, hα₀, hx₀⟩ := hRec hS p hp
    refine dense_of_nonempty_smul_invariant G ⟨x₀, α₀, hα₀, hx₀⟩ ?_
    rintro g _ ⟨x, ⟨α, hα, hx⟩, rfl⟩
    refine ⟨α, hα, fun i ↦ ?_⟩
    have hcomm : p i α • (g • x) = g • (p i α • x) := by rw [smul_smul, mul_comm, smul_smul]
    rw [hcomm, dist_smul]; exact hx i

end Dynamics

/-! ### 5. Concrete Degree-2 and Hypothesis-Sharpness Witnesses -/

namespace Combinatorics

/-- The squared-cardinality map `α ↦ (#α : ℤ) ^ 2` on `Finset (Fin 2)`. -/
def cardSqSetPoly (α : Finset (Fin 2)) : ℤ := (α.card : ℤ) ^ 2

lemma cardSqSetPoly_def : cardSqSetPoly = fun α : Finset (Fin 2) ↦ (α.card : ℤ) ^ 2 := by rfl

@[simp, grind =]
lemma cardSqSetPoly_apply (α : Finset (Fin 2)) : cardSqSetPoly α = (α.card : ℤ) ^ 2 := by rfl

private lemma isAddSetPolynomialOfDegLe_two_cardSqSetPoly :
    IsAddSetPolynomialOfDegLe 2 cardSqSetPoly := by
  refine (isAddSetPolynomialOfDegLe_and_empty_iff_subset_sum.mpr
    ⟨fun B ↦ if B.card = 1 then 1 else 2, fun α ↦ ?_⟩).1
  rw [cardSqSetPoly_apply]; revert α; decide

/-- `cardSqSetPoly` is an additive set-polynomial on `Fin 2`. -/
theorem isAddSetPolynomial_cardSqSetPoly : IsAddSetPolynomial cardSqSetPoly :=
  isAddSetPolynomialOfDegLe_two_cardSqSetPoly.isAddSetPolynomial

/-- `cardSqSetPoly` has exact additive set-polynomial degree `2` (and vanishes on `∅`). -/
theorem addSetPolynomialDegree_cardSqSetPoly :
    addSetPolynomialDegree cardSqSetPoly = 2 ∧ cardSqSetPoly ∅ = 0 := by
  have hle2 := isAddSetPolynomialOfDegLe_two_cardSqSetPoly.addSetPolynomialDegree_le
  have hnot1 : ¬ IsAddSetPolynomialOfDegLe 1 cardSqSetPoly := fun h1 ↦ by
    obtain ⟨coeff, hcoeff⟩ := isAddSetPolynomialOfDegLe_and_empty_iff_subset_sum.mp ⟨h1, by simp⟩
    have h0 := hcoeff {0}; have h1' := hcoeff {1}; have h01 := hcoeff {0, 1}
    have hs0 : ({0} : Finset (Fin 2)).powerset.filter (fun B ↦ 1 ≤ B.card ∧ B.card ≤ 1) = {{0}} :=
      by decide
    have hs1 : ({1} : Finset (Fin 2)).powerset.filter (fun B ↦ 1 ≤ B.card ∧ B.card ≤ 1) = {{1}} :=
      by decide
    have hs01 : ({0, 1} : Finset (Fin 2)).powerset.filter (fun B ↦ 1 ≤ B.card ∧ B.card ≤ 1) =
        {{0}, {1}} := by decide
    rw [cardSqSetPoly_apply, hs0, Finset.sum_singleton] at h0
    rw [cardSqSetPoly_apply, hs1, Finset.sum_singleton] at h1'
    rw [cardSqSetPoly_apply, hs01, Finset.sum_pair (by decide)] at h01
    norm_num at h0 h1' h01; omega
  have hgt1 : ¬ addSetPolynomialDegree cardSqSetPoly ≤ 1 := fun hle ↦
    hnot1 (isAddSetPolynomial_and_degree_le_iff.mp ⟨isAddSetPolynomial_cardSqSetPoly, hle⟩)
  exact ⟨by omega, by simp⟩

/-- **Sharpness of `p ∅ = 0`**: the constant degree-`0` set-polynomial `α ↦ (1 : ℤ)` admits no
monochromatic shift `{g₀, p α + g₀}` under parity coloring `ℤ → Fin 2`. -/
theorem not_exists_mono_addSetPolynomial_const_one :
    IsAddSetPolynomial (fun _ : Finset (Fin 1) ↦ (1 : ℤ)) ∧
    addSetPolynomialDegree (fun _ : Finset (Fin 1) ↦ (1 : ℤ)) = 0 ∧
    ∃ c : ℤ → Fin 2, ∀ (g₀ : ℤ) (α : Finset (Fin 1)),
      c ((fun _ : Finset (Fin 1) ↦ (1 : ℤ)) α + g₀) ≠ c g₀ := by
  have h0 : IsAddSetPolynomialOfDegLe 0 (fun _ : Finset (Fin 1) ↦ (1 : ℤ)) :=
    isAddSetPolynomialOfDegLe_const 0 1
  refine ⟨h0.isAddSetPolynomial, Nat.eq_zero_of_le_zero h0.addSetPolynomialDegree_le,
    ⟨fun n ↦ ⟨(n % 2).toNat, by omega⟩, fun g₀ _ hEq ↦ ?_⟩⟩
  have hv := congrArg Fin.val hEq; dsimp only at hv; omega

/-- **Sharpness of `[Finite κ]`**: the degree-`1` additive set-polynomial `α ↦ (#α : ℤ)` on
`Fin 1` vanishes at `∅`, yet under `id : ℤ → ℤ` no nonempty `α` satisfies `p α + g₀ = g₀`. -/
theorem not_exists_mono_addSetPolynomial_infinite_palette :
    IsAddSetPolynomialOfDegLe 1 (fun α : Finset (Fin 1) ↦ (α.card : ℤ)) ∧
    (fun α : Finset (Fin 1) ↦ (α.card : ℤ)) ∅ = 0 ∧
    ∀ (g₀ : ℤ) (α : Finset (Fin 1)), α.Nonempty →
      id ((fun β : Finset (Fin 1) ↦ (β.card : ℤ)) α + g₀) ≠ id g₀ := by
  refine ⟨?_, by simp, fun g₀ α hα hEq ↦ ?_⟩
  · have heq : (fun α : Finset (Fin 1) ↦ (α.card : ℤ)) =
        addSetMonomialMap (fun _ : Fin 1 → Fin 1 ↦ (1 : ℤ)) := by
      funext α
      rw [addSetMonomialMap_apply, Finset.sum_const, Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, pow_one, nsmul_one]
    rw [heq]; exact isAddSetPolynomialOfDegLe_addSetMonomialMap le_rfl _
  · have hpos : 0 < α.card := Finset.card_pos.mpr hα
    simp only [id_eq] at hEq; omega

end Combinatorics
