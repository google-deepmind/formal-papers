module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homomesy for Finite-Orbit Group Actions, Permutations, and Polynomial Statistics

Infrastructure for finite-orbit group-action homomesy, permutation homomesy, and polynomial
(monomial-factor) homomesy, proved under standard Lean axioms. Propp--Roby (2015), Definition 1,
uses finite permutation orbits over characteristic-zero fields and also allows vector-valued
statistics. Jiang (arXiv:2312.09427), Definition 5.2, assumes a finite group and finitely many
polynomial variables over a characteristic-zero field.

The local definitions allow arbitrary groups with finite orbits, arbitrary variable index types
for polynomials, and any characteristic-zero field `K`. The orbit's cardinality is nonzero in
`K` because every orbit is nonempty and natural numbers embed in a characteristic-zero field.
This avoids degenerate averages arising from the totalized inverse of zero in positive
characteristic.

## Main declarations

* **Finite-orbit finsets**: `Combinatorics.orbitFinset`, `Combinatorics.orbitFinset_def`,
  `Combinatorics.mem_orbitFinset_iff`, `Combinatorics.orbitFinset_nonempty`,
  `Combinatorics.orbitFinset_eq_of_mem`, `Combinatorics.orbitFinset_smul`,
  `Combinatorics.orbitFinset_eq_orbitFilter`, `Combinatorics.orbitFinset_map_mulEquiv`,
  `Combinatorics.orbitFinset_map_equiv`.
* **Orbit averages**: `Combinatorics.orbitAvg`, `Combinatorics.orbitAvg_def`,
  `Combinatorics.orbitAvg_eq_of_mem`, `Combinatorics.orbitAvg_smul`, `Combinatorics.orbitAvg_add`,
  `Combinatorics.orbitAvg_const_smul`, `Combinatorics.orbitAvg_eq_iff`,
  `Combinatorics.orbitAvg_const`, `Combinatorics.orbitAvg_eq_orbitFilter`,
  `Combinatorics.orbitAvg_comp_mulEquiv`, `Combinatorics.orbitAvg_comp_equiv`.
* **Group-action homomesy**: `Combinatorics.IsGroupHomomesicWith`,
  `Combinatorics.isGroupHomomesicWith_def`, `Combinatorics.isGroupHomomesicWith_iff`,
  `Combinatorics.IsGroupHomomesicWith.const`, `Combinatorics.IsGroupHomomesicWith.add`,
  `Combinatorics.IsGroupHomomesicWith.smul`, `Combinatorics.IsGroupHomomesic`,
  `Combinatorics.isGroupHomomesic_def`, `Combinatorics.isGroupHomomesic_iff`,
  `Combinatorics.isGroupHomomesic_iff_exists`, `Combinatorics.IsGroupHomomesic.const`,
  `Combinatorics.IsGroupHomomesic.add`, `Combinatorics.IsGroupHomomesic.smul`,
  `Combinatorics.IsGroupHomomesic.of_sum_eq`, `Combinatorics.isGroupHomomesic_comp_mulEquiv_iff`,
  `Combinatorics.isGroupHomomesic_comp_equiv_iff`.
* **Permutation homomesy**: `Combinatorics.IsPermHomomesic`, `Combinatorics.isPermHomomesic_def`,
  `Combinatorics.isPermHomomesic_iff`, `Combinatorics.mem_orbit_zpowers_iff`,
  `Combinatorics.mem_orbit_zpowers_iff_nat`, `Combinatorics.isPermHomomesic_const`,
  `Combinatorics.isPermHomomesic_add`, `Combinatorics.isPermHomomesic_smul`,
  `Combinatorics.isPermHomomesic_comp_equiv_iff`.
* **Polynomial homomesy**: `Combinatorics.IsPolynomialHomomesic`,
  `Combinatorics.isPolynomialHomomesic_def`, `Combinatorics.isPolynomialHomomesic_iff`,
  `Combinatorics.monomial_one_eq_prod_X`, `Combinatorics.isPolynomialHomomesic_iff_prod_X`,
  `Combinatorics.isPolynomialHomomesic_of_sum_eq`,
  `Combinatorics.isPolynomialHomomesic_of_sum_eq_prod_X`,
  `Combinatorics.IsGroupHomomesic.isPolynomialHomomesic`,
  `Combinatorics.IsPolynomialHomomesic.smul`, `Combinatorics.IsPolynomialHomomesic.mul_left`,
  `Combinatorics.isPolynomialHomomesic_comp_mulEquiv_iff`,
  `Combinatorics.isPolynomialHomomesic_comp_equiv_iff`.
* **Witnesses**: `Combinatorics.exists_isPermHomomesic_fin_three`,
  `Combinatorics.not_isPermHomomesic_fin_three`,
  `Combinatorics.exists_isPolynomialHomomesic_fin_three`,
  `Combinatorics.not_isPolynomialHomomesic_fin_three`.

## References

* James Propp and Tom Roby, *Homomesy in Products of Two Chains*, The Electronic Journal of
  Combinatorics 22(3) (2015), #P3.4, Definition 1, DOI: 10.37236/3579.
* Yuhan Jiang, *The doubly asymmetric simple exclusion process, the colored Boolean process, and
  the restricted random growth model*, arXiv:2312.09427 (2023), Section 5, Definition 5.2
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### Finite orbits and orbit averages -/

section OrbitFinset

/-- The `Finset` of elements in the finite `G`-orbit of `x : S`. -/
noncomputable def orbitFinset (G : Type*) {S : Type*} [Group G] [MulAction G S]
    (x : S) (hfin : (MulAction.orbit G x).Finite) : Finset S :=
  hfin.toFinset

/-- Definitional expansion of `orbitFinset` as `hfin.toFinset`. -/
theorem orbitFinset_def (G : Type*) {S : Type*} [Group G] [MulAction G S]
    (x : S) (hfin : (MulAction.orbit G x).Finite) :
    orbitFinset G x hfin = hfin.toFinset := rfl

/-- Membership in `orbitFinset G x hfin` is equivalent to membership in `MulAction.orbit G x`. -/
@[simp, grind =]
theorem mem_orbitFinset_iff {G S : Type*} [Group G] [MulAction G S]
    {x y : S} {hfin : (MulAction.orbit G x).Finite} :
    y ∈ orbitFinset G x hfin ↔ y ∈ MulAction.orbit G x :=
  Set.Finite.mem_toFinset hfin

/-- Every finite orbit finset is nonempty (since it contains `x`). -/
theorem orbitFinset_nonempty (G : Type*) {S : Type*} [Group G] [MulAction G S]
    (x : S) (hfin : (MulAction.orbit G x).Finite) :
    (orbitFinset G x hfin).Nonempty :=
  ⟨x, mem_orbitFinset_iff.mpr (MulAction.mem_orbit_self x)⟩

/-- Any two elements in the same `G`-orbit determine the same `orbitFinset`. -/
theorem orbitFinset_eq_of_mem {G S : Type*} [Group G] [MulAction G S] {x y : S}
    (hy : y ∈ MulAction.orbit G x) (hfiny : (MulAction.orbit G y).Finite)
    (hfinx : (MulAction.orbit G x).Finite) :
    orbitFinset G y hfiny = orbitFinset G x hfinx := by
  ext z; simp [MulAction.orbit_eq_iff.mpr hy]

/-- Shifting the basepoint by `g : G` does not change `orbitFinset`. -/
theorem orbitFinset_smul {G S : Type*} [Group G] [MulAction G S] (g : G) (x : S)
    (hfing : (MulAction.orbit G (g • x)).Finite) (hfin : (MulAction.orbit G x).Finite) :
    orbitFinset G (g • x) hfing = orbitFinset G x hfin :=
  orbitFinset_eq_of_mem (MulAction.mem_orbit x g) hfing hfin

/-- On a `Fintype` carrier `S`, `orbitFinset G x hfin` coincides with the `orbitRel` filter. -/
theorem orbitFinset_eq_orbitFilter (G : Type*) {S : Type*} [Group G] [MulAction G S]
    [Fintype S] (x : S) (hfin : (MulAction.orbit G x).Finite)
    [DecidablePred (fun y ↦ MulAction.orbitRel G S y x)] :
    orbitFinset G x hfin = Finset.univ.filter (fun y ↦ MulAction.orbitRel G S y x) := by
  ext y; simp [MulAction.orbitRel_apply]

/-- Equivariant bijections intertwining `φ : G₁ ≃* G₂` map `orbitFinset` to `orbitFinset`. -/
theorem orbitFinset_map_mulEquiv {G₁ G₂ S₁ S₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ S₁] [MulAction G₂ S₂] (φ : G₁ ≃* G₂) (e : S₁ ≃ S₂)
    (he : ∀ (g : G₁) (x : S₁), e (g • x) = φ g • e x) (x : S₁)
    (hfin₁ : (MulAction.orbit G₁ x).Finite) (hfin₂ : (MulAction.orbit G₂ (e x)).Finite) :
    orbitFinset G₂ (e x) hfin₂ = (orbitFinset G₁ x hfin₁).map e.toEmbedding := by
  ext y
  simp only [mem_orbitFinset_iff, Finset.mem_map, Equiv.coe_toEmbedding, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g₂, hy⟩ ↦ ⟨φ.symm g₂ • x, ⟨φ.symm g₂, rfl⟩, by rw [he, φ.apply_symm_apply, hy]⟩,
    fun ⟨_, ⟨g₁, rfl⟩, hy⟩ ↦ ⟨φ g₁, hy ▸ (he g₁ x).symm⟩⟩

/-- Same-group equivariant bijections send `orbitFinset` to `orbitFinset`. -/
theorem orbitFinset_map_equiv (G : Type*) {S₁ S₂ : Type*} [Group G]
    [MulAction G S₁] [MulAction G S₂] (e : S₁ ≃ S₂)
    (he : ∀ (g : G) (x : S₁), e (g • x) = g • e x) (x : S₁)
    (hfin₁ : (MulAction.orbit G x).Finite) (hfin₂ : (MulAction.orbit G (e x)).Finite) :
    orbitFinset G (e x) hfin₂ = (orbitFinset G x hfin₁).map e.toEmbedding :=
  orbitFinset_map_mulEquiv (MulEquiv.refl G) e he x hfin₁ hfin₂

end OrbitFinset

section OrbitAvg

/-- Average of `f : S → V` over the finite `G`-orbit of `x : S`, scaled in `K`.
The characteristic-zero assumption ensures that the nonempty orbit's cardinality casts to a
nonzero element of `K`. -/
noncomputable def orbitAvg (K : Type*) [Field K] [CharZero K] {G S V : Type*}
    [Group G] [MulAction G S]
    [AddCommMonoid V] [Module K V] (f : S → V) (x : S)
    (hfin : (MulAction.orbit G x).Finite) : V :=
  let n : Kˣ := Units.mk0 (hfin.toFinset.card : K)
    (Nat.cast_ne_zero.mpr (orbitFinset_nonempty G x hfin).card_pos.ne')
  ((n⁻¹ : Kˣ) : K) • ∑ y ∈ hfin.toFinset, f y

/-- Definitional formula for `orbitAvg`. -/
theorem orbitAvg_def (K : Type*) [Field K] [CharZero K] {G S V : Type*} [Group G] [MulAction G S]
    [AddCommMonoid V] [Module K V] (f : S → V) (x : S)
    (hfin : (MulAction.orbit G x).Finite) :
    orbitAvg K f x hfin = ((hfin.toFinset.card : K)⁻¹) • ∑ y ∈ hfin.toFinset, f y := rfl

/-- `orbitAvg` depends only on the `G`-orbit of `x`. -/
theorem orbitAvg_eq_of_mem (K : Type*) [Field K] [CharZero K] {G S V : Type*}
    [Group G] [MulAction G S]
    [AddCommMonoid V] [Module K V] (f : S → V) {x y : S}
    (hy : y ∈ MulAction.orbit G x) (hfiny : (MulAction.orbit G y).Finite)
    (hfinx : (MulAction.orbit G x).Finite) :
    orbitAvg K f y hfiny = orbitAvg K f x hfinx := by
  have horb := orbitFinset_eq_of_mem hy hfiny hfinx
  rw [orbitFinset_def, orbitFinset_def] at horb
  rw [orbitAvg_def, orbitAvg_def, horb]

/-- `orbitAvg` is invariant under replacing `x` by `g • x`. -/
theorem orbitAvg_smul (K : Type*) [Field K] [CharZero K] {G S V : Type*} [Group G] [MulAction G S]
    [AddCommMonoid V] [Module K V] (f : S → V) (g : G) (x : S)
    (hfing : (MulAction.orbit G (g • x)).Finite) (hfin : (MulAction.orbit G x).Finite) :
    orbitAvg K f (g • x) hfing = orbitAvg K f x hfin :=
  orbitAvg_eq_of_mem K f (MulAction.mem_orbit x g) hfing hfin

/-- Additivity of `orbitAvg` on pointwise sums `f + g`. -/
theorem orbitAvg_add (K : Type*) [Field K] [CharZero K] {G S V : Type*} [Group G] [MulAction G S]
    [AddCommMonoid V] [Module K V] (f g : S → V) (x : S)
    (hfin : (MulAction.orbit G x).Finite) :
    orbitAvg K (f + g) x hfin = orbitAvg K f x hfin + orbitAvg K g x hfin := by
  simp only [orbitAvg_def, Pi.add_apply, Finset.sum_add_distrib, smul_add]

/-- `K`-linearity of `orbitAvg` under scalar multiplication `a • f`. -/
theorem orbitAvg_const_smul (K : Type*) [Field K] [CharZero K] {G S V : Type*}
    [Group G] [MulAction G S]
    [AddCommMonoid V] [Module K V] (a : K) (f : S → V) (x : S)
    (hfin : (MulAction.orbit G x).Finite) :
    orbitAvg K (a • f) x hfin = a • orbitAvg K f x hfin := by
  simp only [orbitAvg_def, Pi.smul_apply, ← Finset.smul_sum, smul_smul, mul_comm]

/-- In characteristic zero, `orbitAvg K f x hfin = c` iff the orbit sum equals
`(hfin.toFinset.card : K) • c`. -/
theorem orbitAvg_eq_iff (K : Type*) [Field K] [CharZero K] {G S V : Type*} [Group G]
    [MulAction G S] [AddCommMonoid V] [Module K V] (f : S → V) (x : S)
    (hfin : (MulAction.orbit G x).Finite) (c : V) :
    orbitAvg K f x hfin = c ↔ ∑ y ∈ hfin.toFinset, f y = (hfin.toFinset.card : K) • c := by
  have hne : (hfin.toFinset.card : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (orbitFinset_nonempty G x hfin).card_pos.ne'
  rw [orbitAvg_def]
  exact ⟨fun h ↦ by rw [← h, smul_smul, mul_inv_cancel₀ hne, one_smul],
    fun h ↦ by rw [h, smul_smul, inv_mul_cancel₀ hne, one_smul]⟩

/-- In characteristic zero, the orbit average of a constant function `fun _ ↦ c` is `c`. -/
@[simp]
theorem orbitAvg_const (K : Type*) [Field K] [CharZero K] {G S V : Type*} [Group G]
    [MulAction G S] [AddCommMonoid V] [Module K V] (c : V) (x : S)
    (hfin : (MulAction.orbit G x).Finite) :
    orbitAvg K (fun _ ↦ c) x hfin = c := by
  rw [orbitAvg_eq_iff, Finset.sum_const, Nat.cast_smul_eq_nsmul K]

/-- On a `Fintype` carrier `S`, `orbitAvg` can be expressed using the `orbitRel` filter. -/
theorem orbitAvg_eq_orbitFilter (K : Type*) [Field K] [CharZero K] {G S V : Type*}
    [Group G] [MulAction G S]
    [AddCommMonoid V] [Module K V] [Fintype S] (f : S → V) (x : S)
    (hfin : (MulAction.orbit G x).Finite)
    [DecidablePred (fun y ↦ MulAction.orbitRel G S y x)] :
    orbitAvg K f x hfin =
      ((Finset.univ.filter (fun y ↦ MulAction.orbitRel G S y x)).card : K)⁻¹ •
        ∑ y ∈ Finset.univ.filter (fun y ↦ MulAction.orbitRel G S y x), f y := by
  have hfilt := orbitFinset_eq_orbitFilter G x hfin
  rw [orbitFinset_def] at hfilt; rw [orbitAvg_def, hfilt]

/-- Transport of `orbitAvg` along an equivariant bijection intertwining `φ : G₁ ≃* G₂`. -/
theorem orbitAvg_comp_mulEquiv (K : Type*) [Field K] [CharZero K] {G₁ G₂ S₁ S₂ V : Type*}
    [Group G₁] [Group G₂] [MulAction G₁ S₁] [MulAction G₂ S₂]
    [AddCommMonoid V] [Module K V] (φ : G₁ ≃* G₂) (e : S₁ ≃ S₂)
    (he : ∀ (g : G₁) (x : S₁), e (g • x) = φ g • e x) (f : S₂ → V) (x : S₁)
    (hfin₁ : (MulAction.orbit G₁ x).Finite) (hfin₂ : (MulAction.orbit G₂ (e x)).Finite) :
    orbitAvg K (f ∘ e) x hfin₁ = orbitAvg K f (e x) hfin₂ := by
  have hmap := orbitFinset_map_mulEquiv φ e he x hfin₁ hfin₂
  rw [orbitFinset_def, orbitFinset_def] at hmap
  rw [orbitAvg_def, orbitAvg_def, hmap, Finset.card_map, Finset.sum_map]; rfl

/-- Transport of `orbitAvg` along a same-group equivariant bijection `e : S₁ ≃ S₂`. -/
theorem orbitAvg_comp_equiv (K : Type*) [Field K] [CharZero K] (G : Type*) {S₁ S₂ V : Type*}
    [Group G] [MulAction G S₁] [MulAction G S₂] [AddCommMonoid V] [Module K V]
    (e : S₁ ≃ S₂) (he : ∀ (g : G) (x : S₁), e (g • x) = g • e x) (f : S₂ → V) (x : S₁)
    (hfin₁ : (MulAction.orbit G x).Finite) (hfin₂ : (MulAction.orbit G (e x)).Finite) :
    orbitAvg K (f ∘ e) x hfin₁ = orbitAvg K f (e x) hfin₂ :=
  orbitAvg_comp_mulEquiv K (MulEquiv.refl G) e he f x hfin₁ hfin₂

end OrbitAvg

/-! ### Group-action homomesy -/

section GroupHomomesy

/-- A statistic `f : S → V` is `c`-homomesic under `G` over `K` if every `G`-orbit is finite
and has `orbitAvg` equal to `c`. -/
def IsGroupHomomesicWith (K G : Type*) [Field K] [CharZero K] {S V : Type*} [Group G]
    [MulAction G S] [AddCommMonoid V] [Module K V] (f : S → V) (c : V) : Prop :=
  (∀ x : S, (MulAction.orbit G x).Finite) ∧
    ∀ (x : S) (hfin : (MulAction.orbit G x).Finite), orbitAvg K f x hfin = c

/-- Definitional equivalence for `IsGroupHomomesicWith`. -/
theorem isGroupHomomesicWith_def (K G : Type*) [Field K] [CharZero K] {S V : Type*} [Group G]
    [MulAction G S] [AddCommMonoid V] [Module K V] (f : S → V) (c : V) :
    IsGroupHomomesicWith K G f c ↔ (∀ x : S, (MulAction.orbit G x).Finite) ∧
      ∀ (x : S) (hfin : (MulAction.orbit G x).Finite), orbitAvg K f x hfin = c := Iff.rfl

/-- Characterization of `IsGroupHomomesicWith`. -/
@[simp, grind =]
theorem isGroupHomomesicWith_iff (K G : Type*) [Field K] [CharZero K] {S V : Type*} [Group G]
    [MulAction G S] [AddCommMonoid V] [Module K V] (f : S → V) (c : V) :
    IsGroupHomomesicWith K G f c ↔ (∀ x : S, (MulAction.orbit G x).Finite) ∧
      ∀ (x : S) (hfin : (MulAction.orbit G x).Finite), orbitAvg K f x hfin = c := Iff.rfl

/-- In characteristic zero, `fun _ ↦ c` is `c`-homomesic when all `G`-orbits are finite. -/
theorem IsGroupHomomesicWith.const (K G : Type*) [Field K] [CharZero K] {S V : Type*}
    [Group G] [MulAction G S] [AddCommMonoid V] [Module K V]
    (hfin : ∀ x : S, (MulAction.orbit G x).Finite) (c : V) :
    IsGroupHomomesicWith K G (fun _ : S ↦ c) c :=
  ⟨hfin, fun x hx ↦ orbitAvg_const K c x hx⟩

/-- Pointwise sum of `c₁`- and `c₂`-homomesic statistics is `(c₁ + c₂)`-homomesic. -/
theorem IsGroupHomomesicWith.add {K G S V : Type*} [Field K] [CharZero K] [Group G] [MulAction G S]
    [AddCommMonoid V] [Module K V] {f g : S → V} {c₁ c₂ : V}
    (hf : IsGroupHomomesicWith K G f c₁) (hg : IsGroupHomomesicWith K G g c₂) :
    IsGroupHomomesicWith K G (f + g) (c₁ + c₂) :=
  ⟨hf.1, fun x hx ↦ by rw [orbitAvg_add, hf.2 x hx, hg.2 x hx]⟩

/-- Scalar multiple `a • f` of a `c`-homomesic statistic is `(a • c)`-homomesic. -/
theorem IsGroupHomomesicWith.smul {K G S V : Type*} [Field K] [CharZero K] [Group G] [MulAction G S]
    [AddCommMonoid V] [Module K V] {f : S → V} {c : V}
    (hf : IsGroupHomomesicWith K G f c) (a : K) :
    IsGroupHomomesicWith K G (a • f) (a • c) :=
  ⟨hf.1, fun x hx ↦ by rw [orbitAvg_const_smul, hf.2 x hx]⟩

/-- A statistic `f : S → V` is group-homomesic under `G` over `K` if every `G`-orbit is finite
and there exists `c : V` equal to every orbit average of `f`. -/
def IsGroupHomomesic (K G : Type*) [Field K] [CharZero K] {S V : Type*} [Group G]
    [MulAction G S] [AddCommMonoid V] [Module K V] (f : S → V) : Prop :=
  (∀ x : S, (MulAction.orbit G x).Finite) ∧
    ∃ c : V, ∀ (x : S) (hfin : (MulAction.orbit G x).Finite), orbitAvg K f x hfin = c

/-- Definitional equivalence for `IsGroupHomomesic`. -/
theorem isGroupHomomesic_def (K G : Type*) [Field K] [CharZero K] {S V : Type*} [Group G]
    [MulAction G S] [AddCommMonoid V] [Module K V] (f : S → V) :
    IsGroupHomomesic K G f ↔ (∀ x : S, (MulAction.orbit G x).Finite) ∧
      ∃ c : V, ∀ (x : S) (hfin : (MulAction.orbit G x).Finite), orbitAvg K f x hfin = c := Iff.rfl

/-- Characterization of `IsGroupHomomesic`. -/
@[simp, grind =]
theorem isGroupHomomesic_iff (K G : Type*) [Field K] [CharZero K] {S V : Type*} [Group G]
    [MulAction G S] [AddCommMonoid V] [Module K V] (f : S → V) :
    IsGroupHomomesic K G f ↔ (∀ x : S, (MulAction.orbit G x).Finite) ∧
      ∃ c : V, ∀ (x : S) (hfin : (MulAction.orbit G x).Finite), orbitAvg K f x hfin = c := Iff.rfl

/-- `IsGroupHomomesic K G f` holds iff `f` is `c`-homomesic for some `c : V`. -/
theorem isGroupHomomesic_iff_exists (K G : Type*) [Field K] [CharZero K] {S V : Type*} [Group G]
    [MulAction G S] [AddCommMonoid V] [Module K V] (f : S → V) :
    IsGroupHomomesic K G f ↔ ∃ c : V, IsGroupHomomesicWith K G f c :=
  ⟨fun ⟨hfin, c, hc⟩ ↦ ⟨c, hfin, hc⟩, fun ⟨c, hfin, hc⟩ ↦ ⟨hfin, c, hc⟩⟩

/-- Any `c`-homomesic statistic is group-homomesic. -/
theorem IsGroupHomomesicWith.isGroupHomomesic {K G S V : Type*} [Field K] [CharZero K] [Group G]
    [MulAction G S] [AddCommMonoid V] [Module K V] {f : S → V} {c : V}
    (hf : IsGroupHomomesicWith K G f c) : IsGroupHomomesic K G f :=
  ⟨hf.1, c, hf.2⟩

/-- In characteristic zero, constant statistics are group-homomesic when all orbits are finite. -/
theorem IsGroupHomomesic.const (K G : Type*) [Field K] [CharZero K] {S V : Type*} [Group G]
    [MulAction G S] [AddCommMonoid V] [Module K V]
    (hfin : ∀ x : S, (MulAction.orbit G x).Finite) (c : V) :
    IsGroupHomomesic K G (fun _ : S ↦ c) :=
  (IsGroupHomomesicWith.const K G hfin c).isGroupHomomesic

/-- Pointwise sum of two group-homomesic statistics is group-homomesic. -/
theorem IsGroupHomomesic.add {K G S V : Type*} [Field K] [CharZero K] [Group G] [MulAction G S]
    [AddCommMonoid V] [Module K V] {f g : S → V}
    (hf : IsGroupHomomesic K G f) (hg : IsGroupHomomesic K G g) :
    IsGroupHomomesic K G (f + g) := by
  rcases hf with ⟨hfin, c₁, hc₁⟩; rcases hg with ⟨_, c₂, hc₂⟩
  exact ⟨hfin, c₁ + c₂, fun x hx ↦ by rw [orbitAvg_add, hc₁ x hx, hc₂ x hx]⟩

/-- Scalar multiple `a • f` of a group-homomesic statistic is group-homomesic. -/
theorem IsGroupHomomesic.smul {K G S V : Type*} [Field K] [CharZero K] [Group G] [MulAction G S]
    [AddCommMonoid V] [Module K V] {f : S → V} (hf : IsGroupHomomesic K G f) (a : K) :
    IsGroupHomomesic K G (a • f) := by
  rcases hf with ⟨hfin, c, hc⟩
  exact ⟨hfin, a • c, fun x hx ↦ by rw [orbitAvg_const_smul, hc x hx]⟩

/-- On a `Fintype` carrier `S` in characteristic zero, uniform orbit sums over `orbitRel` filters
yield `IsGroupHomomesic`. -/
theorem IsGroupHomomesic.of_sum_eq (K G : Type*) [Field K] [CharZero K] {S V : Type*}
    [Group G] [MulAction G S] [Fintype S] [DecidableRel (MulAction.orbitRel G S)]
    [AddCommMonoid V] [Module K V] (f : S → V) (c : V)
    (h : ∀ x : S, ∑ y ∈ Finset.univ.filter (fun y ↦ MulAction.orbitRel G S y x), f y =
      ((Finset.univ.filter (fun y ↦ MulAction.orbitRel G S y x)).card : K) • c) :
    IsGroupHomomesic K G f := by
  refine ⟨fun x ↦ Set.toFinite _, c, fun x hx ↦ ?_⟩
  rw [orbitAvg_eq_iff]
  have hfilt := orbitFinset_eq_orbitFilter G x hx
  rw [orbitFinset_def] at hfilt; rw [hfilt]; exact h x

private lemma orbit_finite_iff_of_mulEquiv {G₁ G₂ S₁ S₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ S₁] [MulAction G₂ S₂] (φ : G₁ ≃* G₂) (e : S₁ ≃ S₂)
    (he : ∀ (g : G₁) (x : S₁), e (g • x) = φ g • e x) :
    (∀ x : S₁, (MulAction.orbit G₁ x).Finite) ↔ ∀ y : S₂, (MulAction.orbit G₂ y).Finite := by
  have horb : ∀ x : S₁, e '' MulAction.orbit G₁ x = MulAction.orbit G₂ (e x) := fun x ↦ by
    ext y; simp only [Set.mem_image, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨_, ⟨g₁, rfl⟩, hy⟩ ↦ ⟨φ g₁, hy ▸ (he g₁ x).symm⟩,
      fun ⟨g₂, hy⟩ ↦ ⟨φ.symm g₂ • x, ⟨φ.symm g₂, rfl⟩, by rw [he, φ.apply_symm_apply, hy]⟩⟩
  exact ⟨fun h y ↦ by simpa [horb] using (h (e.symm y)).image e,
    fun h x ↦ Set.Finite.of_finite_image ((horb x).symm ▸ h (e x)) e.injective.injOn⟩

private lemma orbitAvg_comp_mulEquiv_symm (K : Type*) [Field K] [CharZero K] {G₁ G₂ S₁ S₂ V : Type*}
    [Group G₁] [Group G₂] [MulAction G₁ S₁] [MulAction G₂ S₂]
    [AddCommMonoid V] [Module K V] (φ : G₁ ≃* G₂) (e : S₁ ≃ S₂)
    (he : ∀ (g : G₁) (x : S₁), e (g • x) = φ g • e x) (f : S₂ → V) (y : S₂)
    (hx : (MulAction.orbit G₁ (e.symm y)).Finite) (hy : (MulAction.orbit G₂ y).Finite) :
    orbitAvg K (f ∘ e) (e.symm y) hx = orbitAvg K f y hy := by
  have hy' : (MulAction.orbit G₂ (e (e.symm y))).Finite := by simpa using hy
  have hmem : e (e.symm y) ∈ MulAction.orbit G₂ y := by
    rw [e.apply_symm_apply]; exact MulAction.mem_orbit_self y
  exact (orbitAvg_comp_mulEquiv K φ e he f (e.symm y) hx hy').trans
    (orbitAvg_eq_of_mem K f hmem hy' hy)

/-- Transport of `IsGroupHomomesicWith` along an equivariant bijection intertwining `φ`. -/
theorem isGroupHomomesicWith_comp_mulEquiv_iff (K : Type*) [Field K] [CharZero K]
    {G₁ G₂ S₁ S₂ V : Type*} [Group G₁] [Group G₂] [MulAction G₁ S₁] [MulAction G₂ S₂]
    [AddCommMonoid V] [Module K V] (φ : G₁ ≃* G₂) (e : S₁ ≃ S₂)
    (he : ∀ (g : G₁) (x : S₁), e (g • x) = φ g • e x) (f : S₂ → V) (c : V) :
    IsGroupHomomesicWith K G₁ (f ∘ e) c ↔ IsGroupHomomesicWith K G₂ f c := by
  have hfin_iff := orbit_finite_iff_of_mulEquiv φ e he
  simp only [isGroupHomomesicWith_iff]
  refine ⟨fun ⟨hfin₁, hc⟩ ↦ ⟨hfin_iff.mp hfin₁, fun y hy ↦ ?_⟩,
    fun ⟨hfin₂, hc⟩ ↦ ⟨hfin_iff.mpr hfin₂, fun x hx ↦ ?_⟩⟩
  · rw [← orbitAvg_comp_mulEquiv_symm K φ e he f y (hfin₁ (e.symm y)) hy, hc]
  · rw [orbitAvg_comp_mulEquiv K φ e he f x hx (hfin₂ (e x)), hc]

/-- Transport of `IsGroupHomomesicWith` along a same-group equivariant bijection. -/
theorem isGroupHomomesicWith_comp_equiv_iff (K G : Type*) [Field K] [CharZero K] {S₁ S₂ V : Type*}
    [Group G] [MulAction G S₁] [MulAction G S₂] [AddCommMonoid V] [Module K V]
    (e : S₁ ≃ S₂) (he : ∀ (g : G) (x : S₁), e (g • x) = g • e x) (f : S₂ → V) (c : V) :
    IsGroupHomomesicWith K G (f ∘ e) c ↔ IsGroupHomomesicWith K G f c :=
  isGroupHomomesicWith_comp_mulEquiv_iff K (MulEquiv.refl G) e he f c

/-- Transport of `IsGroupHomomesic` along an equivariant bijection intertwining `φ`. -/
theorem isGroupHomomesic_comp_mulEquiv_iff (K : Type*) [Field K] [CharZero K]
    {G₁ G₂ S₁ S₂ V : Type*} [Group G₁] [Group G₂] [MulAction G₁ S₁] [MulAction G₂ S₂]
    [AddCommMonoid V] [Module K V] (φ : G₁ ≃* G₂) (e : S₁ ≃ S₂)
    (he : ∀ (g : G₁) (x : S₁), e (g • x) = φ g • e x) (f : S₂ → V) :
    IsGroupHomomesic K G₁ (f ∘ e) ↔ IsGroupHomomesic K G₂ f := by
  simp only [isGroupHomomesic_iff_exists]
  exact exists_congr fun c ↦ isGroupHomomesicWith_comp_mulEquiv_iff K φ e he f c

/-- Transport of `IsGroupHomomesic` along a same-group equivariant bijection. -/
theorem isGroupHomomesic_comp_equiv_iff (K G : Type*) [Field K] [CharZero K] {S₁ S₂ V : Type*}
    [Group G] [MulAction G S₁] [MulAction G S₂] [AddCommMonoid V] [Module K V]
    (e : S₁ ≃ S₂) (he : ∀ (g : G) (x : S₁), e (g • x) = g • e x) (f : S₂ → V) :
    IsGroupHomomesic K G (f ∘ e) ↔ IsGroupHomomesic K G f :=
  isGroupHomomesic_comp_mulEquiv_iff K (MulEquiv.refl G) e he f

end GroupHomomesy

/-! ### Propp--Roby cyclic permutation homomesy -/

section PermHomomesy

/-- A statistic `f : S → V` is locally permutation-homomesic under `τ : Equiv.Perm S`
over `K` if it is group-homomesic under `Subgroup.zpowers τ` acting on `S`.
This realizes the characteristic-zero, finite-orbit notion of Propp--Roby (2015),
Definition 1, including their vector-valued generalization. -/
def IsPermHomomesic (K : Type*) [Field K] [CharZero K] {S V : Type*} (τ : Equiv.Perm S)
    [AddCommMonoid V] [Module K V] (f : S → V) : Prop :=
  IsGroupHomomesic K (Subgroup.zpowers τ) f

/-- Definitional bridge from `IsPermHomomesic` to `IsGroupHomomesic`. -/
theorem isPermHomomesic_def (K : Type*) [Field K] [CharZero K] {S V : Type*} (τ : Equiv.Perm S)
    [AddCommMonoid V] [Module K V] (f : S → V) :
    IsPermHomomesic K τ f ↔ IsGroupHomomesic K (Subgroup.zpowers τ) f := Iff.rfl

/-- Characterization of `IsPermHomomesic` via `Subgroup.zpowers τ`-orbits and averages. -/
@[simp, grind =]
theorem isPermHomomesic_iff (K : Type*) [Field K] [CharZero K] {S V : Type*} (τ : Equiv.Perm S)
    [AddCommMonoid V] [Module K V] (f : S → V) :
    IsPermHomomesic K τ f ↔ (∀ x : S, (MulAction.orbit (Subgroup.zpowers τ) x).Finite) ∧
      ∃ c : V, ∀ (x : S) (hfin : (MulAction.orbit (Subgroup.zpowers τ) x).Finite),
        orbitAvg K f x hfin = c := Iff.rfl

/-- Membership in `MulAction.orbit (Subgroup.zpowers τ) x` iff `∃ k : ℤ, (τ ^ k) x = y`. -/
theorem mem_orbit_zpowers_iff {S : Type*} (τ : Equiv.Perm S) {x y : S} :
    y ∈ MulAction.orbit (Subgroup.zpowers τ) x ↔ ∃ k : ℤ, (τ ^ k) x = y := by
  simp only [MulAction.mem_orbit_iff, Subgroup.exists_zpowers, Subgroup.smul_def,
    Equiv.Perm.smul_def]

/-- On a finite carrier `S`, `Subgroup.zpowers τ`-orbits are described by `ℕ`-iterates. -/
theorem mem_orbit_zpowers_iff_nat {S : Type*} [Finite S] (τ : Equiv.Perm S) {x y : S} :
    y ∈ MulAction.orbit (Subgroup.zpowers τ) x ↔ ∃ k : ℕ, (τ ^ k) x = y := by
  rw [MulAction.mem_orbit_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨⟨τ ^ k, Subgroup.npow_mem_zpowers τ k⟩, hk⟩⟩
  obtain ⟨k, hk⟩ := _root_.mem_powers_iff_mem_zpowers.mpr g.property
  dsimp only at hk
  exact ⟨k, by rw [← hg, Subgroup.smul_def, Equiv.Perm.smul_def, hk]⟩

/-- In characteristic zero, constant statistics are `τ`-homomesic when all `τ`-orbits are
finite. -/
theorem isPermHomomesic_const (K : Type*) [Field K] [CharZero K] {S V : Type*}
    (τ : Equiv.Perm S) [AddCommMonoid V] [Module K V]
    (hfin : ∀ x : S, (MulAction.orbit (Subgroup.zpowers τ) x).Finite) (c : V) :
    IsPermHomomesic K τ (fun _ : S ↦ c) :=
  IsGroupHomomesic.const K (Subgroup.zpowers τ) hfin c

/-- Pointwise sum of two `τ`-homomesic statistics is `τ`-homomesic. -/
theorem isPermHomomesic_add {K S V : Type*} [Field K] [CharZero K] {τ : Equiv.Perm S}
    [AddCommMonoid V] [Module K V] {f g : S → V}
    (hf : IsPermHomomesic K τ f) (hg : IsPermHomomesic K τ g) :
    IsPermHomomesic K τ (f + g) := IsGroupHomomesic.add hf hg

/-- Scalar multiple `a • f` of a `τ`-homomesic statistic is `τ`-homomesic. -/
theorem isPermHomomesic_smul {K S V : Type*} [Field K] [CharZero K] {τ : Equiv.Perm S}
    [AddCommMonoid V] [Module K V] {f : S → V} (hf : IsPermHomomesic K τ f) (a : K) :
    IsPermHomomesic K τ (a • f) := IsGroupHomomesic.smul hf a

/-- Conjugacy transport of `IsPermHomomesic`: if `e : S₁ ≃ S₂` satisfies `e (τ₁ x) = τ₂ (e x)` for
all `x`, then `f ∘ e` is `τ₁`-homomesic iff `f` is `τ₂`-homomesic. -/
theorem isPermHomomesic_comp_equiv_iff (K : Type*) [Field K] [CharZero K] {S₁ S₂ V : Type*}
    (τ₁ : Equiv.Perm S₁) (τ₂ : Equiv.Perm S₂) [AddCommMonoid V] [Module K V]
    (e : S₁ ≃ S₂) (he : ∀ x : S₁, e (τ₁ x) = τ₂ (e x)) (f : S₂ → V) :
    IsPermHomomesic K τ₁ (f ∘ e) ↔ IsPermHomomesic K τ₂ f := by
  have hconj : e.permCongrHom τ₁ = τ₂ := by ext y; simp [Equiv.permCongrHom_coe, he]
  have hmap : (Subgroup.zpowers τ₁).map e.permCongrHom.toMonoidHom = Subgroup.zpowers τ₂ := by
    rw [MonoidHom.map_zpowers, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, hconj]
  let φ : Subgroup.zpowers τ₁ ≃* Subgroup.zpowers τ₂ :=
    (e.permCongrHom.subgroupMap (Subgroup.zpowers τ₁)).trans (MulEquiv.subgroupCongr hmap)
  have hφ : ∀ (g : Subgroup.zpowers τ₁) (x : S₁), e (g • x) = φ g • e x := fun g x ↦ by
    change e ((g : Equiv.Perm S₁) x) = e.permCongrHom (g : Equiv.Perm S₁) (e x)
    simp [Equiv.permCongrHom_coe]
  exact isGroupHomomesic_comp_mulEquiv_iff K φ e hφ f

end PermHomomesy

/-! ### Generalized polynomial (monomial-factor) homomesy -/

section PolynomialHomomesy

/-- A polynomial-valued statistic `f : S → MvPolynomial σ K` exhibits *polynomial homomesy* under
`G` if every `G`-orbit is finite and there exists `c : MvPolynomial σ K` such that every orbit
average equals `MvPolynomial.monomial e 1 * c` for some exponent `e : σ →₀ ℕ`.
This local extension of Jiang (arXiv:2312.09427), Definition 5.2, permits arbitrary groups with
finite orbits and arbitrary variable index types, retaining the characteristic-zero assumption.
The original definition uses a finite group and finitely many variables. -/
def IsPolynomialHomomesic (G : Type*) [Group G] {S σ K : Type*} [MulAction G S]
    [Field K] [CharZero K]
    (f : S → MvPolynomial σ K) : Prop :=
  (∀ x : S, (MulAction.orbit G x).Finite) ∧
    ∃ c : MvPolynomial σ K, ∀ x : S, ∃ e : σ →₀ ℕ,
      ∀ hfin : (MulAction.orbit G x).Finite, orbitAvg K f x hfin = MvPolynomial.monomial e 1 * c

/-- Definitional equivalence for `IsPolynomialHomomesic`. -/
theorem isPolynomialHomomesic_def (G : Type*) [Group G] {S σ K : Type*} [MulAction G S]
    [Field K] [CharZero K] (f : S → MvPolynomial σ K) :
    IsPolynomialHomomesic G f ↔ (∀ x : S, (MulAction.orbit G x).Finite) ∧
      ∃ c : MvPolynomial σ K, ∀ x : S, ∃ e : σ →₀ ℕ,
        ∀ hfin : (MulAction.orbit G x).Finite,
          orbitAvg K f x hfin = MvPolynomial.monomial e 1 * c := Iff.rfl

/-- Characterization of `IsPolynomialHomomesic`. -/
@[simp, grind =]
theorem isPolynomialHomomesic_iff (G : Type*) [Group G] {S σ K : Type*} [MulAction G S]
    [Field K] [CharZero K] (f : S → MvPolynomial σ K) :
    IsPolynomialHomomesic G f ↔ (∀ x : S, (MulAction.orbit G x).Finite) ∧
      ∃ c : MvPolynomial σ K, ∀ x : S, ∃ e : σ →₀ ℕ,
        ∀ hfin : (MulAction.orbit G x).Finite,
          orbitAvg K f x hfin = MvPolynomial.monomial e 1 * c := Iff.rfl

/-- On a finite variable index type `σ`, `MvPolynomial.monomial e 1` equals
`∏ i : σ, MvPolynomial.X i ^ (e i)`. -/
theorem monomial_one_eq_prod_X {σ R : Type*} [Fintype σ] [CommSemiring R] (e : σ →₀ ℕ) :
    (MvPolynomial.monomial e 1 : MvPolynomial σ R) = ∏ i : σ, MvPolynomial.X i ^ (e i) := by
  rw [MvPolynomial.monic_monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]

/-- On a finite variable index type `σ`, `IsPolynomialHomomesic` expressed with `e : σ → ℕ` and
`∏ i : σ, MvPolynomial.X i ^ (e i)`. -/
theorem isPolynomialHomomesic_iff_prod_X (G : Type*) [Group G] {S σ K : Type*}
    [MulAction G S] [Fintype σ] [Field K] [CharZero K] (f : S → MvPolynomial σ K) :
    IsPolynomialHomomesic G f ↔ (∀ x : S, (MulAction.orbit G x).Finite) ∧
      ∃ c : MvPolynomial σ K, ∀ x : S, ∃ e : σ → ℕ, ∀ hfin : (MulAction.orbit G x).Finite,
        orbitAvg K f x hfin = (∏ i : σ, MvPolynomial.X i ^ (e i)) * c := by
  simp only [isPolynomialHomomesic_iff]
  refine and_congr_right fun _ ↦ exists_congr fun c ↦ forall_congr' fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨e, he⟩; exact ⟨e, fun hfin ↦ by rw [he hfin, monomial_one_eq_prod_X]⟩
  · rintro ⟨e, he⟩
    refine ⟨Finsupp.equivFunOnFinite.symm e, fun hfin ↦ ?_⟩
    rw [monomial_one_eq_prod_X, Finsupp.coe_equivFunOnFinite_symm]; exact he hfin

/-- Direct `[Fintype S] [CharZero K]` criterion for `IsPolynomialHomomesic` via orbit-filter
sums. -/
theorem isPolynomialHomomesic_of_sum_eq (G : Type*) [Group G] {S σ K : Type*}
    [MulAction G S] [Fintype S] [DecidableRel (MulAction.orbitRel G S)]
    [Field K] [CharZero K] (f : S → MvPolynomial σ K) (c : MvPolynomial σ K)
    (h : ∀ x : S, ∃ e : σ →₀ ℕ,
      ∑ y ∈ Finset.univ.filter (fun y ↦ MulAction.orbitRel G S y x), f y =
        ((Finset.univ.filter (fun y ↦ MulAction.orbitRel G S y x)).card : K) •
          (MvPolynomial.monomial e 1 * c)) :
    IsPolynomialHomomesic G f := by
  refine ⟨fun x ↦ Set.toFinite _, c, fun x ↦ ?_⟩
  obtain ⟨e, he⟩ := h x
  refine ⟨e, fun hfin ↦ ?_⟩
  rw [orbitAvg_eq_iff]
  have hfilt := orbitFinset_eq_orbitFilter G x hfin
  rw [orbitFinset_def] at hfilt; rw [hfilt]; exact he

/-- Finite-variable specialization of `isPolynomialHomomesic_of_sum_eq` using `e : σ → ℕ` and
`∏ i : σ, MvPolynomial.X i ^ (e i)`. -/
theorem isPolynomialHomomesic_of_sum_eq_prod_X (G : Type*) [Group G] {S σ K : Type*}
    [MulAction G S] [Fintype S] [Fintype σ] [DecidableRel (MulAction.orbitRel G S)]
    [Field K] [CharZero K] (f : S → MvPolynomial σ K) (c : MvPolynomial σ K)
    (h : ∀ x : S, ∃ e : σ → ℕ,
      ∑ y ∈ Finset.univ.filter (fun y ↦ MulAction.orbitRel G S y x), f y =
        ((Finset.univ.filter (fun y ↦ MulAction.orbitRel G S y x)).card : K) •
          ((∏ i : σ, MvPolynomial.X i ^ (e i)) * c)) :
    IsPolynomialHomomesic G f := by
  refine isPolynomialHomomesic_of_sum_eq G f c fun x ↦ ?_
  obtain ⟨e, he⟩ := h x
  refine ⟨Finsupp.equivFunOnFinite.symm e, ?_⟩
  rw [monomial_one_eq_prod_X, Finsupp.coe_equivFunOnFinite_symm]; exact he

/-- Ordinary group homomesy implies polynomial homomesy (taking the zero exponent `e = 0`). -/
theorem IsGroupHomomesic.isPolynomialHomomesic {K G S σ : Type*} [Field K] [CharZero K] [Group G]
    [MulAction G S] {f : S → MvPolynomial σ K} (hf : IsGroupHomomesic K G f) :
    IsPolynomialHomomesic G f := by
  rcases hf with ⟨hfin, c, hc⟩
  exact ⟨hfin, c, fun x ↦ ⟨0, fun hx ↦ by
    rw [hc x hx, MvPolynomial.monomial_zero', MvPolynomial.C_1, one_mul]⟩⟩

/-- Scaling by `a : K` preserves `IsPolynomialHomomesic`. -/
theorem IsPolynomialHomomesic.smul {G S σ K : Type*} [Group G] [MulAction G S]
    [Field K] [CharZero K]
    {f : S → MvPolynomial σ K} (hf : IsPolynomialHomomesic G f) (a : K) :
    IsPolynomialHomomesic G (a • f) := by
  rcases hf with ⟨hfin, c, hc⟩
  refine ⟨hfin, a • c, fun x ↦ ?_⟩
  obtain ⟨e, he⟩ := hc x
  exact ⟨e, fun hx ↦ by
    rw [orbitAvg_const_smul, he hx, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
      mul_left_comm]⟩

/-- Left multiplication by a fixed polynomial `p` preserves `IsPolynomialHomomesic`. -/
theorem IsPolynomialHomomesic.mul_left {G S σ K : Type*} [Group G] [MulAction G S]
    [Field K] [CharZero K]
    {f : S → MvPolynomial σ K} (hf : IsPolynomialHomomesic G f) (p : MvPolynomial σ K) :
    IsPolynomialHomomesic G (fun x ↦ p * f x) := by
  rcases hf with ⟨hfin, c, hc⟩
  refine ⟨hfin, p * c, fun x ↦ ?_⟩
  obtain ⟨e, he⟩ := hc x
  refine ⟨e, fun hx ↦ ?_⟩
  have hm : orbitAvg K (fun y ↦ p * f y) x hx = p * orbitAvg K f x hx := by
    rw [orbitAvg_def, orbitAvg_def, ← Finset.mul_sum, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.smul_eq_C_mul, mul_left_comm]
  rw [hm, he hx, mul_left_comm]

/-- Transport of `IsPolynomialHomomesic` along an equivariant bijection intertwining `φ`. -/
theorem isPolynomialHomomesic_comp_mulEquiv_iff {G₁ G₂ S₁ S₂ σ K : Type*}
    [Group G₁] [Group G₂] [MulAction G₁ S₁] [MulAction G₂ S₂] [Field K] [CharZero K]
    (φ : G₁ ≃* G₂) (e : S₁ ≃ S₂)
    (he : ∀ (g : G₁) (x : S₁), e (g • x) = φ g • e x) (f : S₂ → MvPolynomial σ K) :
    IsPolynomialHomomesic G₁ (f ∘ e) ↔ IsPolynomialHomomesic G₂ f := by
  have hfin_iff := orbit_finite_iff_of_mulEquiv φ e he
  simp only [isPolynomialHomomesic_iff]
  constructor
  · rintro ⟨hfin₁, c, hc⟩
    refine ⟨hfin_iff.mp hfin₁, c, fun y ↦ ?_⟩
    obtain ⟨exp, hexp⟩ := hc (e.symm y)
    exact ⟨exp, fun hy ↦ by
      rw [← orbitAvg_comp_mulEquiv_symm K φ e he f y (hfin₁ (e.symm y)) hy, hexp]⟩
  · rintro ⟨hfin₂, c, hc⟩
    refine ⟨hfin_iff.mpr hfin₂, c, fun x ↦ ?_⟩
    obtain ⟨exp, hexp⟩ := hc (e x)
    exact ⟨exp, fun hx ↦ by rw [orbitAvg_comp_mulEquiv K φ e he f x hx (hfin₂ (e x)), hexp]⟩

/-- Transport of `IsPolynomialHomomesic` along a same-group equivariant bijection. -/
theorem isPolynomialHomomesic_comp_equiv_iff (G : Type*) [Group G] {S₁ S₂ σ K : Type*}
    [MulAction G S₁] [MulAction G S₂] [Field K] [CharZero K] (e : S₁ ≃ S₂)
    (he : ∀ (g : G) (x : S₁), e (g • x) = g • e x) (f : S₂ → MvPolynomial σ K) :
    IsPolynomialHomomesic G (f ∘ e) ↔ IsPolynomialHomomesic G f :=
  isPolynomialHomomesic_comp_mulEquiv_iff (MulEquiv.refl G) e he f

end PolynomialHomomesy

/-! ### Non-vacuity and separation witnesses on `Fin 3` -/

section Witnesses

private lemma orbit_swap01_zero :
    MulAction.orbit (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) 0 = ({0, 1} : Set (Fin 3)) := by
  ext y; rw [mem_orbit_zpowers_iff_nat]
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ih
      rw [pow_succ', Equiv.Perm.mul_apply]; rcases ih with h | h <;> simp [h]
  · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, by simp⟩]

private lemma orbit_swap01_two :
    MulAction.orbit (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) 2 = ({2} : Set (Fin 3)) := by
  ext y; rw [mem_orbit_zpowers_iff_nat]
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Set.mem_singleton_iff] at ih
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact Set.mem_singleton 2
  · intro hy; exact ⟨0, hy.symm⟩

private lemma orbitAvg_swap01_zero {V : Type*} [AddCommMonoid V] [Module ℚ V] (f : Fin 3 → V)
    (hfin : (MulAction.orbit (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) 0).Finite) :
    orbitAvg ℚ f 0 hfin = (2⁻¹ : ℚ) • (f 0 + f 1) := by
  have hs : hfin.toFinset = ({0, 1} : Finset (Fin 3)) := by
    ext y; rw [Set.Finite.mem_toFinset, orbit_swap01_zero]; simp
  rw [orbitAvg_def, hs, Finset.sum_pair (by decide), Finset.card_pair (by decide)]; norm_num

private lemma orbitAvg_swap01_one {V : Type*} [AddCommMonoid V] [Module ℚ V] (f : Fin 3 → V)
    (hfin : (MulAction.orbit (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) 1).Finite) :
    orbitAvg ℚ f 1 hfin = (2⁻¹ : ℚ) • (f 0 + f 1) := by
  have h0 : (MulAction.orbit (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) (0 : Fin 3)).Finite :=
    Set.toFinite _
  have hmem : (1 : Fin 3) ∈
      MulAction.orbit (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) (0 : Fin 3) := by
    rw [orbit_swap01_zero]; simp
  rw [orbitAvg_eq_of_mem ℚ f hmem hfin h0, orbitAvg_swap01_zero f h0]

private lemma orbitAvg_swap01_two {V : Type*} [AddCommMonoid V] [Module ℚ V] (f : Fin 3 → V)
    (hfin : (MulAction.orbit (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) 2).Finite) :
    orbitAvg ℚ f 2 hfin = f 2 := by
  have hs : hfin.toFinset = ({2} : Finset (Fin 3)) := by
    ext y; rw [Set.Finite.mem_toFinset, orbit_swap01_two]; simp
  rw [orbitAvg_def, hs, Finset.sum_singleton, Finset.card_singleton]; simp

/-- Non-vacuity witness on `Fin 3`: `Equiv.swap 0 1 ≠ 1` and the non-constant statistic
`![0, 2, 1]` are `ℚ`-homomesic (every orbit average equals `1`). -/
theorem exists_isPermHomomesic_fin_three :
    ∃ (τ : Equiv.Perm (Fin 3)) (f : Fin 3 → ℚ),
      τ ≠ 1 ∧ (∃ x y : Fin 3, f x ≠ f y) ∧ IsPermHomomesic ℚ τ f := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let f : Fin 3 → ℚ := ![0, 2, 1]
  refine ⟨τ, f, ?_, ⟨0, 1, by decide⟩, fun x ↦ Set.toFinite _, 1, fun x hx ↦ ?_⟩
  · intro h; have h0 : τ 0 = (1 : Equiv.Perm (Fin 3)) 0 := congrFun (congrArg DFunLike.coe h) 0
    simp [τ] at h0
  · fin_cases x <;> dsimp at hx ⊢
    · rw [orbitAvg_swap01_zero f hx]; norm_num [f]
    · rw [orbitAvg_swap01_one f hx]; norm_num [f]
    · rw [orbitAvg_swap01_two f hx]; norm_num [f]

/-- Non-tautology witness on `Fin 3`: `![0, 0, 1]` is not homomesic under `Equiv.swap 0 1`. -/
theorem not_isPermHomomesic_fin_three :
    ¬ IsPermHomomesic ℚ (Equiv.swap (0 : Fin 3) 1) (![0, 0, 1] : Fin 3 → ℚ) := by
  rintro ⟨hfin, c, hc⟩
  have h0 := hc 0 (hfin 0); have h2 := hc 2 (hfin 2)
  rw [orbitAvg_swap01_zero _ (hfin 0)] at h0; rw [orbitAvg_swap01_two _ (hfin 2)] at h2
  norm_num at h0 h2; linarith

/-- Non-vacuity and separation witness on `Fin 3`: over `MvPolynomial (Fin 2) ℚ`, the statistic
`![2 * X 0 ^ 2, 2 * X 0 * X 1, X 1 * (X 0 + X 1)]` is polynomial-homomesic under
`Subgroup.zpowers (Equiv.swap 0 1)` (with `c = X 0 + X 1` and exponents `(1, 0)` and `(0, 1)`),
yet is not group-homomesic. -/
theorem exists_isPolynomialHomomesic_fin_three :
    ∃ f : Fin 3 → MvPolynomial (Fin 2) ℚ,
      IsPolynomialHomomesic (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) f ∧
        ¬ IsGroupHomomesic ℚ (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) f := by
  let x₀ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  let f : Fin 3 → MvPolynomial (Fin 2) ℚ := ![2 * x₀ ^ 2, 2 * x₀ * x₁, x₁ * (x₀ + x₁)]
  refine ⟨f, ⟨fun x ↦ Set.toFinite _, x₀ + x₁, fun x ↦ ?_⟩, ?_⟩
  · have hsum : f 0 + f 1 = ((2 : ℕ) : ℚ) • (x₀ * (x₀ + x₁)) := by
      rw [Nat.cast_smul_eq_nsmul ℚ, two_smul]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    fin_cases x
    · refine ⟨Finsupp.single 0 1, fun hfin ↦ ?_⟩; dsimp at hfin ⊢
      rw [orbitAvg_swap01_zero f hfin, hsum, smul_smul,
        show (2⁻¹ : ℚ) * ((2 : ℕ) : ℚ) = 1 by norm_num, one_smul,
        MvPolynomial.X_pow_eq_monomial.symm, pow_one]
    · refine ⟨Finsupp.single 0 1, fun hfin ↦ ?_⟩; dsimp at hfin ⊢
      rw [orbitAvg_swap01_one f hfin, hsum, smul_smul,
        show (2⁻¹ : ℚ) * ((2 : ℕ) : ℚ) = 1 by norm_num, one_smul,
        MvPolynomial.X_pow_eq_monomial.symm, pow_one]
    · refine ⟨Finsupp.single 1 1, fun hfin ↦ ?_⟩; dsimp at hfin ⊢
      rw [orbitAvg_swap01_two f hfin, MvPolynomial.X_pow_eq_monomial.symm, pow_one]; rfl
  · rintro ⟨hfin, c, hc⟩
    have havg0 := orbitAvg_swap01_zero f (hfin 0); have havg2 := orbitAvg_swap01_two f (hfin 2)
    rw [hc 0 (hfin 0)] at havg0; rw [hc 2 (hfin 2)] at havg2
    have heq : (2⁻¹ : ℚ) • (f 0 + f 1) = f 2 := havg0.symm.trans havg2
    have heval := congrArg (MvPolynomial.eval ![1, 2]) heq
    simp only [f, x₀, x₁, MvPolynomial.smul_eq_C_mul, map_mul, map_add, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at heval
    norm_num at heval

/-- Non-tautology witness on `Fin 3`: over `MvPolynomial (Fin 2) ℚ`, the statistic
`![X 0 + 1, X 0 + 1, X 1 + 1]` is not polynomial-homomesic under
`Subgroup.zpowers (Equiv.swap 0 1)`. -/
theorem not_isPolynomialHomomesic_fin_three :
    ¬ IsPolynomialHomomesic (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
      (![MvPolynomial.X 0 + 1, MvPolynomial.X 0 + 1, MvPolynomial.X 1 + 1] :
        Fin 3 → MvPolynomial (Fin 2) ℚ) := by
  rintro ⟨hfin, c, hc⟩
  obtain ⟨e₀, he₀⟩ := hc 0; obtain ⟨e₂, he₂⟩ := hc 2
  have h0_eq := he₀ (hfin 0); have h2_eq := he₂ (hfin 2)
  rw [orbitAvg_swap01_zero _ (hfin 0)] at h0_eq; rw [orbitAvg_swap01_two _ (hfin 2)] at h2_eq
  rw [monomial_one_eq_prod_X, Fin.prod_univ_two] at h0_eq h2_eq
  have ev0 := congrArg (MvPolynomial.eval ![(-1 : ℚ), 1]) h0_eq
  have ev2 := congrArg (MvPolynomial.eval ![(-1 : ℚ), 1]) h2_eq
  simp only [MvPolynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_one,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_pow, mul_one] at ev0 ev2
  have hc_zero : MvPolynomial.eval ![(-1 : ℚ), 1] c = 0 := by
    have hzero : (-1 : ℚ) ^ e₀ 0 * MvPolynomial.eval ![(-1 : ℚ), 1] c = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hpow | hcz
    · exact False.elim (pow_ne_zero (e₀ 0) (by norm_num) hpow)
    · exact hcz
  rw [hc_zero, mul_zero] at ev2; norm_num at ev2

end Witnesses

end Combinatorics
