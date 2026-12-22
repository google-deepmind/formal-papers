module

public import PaperLib.Combinatorics.Digraph.AntiAut
public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Algebra.Order.Group.End

import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Index.Two

/-!
# Extended Automorphism Group of Directed Graphs

This module develops the extended automorphism group `Digraph.ExtendedAut D` of a directed graph
`D : Digraph V` (permitting self-loops unless excluded explicitly), consisting of all vertex
bijections `V ≃ V` that either preserve every arc (`D.Iso D`) or reverse every arc (`D.AntiAut`):

1. **Extended automorphisms, group structure, and faithful vertex action**:
   `Digraph.ExtendedAut` with `EquivLike`, `Group`, `MulAction`, and `FaithfulSMul` instances,
   evaluation and inversion `@[simp]` API, and the injective permutation representation
   `Digraph.ExtendedAut.toPermHom`.
2. **Automorphism subgroup of index dividing two**:
   conversions `ofIso`, `ofAntiAut`, `toIso`, and `toAntiAut`; the canonical normal subgroup
   `Digraph.ExtendedAut.autSubgroup D` identified multiplicatively with `D.Iso D` via
   `isoMulEquivAutSubgroup`; arc-reversal and coset-product laws for elements outside
   `autSubgroup D`; index bounds `autSubgroup_index_dvd_two` and `autSubgroup_index_le_two`; and
   orbit equivariance `orbit_autSubgroup_smul`.
3. **Vertex-transitivity for odd finite order and triviality criterion**:
   any finite digraph of odd vertex cardinality on which `ExtendedAut D` acts pretransitively is
   vertex-transitive (`Digraph.isVertexTransitive_of_extendedAut_isPretransitive_of_odd`); and for
   non-symmetric digraphs, triviality of `ExtendedAut D` is equivalent to simultaneous triviality
   of `D.Iso D` and emptiness of `D.AntiAut` (`Digraph.subsingleton_extendedAut_iff`).
4. **Concrete finite witnesses on `Fin 3` and `Fin 4`**:
   `Digraph.exists_extendedAut_notMem_autSubgroup_cycTournamentFinThree` (exhibiting an extended
   automorphism outside the automorphism subgroup) and
   `Digraph.exists_fin_four_subsingleton_extendedAut` (an asymmetric, non-symmetric 4-vertex
   digraph with trivial extended automorphism group).

## Main declarations

- `Digraph.ExtendedAut`, `Digraph.ExtendedAut.instEquivLike`, `Digraph.ExtendedAut.instGroup`,
  `Digraph.ExtendedAut.instMulAction`, `Digraph.ExtendedAut.instFaithfulSMul`,
  `Digraph.ExtendedAut.toPermHom`, `Digraph.ExtendedAut.toPermHom_injective`
- `Digraph.ExtendedAut.ofIso`, `Digraph.ExtendedAut.ofAntiAut`, `Digraph.ExtendedAut.toIso`,
  `Digraph.ExtendedAut.toAntiAut`, `Digraph.ExtendedAut.autSubgroup`,
  `Digraph.ExtendedAut.mem_autSubgroup_iff`, `Digraph.ExtendedAut.isoMulEquivAutSubgroup`,
  `Digraph.ExtendedAut.map_adj_iff_rev_of_notMem`, `Digraph.ExtendedAut.instNormalAutSubgroup`,
  `Digraph.ExtendedAut.inv_mul_mem_autSubgroup_of_notMem`,
  `Digraph.ExtendedAut.mul_inv_mem_autSubgroup_of_notMem`,
  `Digraph.ExtendedAut.mul_mem_autSubgroup_iff`, `Digraph.ExtendedAut.autSubgroup_index_dvd_two`,
  `Digraph.ExtendedAut.autSubgroup_index_le_two`, `Digraph.ExtendedAut.orbit_autSubgroup_smul`
- `Digraph.isVertexTransitive_of_extendedAut_isPretransitive_of_odd`,
  `Digraph.subsingleton_extendedAut_iff`
- `Digraph.exists_extendedAut_notMem_autSubgroup_cycTournamentFinThree`,
  `Digraph.exists_fin_four_subsingleton_extendedAut`

## References

* Štefan Gyürki, *An infinite family of intransitive directed strongly regular graphs with rank
  6 Weisfeiler--Leman closure*, arXiv:2609.25282 (2026) (source licensed under CC BY 4.0).
-/

public section

open Function
open scoped Pointwise

namespace Digraph

/-! ### Section 1: Extended Automorphisms, Group Structure, and Vertex Action -/

/-- An extended automorphism of a digraph `D` is a vertex bijection `V ≃ V` that either preserves
every directed arc (`Iso`) or reverses every directed arc (`AntiAut`). -/
@[ext]
structure ExtendedAut {V : Type*} (D : Digraph V) where
  /-- The underlying bijection on vertices. -/
  toEquiv : V ≃ V
  /-- Every extended automorphism either preserves adjacency or reverses adjacency. -/
  isIsoOrAntiAut :
    (∀ x y : V, D.Adj (toEquiv x) (toEquiv y) ↔ D.Adj x y) ∨
      (∀ x y : V, D.Adj (toEquiv x) (toEquiv y) ↔ D.Adj y x)

namespace ExtendedAut

section GroupAndAction
variable {V : Type*} {D : Digraph V}

/-- Coercion of an extended automorphism to a vertex bijection via `EquivLike`. -/
instance instEquivLike : EquivLike (ExtendedAut D) V V where
  coe g := g.toEquiv
  inv g := g.toEquiv.symm
  left_inv g := g.toEquiv.left_inv
  right_inv g := g.toEquiv.right_inv
  coe_injective' g h h₁ _ := by
    cases g
    cases h
    congr
    exact DFunLike.coe_injective h₁

/-- The underlying vertex bijection coerces identically to `g`. -/
@[simp]
theorem coe_toEquiv (g : ExtendedAut D) : ⇑g.toEquiv = g := rfl

/-- Group structure on `ExtendedAut D` under composition `(g * h) v = g (h v)`. -/
instance instGroup : Group (ExtendedAut D) where
  one :=
    { toEquiv := 1
      isIsoOrAntiAut := Or.inl fun _ _ ↦ Iff.rfl }
  mul g h :=
    { toEquiv := g.toEquiv * h.toEquiv
      isIsoOrAntiAut := by
        rcases g.isIsoOrAntiAut with hg | hg <;> rcases h.isIsoOrAntiAut with hh | hh
        · exact Or.inl fun x y ↦ (hg (h x) (h y)).trans (hh x y)
        · exact Or.inr fun x y ↦ (hg (h x) (h y)).trans (hh x y)
        · exact Or.inr fun x y ↦ (hg (h x) (h y)).trans (hh y x)
        · exact Or.inl fun x y ↦ (hg (h x) (h y)).trans (hh y x) }
  inv g :=
    { toEquiv := g.toEquiv⁻¹
      isIsoOrAntiAut := by
        rcases g.isIsoOrAntiAut with hg | hg
        · refine Or.inl fun x y ↦ ?_
          have hxy := (hg (g.toEquiv.symm x) (g.toEquiv.symm y)).symm
          rwa [g.toEquiv.apply_symm_apply, g.toEquiv.apply_symm_apply] at hxy
        · refine Or.inr fun x y ↦ ?_
          have hxy := (hg (g.toEquiv.symm y) (g.toEquiv.symm x)).symm
          rwa [g.toEquiv.apply_symm_apply, g.toEquiv.apply_symm_apply] at hxy }
  mul_assoc _ _ _ := by ext v; rfl
  one_mul _ := by ext v; rfl
  mul_one _ := by ext v; rfl
  inv_mul_cancel g := by ext v; exact g.toEquiv.symm_apply_apply v

/-- The identity extended automorphism acts via the identity permutation. -/
@[simp]
theorem toEquiv_one : (1 : ExtendedAut D).toEquiv = 1 := rfl

/-- Multiplication in `ExtendedAut D` multiplies the underlying permutations. -/
@[simp]
theorem toEquiv_mul (g h : ExtendedAut D) :
    (g * h).toEquiv = g.toEquiv * h.toEquiv := rfl

/-- Inversion in `ExtendedAut D` inverts the underlying permutation. -/
@[simp]
theorem toEquiv_inv (g : ExtendedAut D) : g⁻¹.toEquiv = g.toEquiv⁻¹ := rfl

/-- The identity extended automorphism fixes every vertex. -/
@[simp]
theorem one_apply (v : V) : (1 : ExtendedAut D) v = v := rfl

/-- Product evaluation law `(g * h) v = g (h v)`. -/
@[simp]
theorem mul_apply (g h : ExtendedAut D) (v : V) : (g * h) v = g (h v) := rfl

/-- Left inverse evaluation law `g⁻¹ (g v) = v`. -/
@[simp]
theorem inv_apply_self (g : ExtendedAut D) (v : V) : g⁻¹ (g v) = v :=
  g.toEquiv.symm_apply_apply v

/-- Right inverse evaluation law `g (g⁻¹ v) = v`. -/
@[simp]
theorem apply_inv_self (g : ExtendedAut D) (v : V) : g (g⁻¹ v) = v :=
  g.toEquiv.apply_symm_apply v

/-- Left action of `ExtendedAut D` on vertices `V` via `g • v = g v`. -/
instance instMulAction : MulAction (ExtendedAut D) V where
  smul g v := g v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Scalar action of an extended automorphism agrees with function application. -/
@[simp]
theorem smul_def (g : ExtendedAut D) (v : V) : g • v = g v := rfl

/-- `ExtendedAut D` acts faithfully on the vertex set `V`. -/
instance instFaithfulSMul : FaithfulSMul (ExtendedAut D) V where
  eq_of_smul_eq_smul h := ExtendedAut.ext (Equiv.ext h)

/-- Canonical group homomorphism embedding `ExtendedAut D` into `Equiv.Perm V`. -/
@[expose]
def toPermHom (D : Digraph V) : ExtendedAut D →* Equiv.Perm V where
  toFun g := g.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `toPermHom D` maps an extended automorphism to its underlying permutation. -/
@[simp]
theorem toPermHom_apply (D : Digraph V) (g : ExtendedAut D) :
    toPermHom D g = g.toEquiv := rfl

/-- The permutation representation `toPermHom D` is injective. -/
theorem toPermHom_injective (D : Digraph V) : Injective (toPermHom D) :=
  fun _ _ h ↦ ExtendedAut.ext h

end GroupAndAction

/-! ### Section 2: Automorphism Subgroup, Conversions, and Index-Two Structure -/

section SubgroupStructure
variable {V : Type*} {D : Digraph V}

/-- Embed a digraph automorphism `φ : D.Iso D` into `ExtendedAut D`. -/
@[expose]
def ofIso (φ : D.Iso D) : ExtendedAut D where
  toEquiv := φ.toEquiv
  isIsoOrAntiAut := Or.inl fun _ _ ↦ φ.map_rel_iff

/-- Evaluation of `ofIso φ` agrees with `φ`. -/
@[simp]
theorem ofIso_apply (φ : D.Iso D) (v : V) : ofIso φ v = φ v := rfl

/-- Embed a digraph anti-automorphism `f : D.AntiAut` into `ExtendedAut D`. -/
@[expose]
def ofAntiAut (f : D.AntiAut) : ExtendedAut D where
  toEquiv := f.toEquiv
  isIsoOrAntiAut := Or.inr fun _ _ ↦ f.map_rel_iff

/-- Evaluation of `ofAntiAut f` agrees with `f`. -/
@[simp]
theorem ofAntiAut_apply (f : D.AntiAut) (v : V) : ofAntiAut f v = f v := rfl

/-- Extract a digraph automorphism `D.Iso D` from an arc-preserving extended automorphism. -/
@[expose]
def toIso (g : ExtendedAut D) (hg : ∀ x y : V, D.Adj (g x) (g y) ↔ D.Adj x y) :
    D.Iso D where
  toEquiv := g.toEquiv
  map_rel_iff' := hg _ _

/-- Evaluation of `g.toIso hg` agrees with `g`. -/
@[simp]
theorem toIso_apply (g : ExtendedAut D)
    (hg : ∀ x y : V, D.Adj (g x) (g y) ↔ D.Adj x y) (v : V) :
    g.toIso hg v = g v := rfl

/-- Extract a digraph anti-automorphism `D.AntiAut` from an arc-reversing extended
automorphism. -/
@[expose]
def toAntiAut (g : ExtendedAut D) (hg : ∀ x y : V, D.Adj (g x) (g y) ↔ D.Adj y x) :
    D.AntiAut where
  toEquiv := g.toEquiv
  map_rel_iff' := hg _ _

/-- Evaluation of `g.toAntiAut hg` agrees with `g`. -/
@[simp]
theorem toAntiAut_apply (g : ExtendedAut D)
    (hg : ∀ x y : V, D.Adj (g x) (g y) ↔ D.Adj y x) (v : V) :
    g.toAntiAut hg v = g v := rfl

/-- The subgroup of `ExtendedAut D` consisting of arc-preserving automorphisms of `D`. -/
@[expose]
def autSubgroup (D : Digraph V) : Subgroup (ExtendedAut D) where
  carrier := {g | ∀ x y : V, D.Adj (g x) (g y) ↔ D.Adj x y}
  one_mem' _ _ := Iff.rfl
  mul_mem' {g h} hg hh x y := (hg (h x) (h y)).trans (hh x y)
  inv_mem' {g} hg x y := by
    have hxy := (hg (g⁻¹ x) (g⁻¹ y)).symm
    rwa [apply_inv_self, apply_inv_self] at hxy

/-- Membership characterization for `ExtendedAut.autSubgroup`. -/
@[simp]
theorem mem_autSubgroup_iff {g : ExtendedAut D} :
    g ∈ autSubgroup D ↔ ∀ x y : V, D.Adj (g x) (g y) ↔ D.Adj x y := .rfl

/-- Multiplicative isomorphism identifying `D.Iso D` with `ExtendedAut.autSubgroup D`. -/
@[expose]
def isoMulEquivAutSubgroup (D : Digraph V) : D.Iso D ≃* autSubgroup D where
  toFun φ := ⟨ofIso φ, fun _ _ ↦ φ.map_rel_iff⟩
  invFun g := g.val.toIso (mem_autSubgroup_iff.mp g.property)
  left_inv _ := RelIso.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (ExtendedAut.ext (Equiv.ext fun _ ↦ rfl))
  map_mul' _ _ := Subtype.ext (ExtendedAut.ext (Equiv.ext fun _ ↦ rfl))

/-- Evaluation of `isoMulEquivAutSubgroup D φ` on vertices agrees with `φ`. -/
@[simp]
theorem coe_isoMulEquivAutSubgroup_apply (φ : D.Iso D) (v : V) :
    (isoMulEquivAutSubgroup D φ : ExtendedAut D) v = φ v := rfl

/-- Evaluation of `(isoMulEquivAutSubgroup D).symm g` on vertices agrees with `g`. -/
@[simp]
theorem isoMulEquivAutSubgroup_symm_apply (g : autSubgroup D) (v : V) :
    (isoMulEquivAutSubgroup D).symm g v = g.val v := rfl

/-- Every extended automorphism outside `autSubgroup D` reverses every directed arc of `D`. -/
theorem map_adj_iff_rev_of_notMem {g : ExtendedAut D} (hg : g ∉ autSubgroup D) (x y : V) :
    D.Adj (g x) (g y) ↔ D.Adj y x :=
  g.isIsoOrAntiAut.resolve_left (mem_autSubgroup_iff.not.mp hg) x y

/-- The automorphism subgroup `autSubgroup D` is normal in `ExtendedAut D`. -/
instance instNormalAutSubgroup (D : Digraph V) : (autSubgroup D).Normal where
  conj_mem h hh g := by
    rw [mem_autSubgroup_iff] at hh ⊢
    intro x y
    by_cases hg : g ∈ autSubgroup D
    · have hg' := mem_autSubgroup_iff.mp hg
      have hginv := mem_autSubgroup_iff.mp ((autSubgroup D).inv_mem hg)
      simp only [mul_apply, hg', hh, hginv]
    · have hginv : g⁻¹ ∉ autSubgroup D := fun h' ↦
        hg (inv_inv g ▸ (autSubgroup D).inv_mem h')
      simp only [mul_apply, map_adj_iff_rev_of_notMem hg, hh, map_adj_iff_rev_of_notMem hginv]

/-- The product `g⁻¹ * h` of two extended automorphisms outside `autSubgroup D` lies in
`autSubgroup D`. -/
theorem inv_mul_mem_autSubgroup_of_notMem {g h : ExtendedAut D}
    (hg : g ∉ autSubgroup D) (hh : h ∉ autSubgroup D) :
    g⁻¹ * h ∈ autSubgroup D := by
  have hginv : g⁻¹ ∉ autSubgroup D := fun h' ↦
    hg (inv_inv g ▸ (autSubgroup D).inv_mem h')
  rw [mem_autSubgroup_iff]
  intro x y
  simp only [mul_apply, map_adj_iff_rev_of_notMem hginv, map_adj_iff_rev_of_notMem hh]

/-- The product `g * h⁻¹` of two extended automorphisms outside `autSubgroup D` lies in
`autSubgroup D`. -/
theorem mul_inv_mem_autSubgroup_of_notMem {g h : ExtendedAut D}
    (hg : g ∉ autSubgroup D) (hh : h ∉ autSubgroup D) :
    g * h⁻¹ ∈ autSubgroup D := by
  have hhinv : h⁻¹ ∉ autSubgroup D := fun h' ↦
    hh (inv_inv h ▸ (autSubgroup D).inv_mem h')
  rw [mem_autSubgroup_iff]
  intro x y
  simp only [mul_apply, map_adj_iff_rev_of_notMem hg, map_adj_iff_rev_of_notMem hhinv]

private lemma mul_mem_autSubgroup_of_notMem {g h : ExtendedAut D}
    (hg : g ∉ autSubgroup D) (hh : h ∉ autSubgroup D) :
    g * h ∈ autSubgroup D := by
  rw [mem_autSubgroup_iff]
  intro x y
  simp only [mul_apply, map_adj_iff_rev_of_notMem hg, map_adj_iff_rev_of_notMem hh]

/-- A product `g * h` lies in `autSubgroup D` if and only if `g` and `h` lie in the same
coset of `autSubgroup D`. -/
theorem mul_mem_autSubgroup_iff {g h : ExtendedAut D} :
    g * h ∈ autSubgroup D ↔ (g ∈ autSubgroup D ↔ h ∈ autSubgroup D) := by
  by_cases hg : g ∈ autSubgroup D <;> by_cases hh : h ∈ autSubgroup D
  · exact iff_of_true ((autSubgroup D).mul_mem hg hh) (iff_of_true hg hh)
  · refine iff_of_false (fun hgh ↦ hh ?_) (fun heq ↦ hh (heq.mp hg))
    exact inv_mul_cancel_left g h ▸ (autSubgroup D).mul_mem ((autSubgroup D).inv_mem hg) hgh
  · refine iff_of_false (fun hgh ↦ hg ?_) (fun heq ↦ hg (heq.mpr hh))
    exact mul_inv_cancel_right g h ▸ (autSubgroup D).mul_mem hgh ((autSubgroup D).inv_mem hh)
  · exact iff_of_true (mul_mem_autSubgroup_of_notMem hg hh) (iff_of_false hg hh)

/-- The automorphism subgroup `autSubgroup D` has index dividing `2` in `ExtendedAut D`. -/
theorem autSubgroup_index_dvd_two (D : Digraph V) : (autSubgroup D).index ∣ 2 :=
  Subgroup.index_dvd_two_of_mul_mem fun _ _ ha hb ↦ mul_mem_autSubgroup_of_notMem ha hb

/-- The automorphism subgroup `autSubgroup D` has index at most `2` in `ExtendedAut D`. -/
theorem autSubgroup_index_le_two (D : Digraph V) : (autSubgroup D).index ≤ 2 :=
  Nat.le_of_dvd (by decide) (autSubgroup_index_dvd_two D)

/-- Normal-subgroup equivariance of `autSubgroup D`-orbits under `ExtendedAut D`. -/
theorem orbit_autSubgroup_smul (g : ExtendedAut D) (v : V) :
    MulAction.orbit (autSubgroup D) (g • v) = g • MulAction.orbit (autSubgroup D) v :=
  (MulAction.smul_orbit_eq_orbit_smul (autSubgroup D) v g).symm

end SubgroupStructure

end ExtendedAut

/-! ### Section 3: Vertex-Transitivity on Odd Finite Digraphs and Triviality Criterion -/

section StructuralTheorems

/-- Every finite digraph of odd vertex cardinality admitting a pretransitive `ExtendedAut D`
action is vertex-transitive under `D.Iso D`. -/
theorem isVertexTransitive_of_extendedAut_isPretransitive_of_odd {V : Type*} [Fintype V]
    {D : Digraph V} (hodd : Odd (Fintype.card V))
    (hvt : MulAction.IsPretransitive (ExtendedAut D) V) : D.IsVertexTransitive := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by rcases hodd with ⟨k, hk⟩; omega)
  obtain ⟨v₀⟩ := hne
  rw [isVertexTransitive_iff]
  by_cases hproper : ∃ s : ExtendedAut D, s ∉ ExtendedAut.autSubgroup D
  · obtain ⟨s, hs⟩ := hproper
    have hcover : ∀ u : V,
        u ∈ MulAction.orbit (ExtendedAut.autSubgroup D) v₀ ∨
          u ∈ MulAction.orbit (ExtendedAut.autSubgroup D) (s • v₀) := by
      intro u
      obtain ⟨g, rfl⟩ := hvt.exists_smul_eq v₀ u
      by_cases hg : g ∈ ExtendedAut.autSubgroup D
      · exact Or.inl ⟨⟨g, hg⟩, rfl⟩
      · refine Or.inr ⟨⟨g * s⁻¹, ExtendedAut.mul_inv_mem_autSubgroup_of_notMem hg hs⟩, ?_⟩
        change (g * s⁻¹) • (s • v₀) = g • v₀
        rw [← mul_smul, inv_mul_cancel_right]
    have hsame : MulAction.orbit (ExtendedAut.autSubgroup D) v₀ =
        MulAction.orbit (ExtendedAut.autSubgroup D) (s • v₀) := by
      rcases MulAction.orbit.eq_or_disjoint
          (G := ExtendedAut.autSubgroup D) v₀ (s • v₀) with heq | hdisj
      · exact heq
      · exfalso
        have huniv :
            MulAction.orbit (ExtendedAut.autSubgroup D) v₀ ∪
              MulAction.orbit (ExtendedAut.autSubgroup D) (s • v₀) = Set.univ :=
          Set.eq_univ_iff_forall.mpr hcover
        have hcard_eq :
            (MulAction.orbit (ExtendedAut.autSubgroup D) (s • v₀)).ncard =
              (MulAction.orbit (ExtendedAut.autSubgroup D) v₀).ncard := by
          rw [ExtendedAut.orbit_autSubgroup_smul s v₀, ← Set.image_smul]
          exact Set.ncard_image_of_injective _ (MulAction.injective s)
        have hsum :
            Fintype.card V =
              (MulAction.orbit (ExtendedAut.autSubgroup D) v₀).ncard +
                (MulAction.orbit (ExtendedAut.autSubgroup D) (s • v₀)).ncard := by
          rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ V, ← huniv,
            Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        rw [hcard_eq] at hsum
        rcases hodd with ⟨k, hk⟩
        omega
    have hall : ∀ u : V, u ∈ MulAction.orbit (ExtendedAut.autSubgroup D) v₀ := fun u ↦ by
      rcases hcover u with hu | hu
      · exact hu
      · exact hsame ▸ hu
    intro u v
    obtain ⟨⟨g₁, hg₁⟩, hg₁u⟩ := hall u
    obtain ⟨⟨g₂, hg₂⟩, hg₂v⟩ := hall v
    have hmem : g₂ * g₁⁻¹ ∈ ExtendedAut.autSubgroup D :=
      (ExtendedAut.autSubgroup D).mul_mem hg₂ ((ExtendedAut.autSubgroup D).inv_mem hg₁)
    refine ⟨ExtendedAut.toIso (g₂ * g₁⁻¹) (ExtendedAut.mem_autSubgroup_iff.mp hmem), ?_⟩
    change (g₂ * g₁⁻¹) u = v
    change g₁ • v₀ = u at hg₁u
    change g₂ • v₀ = v at hg₂v
    rw [← hg₁u, ← hg₂v]
    change (g₂ * g₁⁻¹) • (g₁ • v₀) = g₂ • v₀
    rw [← mul_smul, inv_mul_cancel_right]
  · push Not at hproper
    intro u v
    obtain ⟨g, hgu⟩ := hvt.exists_smul_eq u v
    exact ⟨ExtendedAut.toIso g (ExtendedAut.mem_autSubgroup_iff.mp (hproper g)), hgu⟩

/-- For any non-symmetric digraph `D`, `ExtendedAut D` is trivial (`Subsingleton`) if and only if
`D.Iso D` is trivial and `D` admits no anti-automorphism. -/
theorem subsingleton_extendedAut_iff {V : Type*} {D : Digraph V} (h : ¬ D.IsSymmetric) :
    Subsingleton (ExtendedAut D) ↔ Subsingleton (D.Iso D) ∧ IsEmpty D.AntiAut := by
  constructor
  · intro _
    refine ⟨⟨fun φ ψ ↦ RelIso.ext fun v ↦ ?_⟩, ⟨fun f ↦ h ?_⟩⟩
    · have heq : ExtendedAut.ofIso φ = ExtendedAut.ofIso ψ := Subsingleton.elim _ _
      exact DFunLike.congr_fun heq v
    · intro x y hxy
      have heq : ExtendedAut.ofAntiAut f = (1 : ExtendedAut D) := Subsingleton.elim _ _
      have hfix : ∀ v : V, f v = v := fun v ↦ DFunLike.congr_fun heq v
      have := (f.map_rel_iff (u := x) (v := y)).mpr hxy
      rwa [hfix x, hfix y] at this
  · rintro ⟨hiso, hempty⟩
    refine ⟨fun g₁ g₂ ↦ ?_⟩
    have h₁ : ∀ x y : V, D.Adj (g₁ x) (g₁ y) ↔ D.Adj x y :=
      g₁.isIsoOrAntiAut.resolve_right fun hrev ↦ hempty.false (g₁.toAntiAut hrev)
    have h₂ : ∀ x y : V, D.Adj (g₂ x) (g₂ y) ↔ D.Adj x y :=
      g₂.isIsoOrAntiAut.resolve_right fun hrev ↦ hempty.false (g₂.toAntiAut hrev)
    have heq : g₁.toIso h₁ = g₂.toIso h₂ := hiso.elim _ _
    ext v
    exact DFunLike.congr_fun heq v

end StructuralTheorems

/-! ### Section 4: Positive and Negative Finite Witnesses -/

section Witnesses

/-- Positive witness on `Fin 3`: `cycTournamentFinThree` admits an extended automorphism outside
`ExtendedAut.autSubgroup cycTournamentFinThree` (namely the transposition swapping `1` and `2`). -/
theorem exists_extendedAut_notMem_autSubgroup_cycTournamentFinThree :
    ∃ g : ExtendedAut cycTournamentFinThree,
      g ∉ ExtendedAut.autSubgroup cycTournamentFinThree := by
  refine ⟨⟨Equiv.swap (1 : Fin 3) 2, Or.inr fun x y ↦ ?_⟩, fun hg ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> decide
  · have h01 : cycTournamentFinThree.Adj
        (Equiv.swap (1 : Fin 3) 2 0) (Equiv.swap (1 : Fin 3) 2 1) :=
      (ExtendedAut.mem_autSubgroup_iff.mp hg 0 1).mpr (by decide)
    revert h01; decide

/-- Negative witness on `Fin 4`: the non-symmetric digraph with arcs `0 → 1`, `1 → 2`, and `0 → 3`
has trivial extended automorphism group `Subsingleton (ExtendedAut D)`. -/
theorem exists_fin_four_subsingleton_extendedAut :
    ∃ D : Digraph (Fin 4), ¬ D.IsSymmetric ∧ Subsingleton (ExtendedAut D) := by
  let D : Digraph (Fin 4) :=
    ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3)⟩
  have hnot : ¬ D.IsSymmetric := fun hs ↦ by
    have h10 : D.Adj 1 0 := hs (Or.inl ⟨rfl, rfl⟩)
    rcases h10 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  have hiso : Subsingleton (D.Iso D) := ⟨fun φ ψ ↦ by
    have hfix : ∀ χ : D.Iso D, ∀ v : Fin 4, χ v = v := fun χ ↦ by
      have h01 : D.Adj (χ 0) (χ 1) := χ.map_rel_iff.mpr (Or.inl ⟨rfl, rfl⟩)
      have h03 : D.Adj (χ 0) (χ 3) := χ.map_rel_iff.mpr (Or.inr (.inr ⟨rfl, rfl⟩))
      have hne13 : χ 1 ≠ χ 3 := χ.injective.ne (by decide)
      have hχ0 : χ 0 = 0 := by
        rcases h01 with ⟨h, _⟩ | ⟨h, h1⟩ | ⟨h, _⟩
        · exact h
        · rcases h03 with ⟨h', _⟩ | ⟨_, h3⟩ | ⟨h', _⟩
          · exact h'
          · exact (hne13 (h1.trans h3.symm)).elim
          · exact h'
        · exact h
      have h12 : D.Adj (χ 1) (χ 2) := χ.map_rel_iff.mpr (Or.inr (.inl ⟨rfl, rfl⟩))
      have hne01 : χ 1 ≠ 0 := hχ0 ▸ χ.injective.ne (by decide)
      have hχ1 : χ 1 = 1 := by
        rcases h12 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact (hne01 h).elim
        · exact h
        · exact (hne01 h).elim
      have hχ2 : χ 2 = 2 := by
        rw [hχ1] at h12
        rcases h12 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact (by decide : (1 : Fin 4) ≠ 0) h |>.elim
        · exact h
        · exact (by decide : (1 : Fin 4) ≠ 0) h |>.elim
      have hne13' : χ 3 ≠ 1 := hχ1 ▸ χ.injective.ne (by decide)
      have hχ3 : χ 3 = 3 := by
        rw [hχ0] at h03
        rcases h03 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact (hne13' h).elim
        · exact (by decide : (0 : Fin 4) ≠ 1) h |>.elim
        · exact h
      intro v
      fin_cases v <;> assumption
    exact RelIso.ext fun v ↦ (hfix φ v).trans (hfix ψ v).symm⟩
  have hempty : IsEmpty D.AntiAut := ⟨fun f ↦ by
    have huniq : ∀ {a b w : Fin 4}, D.Adj a w → D.Adj b w → a = b := fun {a b w} ha hb ↦ by
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> first | rfl | cases hb
    have h10 : D.Adj (f 1) (f 0) := f.map_rel_iff.mpr (Or.inl ⟨rfl, rfl⟩)
    have h30 : D.Adj (f 3) (f 0) := f.map_rel_iff.mpr (Or.inr (.inr ⟨rfl, rfl⟩))
    exact f.injective.ne (by decide : (1 : Fin 4) ≠ 3) (huniq h10 h30)⟩
  exact ⟨D, hnot, (subsingleton_extendedAut_iff hnot).mpr ⟨hiso, hempty⟩⟩

end Witnesses

end Digraph
