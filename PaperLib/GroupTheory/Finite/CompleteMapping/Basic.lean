module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.Coset.Transversal
import Mathlib.GroupTheory.SpecificGroups.Alternating
import TauCeti.GroupTheory.Index.Two

/-!
# Complete Mappings, Orthomorphisms, and Lifting Constructions in Groups

A *complete mapping* on a magma `(G, *)` is a bijection $\theta : G \to G$ such that
$x \mapsto x \theta(x)$ is also bijective; in a group, $\theta$ is a complete mapping if and only
if $\varphi(x) = x \theta(x)$ is an *orthomorphism* (a bijection such that
$x \mapsto x^{-1}\varphi(x)$ is bijective). On a subset $S \subseteq G$, a *complete mapping triple*
$A, B, C : I \to S$ satisfying $A(i) B(i) = C(i)$ for all $i \in I$.

This module establishes the foundational API for complete mappings, orthomorphisms, and complete
mapping triples, proves elementary existence and obstruction theorems (odd-order groups, direct
products, normalization, and the index-$2$ odd-order subgroup obstruction), and formalizes the
general lifting constructions of Wilcox and normal/exact-factorization/double-coset extensions.

## Main definitions

- `PaperLib.Group.IsCompleteMapping`, `PaperLib.Group.IsOrthomorphism`,
  `PaperLib.Group.HasCompleteMapping`: complete mappings, orthomorphisms, and existence of complete
  mappings on magmas and groups.
- `PaperLib.Group.IsCompleteMappingTriple`, `PaperLib.Group.HasCompleteMappingTriple`: complete
  mapping triples on subsets and their bridge to global complete mappings.

## Main results

- `PaperLib.Group.isCompleteMapping_iff_isOrthomorphism_mul`,
  `PaperLib.Group.IsCompleteMappingTriple.exists_isCompleteMapping_eq`,
  `PaperLib.Group.IsCompleteMapping.isCompleteMappingTriple_univ`,
  `PaperLib.Group.hasCompleteMapping_iff_hasCompleteMappingTriple_univ`: equivalence between
  complete mappings, orthomorphisms, and complete mapping triples.
- `PaperLib.MulEquiv.isCompleteMapping_conj_iff`, `PaperLib.MulEquiv.hasCompleteMapping_iff`,
  `PaperLib.MulEquiv.exists_isCompleteMapping_image_eq_iff`,
  `PaperLib.Group.HasCompleteMapping.prod`, `PaperLib.Group.IsCompleteMapping.mul_inv_one`:
  transport along isomorphisms, direct products, and normalization fixing `1` while preserving
  subgroup stabilization.
- `PaperLib.Group.isCompleteMapping_id_of_subsingleton`,
  `PaperLib.Group.isCompleteMapping_id_of_odd_card`,
  `PaperLib.Group.hasCompleteMapping_of_odd_card`,
  `PaperLib.Group.not_hasCompleteMapping_of_index_two_odd`: existence on trivial and odd-order
  finite groups and the parity obstruction for index-$2$ odd-order subgroups.
- `PaperLib.Group.exists_isCompleteMapping_image_eq_of_normal`,
  `PaperLib.Group.HasCompleteMapping.of_normal`,
  `PaperLib.Group.exists_isCompleteMapping_image_sylow_of_normal`: normal-extension lifting
  preserving subgroups and Sylow $2$-subgroups.
- `PaperLib.Group.exists_isCompleteMappingTriple_local_wilcox`,
  `PaperLib.Group.hasCompleteMapping_of_wilcox`,
  `PaperLib.Group.exists_isCompleteMapping_eqOn_of_isComplement'`,
  `PaperLib.Group.hasCompleteMappingTriple_doubleCoset`,
  `PaperLib.Group.hasCompleteMappingTriple_biUnion`,
  `PaperLib.Group.exists_isCompleteMapping_eqOn_of_partition`: local Wilcox lifting with prescribed
  representatives, Wilcox's theorem, exact-factorization extension, single double-coset lifting,
  and disjoint patching.
- `PaperLib.Group.hasCompleteMapping_multiplicative_zmod_three`,
  `PaperLib.Group.not_hasCompleteMapping_multiplicative_zmod_two`,
  `PaperLib.Group.not_hasCompleteMapping_perm_fin_three`: concrete `[Nontrivial]` positive and
  negative witnesses.

## References

- L. J. Paige, *Complete mappings of finite groups*, Pacific J. Math. 1 (1951), 111–116,
  doi:10.2140/pjm.1951.1.111.
- M. Hall and L. J. Paige, *Complete mappings of finite groups*, Pacific J. Math. 5 (1955),
  541–549, doi:10.2140/pjm.1955.5.541.
- S. Wilcox, *Reduction of the Hall–Paige conjecture to sporadic simple groups*, J. Algebra 321
  (2009), 1407–1428, doi:10.1016/j.jalgebra.2008.11.033.
- A. B. Evans, *Orthomorphism Graphs of Groups*, Lecture Notes in Mathematics 1535, Springer,
  1992, doi:10.1007/bfb0092363.
- A. B. Evans, *Orthogonal Latin Squares Based on Groups*, Developments in Mathematics 57,
  Springer, 2018, doi:10.1007/978-3-319-94430-2.
-/

public section

open scoped Pointwise

namespace PaperLib

namespace Group

/-! ### 1. Complete Mappings, Orthomorphisms, and Complete Mapping Triples -/

section Defs

variable {G : Type*} [Mul G]

/-- A map $\theta : G \to G$ on a magma is a *complete mapping* if both $\theta$ and
$x \mapsto x \theta(x)$ are bijective. -/
def IsCompleteMapping (θ : G → G) : Prop :=
  Function.Bijective θ ∧ Function.Bijective (fun x ↦ x * θ x)

/-- Definitional unfolding of `PaperLib.Group.IsCompleteMapping`. -/
theorem isCompleteMapping_def (θ : G → G) :
    IsCompleteMapping θ ↔ Function.Bijective θ ∧ Function.Bijective (fun x ↦ x * θ x) := Iff.rfl

/-- Characterization of `PaperLib.Group.IsCompleteMapping` via bijectivity of $\theta$ and
$x \mapsto x \theta(x)$. -/
@[simp, grind =]
theorem isCompleteMapping_iff {θ : G → G} :
    IsCompleteMapping θ ↔ Function.Bijective θ ∧ Function.Bijective (fun x ↦ x * θ x) := Iff.rfl

/-- A complete mapping $\theta : G \to G$ is bijective. -/
theorem IsCompleteMapping.bijective {θ : G → G} (hθ : IsCompleteMapping θ) :
    Function.Bijective θ := hθ.1

/-- For a complete mapping $\theta : G \to G$, the map $x \mapsto x \theta(x)$ is bijective. -/
theorem IsCompleteMapping.bijective_mul {θ : G → G} (hθ : IsCompleteMapping θ) :
    Function.Bijective (fun x ↦ x * θ x) := hθ.2

end Defs

/-- A magma $G$ admits a complete mapping if there exists $\theta : G \to G$ with
`PaperLib.Group.IsCompleteMapping θ`. -/
def HasCompleteMapping (G : Type*) [Mul G] : Prop :=
  ∃ θ : G → G, IsCompleteMapping θ

section Defs

variable {G : Type*} [Mul G]

/-- Definitional unfolding of `PaperLib.Group.HasCompleteMapping`. -/
theorem hasCompleteMapping_def :
    HasCompleteMapping G ↔ ∃ θ : G → G, IsCompleteMapping θ := Iff.rfl

/-- Characterization of `PaperLib.Group.HasCompleteMapping`. -/
@[grind =]
theorem hasCompleteMapping_iff :
    HasCompleteMapping G ↔ ∃ θ : G → G, IsCompleteMapping θ := Iff.rfl

/-- A triple of maps $A, B, C : I \to G$ is a *complete mapping triple* on a subset $S \subseteq G$
if $A, B, C$ each map `Set.univ` bijectively onto $S$ and satisfy $A(i) B(i) = C(i)$ for all $i$. -/
def IsCompleteMappingTriple {I : Type*} (S : Set G) (A B C : I → G) : Prop :=
  Set.BijOn A Set.univ S ∧ Set.BijOn B Set.univ S ∧ Set.BijOn C Set.univ S ∧
    ∀ i, A i * B i = C i

/-- Definitional unfolding of `PaperLib.Group.IsCompleteMappingTriple`. -/
theorem isCompleteMappingTriple_def {I : Type*} (S : Set G) (A B C : I → G) :
    IsCompleteMappingTriple S A B C ↔
      Set.BijOn A Set.univ S ∧ Set.BijOn B Set.univ S ∧ Set.BijOn C Set.univ S ∧
        ∀ i, A i * B i = C i := Iff.rfl

/-- Characterization of `PaperLib.Group.IsCompleteMappingTriple`. -/
@[grind =]
theorem isCompleteMappingTriple_iff {I : Type*} {S : Set G} {A B C : I → G} :
    IsCompleteMappingTriple S A B C ↔
      Set.BijOn A Set.univ S ∧ Set.BijOn B Set.univ S ∧ Set.BijOn C Set.univ S ∧
        ∀ i, A i * B i = C i := Iff.rfl

/-- A subset $S \subseteq G$ admits a complete mapping triple if there exist $A, B, C : S \to G$
forming a complete mapping triple on $S$ (in the same universe as $G$). -/
def HasCompleteMappingTriple (S : Set G) : Prop :=
  ∃ A B C : S → G, IsCompleteMappingTriple S A B C

/-- Definitional unfolding of `PaperLib.Group.HasCompleteMappingTriple`. -/
theorem hasCompleteMappingTriple_def (S : Set G) :
    HasCompleteMappingTriple S ↔ ∃ A B C : S → G, IsCompleteMappingTriple S A B C := Iff.rfl

/-- Any complete mapping triple on $S$ indexed by an arbitrary type $I$ yields
`PaperLib.Group.HasCompleteMappingTriple S`. -/
theorem HasCompleteMappingTriple.of_triple {I : Type*} {S : Set G} {A B C : I → G}
    (h : IsCompleteMappingTriple S A B C) : HasCompleteMappingTriple S := by
  let e : I ≃ S := Equiv.ofBijective (fun i ↦ ⟨A i, h.1.mapsTo (Set.mem_univ i)⟩)
    ⟨fun i j hij ↦ h.1.injOn (Set.mem_univ i) (Set.mem_univ j) (congrArg Subtype.val hij),
      fun ⟨s, hs⟩ ↦ let ⟨i, _, hi⟩ := h.1.surjOn hs; ⟨i, Subtype.ext hi⟩⟩
  refine ⟨A ∘ e.symm, B ∘ e.symm, C ∘ e.symm, ?_, ?_, ?_, fun s ↦ h.2.2.2 (e.symm s)⟩
  · exact h.1.comp (e.symm.bijective.bijOn_univ)
  · exact h.2.1.comp (e.symm.bijective.bijOn_univ)
  · exact h.2.2.1.comp (e.symm.bijective.bijOn_univ)

/-- A complete mapping triple on `Set.univ` induces a complete mapping $\theta : G \to G$ satisfying
$\theta(A(i)) = B(i)$ for all $i \in I$. -/
theorem IsCompleteMappingTriple.exists_isCompleteMapping_eq {I : Type*} {A B C : I → G}
    (h : IsCompleteMappingTriple (Set.univ : Set G) A B C) :
    ∃ θ : G → G, IsCompleteMapping θ ∧ ∀ i, θ (A i) = B i := by
  have hA : Function.Bijective A := Set.bijOn_univ.mp h.1
  have hB : Function.Bijective B := Set.bijOn_univ.mp h.2.1
  have hC : Function.Bijective C := Set.bijOn_univ.mp h.2.2.1
  let eA : I ≃ G := Equiv.ofBijective A hA
  refine ⟨B ∘ eA.symm, ⟨hB.comp eA.symm.bijective, ?_⟩, fun i ↦ ?_⟩
  · have hmul : (fun x ↦ x * (B ∘ eA.symm) x) = C ∘ eA.symm := by
      funext x
      have hx : A (eA.symm x) = x := eA.apply_symm_apply x
      calc x * B (eA.symm x) = A (eA.symm x) * B (eA.symm x) := by rw [hx]
        _ = C (eA.symm x) := h.2.2.2 (eA.symm x)
    rw [hmul]
    exact hC.comp eA.symm.bijective
  · change B (eA.symm (eA i)) = B i
    rw [eA.symm_apply_apply]

/-- Every complete mapping $\theta : G \to G$ yields the complete mapping triple
$(\mathrm{id}, \theta, x \mapsto x \theta(x))$ on `Set.univ`. -/
theorem IsCompleteMapping.isCompleteMappingTriple_univ {θ : G → G} (hθ : IsCompleteMapping θ) :
    IsCompleteMappingTriple (Set.univ : Set G) id θ (fun x ↦ x * θ x) :=
  ⟨Function.bijective_id.bijOn_univ, hθ.1.bijOn_univ, hθ.2.bijOn_univ, fun _ ↦ rfl⟩

/-- A magma $G$ admits a complete mapping if and only if `Set.univ` admits a complete mapping
triple. -/
theorem hasCompleteMapping_iff_hasCompleteMappingTriple_univ :
    HasCompleteMapping G ↔ HasCompleteMappingTriple (Set.univ : Set G) :=
  ⟨fun ⟨_, hθ⟩ ↦ HasCompleteMappingTriple.of_triple hθ.isCompleteMappingTriple_univ,
    fun ⟨_, _, _, h⟩ ↦ let ⟨θ, hθ, _⟩ := h.exists_isCompleteMapping_eq; ⟨θ, hθ⟩⟩

end Defs

section Orthomorphism

variable {G : Type*} [Group G]

/-- A map $\varphi : G \to G$ on a group is an *orthomorphism* if both $\varphi$ and
$x \mapsto x^{-1} \varphi(x)$ are bijective. -/
def IsOrthomorphism (φ : G → G) : Prop :=
  Function.Bijective φ ∧ Function.Bijective (fun x ↦ x⁻¹ * φ x)

/-- Definitional unfolding of `PaperLib.Group.IsOrthomorphism`. -/
theorem isOrthomorphism_def (φ : G → G) :
    IsOrthomorphism φ ↔ Function.Bijective φ ∧ Function.Bijective (fun x ↦ x⁻¹ * φ x) := Iff.rfl

/-- Characterization of `PaperLib.Group.IsOrthomorphism`. -/
@[simp, grind =]
theorem isOrthomorphism_iff {φ : G → G} :
    IsOrthomorphism φ ↔ Function.Bijective φ ∧ Function.Bijective (fun x ↦ x⁻¹ * φ x) := Iff.rfl

/-- A map $\theta : G \to G$ is a complete mapping if and only if $x \mapsto x \theta(x)$ is an
orthomorphism. -/
theorem isCompleteMapping_iff_isOrthomorphism_mul {θ : G → G} :
    IsCompleteMapping θ ↔ IsOrthomorphism (fun x ↦ x * θ x) := by
  have heq : (fun x : G ↦ x⁻¹ * (x * θ x)) = θ := funext fun x ↦ inv_mul_cancel_left x (θ x)
  rw [isCompleteMapping_iff, isOrthomorphism_iff, heq, and_comm]

end Orthomorphism

/-! ### 2. Transport, Direct Products, Normalization, and Elementary Cases -/

section TransportAndBasic

/-- Direct product of complete mappings: if $G$ and $H$ admit complete mappings, then so does
$G \times H$. -/
theorem HasCompleteMapping.prod {G H : Type*} [Mul G] [Mul H]
    (hG : HasCompleteMapping G) (hH : HasCompleteMapping H) :
    HasCompleteMapping (G × H) := by
  obtain ⟨θG, hθG⟩ := hG
  obtain ⟨θH, hθH⟩ := hH
  refine ⟨Prod.map θG θH, hθG.1.prodMap hθH.1, ?_⟩
  have heq : (fun p : G × H ↦ p * Prod.map θG θH p) =
      Prod.map (fun x ↦ x * θG x) (fun y ↦ y * θH y) := by
    funext ⟨x, y⟩; rfl
  rw [heq]
  exact hθG.2.prodMap hθH.2

/-- Normalization of a complete mapping: multiplying $\theta$ on the right by $\theta(1)^{-1}$
produces a complete mapping fixing $1$ that preserves any subgroup stabilized by $\theta$. -/
theorem IsCompleteMapping.mul_inv_one {G : Type*} [Group G] {θ : G → G}
    (hθ : IsCompleteMapping θ) :
    IsCompleteMapping (fun x ↦ θ x * (θ 1)⁻¹) ∧ (fun x ↦ θ x * (θ 1)⁻¹) 1 = 1 ∧
      ∀ H : Subgroup G, θ '' (H : Set G) = H →
        (fun x ↦ θ x * (θ 1)⁻¹) '' (H : Set G) = H := by
  let c : G := (θ 1)⁻¹
  have hbij1 : Function.Bijective (fun x ↦ θ x * c) :=
    (Equiv.mulRight c).bijective.comp hθ.1
  have hbij2 : Function.Bijective (fun x ↦ x * (θ x * c)) := by
    have heq : (fun x ↦ x * (θ x * c)) = (fun y ↦ y * c) ∘ (fun x ↦ x * θ x) :=
      funext fun x ↦ (mul_assoc x (θ x) c).symm
    rw [heq]
    exact (Equiv.mulRight c).bijective.comp hθ.2
  refine ⟨⟨hbij1, hbij2⟩, mul_inv_cancel (θ 1), fun H hH ↦ ?_⟩
  have hθ1 : θ 1 ∈ H := by
    rw [← SetLike.mem_coe, ← hH]
    exact ⟨1, H.one_mem, rfl⟩
  have hc : c ∈ H := H.inv_mem hθ1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hθx : θ x ∈ H := by
      rw [← SetLike.mem_coe, ← hH]
      exact ⟨x, hx, rfl⟩
    exact H.mul_mem hθx hc
  · intro hy
    have hyc : y * θ 1 ∈ (H : Set G) := H.mul_mem hy hθ1
    rw [← hH] at hyc
    obtain ⟨x, hx, hθx⟩ := hyc
    exact ⟨x, hx, by simp [hθx]⟩

/-- On any subsingleton magma, `id` is a complete mapping. -/
theorem isCompleteMapping_id_of_subsingleton {G : Type*} [Mul G] [Subsingleton G] :
    IsCompleteMapping (id : G → G) :=
  ⟨Function.bijective_id, Function.bijective_of_subsingleton _⟩

/-- In a finite group of odd order, `id` is a complete mapping (the squaring map $x \mapsto x^2$
is bijective). -/
theorem isCompleteMapping_id_of_odd_card {G : Type*} [Group G]
    (hodd : Odd (Nat.card G)) : IsCompleteMapping (id : G → G) := by
  refine ⟨Function.bijective_id, ?_⟩
  have hsq : (fun x : G ↦ x * id x) = (fun x : G ↦ x ^ 2) := funext fun x ↦ (sq x).symm
  rw [hsq]
  obtain ⟨k, hk⟩ := hodd
  have hpow : ∀ x : G, (x ^ 2) ^ (k + 1) = x := fun x ↦ by
    rw [← pow_mul, show 2 * (k + 1) = Nat.card G + 1 by omega, pow_succ, pow_card_eq_one', one_mul]
  exact Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ x ^ (k + 1), hpow, fun x ↦ by
    dsimp only
    rw [← pow_mul, mul_comm, pow_mul, hpow]⟩

/-- Every finite group of odd order admits a complete mapping. -/
theorem hasCompleteMapping_of_odd_card {G : Type*} [Group G]
    (hodd : Odd (Nat.card G)) : HasCompleteMapping G :=
  ⟨id, isCompleteMapping_id_of_odd_card hodd⟩

/-- Elementary parity obstruction: if a finite group $G$ possesses a subgroup $H$ of index $2$ and
odd order, then $G$ admits no complete mapping. -/
theorem not_hasCompleteMapping_of_index_two_odd {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hidx : H.index = 2) (hodd : Odd (Nat.card H)) :
    ¬ HasCompleteMapping G := by
  classical
  let _ := Fintype.ofFinite G
  rintro ⟨θ, hθ⟩
  let sgn : G →* ℤˣ := H.signIndicatorHom (hidx ▸ dvd_rfl)
  have hprod_eq : ∏ g : G, sgn (g * θ g) = ∏ g : G, sgn g :=
    Fintype.prod_bijective (fun g ↦ g * θ g) hθ.2 _ _ fun _ ↦ rfl
  have hprod_θ : ∏ g : G, sgn (θ g) = ∏ g : G, sgn g :=
    Fintype.prod_bijective θ hθ.1 _ _ fun _ ↦ rfl
  have hprod_split : ∏ g : G, sgn (g * θ g) = (∏ g : G, sgn g) * (∏ g : G, sgn g) := by
    simp_rw [map_mul, Finset.prod_mul_distrib, hprod_θ]
  have hprod_one : ∏ g : G, sgn g = 1 :=
    mul_left_cancel (a := ∏ g : G, sgn g) (by rw [← hprod_split, hprod_eq, mul_one])
  have hprod_neg : ∏ g : G, sgn g = (-1 : ℤˣ) ^ Nat.card H := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset G) (fun g ↦ g ∈ H)]
    have h1 : ∏ g ∈ Finset.univ.filter (fun g : G ↦ g ∈ H), sgn g = 1 :=
      Finset.prod_eq_one fun g hg ↦ by
        rw [Subgroup.signIndicatorHom_apply, H.signIndicator_of_mem (Finset.mem_filter.mp hg).2]
    have h2 : ∏ g ∈ Finset.univ.filter (fun g : G ↦ g ∉ H), sgn g =
        (-1 : ℤˣ) ^ (Finset.univ.filter (fun g : G ↦ g ∉ H)).card := by
      rw [Finset.prod_congr rfl fun g hg ↦ by
          rw [Subgroup.signIndicatorHom_apply,
            H.signIndicator_of_notMem (Finset.mem_filter.mp hg).2],
        Finset.prod_const]
    rw [h1, one_mul, h2, TauCeti.card_filter_notMem_eq_card_of_index_two hidx]
  rw [hodd.neg_one_pow] at hprod_neg
  have hcontra : (1 : ℤˣ) = -1 := hprod_one.symm.trans hprod_neg
  exact absurd hcontra (by decide)

end TransportAndBasic

end Group

namespace MulEquiv

/-- Conjugation by a multiplicative equivalence $e : G \simeq* H$ preserves complete mappings. -/
theorem isCompleteMapping_conj_iff {G H : Type*} [Mul G] [Mul H] (e : G ≃* H) {θ : G → G} :
    Group.IsCompleteMapping (fun y ↦ e (θ (e.symm y))) ↔ Group.IsCompleteMapping θ := by
  have h1 : Function.Bijective (fun y ↦ e (θ (e.symm y))) ↔ Function.Bijective θ := by
    change Function.Bijective (e ∘ (θ ∘ e.symm)) ↔ Function.Bijective θ
    rw [e.bijective.of_comp_iff', e.symm.bijective.of_comp_iff]
  have hmul : (fun y ↦ y * e (θ (e.symm y))) = e ∘ ((fun x ↦ x * θ x) ∘ e.symm) := by
    funext y
    simp only [Function.comp_apply, map_mul, e.apply_symm_apply]
  have h2 : Function.Bijective (fun y ↦ y * e (θ (e.symm y))) ↔
      Function.Bijective (fun x ↦ x * θ x) := by
    rw [hmul, e.bijective.of_comp_iff', e.symm.bijective.of_comp_iff]
  exact and_congr h1 h2

/-- Existence of a complete mapping is invariant under multiplicative equivalence. -/
theorem hasCompleteMapping_iff {G H : Type*} [Mul G] [Mul H] (e : G ≃* H) :
    Group.HasCompleteMapping G ↔ Group.HasCompleteMapping H := by
  constructor
  · rintro ⟨θ, hθ⟩
    exact ⟨fun y ↦ e (θ (e.symm y)), (isCompleteMapping_conj_iff e).mpr hθ⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨fun x ↦ e.symm (ψ (e x)), (isCompleteMapping_conj_iff e.symm).mpr hψ⟩

/-- Existence of a complete mapping stabilizing a subgroup transfers along a group isomorphism. -/
theorem exists_isCompleteMapping_image_eq_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (P : Subgroup G) :
    (∃ θ : G → G, Group.IsCompleteMapping θ ∧ θ '' (P : Set G) = P) ↔
      (∃ ψ : H → H, Group.IsCompleteMapping ψ ∧
        ψ '' (P.map e.toMonoidHom : Set H) = (P.map e.toMonoidHom : Set H)) := by
  have himg_coe : (P.map e.toMonoidHom : Set H) = e '' (P : Set G) := Subgroup.coe_map _ _
  constructor
  · rintro ⟨θ, hθ, hP⟩
    refine ⟨fun y ↦ e (θ (e.symm y)), (isCompleteMapping_conj_iff e).mpr hθ, ?_⟩
    rw [himg_coe]
    ext z
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [e.symm_apply_apply]
      have hθx : θ x ∈ (P : Set G) := hP ▸ ⟨x, hx, rfl⟩
      exact ⟨θ x, hθx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [← SetLike.mem_coe, ← hP] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨e x, ⟨x, hx, rfl⟩, by rw [e.symm_apply_apply]⟩
  · rintro ⟨ψ, hψ, hP⟩
    refine ⟨fun x ↦ e.symm (ψ (e x)), (isCompleteMapping_conj_iff e.symm).mpr hψ, ?_⟩
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have heu : e u ∈ (P.map e.toMonoidHom : Set H) := Subgroup.mem_map_of_mem _ hu
      have hψu : ψ (e u) ∈ (P.map e.toMonoidHom : Set H) := hP ▸ ⟨e u, heu, rfl⟩
      rw [himg_coe] at hψu
      obtain ⟨v, hv, hveq⟩ := hψu
      change e.symm (ψ (e u)) ∈ (P : Set G)
      rw [← hveq, e.symm_apply_apply]
      exact hv
    · intro hx
      have hex : e x ∈ (P.map e.toMonoidHom : Set H) := Subgroup.mem_map_of_mem _ hx
      rw [← hP] at hex
      obtain ⟨y, hy, hψy⟩ := hex
      rw [himg_coe] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      exact ⟨u, hu, by dsimp only; rw [hψy, e.symm_apply_apply]⟩

end MulEquiv

/-! ### 3. General Lifting Constructions -/

namespace Group

section Lifting

variable {G : Type*} [Group G]

/-- **Normal-extension lifting preserving a subgroup**: let $N \trianglelefteq G$ and $P \le G$ in
a finite group $G$. If $N$ admits a complete mapping stabilizing $P \cap N$ and $G / N$ admits a
complete mapping stabilizing $P N / N$, then $G$ admits a complete mapping stabilizing $P$. -/
theorem exists_isCompleteMapping_image_eq_of_normal [Finite G]
    (N : Subgroup G) [N.Normal] (P : Subgroup G)
    (hN : ∃ φ : N → N, IsCompleteMapping φ ∧
      φ '' (P.subgroupOf N : Set N) = (P.subgroupOf N : Set N))
    (hQ : ∃ θbar : G ⧸ N → G ⧸ N, IsCompleteMapping θbar ∧
      θbar '' (P.map (QuotientGroup.mk' N) : Set (G ⧸ N)) =
        (P.map (QuotientGroup.mk' N) : Set (G ⧸ N))) :
    ∃ θ : G → G, IsCompleteMapping θ ∧ θ '' (P : Set G) = P := by
  classical
  obtain ⟨φ, hφ, hφP⟩ := hN
  obtain ⟨θbar, hθbar, hθbarP⟩ := hQ
  let P0 : Subgroup N := P.subgroupOf N
  let Pbar : Subgroup (G ⧸ N) := P.map (QuotientGroup.mk' N)
  have hrep : ∀ t : G ⧸ N, ∃ g : G, (g : G ⧸ N) = t ∧ (t ∈ Pbar → g ∈ P) := fun t ↦ by
    by_cases ht : t ∈ Pbar
    · obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.mp ht
      exact ⟨p, rfl, fun _ ↦ hp⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
      exact ⟨g, rfl, fun h ↦ absurd h ht⟩
  let x : G ⧸ N → G := fun t ↦ (hrep t).choose
  have hx_mk : ∀ t, (x t : G ⧸ N) = t := fun t ↦ (hrep t).choose_spec.1
  have hx_P : ∀ {t}, t ∈ Pbar → x t ∈ P := fun {t} ht ↦ (hrep t).choose_spec.2 ht
  let y : G ⧸ N → G := fun t ↦ x (θbar t)
  have hy_mk : ∀ t, (y t : G ⧸ N) = θbar t := fun t ↦ hx_mk (θbar t)
  have hy_P : ∀ {t}, t ∈ Pbar → y t ∈ P := fun {t} ht ↦
    hx_P (by rw [← SetLike.mem_coe, ← hθbarP]; exact ⟨t, ht, rfl⟩)
  let A : (G ⧸ N) × N → G := fun p ↦ x p.1 * (y p.1 * (p.2 : G) * (y p.1)⁻¹)
  let B : (G ⧸ N) × N → G := fun p ↦ y p.1 * (φ p.2 : G)
  let C : (G ⧸ N) × N → G := fun p ↦ x p.1 * y p.1 * (p.2 : G) * (φ p.2 : G)
  have hABC : ∀ p, A p * B p = C p := fun ⟨t, n⟩ ↦ by
    dsimp only [A, B, C]; group
  have hcard_prod : Nat.card ((G ⧸ N) × N) = Nat.card G := by
    rw [Nat.card_prod, mul_comm, ← Subgroup.index_eq_card, N.card_mul_index]
  have hA_inj : Function.Injective A := by
    rintro ⟨t₁, n₁⟩ ⟨t₂, n₂⟩ h
    have hq : (A (t₁, n₁) : G ⧸ N) = (A (t₂, n₂) : G ⧸ N) := congrArg QuotientGroup.mk h
    have hconj1 : y t₁ * (n₁ : G) * (y t₁)⁻¹ ∈ N := ‹N.Normal›.conj_mem n₁ n₁.property (y t₁)
    have hconj2 : y t₂ * (n₂ : G) * (y t₂)⁻¹ ∈ N := ‹N.Normal›.conj_mem n₂ n₂.property (y t₂)
    have hmk1 : (A (t₁, n₁) : G ⧸ N) = t₁ := by
      change ((x t₁ * (y t₁ * (n₁ : G) * (y t₁)⁻¹) : G) : G ⧸ N) = t₁
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hconj1, mul_one, hx_mk]
    have hmk2 : (A (t₂, n₂) : G ⧸ N) = t₂ := by
      change ((x t₂ * (y t₂ * (n₂ : G) * (y t₂)⁻¹) : G) : G ⧸ N) = t₂
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hconj2, mul_one, hx_mk]
    have ht : t₁ = t₂ := hmk1.symm.trans (hq.trans hmk2)
    subst ht
    have h1 : y t₁ * (n₁ : G) * (y t₁)⁻¹ = y t₁ * (n₂ : G) * (y t₁)⁻¹ := mul_left_cancel h
    have h2 : (n₁ : G) = (n₂ : G) := mul_left_cancel (mul_right_cancel h1)
    exact Prod.ext rfl (Subtype.ext h2)
  have hB_inj : Function.Injective B := by
    rintro ⟨t₁, n₁⟩ ⟨t₂, n₂⟩ h
    have hq : (B (t₁, n₁) : G ⧸ N) = (B (t₂, n₂) : G ⧸ N) := congrArg QuotientGroup.mk h
    have hmk1 : (B (t₁, n₁) : G ⧸ N) = θbar t₁ := by
      change ((y t₁ * (φ n₁ : G) : G) : G ⧸ N) = θbar t₁
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (φ n₁).property, mul_one, hy_mk]
    have hmk2 : (B (t₂, n₂) : G ⧸ N) = θbar t₂ := by
      change ((y t₂ * (φ n₂ : G) : G) : G ⧸ N) = θbar t₂
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (φ n₂).property, mul_one, hy_mk]
    have ht : t₁ = t₂ := hθbar.1.1 (hmk1.symm.trans (hq.trans hmk2))
    subst ht
    exact Prod.ext rfl (hφ.1.1 (Subtype.ext (mul_left_cancel h)))
  have hC_inj : Function.Injective C := by
    rintro ⟨t₁, n₁⟩ ⟨t₂, n₂⟩ h
    have hq : (C (t₁, n₁) : G ⧸ N) = (C (t₂, n₂) : G ⧸ N) := congrArg QuotientGroup.mk h
    have hmk1 : (C (t₁, n₁) : G ⧸ N) = t₁ * θbar t₁ := by
      change ((x t₁ * y t₁ * (n₁ : G) * (φ n₁ : G) : G) : G ⧸ N) = t₁ * θbar t₁
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff _).mpr n₁.property, (QuotientGroup.eq_one_iff _).mpr
            (φ n₁).property,
        mul_one, mul_one, hx_mk, hy_mk]
    have hmk2 : (C (t₂, n₂) : G ⧸ N) = t₂ * θbar t₂ := by
      change ((x t₂ * y t₂ * (n₂ : G) * (φ n₂ : G) : G) : G ⧸ N) = t₂ * θbar t₂
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff _).mpr n₂.property, (QuotientGroup.eq_one_iff _).mpr
            (φ n₂).property,
        mul_one, mul_one, hx_mk, hy_mk]
    have ht : t₁ = t₂ := hθbar.2.1 (hmk1.symm.trans (hq.trans hmk2))
    subst ht
    have h1 : (n₁ : G) * (φ n₁ : G) = (n₂ : G) * (φ n₂ : G) := by
      apply mul_left_cancel (a := x t₁ * y t₁)
      simpa [C, mul_assoc] using h
    exact Prod.ext rfl (hφ.2.1 (Subtype.ext h1))
  have hbij : ∀ f : (G ⧸ N) × N → G, Function.Injective f → Function.Bijective f := fun f hf ↦ by
    let _ := Fintype.ofFinite ((G ⧸ N) × N)
    let _ := Fintype.ofFinite G
    exact (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_prod]⟩
  have htriple : IsCompleteMappingTriple (Set.univ : Set G) A B C :=
    ⟨(hbij A hA_inj).bijOn_univ, (hbij B hB_inj).bijOn_univ, (hbij C hC_inj).bijOn_univ, hABC⟩
  obtain ⟨θ, hθ, hθ_eq⟩ := htriple.exists_isCompleteMapping_eq
  refine ⟨θ, hθ, ?_⟩
  have hAP_mem : ∀ p : Pbar × P0, A (p.1.val, p.2.val) ∈ P := fun ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ ↦ by
    dsimp only [A]
    exact P.mul_mem (hx_P ht) (P.mul_mem (P.mul_mem (hy_P ht) hn) (P.inv_mem (hy_P ht)))
  have hBP_mem : ∀ p : Pbar × P0, B (p.1.val, p.2.val) ∈ P := fun ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ ↦ by
    dsimp only [B]
    have hφn : φ n ∈ P0 := by
      rw [← SetLike.mem_coe, ← hφP]
      exact ⟨n, hn, rfl⟩
    exact P.mul_mem (hy_P ht) hφn
  have hcard_P : Nat.card (Pbar × P0) = Nat.card P := by
    let f : P →* G ⧸ N := (QuotientGroup.mk' N).comp P.subtype
    have hcard_ker : Nat.card f.ker = Nat.card P0 := by
      let e : f.ker ≃ P0 :=
        { toFun := fun ⟨⟨p, hp⟩, hpf⟩ ↦
            ⟨⟨p, (QuotientGroup.eq_one_iff p).mp (MonoidHom.mem_ker.mp hpf)⟩, hp⟩
          invFun := fun ⟨⟨p, hpN⟩, hpP⟩ ↦
            ⟨⟨p, hpP⟩, MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff p).mpr hpN)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Nat.card_congr e
    have hrange : f.range = Pbar := by
      ext q; simp [f, Pbar]
    have hcard_range : Nat.card f.range = Nat.card Pbar := by rw [hrange]
    have hmul := f.ker.card_mul_index
    rw [Subgroup.index_ker, hcard_ker, hcard_range, mul_comm] at hmul
    rw [Nat.card_prod, hmul]
  let AR : Pbar × P0 → P := fun p ↦ ⟨A (p.1.val, p.2.val), hAP_mem p⟩
  have hAR_inj : Function.Injective AR := fun p₁ p₂ h ↦ by
    have h1 := hA_inj (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))
  have hAR_surj : Function.Surjective AR := by
    let _ := Fintype.ofFinite (Pbar × P0)
    let _ := Fintype.ofFinite P
    exact ((Fintype.bijective_iff_injective_and_card AR).mpr
      ⟨hAR_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_P]⟩).2
  have hsub : θ '' (P : Set G) ⊆ (P : Set G) := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨p, hp⟩ := hAR_surj ⟨g, hg⟩
    have hg_eq : g = A (p.1.val, p.2.val) := (congrArg Subtype.val hp).symm
    rw [hg_eq, hθ_eq]
    exact hBP_mem p
  let _ := Fintype.ofFinite G
  have hfin : (θ '' (P : Set G)).toFinset = (P : Set G).toFinset := by
    refine Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hsub) ?_
    rw [Set.toFinset_image, Finset.card_image_of_injective _ hθ.1.1]
  simpa using congrArg (fun s : Finset G ↦ (s : Set G)) hfin

/-- **Normal-extension lifting**: if $N \trianglelefteq G$ is a normal subgroup of a finite group
$G$ and both $N$ and $G / N$ admit complete mappings, then $G$ admits a complete mapping. -/
theorem HasCompleteMapping.of_normal [Finite G] (N : Subgroup G) [N.Normal]
    (hN : HasCompleteMapping N) (hQ : HasCompleteMapping (G ⧸ N)) :
    HasCompleteMapping G := by
  obtain ⟨φ, hφ⟩ := hN
  obtain ⟨θbar, hθbar⟩ := hQ
  have hφ' : φ '' ((⊤ : Subgroup G).subgroupOf N : Set N) =
      ((⊤ : Subgroup G).subgroupOf N : Set N) := by
    simp [hφ.1.surjective.range_eq]
  have hQ' : θbar '' ((⊤ : Subgroup G).map (QuotientGroup.mk' N) : Set (G ⧸ N)) =
      ((⊤ : Subgroup G).map (QuotientGroup.mk' N) : Set (G ⧸ N)) := by
    rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
    simp [hθbar.1.surjective.range_eq]
  obtain ⟨θ, hθ, -⟩ :=
    exists_isCompleteMapping_image_eq_of_normal N ⊤ ⟨φ, hφ, hφ'⟩ ⟨θbar, hθbar, hQ'⟩
  exact ⟨θ, hθ⟩

/-- **Sylow $2$-subgroup normal-extension lifting**: if $N \trianglelefteq G$ and $P \in
\mathrm{Syl}_2(G)$ in a finite group $G$, and $N$ admits a complete mapping stabilizing $P \cap N$
while $G / N$ admits a complete mapping stabilizing $P N / N$, then $G$ admits a complete mapping
stabilizing $P$. -/
theorem exists_isCompleteMapping_image_sylow_of_normal [Finite G]
    (N : Subgroup G) [N.Normal] (P : Sylow 2 G)
    (hN : ∃ φ : N → N, IsCompleteMapping φ ∧
      φ '' ((P : Subgroup G).subgroupOf N : Set N) = ((P : Subgroup G).subgroupOf N : Set N))
    (hQ : ∃ θbar : G ⧸ N → G ⧸ N, IsCompleteMapping θbar ∧
      θbar '' ((P : Subgroup G).map (QuotientGroup.mk' N) : Set (G ⧸ N)) =
        ((P : Subgroup G).map (QuotientGroup.mk' N) : Set (G ⧸ N))) :
    ∃ θ : G → G, IsCompleteMapping θ ∧ θ '' (P : Set G) = P :=
  exists_isCompleteMapping_image_eq_of_normal N (P : Subgroup G) hN hQ

/-- **Local Wilcox lifting with prescribed representatives**: let $H \le G$ in a finite group $G$,
let $(a, b, c)$ be a complete mapping triple on $H$ indexed by a finite set $J$, and let
$S \subseteq G$ be closed under left and right multiplication by $H$. Given bijections
$\tilde{x}, \tilde{y}, \tilde{z} : I \to \{s H \mid s \in S\}$ with
$\tilde{z}(i) \subseteq \tilde{x}(i) \tilde{y}(i)$ and representatives $y_i \in \tilde{y}(i)$
forming simultaneously a left and right $H$-transversal in $S$, there exists a complete mapping
triple $(A, B, C)$ on $S$ indexed by $I \times J$. Moreover, if $a(j_0) = b(j_0) = c(j_0) = 1$
and representatives $x_i \in \tilde{x}(i)$, $z_i \in \tilde{z}(i)$ with $z_i = x_i y_i$ are
prescribed on a subset $p$ of indices, then $(A, B, C)$ may be chosen with
$A(i, j_0) = x_i$, $B(i, j_0) = y_i$, and $C(i, j_0) = z_i$ whenever $p(i)$ holds. -/
theorem exists_isCompleteMappingTriple_local_wilcox [Finite G]
    (H : Subgroup G) {I J : Type*} [Finite J] {S : Set G}
    (hS_right : ∀ s ∈ S, ∀ h ∈ H, s * h ∈ S)
    (hS_left : ∀ s ∈ S, ∀ h ∈ H, h * s ∈ S)
    {a b c : J → H} (habc : IsCompleteMappingTriple (Set.univ : Set H) a b c)
    (tx ty tz : I → Set G)
    (htx : Set.BijOn tx Set.univ {C : Set G | ∃ s ∈ S, C = s • (H : Set G)})
    (hty : Set.BijOn ty Set.univ {C : Set G | ∃ s ∈ S, C = s • (H : Set G)})
    (htz : Set.BijOn tz Set.univ {C : Set G | ∃ s ∈ S, C = s • (H : Set G)})
    (hmul : ∀ i, tz i ⊆ tx i * ty i)
    (y : I → G) (hy_mem : ∀ i, y i ∈ ty i)
    (hy_right : ∀ s ∈ S, ∃! p : H × I, (p.1 : G) * y p.2 = s)
    (j₀ : J) (hj₀ : a j₀ = 1 ∧ b j₀ = 1 ∧ c j₀ = 1)
    (p : I → Prop) (x₀ z₀ : I → G)
    (hp : ∀ i, p i → x₀ i ∈ tx i ∧ z₀ i ∈ tz i ∧ z₀ i = x₀ i * y i) :
    ∃ A B C : I × J → G, IsCompleteMappingTriple S A B C ∧
      ∀ i, p i → A (i, j₀) = x₀ i ∧ B (i, j₀) = y i ∧ C (i, j₀) = z₀ i := by
  classical
  have hcoset_eq : ∀ {C : Set G}, C ∈ {C : Set G | ∃ s ∈ S, C = s • (H : Set G)} →
      ∀ {u : G}, u ∈ C → u • (H : Set G) = C := by
    rintro C ⟨s, -, rfl⟩ u hu
    obtain ⟨h, hh, rfl⟩ := hu
    exact (leftCoset_eq_iff H).mpr (by simpa using H.inv_mem hh)
  have hcoset_sub : ∀ {C : Set G}, C ∈ {C : Set G | ∃ s ∈ S, C = s • (H : Set G)} → C ⊆ S := by
    rintro C ⟨s, hs, rfl⟩ _ ⟨h, hh, rfl⟩
    exact hS_right s hs h hh
  have hxz_exists : ∀ i : I, ∃ xi zi : G, xi ∈ tx i ∧ zi ∈ tz i ∧ zi = xi * y i ∧
      (p i → xi = x₀ i ∧ zi = z₀ i) := fun i ↦ by
    by_cases hpi : p i
    · exact ⟨x₀ i, z₀ i, (hp i hpi).1, (hp i hpi).2.1, (hp i hpi).2.2, fun _ ↦ ⟨rfl, rfl⟩⟩
    · obtain ⟨s, -, hs⟩ := htz.mapsTo (Set.mem_univ i)
      have hw : s ∈ tz i := hs.symm ▸ ⟨1, H.one_mem, mul_one s⟩
      obtain ⟨xi, hxi, ui, hui, hw_eq⟩ := Set.mem_mul.mp (hmul i hw)
      have hui_eq : ui • (H : Set G) = ty i := hcoset_eq (hty.mapsTo (Set.mem_univ i)) hui
      have hyi_eq : y i • (H : Set G) = ty i := hcoset_eq (hty.mapsTo (Set.mem_univ i)) (hy_mem i)
      have hhy : ui⁻¹ * y i ∈ H := (leftCoset_eq_iff H).mp (hui_eq.trans hyi_eq.symm)
      have hzi : xi * y i ∈ tz i := by
        have hz_eq : (xi * ui) • (H : Set G) = tz i := by
          rw [hw_eq]; exact hcoset_eq (htz.mapsTo (Set.mem_univ i)) hw
        rw [← hz_eq]
        exact ⟨ui⁻¹ * y i, hhy, by simp [mul_assoc]⟩
      exact ⟨xi, xi * y i, hxi, hzi, rfl, fun h ↦ absurd h hpi⟩
  let x : I → G := fun i ↦ (hxz_exists i).choose
  let z : I → G := fun i ↦ (hxz_exists i).choose_spec.choose
  have hx_mem : ∀ i, x i ∈ tx i := fun i ↦ (hxz_exists i).choose_spec.choose_spec.1
  have hz_mem : ∀ i, z i ∈ tz i := fun i ↦ (hxz_exists i).choose_spec.choose_spec.2.1
  have hz_eq : ∀ i, z i = x i * y i := fun i ↦ (hxz_exists i).choose_spec.choose_spec.2.2.1
  have hxz_p : ∀ i, p i → x i = x₀ i ∧ z i = z₀ i :=
    fun i ↦ (hxz_exists i).choose_spec.choose_spec.2.2.2
  have hx_coset : ∀ i, x i • (H : Set G) = tx i :=
    fun i ↦ hcoset_eq (htx.mapsTo (Set.mem_univ i)) (hx_mem i)
  have hy_coset : ∀ i, y i • (H : Set G) = ty i :=
    fun i ↦ hcoset_eq (hty.mapsTo (Set.mem_univ i)) (hy_mem i)
  have hz_coset : ∀ i, z i • (H : Set G) = tz i :=
    fun i ↦ hcoset_eq (htz.mapsTo (Set.mem_univ i)) (hz_mem i)
  have hy_in_S : ∀ i, y i ∈ S := fun i ↦ hcoset_sub (hty.mapsTo (Set.mem_univ i)) (hy_mem i)
  have hy_mul_in_S : ∀ i j, y i * (a j : G) ∈ S :=
    fun i j ↦ hS_right (y i) (hy_in_S i) (a j) (a j).property
  let dr : I → J → H × I := fun i j ↦ (hy_right (y i * (a j : G)) (hy_mul_in_S i j)).choose
  let d : I → J → H := fun i j ↦ (dr i j).1
  let r : I → J → I := fun i j ↦ (dr i j).2
  have hdr_eq : ∀ i j, (d i j : G) * y (r i j) = y i * (a j : G) :=
    fun i j ↦ (hy_right (y i * (a j : G)) (hy_mul_in_S i j)).choose_spec.1
  have hdr_uniq : ∀ i j (q : H × I), (q.1 : G) * y q.2 = y i * (a j : G) → q = dr i j :=
    fun i j q hq ↦ (hy_right (y i * (a j : G)) (hy_mul_in_S i j)).choose_spec.2 q hq
  let A : I × J → G := fun q ↦ x q.1 * (d q.1 q.2 : G)
  let B : I × J → G := fun q ↦ y (r q.1 q.2) * (b q.2 : G)
  let C : I × J → G := fun q ↦ z q.1 * (c q.2 : G)
  have hABC : ∀ q, A q * B q = C q := fun ⟨i, j⟩ ↦ by
    dsimp only [A, B, C]
    calc x i * (d i j : G) * (y (r i j) * (b j : G))
        = x i * ((d i j : G) * y (r i j)) * (b j : G) := by group
      _ = x i * (y i * (a j : G)) * (b j : G) := by rw [hdr_eq]
      _ = (x i * y i) * ((a j : G) * (b j : G)) := by group
      _ = z i * (c j : G) := by rw [← hz_eq, ← Subgroup.coe_mul, habc.2.2.2 j]
  have hleft_uniq : ∀ {f : I → G} {tf : I → Set G},
      Set.BijOn tf Set.univ {C : Set G | ∃ s ∈ S, C = s • (H : Set G)} →
      (∀ i, f i • (H : Set G) = tf i) →
      ∀ {i₁ i₂ : I} {h₁ h₂ : H}, f i₁ * (h₁ : G) = f i₂ * (h₂ : G) → i₁ = i₂ ∧ h₁ = h₂ := by
    intro f tf htf hf i₁ i₂ h₁ h₂ heq
    have hcos : f i₁ • (H : Set G) = f i₂ • (H : Set G) := by
      rw [leftCoset_eq_iff]
      have h1 : (f i₁)⁻¹ * f i₂ = (h₁ : G) * (h₂ : G)⁻¹ := by
        calc (f i₁)⁻¹ * f i₂ = (f i₁)⁻¹ * (f i₂ * (h₂ : G)) * (h₂ : G)⁻¹ := by group
          _ = (f i₁)⁻¹ * (f i₁ * (h₁ : G)) * (h₂ : G)⁻¹ := by rw [← heq]
          _ = (h₁ : G) * (h₂ : G)⁻¹ := by group
      exact h1 ▸ H.mul_mem h₁.property (H.inv_mem h₂.property)
    have hi : i₁ = i₂ :=
      htf.injOn (Set.mem_univ i₁) (Set.mem_univ i₂) ((hf i₁).symm.trans (hcos.trans (hf i₂)))
    subst hi
    exact ⟨rfl, Subtype.ext (mul_left_cancel heq)⟩
  have hA_maps : Set.MapsTo A Set.univ S := fun ⟨i, j⟩ _ ↦
    hcoset_sub (htx.mapsTo (Set.mem_univ i)) (hx_coset i ▸ ⟨d i j, (d i j).property, rfl⟩)
  have hB_maps : Set.MapsTo B Set.univ S := fun ⟨i, j⟩ _ ↦
    hcoset_sub (hty.mapsTo (Set.mem_univ (r i j))) (hy_coset (r i j) ▸ ⟨b j, (b j).property, rfl⟩)
  have hC_maps : Set.MapsTo C Set.univ S := fun ⟨i, j⟩ _ ↦
    hcoset_sub (htz.mapsTo (Set.mem_univ i)) (hz_coset i ▸ ⟨c j, (c j).property, rfl⟩)
  have ha_inj : Function.Injective a := (Set.bijOn_univ.mp habc.1).1
  have hb_inj : Function.Injective b := (Set.bijOn_univ.mp habc.2.1).1
  have hc_inj : Function.Injective c := (Set.bijOn_univ.mp habc.2.2.1).1
  have hA_inj : Function.Injective A := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    obtain ⟨rfl, hd⟩ := hleft_uniq htx hx_coset heq
    have hy_eq : y (r i₁ j₁) * ((a j₁)⁻¹ : H) = y (r i₁ j₂) * ((a j₂)⁻¹ : H) := by
      have h1 : y (r i₁ j₁) * ((a j₁ : G)⁻¹) = (d i₁ j₁ : G)⁻¹ * y i₁ := by
        have h := hdr_eq i₁ j₁
        calc y (r i₁ j₁) * (a j₁ : G)⁻¹
            = (d i₁ j₁ : G)⁻¹ * ((d i₁ j₁ : G) * y (r i₁ j₁)) * (a j₁ : G)⁻¹ := by group
          _ = (d i₁ j₁ : G)⁻¹ * (y i₁ * (a j₁ : G)) * (a j₁ : G)⁻¹ := by rw [h]
          _ = (d i₁ j₁ : G)⁻¹ * y i₁ := by group
      have h2 : y (r i₁ j₂) * ((a j₂ : G)⁻¹) = (d i₁ j₂ : G)⁻¹ * y i₁ := by
        have h := hdr_eq i₁ j₂
        calc y (r i₁ j₂) * (a j₂ : G)⁻¹
            = (d i₁ j₂ : G)⁻¹ * ((d i₁ j₂ : G) * y (r i₁ j₂)) * (a j₂ : G)⁻¹ := by group
          _ = (d i₁ j₂ : G)⁻¹ * (y i₁ * (a j₂ : G)) * (a j₂ : G)⁻¹ := by rw [h]
          _ = (d i₁ j₂ : G)⁻¹ * y i₁ := by group
      simpa [Subgroup.coe_inv] using h1.trans (by rw [hd, ← h2])
    obtain ⟨_, hainv⟩ := hleft_uniq hty hy_coset hy_eq
    exact Prod.ext rfl (ha_inj (inv_injective hainv))
  have hB_inj : Function.Injective B := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    obtain ⟨hr, hb⟩ := hleft_uniq hty hy_coset heq
    have hj : j₁ = j₂ := hb_inj hb
    subst hj
    have hy_same : ((d i₁ j₁)⁻¹ : H) * y i₁ = ((d i₂ j₁)⁻¹ : H) * y i₂ := by
      have h1 : (d i₁ j₁ : G)⁻¹ * y i₁ = y (r i₁ j₁) * (a j₁ : G)⁻¹ := by
        have h := hdr_eq i₁ j₁
        calc (d i₁ j₁ : G)⁻¹ * y i₁
            = (d i₁ j₁ : G)⁻¹ * (y i₁ * (a j₁ : G)) * (a j₁ : G)⁻¹ := by group
          _ = (d i₁ j₁ : G)⁻¹ * ((d i₁ j₁ : G) * y (r i₁ j₁)) * (a j₁ : G)⁻¹ := by rw [← h]
          _ = y (r i₁ j₁) * (a j₁ : G)⁻¹ := by group
      have h2 : (d i₂ j₁ : G)⁻¹ * y i₂ = y (r i₂ j₁) * (a j₁ : G)⁻¹ := by
        have h := hdr_eq i₂ j₁
        calc (d i₂ j₁ : G)⁻¹ * y i₂
            = (d i₂ j₁ : G)⁻¹ * (y i₂ * (a j₁ : G)) * (a j₁ : G)⁻¹ := by group
          _ = (d i₂ j₁ : G)⁻¹ * ((d i₂ j₁ : G) * y (r i₂ j₁)) * (a j₁ : G)⁻¹ := by rw [← h]
          _ = y (r i₂ j₁) * (a j₁ : G)⁻¹ := by group
      simpa [Subgroup.coe_inv] using h1.trans (by rw [hr, ← h2])
    have hs_mem : ((d i₁ j₁)⁻¹ : G) * y i₁ ∈ S :=
      hS_left (y i₁) (hy_in_S i₁) ((d i₁ j₁)⁻¹ : H) ((d i₁ j₁)⁻¹).property
    have huniq := (hy_right _ hs_mem).unique (y₁ := ((d i₁ j₁)⁻¹, i₁)) (y₂ := ((d i₂ j₁)⁻¹, i₂))
      rfl hy_same.symm
    exact Prod.ext (congrArg Prod.snd huniq) rfl
  have hC_inj : Function.Injective C := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    obtain ⟨rfl, hc⟩ := hleft_uniq htz hz_coset heq
    exact Prod.ext rfl (hc_inj hc)
  have hC_surj : Set.SurjOn C Set.univ S := fun s hs ↦ by
    obtain ⟨i, -, hti⟩ := htz.surjOn ⟨s, hs, rfl⟩
    have hs_mem : s ∈ z i • (H : Set G) := by
      rw [hz_coset, hti]; exact ⟨1, H.one_mem, mul_one s⟩
    obtain ⟨h, hh, hzh⟩ := hs_mem
    obtain ⟨j, -, hj⟩ := habc.2.2.1.surjOn (Set.mem_univ (⟨h, hh⟩ : H))
    exact ⟨(i, j), Set.mem_univ _, by dsimp only [C]; rw [hj]; exact hzh⟩
  have hI_fin : Finite I := by
    let _ := Fintype.ofFinite G
    have : Finite (Set G) := inferInstance
    exact Finite.of_injective tx fun i₁ i₂ h ↦ htx.injOn (Set.mem_univ i₁) (Set.mem_univ i₂) h
  have hcard_IJ : Nat.card (I × J) = Nat.card S := by
    let eC : I × J ≃ S := Equiv.ofBijective (fun q ↦ ⟨C q, hC_maps (Set.mem_univ q)⟩)
      ⟨fun q₁ q₂ h ↦ hC_inj (congrArg Subtype.val h),
        fun ⟨s, hs⟩ ↦ let ⟨q, _, hq⟩ := hC_surj hs; ⟨q, Subtype.ext hq⟩⟩
    exact Nat.card_congr eC
  have hbij_S : ∀ f : I × J → G, Set.MapsTo f Set.univ S → Function.Injective f →
      Set.BijOn f Set.univ S := fun f hmaps hinj ↦ by
    let _ := Fintype.ofFinite (I × J)
    let _ := Fintype.ofFinite S
    let fS : I × J → S := fun q ↦ ⟨f q, hmaps (Set.mem_univ q)⟩
    have hfS_bij : Function.Bijective fS := (Fintype.bijective_iff_injective_and_card fS).mpr
      ⟨fun q₁ q₂ h ↦ hinj (congrArg Subtype.val h),
        by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_IJ]⟩
    refine ⟨hmaps, hinj.injOn, fun s hs ↦ ?_⟩
    obtain ⟨q, hq⟩ := hfS_bij.2 ⟨s, hs⟩
    exact ⟨q, Set.mem_univ _, congrArg Subtype.val hq⟩
  refine ⟨A, B, C, ⟨hbij_S A hA_maps hA_inj, hbij_S B hB_maps hB_inj,
    ⟨hC_maps, hC_inj.injOn, hC_surj⟩, hABC⟩, fun i hpi ↦ ?_⟩
  have hdr0 : ((1 : H), i) = dr i j₀ :=
    hdr_uniq i j₀ (1, i) (by simp [hj₀.1])
  have hd0 : d i j₀ = 1 := (congrArg Prod.fst hdr0).symm
  have hr0 : r i j₀ = i := (congrArg Prod.snd hdr0).symm
  obtain ⟨hx0, hz0⟩ := hxz_p i hpi
  refine ⟨?_, ?_, ?_⟩
  · simp [A, hd0, hx0]
  · simp [B, hr0, hj₀.2.1]
  · simp [C, hj₀.2.2, hz0]

/-- **Wilcox's theorem**: let $H \le G$ be a subgroup of a finite group $G$ admitting a complete
mapping. If there exist bijections $\tilde{x}, \tilde{y}, \tilde{z} : I \to G / H$ (viewed as left
cosets in $G$) such that $\tilde{z}(i) \subseteq \tilde{x}(i) \tilde{y}(i)$ for every $i \in I$,
then $G$ admits a complete mapping. -/
theorem hasCompleteMapping_of_wilcox [Finite G] (H : Subgroup G) (hH : HasCompleteMapping H)
    {I : Type*} (tx ty tz : I → Set G)
    (htx : Set.BijOn tx Set.univ {C : Set G | ∃ s : G, C = s • (H : Set G)})
    (hty : Set.BijOn ty Set.univ {C : Set G | ∃ s : G, C = s • (H : Set G)})
    (htz : Set.BijOn tz Set.univ {C : Set G | ∃ s : G, C = s • (H : Set G)})
    (hmul : ∀ i, tz i ⊆ tx i * ty i) :
    HasCompleteMapping G := by
  classical
  obtain ⟨θH, hθH⟩ := hH
  obtain ⟨hθ1, h1_fix, -⟩ := hθH.mul_inv_one
  let φ : H → H := fun h ↦ θH h * (θH 1)⁻¹
  have htripleH : IsCompleteMappingTriple (Set.univ : Set H) id φ (fun h ↦ h * φ h) :=
    hθ1.isCompleteMappingTriple_univ
  obtain ⟨T, -, -, hT, -⟩ := Subgroup.exists_isTwoSidedTransversal H
  have hT_left : ∀ i : I, ∃! t : T, (t : G) ∈ ty i := fun i ↦ by
    obtain ⟨s, hs⟩ := hty.mapsTo (Set.mem_univ i)
    obtain ⟨t, ht, ht_uniq⟩ :=
      Subgroup.isComplement_iff_existsUnique_inv_mul_mem.mp hT.isComplement_left s
    have hmem_iff : ∀ u : T, (u : G) ∈ ty i ↔ (u : G)⁻¹ * s ∈ H := fun u ↦ by
      rw [hs, mem_leftCoset_iff]
      exact ⟨fun h ↦ by simpa using H.inv_mem h, fun h ↦ by simpa using H.inv_mem h⟩
    refine ⟨t, (hmem_iff t).mpr ht, fun u hu ↦ ht_uniq u ((hmem_iff u).mp hu)⟩
  let yT : I → T := fun i ↦ (hT_left i).choose
  let y : I → G := fun i ↦ (yT i : G)
  have hy_mem : ∀ i, y i ∈ ty i := fun i ↦ (hT_left i).choose_spec.1
  have hyT_bij : Function.Bijective yT := by
    refine ⟨fun i₁ i₂ h ↦ ?_, fun t ↦ ?_⟩
    · have h1 : y i₁ ∈ ty i₁ := hy_mem i₁
      have h2 : y i₁ ∈ ty i₂ := by
        have h' : y i₁ = y i₂ := congrArg Subtype.val h
        rw [h']
        exact hy_mem i₂
      obtain ⟨s₁, hs₁⟩ := hty.mapsTo (Set.mem_univ i₁)
      obtain ⟨s₂, hs₂⟩ := hty.mapsTo (Set.mem_univ i₂)
      have heq1 : y i₁ • (H : Set G) = ty i₁ := by
        rw [hs₁] at h1 ⊢
        obtain ⟨k, hk, hkeq⟩ := h1
        rw [← hkeq]
        exact (leftCoset_eq_iff H).mpr (by simpa using H.inv_mem hk)
      have heq2 : y i₁ • (H : Set G) = ty i₂ := by
        rw [hs₂] at h2 ⊢
        obtain ⟨k, hk, hkeq⟩ := h2
        rw [← hkeq]
        exact (leftCoset_eq_iff H).mpr (by simpa using H.inv_mem hk)
      exact hty.injOn (Set.mem_univ i₁) (Set.mem_univ i₂) (heq1.symm.trans heq2)
    · obtain ⟨i, -, hti⟩ := hty.surjOn ⟨(t : G), rfl⟩
      have ht_mem : (t : G) ∈ ty i := hti.symm ▸ ⟨1, H.one_mem, mul_one _⟩
      exact ⟨i, ((hT_left i).choose_spec.2 t ht_mem).symm⟩
  have hy_right : ∀ s ∈ (Set.univ : Set G), ∃! q : H × I, (q.1 : G) * y q.2 = s := fun s _ ↦ by
    obtain ⟨⟨h, t⟩, hht, huniq⟩ := hT.isComplement_right.existsUnique s
    obtain ⟨i, rfl⟩ := hyT_bij.2 t
    refine ⟨(h, i), hht, fun ⟨h', i'⟩ h'eq ↦ ?_⟩
    have hq : (h', yT i') = (h, yT i) := huniq (h', yT i') h'eq
    have hh' : h' = h := congrArg Prod.fst hq
    have hi' : yT i' = yT i := congrArg Prod.snd hq
    exact Prod.ext hh' (hyT_bij.1 hi')
  have hcos_univ : {C : Set G | ∃ s ∈ (Set.univ : Set G), C = s • (H : Set G)} =
      {C : Set G | ∃ s : G, C = s • (H : Set G)} := by ext C; simp
  rw [← hcos_univ] at htx hty htz
  have hφ1 : φ 1 = 1 := h1_fix
  obtain ⟨A, B, C, htriple, -⟩ := exists_isCompleteMappingTriple_local_wilcox H
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) htripleH tx ty tz htx hty htz hmul
    y hy_mem hy_right 1 ⟨rfl, hφ1, by simp [hφ1]⟩ (fun _ ↦ False) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ h ↦ False.elim h)
  obtain ⟨θ, hθ, -⟩ := htriple.exists_isCompleteMapping_eq
  exact ⟨θ, hθ⟩

/-- **Exact-factorization extension**: if $G = K H$ is an exact factorization (`K.IsComplement' H`)
in a finite group $G$, $K$ admits a complete mapping, and $\alpha : H \to H$ is a complete mapping,
then there exists a complete mapping $\theta : G \to G$ extending $\alpha$ on $H$. -/
theorem exists_isCompleteMapping_eqOn_of_isComplement' [Finite G]
    {K H : Subgroup G} (hKH : K.IsComplement' H) (hK : HasCompleteMapping K)
    {α : H → H} (hα : IsCompleteMapping α) :
    ∃ θ : G → G, IsCompleteMapping θ ∧ ∀ h : H, θ (h : G) = (α h : G) := by
  classical
  obtain ⟨β, hβ⟩ := hK
  obtain ⟨hβ1, h1_fix, -⟩ := hβ.mul_inv_one
  let β' : K → K := fun k ↦ β k * (β 1)⁻¹
  have htripleK : IsCompleteMappingTriple (Set.univ : Set K) id β' (fun k ↦ k * β' k) :=
    hβ1.isCompleteMappingTriple_univ
  have hHK : H.IsComplement' K := hKH.symm
  have hbij_coset : Set.BijOn (fun h : H ↦ (h : G) • (K : Set G)) Set.univ
      {C : Set G | ∃ s ∈ (Set.univ : Set G), C = s • (K : Set G)} := by
    refine ⟨fun h _ ↦ ⟨(h : G), trivial, rfl⟩, fun h₁ _ h₂ _ heq ↦ ?_, ?_⟩
    · have h12 : (h₁ : G)⁻¹ * (h₂ : G) ∈ K := (leftCoset_eq_iff K).mp heq
      have h12' : (h₁ : G)⁻¹ * (h₂ : G) ∈ H := H.mul_mem (H.inv_mem h₁.property) h₂.property
      have hdisj : Disjoint H K := hHK.disjoint
      have he1 : (h₁ : G)⁻¹ * (h₂ : G) = 1 := Subgroup.disjoint_def.mp hdisj h12' h12
      exact Subtype.ext (inv_mul_eq_one.mp he1)
    · rintro C ⟨s, -, rfl⟩
      obtain ⟨⟨h, k⟩, hhk, -⟩ := hHK.existsUnique s
      refine ⟨h, Set.mem_univ _, ?_⟩
      change (h : G) • (K : Set G) = s • (K : Set G)
      rw [← hhk, leftCoset_eq_iff]
      simp
  let tx : H → Set G := fun h ↦ (h : G) • (K : Set G)
  let ty : H → Set G := fun h ↦ (α h : G) • (K : Set G)
  let tz : H → Set G := fun h ↦ ((h * α h : H) : G) • (K : Set G)
  have htx : Set.BijOn tx Set.univ {C : Set G | ∃ s ∈ (Set.univ : Set G), C = s • (K : Set G)} :=
    hbij_coset
  have hty : Set.BijOn ty Set.univ {C : Set G | ∃ s ∈ (Set.univ : Set G), C = s • (K : Set G)} :=
    hbij_coset.comp hα.1.bijOn_univ
  have htz : Set.BijOn tz Set.univ {C : Set G | ∃ s ∈ (Set.univ : Set G), C = s • (K : Set G)} :=
    hbij_coset.comp hα.2.bijOn_univ
  have hmul : ∀ h : H, tz h ⊆ tx h * ty h := fun h _ ⟨k, hk, hkeq⟩ ↦
    ⟨(h : G), ⟨1, K.one_mem, mul_one _⟩, (α h : G) * k, ⟨k, hk, rfl⟩, by
      rw [← hkeq]; simp [mul_assoc]⟩
  have hy_right : ∀ s ∈ (Set.univ : Set G), ∃! q : K × H, (q.1 : G) * (α q.2 : G) = s := by
    intro s _
    obtain ⟨⟨k, h⟩, hkh, huniq⟩ := hKH.existsUnique s
    obtain ⟨h₀, hh₀⟩ := hα.1.2 h
    refine ⟨(k, h₀), by dsimp only; rw [hh₀]; exact hkh, fun ⟨k', h'⟩ h'eq ↦ ?_⟩
    have hq : (k', α h') = (k, h) := huniq (k', α h') h'eq
    have hk' : k' = k := congrArg Prod.fst hq
    have hh' : α h' = h := congrArg Prod.snd hq
    exact Prod.ext hk' (hα.1.1 (hh'.trans hh₀.symm))
  have hβ'1 : β' 1 = 1 := h1_fix
  obtain ⟨A, B, C, htriple, hpres⟩ := exists_isCompleteMappingTriple_local_wilcox K
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) htripleK tx ty tz htx hty htz hmul
    (fun h ↦ (α h : G)) (fun h ↦ ⟨1, K.one_mem, mul_one _⟩) hy_right
    1 ⟨rfl, hβ'1, by simp [hβ'1]⟩ (fun _ ↦ True) (fun h ↦ (h : G))
    (fun h ↦ ((h * α h : H) : G))
    (fun h _ ↦ ⟨⟨1, K.one_mem, mul_one _⟩, ⟨1, K.one_mem, mul_one _⟩, rfl⟩)
  obtain ⟨θ, hθ, hθ_eq⟩ := htriple.exists_isCompleteMapping_eq
  refine ⟨θ, hθ, fun h ↦ ?_⟩
  obtain ⟨hA, hB, -⟩ := hpres h trivial
  rw [← hA, hθ_eq, hB]

/-- **Single double-coset lifting**: if $H \le G$ is a subgroup of a finite group $G$ admitting a
complete mapping, and a double coset $D = H g H$ satisfies $D \subseteq D \cdot D$, then $D$
admits a complete mapping triple. -/
theorem hasCompleteMappingTriple_doubleCoset [Finite G] (H : Subgroup G)
    (hH : HasCompleteMapping H) (g : G)
    (hD : DoubleCoset.doubleCoset g (H : Set G) H ⊆
      DoubleCoset.doubleCoset g (H : Set G) H * DoubleCoset.doubleCoset g (H : Set G) H) :
    HasCompleteMappingTriple (DoubleCoset.doubleCoset g (H : Set G) H) := by
  classical
  let D : Set G := DoubleCoset.doubleCoset g (H : Set G) H
  have hgD : g ∈ D := DoubleCoset.mem_doubleCoset_self H H g
  obtain ⟨x, hxD, y, hyD, hxy_eq⟩ := Set.mem_mul.mp (hD hgD)
  let z : G := g
  have hzD : z ∈ D := hgD
  have hxy : x * y = z := hxy_eq
  have hD_right : ∀ s ∈ D, ∀ h ∈ H, s * h ∈ D := fun s hs h hh ↦
    Subgroup.leftCoset_subset_doubleCoset hs ⟨h, hh, rfl⟩
  have hD_left : ∀ s ∈ D, ∀ h ∈ H, h * s ∈ D := fun s hs h hh ↦
    Subgroup.rightCoset_subset_doubleCoset hs ⟨h, hh, rfl⟩
  let Hsub (w : G) : Subgroup H := (H ⊓ H.map (MulAut.conj w : G →* G)).subgroupOf H
  have hcard_Hsub : ∀ w ∈ D, (Hsub w).index = (Hsub g).index := fun w hw ↦ by
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hw
    let u : H := ⟨h₁, hh₁⟩
    have hconj : Hsub (h₁ * g * h₂) = (Hsub g).map (MulAut.conj u : H →* H) := by
      ext ⟨k, hk⟩
      simp only [Hsub, Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_map]
      constructor
      · rintro ⟨-, a, ha, haeq⟩
        have haeq' : (h₁ * g * h₂) * a * (h₁ * g * h₂)⁻¹ = k := haeq
        refine ⟨⟨h₁⁻¹ * k * h₁, H.mul_mem (H.mul_mem (H.inv_mem hh₁) hk) hh₁⟩,
          ⟨H.mul_mem (H.mul_mem (H.inv_mem hh₁) hk) hh₁, h₂ * a * h₂⁻¹,
            H.mul_mem (H.mul_mem hh₂ ha) (H.inv_mem hh₂), ?_⟩, Subtype.ext (by simp [u, mul_assoc])⟩
        change g * (h₂ * a * h₂⁻¹) * g⁻¹ = h₁⁻¹ * k * h₁
        calc g * (h₂ * a * h₂⁻¹) * g⁻¹ = h₁⁻¹ * (h₁ * g * h₂ * a * (h₁ * g * h₂)⁻¹) * h₁ := by group
          _ = h₁⁻¹ * k * h₁ := by rw [haeq']
      · rintro ⟨⟨b, hb⟩, ⟨-, a, ha, haeq⟩, hbeq⟩
        have hb_val : h₁ * b * h₁⁻¹ = k := congrArg Subtype.val hbeq
        have haeq' : g * a * g⁻¹ = b := haeq
        refine ⟨hk, h₂⁻¹ * a * h₂, H.mul_mem (H.mul_mem (H.inv_mem hh₂) ha) hh₂, ?_⟩
        change (h₁ * g * h₂) * (h₂⁻¹ * a * h₂) * (h₁ * g * h₂)⁻¹ = k
        calc h₁ * g * h₂ * (h₂⁻¹ * a * h₂) * (h₁ * g * h₂)⁻¹
            = h₁ * (g * a * g⁻¹) * h₁⁻¹ := by group
          _ = h₁ * b * h₁⁻¹ := by rw [haeq']
          _ = k := hb_val
    rw [hconj, Subgroup.index_map_equiv]
  have hidx_xz : (Hsub x).index = (Hsub z).index :=
    (hcard_Hsub x hxD).trans (hcard_Hsub z hzD).symm
  have hidx_xy : (Hsub x).index = (Hsub y).index :=
    (hcard_Hsub x hxD).trans (hcard_Hsub y hyD).symm
  obtain ⟨T, -, hTcard, hTcommon, -⟩ := Subgroup.exists_isCommonLeftTransversal_of_index_eq hidx_xz
  obtain ⟨Ty, -, hTycard, hTy, -⟩ := Subgroup.exists_isCommonLeftTransversal_of_index_eq
    (rfl : (Hsub y).index = (Hsub y).index)
  have hcard_TTy : Nat.card T = Nat.card Ty := by rw [hTcard, hTycard, hidx_xy]
  let _ := Fintype.ofFinite T
  let _ := Fintype.ofFinite Ty
  let μ : T ≃ Ty := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_TTy])
  let cosetsD : Set (Set G) := {C : Set G | ∃ s ∈ D, C = s • (H : Set G)}
  have hbij_from_trans : ∀ {w : G}, w ∈ D → ∀ {U : Set H}, Subgroup.IsComplement U (Hsub w) →
      Set.BijOn (fun t : U ↦ (((t : H) : G) * w) • (H : Set G)) Set.univ cosetsD := by
    intro w hw U hU
    have hD_eq : D = DoubleCoset.doubleCoset w (H : Set G) H :=
      (DoubleCoset.doubleCoset_eq_of_mem hw).symm
    refine ⟨fun t _ ↦ ⟨((t : H) : G) * w, hD_left w hw (t : H) (t : H).property, rfl⟩,
      fun t₁ _ t₂ _ heq ↦ ?_, fun C hC ↦ ?_⟩
    · have hinv : (t₁ : H)⁻¹ * (t₂ : H) ∈ Hsub w := by
        have hm := (leftCoset_eq_iff H).mp heq
        refine ⟨((t₁ : H)⁻¹ * (t₂ : H)).property,
          w⁻¹ * (((t₁ : H) : G)⁻¹ * ((t₂ : H) : G)) * w, ?_,
          by simp [MulAut.conj_apply]; group⟩
        simpa [mul_assoc] using hm
      exact (Subgroup.isComplement_iff_existsUnique_inv_mul_mem.mp hU (t₂ : H)).unique
        (y₁ := t₁) (y₂ := t₂) hinv (by simp)
    · obtain ⟨s, hsD, rfl⟩ := hC
      rw [hD_eq] at hsD
      obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hsD
      obtain ⟨t, ht, -⟩ := Subgroup.isComplement_iff_existsUnique_inv_mul_mem.mp hU ⟨h₁, hh₁⟩
      refine ⟨t, Set.mem_univ _, ?_⟩
      change (((t : H) : G) * w) • (H : Set G) = (h₁ * w * h₂) • (H : Set G)
      rw [leftCoset_eq_iff]
      obtain ⟨-, a, ha, haeq⟩ := ht
      have haeq' : w * a * w⁻¹ = ((t : H) : G)⁻¹ * h₁ := haeq
      have h1 : (((t : H) : G) * w)⁻¹ * (h₁ * w * h₂) = a * h₂ := by
        calc (((t : H) : G) * w)⁻¹ * (h₁ * w * h₂)
            = w⁻¹ * (((t : H) : G)⁻¹ * h₁) * w * h₂ := by group
          _ = w⁻¹ * (w * a * w⁻¹) * w * h₂ := by rw [← haeq']
          _ = a * h₂ := by group
      exact h1 ▸ H.mul_mem ha hh₂
  let tx : T → Set G := fun t ↦ (((t : H) : G) * x) • (H : Set G)
  let ty : T → Set G := fun t ↦ (((μ t : H) : G) * y) • (H : Set G)
  let tz : T → Set G := fun t ↦ (((t : H) : G) * z) • (H : Set G)
  have htx : Set.BijOn tx Set.univ cosetsD := hbij_from_trans hxD hTcommon.isComplement_left
  have hty : Set.BijOn ty Set.univ cosetsD :=
    (hbij_from_trans hyD hTy.isComplement_left).comp μ.bijective.bijOn_univ
  have htz : Set.BijOn tz Set.univ cosetsD := hbij_from_trans hzD hTcommon.isComplement_right
  have hmul : ∀ t : T, tz t ⊆ tx t * ty t := fun t _ ⟨h, hh, hheq⟩ ↦ by
    refine ⟨((t : H) : G) * x * ((μ t : H) : G)⁻¹,
      ⟨((μ t : H) : G)⁻¹, H.inv_mem (μ t : H).property, rfl⟩,
      ((μ t : H) : G) * y * h, ⟨h, hh, rfl⟩, ?_⟩
    dsimp only at hheq ⊢
    rw [← hheq, ← hxy, smul_eq_mul]; group
  let Rcos : Type _ := {r : Quotient (QuotientGroup.rightRel H) //
    Quotient.mk'' ⁻¹' {r} ⊆ D}
  let Lcos : Type _ := {q : G ⧸ H // ((↑) : G → G ⧸ H) ⁻¹' {q} ⊆ D}
  have hcard_LR : Nat.card Lcos = Nat.card Rcos := by
    have h1 := Nat.card_congr (Subgroup.doubleCosetLeftCosetEquiv H H g)
    have h2 := Nat.card_congr (Subgroup.doubleCosetRightCosetEquiv H H g)
    have h3 : Nat.card (H ⧸ (H ⊓ H.map (MulAut.conj g : G →* G)).subgroupOf H) =
        Nat.card (H ⧸ (H ⊓ H.map (MulAut.conj g⁻¹ : G →* G)).subgroupOf H) := by
      rw [← Subgroup.index_eq_card, ← Subgroup.index_eq_card]
      change (H ⊓ H.map (MulAut.conj g : G →* G)).relIndex H =
        (H ⊓ H.map (MulAut.conj g⁻¹ : G →* G)).relIndex H
      rw [Subgroup.inf_relIndex_left, Subgroup.inf_relIndex_left]
      exact Subgroup.relIndex_map_conj_eq_of_index_eq (rfl : H.index = H.index) g
    exact h1.symm.trans (h3.trans h2)
  have hcard_TL : Nat.card T = Nat.card Lcos := by
    let eTL : T ≃ Lcos :=
      { toFun := fun t ↦ ⟨((((μ t : H) : G) * y : G) : G ⧸ H), fun w hw ↦ by
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hw
          have hmem : w ∈ ty t := by
            rw [mem_leftCoset_iff]; exact QuotientGroup.eq.mp hw.symm
          obtain ⟨s, hs, hse⟩ := hty.mapsTo (Set.mem_univ t)
          rw [hse] at hmem
          obtain ⟨k, hk, hkeq⟩ := hmem
          rw [← hkeq]
          exact hD_right s hs k hk⟩
        invFun := fun q ↦ by
          have hqD : q.val.out ∈ D := q.property (by simp)
          exact (hty.surjOn ⟨q.val.out, hqD, rfl⟩).choose
        left_inv := fun t ↦ by
          dsimp only
          set q : G ⧸ H := ((((μ t : H) : G) * y : G) : G ⧸ H)
          have hqD : q.out ∈ D := by
            have hmem : q.out ∈ ty t := by
              rw [mem_leftCoset_iff]; exact QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm
            obtain ⟨s, hs, hse⟩ := hty.mapsTo (Set.mem_univ t)
            rw [hse] at hmem
            obtain ⟨k, hk, hkeq⟩ := hmem
            rw [← hkeq]
            exact hD_right s hs k hk
          have hspec := (hty.surjOn ⟨q.out, hqD, rfl⟩).choose_spec.2
          have hqcos : q.out • (H : Set G) = ty t := by
            rw [leftCoset_eq_iff]; exact QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
          exact hty.injOn (Set.mem_univ _) (Set.mem_univ _) (hspec.trans hqcos)
        right_inv := fun q ↦ by
          apply Subtype.ext
          have hqD : q.val.out ∈ D := q.property (by simp)
          have hspec := (hty.surjOn ⟨q.val.out, hqD, rfl⟩).choose_spec.2
          change ((((μ _ : H) : G) * y : G) : G ⧸ H) = q.val
          rw [← QuotientGroup.out_eq' q.val, QuotientGroup.eq]
          exact (leftCoset_eq_iff H).mp hspec }
    exact Nat.card_congr eTL
  let _ := Fintype.ofFinite Rcos
  let eTR : T ≃ Rcos := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_TL, hcard_LR])
  have hinter : ∀ t : T, (ty t ∩ (Quotient.mk'' ⁻¹' {(eTR t).val})).Nonempty := fun t ↦ by
    have h1 : ((μ t : H) : G) * y ∈ D := hD_left y hyD (μ t : H) (μ t : H).property
    have h2 : (eTR t).val.out ∈ D := (eTR t).property (by simp)
    obtain ⟨w, hwL, hwR⟩ := Subgroup.leftCoset_inter_rightCoset_nonempty_of_mem_doubleCoset h1 h2
    refine ⟨w, hwL, ?_⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← Quotient.out_eq' (eTR t).val, Quotient.eq'',
      QuotientGroup.rightRel_apply]
    simpa using H.inv_mem ((mem_rightCoset_iff _).mp hwR)
  let yRep : T → G := fun t ↦ (hinter t).choose
  have hyRep_mem : ∀ t, yRep t ∈ ty t := fun t ↦ (hinter t).choose_spec.1
  have hyRep_rcos : ∀ t,
      (Quotient.mk'' (yRep t) : Quotient (QuotientGroup.rightRel H)) = (eTR t).val :=
    fun t ↦ Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hinter t).choose_spec.2)
  have hy_right : ∀ s ∈ D, ∃! q : H × T, (q.1 : G) * yRep q.2 = s := fun s hsD ↦ by
    let r : Rcos := ⟨Quotient.mk'' s, fun w hw ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff, Quotient.eq'',
        QuotientGroup.rightRel_apply] at hw
      have hmem : w ∈ MulOpposite.op s • (H : Set G) := by
        rw [mem_rightCoset_iff]; simpa using H.inv_mem hw
      exact Subgroup.rightCoset_subset_doubleCoset hsD hmem⟩
    let t₀ : T := eTR.symm r
    have hrel : QuotientGroup.rightRel H (yRep t₀) s := by
      rw [← Quotient.eq'', hyRep_rcos t₀, eTR.apply_symm_apply]
    have hs_inv : s * (yRep t₀)⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp hrel
    refine ⟨(⟨s * (yRep t₀)⁻¹, hs_inv⟩, t₀), by simp [mul_assoc], fun ⟨h, t⟩ hht ↦ ?_⟩
    have hr_eq : (eTR t).val = r.val := by
      rw [← hyRep_rcos t, Quotient.eq'', QuotientGroup.rightRel_apply, ← hht]
      simp [mul_assoc]
    have ht_eq : t = t₀ := eTR.injective (Subtype.ext hr_eq |>.trans (eTR.apply_symm_apply r).symm)
    subst ht_eq
    have hh_eq : (h : G) = s * (yRep t₀)⁻¹ := by rw [← hht, mul_inv_cancel_right]
    exact Prod.ext (Subtype.ext hh_eq) rfl
  obtain ⟨θH, hθH⟩ := hH
  obtain ⟨hθ1, h1_fix, -⟩ := hθH.mul_inv_one
  let φ : H → H := fun h ↦ θH h * (θH 1)⁻¹
  have htripleH : IsCompleteMappingTriple (Set.univ : Set H) id φ (fun h ↦ h * φ h) :=
    hθ1.isCompleteMappingTriple_univ
  have hφ1 : φ 1 = 1 := h1_fix
  obtain ⟨A, B, C, htriple, -⟩ := exists_isCompleteMappingTriple_local_wilcox H
    hD_right hD_left htripleH tx ty tz htx hty htz hmul
    yRep hyRep_mem hy_right 1 ⟨rfl, hφ1, by simp [hφ1]⟩ (fun _ ↦ False) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ h ↦ False.elim h)
  exact HasCompleteMappingTriple.of_triple htriple

/-- **Disjoint patching of complete mapping triples**: if a family of pairwise disjoint subsets
$S_i \subseteq G$ ($i \in s$) each admits a complete mapping triple, then so does their union
$\bigcup_{i \in s} S_i$. -/
theorem hasCompleteMappingTriple_biUnion {ι : Type*} (s : Set ι) (S : ι → Set G)
    (hdisj : s.PairwiseDisjoint S)
    (hS : ∀ i ∈ s, HasCompleteMappingTriple (S i)) :
    HasCompleteMappingTriple (⋃ i ∈ s, S i) := by
  classical
  let I : Type _ := Σ i : s, S i.val
  let A : I → G := fun p ↦ (hS p.1.val p.1.property).choose p.2
  let B : I → G := fun p ↦ (hS p.1.val p.1.property).choose_spec.choose p.2
  let C : I → G := fun p ↦ (hS p.1.val p.1.property).choose_spec.choose_spec.choose p.2
  have hspec : ∀ i : s, IsCompleteMappingTriple (S i.val)
      (fun x ↦ A ⟨i, x⟩) (fun x ↦ B ⟨i, x⟩) (fun x ↦ C ⟨i, x⟩) :=
    fun i ↦ (hS i.val i.property).choose_spec.choose_spec.choose_spec
  have hbij : ∀ (F : I → G), (∀ i : s, Set.BijOn (fun x ↦ F ⟨i, x⟩) Set.univ (S i.val)) →
      Set.BijOn F Set.univ (⋃ i ∈ s, S i) := fun F hF ↦ by
    refine ⟨fun ⟨i, x⟩ _ ↦ Set.mem_biUnion i.property ((hF i).mapsTo (Set.mem_univ x)),
      fun ⟨i₁, x₁⟩ _ ⟨i₂, x₂⟩ _ heq ↦ ?_, fun g hg ↦ ?_⟩
    · have hm1 : F ⟨i₁, x₁⟩ ∈ S i₁.val := (hF i₁).mapsTo (Set.mem_univ x₁)
      have hm2 : F ⟨i₁, x₁⟩ ∈ S i₂.val := heq ▸ (hF i₂).mapsTo (Set.mem_univ x₂)
      have hi : i₁ = i₂ := Subtype.ext <| by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj i₁.property i₂.property hne) hm1 hm2
      subst hi
      exact congrArg (Sigma.mk i₁) ((hF i₁).injOn (Set.mem_univ x₁) (Set.mem_univ x₂) heq)
    · obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.mp hg
      obtain ⟨x, -, hx⟩ := (hF ⟨i, hi⟩).surjOn hgi
      exact ⟨⟨⟨i, hi⟩, x⟩, Set.mem_univ _, hx⟩
  exact HasCompleteMappingTriple.of_triple
    ⟨hbij A fun i ↦ (hspec i).1, hbij B fun i ↦ (hspec i).2.1,
      hbij C fun i ↦ (hspec i).2.2.1, fun ⟨i, x⟩ ↦ (hspec i).2.2.2 x⟩

/-- **Patching with a preserved triple**: given a complete mapping triple $(A_0, B_0, C_0)$ on a
subset $S_0 \subseteq G$ and a complete mapping triple on $S_0^c$, there exists a complete mapping
$\theta : G \to G$ satisfying $\theta(A_0(i)) = B_0(i)$ for all $i$. -/
theorem exists_isCompleteMapping_eqOn_of_partition {I : Type*} {S₀ : Set G}
    {A₀ B₀ C₀ : I → G} (h₀ : IsCompleteMappingTriple S₀ A₀ B₀ C₀)
    (hcompl : HasCompleteMappingTriple S₀ᶜ) :
    ∃ θ : G → G, IsCompleteMapping θ ∧ ∀ i, θ (A₀ i) = B₀ i := by
  obtain ⟨A₁, B₁, C₁, h₁⟩ := hcompl
  let A : I ⊕ ↥S₀ᶜ → G := Sum.elim A₀ A₁
  let B : I ⊕ ↥S₀ᶜ → G := Sum.elim B₀ B₁
  let C : I ⊕ ↥S₀ᶜ → G := Sum.elim C₀ C₁
  have hbij : ∀ (f₀ : I → G) (f₁ : ↥S₀ᶜ → G),
      Set.BijOn f₀ Set.univ S₀ → Set.BijOn f₁ Set.univ S₀ᶜ →
      Set.BijOn (Sum.elim f₀ f₁) Set.univ Set.univ := fun f₀ f₁ hf₀ hf₁ ↦ by
    refine ⟨fun _ _ ↦ trivial, fun u₁ _ u₂ _ heq ↦ ?_, fun g _ ↦ ?_⟩
    · rcases u₁ with i₁ | j₁ <;> rcases u₂ with i₂ | j₂
      · exact congrArg Sum.inl (hf₀.injOn (Set.mem_univ i₁) (Set.mem_univ i₂) heq)
      · have h0 : f₀ i₁ ∈ S₀ := hf₀.mapsTo (Set.mem_univ i₁)
        have h1 : f₁ j₂ ∈ S₀ᶜ := hf₁.mapsTo (Set.mem_univ j₂)
        have heq' : f₀ i₁ = f₁ j₂ := heq
        exact False.elim (h1 (heq' ▸ h0))
      · have h0 : f₀ i₂ ∈ S₀ := hf₀.mapsTo (Set.mem_univ i₂)
        have h1 : f₁ j₁ ∈ S₀ᶜ := hf₁.mapsTo (Set.mem_univ j₁)
        have heq' : f₁ j₁ = f₀ i₂ := heq
        exact False.elim (h1 (heq'.symm ▸ h0))
      · exact congrArg Sum.inr (hf₁.injOn (Set.mem_univ j₁) (Set.mem_univ j₂) heq)
    · by_cases hg : g ∈ S₀
      · obtain ⟨i, -, hi⟩ := hf₀.surjOn hg
        exact ⟨Sum.inl i, trivial, hi⟩
      · obtain ⟨j, -, hj⟩ := hf₁.surjOn hg
        exact ⟨Sum.inr j, trivial, hj⟩
  have htriple : IsCompleteMappingTriple (Set.univ : Set G) A B C :=
    ⟨hbij A₀ A₁ h₀.1 h₁.1, hbij B₀ B₁ h₀.2.1 h₁.2.1, hbij C₀ C₁ h₀.2.2.1 h₁.2.2.1,
      fun u ↦ by
        rcases u with i | j
        · exact h₀.2.2.2 i
        · exact h₁.2.2.2 j⟩
  obtain ⟨θ, hθ, hθ_eq⟩ := htriple.exists_isCompleteMapping_eq
  exact ⟨θ, hθ, fun i ↦ hθ_eq (Sum.inl i)⟩

end Lifting

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `Multiplicative (ZMod 3)` admits a complete mapping. -/
theorem hasCompleteMapping_multiplicative_zmod_three :
    HasCompleteMapping (Multiplicative (ZMod 3)) :=
  hasCompleteMapping_of_odd_card (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide)

/-- Negative `[Nontrivial]` witness: `Multiplicative (ZMod 2)` admits no complete mapping. -/
theorem not_hasCompleteMapping_multiplicative_zmod_two :
    ¬ HasCompleteMapping (Multiplicative (ZMod 2)) :=
  not_hasCompleteMapping_of_index_two_odd (H := ⊥)
    (by rw [Subgroup.index_bot, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    (by rw [Nat.card_unique]; exact odd_one)

/-- Negative `[Nontrivial]` witness: $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$ admits no complete
mapping (via its index-$2$ odd-order alternating subgroup $A_3$). -/
theorem not_hasCompleteMapping_perm_fin_three :
    ¬ HasCompleteMapping (Equiv.Perm (Fin 3)) := by
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hcardA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hidx : (alternatingGroup (Fin 3)).index = 2 := by
    have hmul := (alternatingGroup (Fin 3)).card_mul_index
    rw [hcardA, hcardG] at hmul
    omega
  exact not_hasCompleteMapping_of_index_two_odd hidx (by rw [hcardA]; decide)

end Witnesses

end Group

end PaperLib

end
