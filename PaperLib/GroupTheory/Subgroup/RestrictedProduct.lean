module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic

import Mathlib.Data.Fintype.Perm

/-!
# Restricted Direct Products and Internal Subgroup Decompositions

This module develops the purely algebraic theory of the restricted direct product
$\prod'_{i \in \iota} G_i := \Pi^{\mathrm{r}}_i\, [G_i, \bot]$ of an arbitrary indexed family of
(possibly non-abelian) groups, without any topological assumptions, together with its canonical
universal property and internal subgroup recognition theory:

- **Finite-support predicate and restricted coproduct**: `PaperLib.RestrictedProduct.finite_ne_one`
  establishes that every element of `Πʳ i, [G i, (⊥ : Subgroup (G i))]` has finite support
  `{i | x i ≠ 1}.Finite`, and `PaperLib.RestrictedProduct.noncommCoprod` constructs the canonical
  homomorphism `(Πʳ i, [G i, (⊥ : Subgroup (G i))]) →* M` induced by pairwise-commuting
  homomorphisms `φ : ∀ i, G i →* M`, with defining characterization `noncommCoprod_def`,
  generator formula `noncommCoprod_mulSingle`, range formula `noncommCoprod_range`, elementwise
  centrality `commute_noncommCoprod`, composition naturality `comp_noncommCoprod`, injectivity
  criteria `injective_noncommCoprod_of_iSupIndep` and `injective_noncommCoprod_iff`, and full
  universal bijection `noncommCoprodEquiv`.
- **Canonical summands and index functoriality**: `PaperLib.RestrictedProduct.summand` defines the
  coordinate factor subgroups `(mulSingleMonoidHom _ i).range`, proved pairwise commuting,
  supremum-independent (`PaperLib.RestrictedProduct.iSupIndep_summand`), and generating the whole
  group (`PaperLib.RestrictedProduct.iSup_summand_eq_top`), alongside the finite-index collapse
  `PaperLib.RestrictedProduct.equivPiOfFinite`, predicate splitting
  `PaperLib.RestrictedProduct.subprodMulEquiv`, and index reindexing
  `PaperLib.RestrictedProduct.congrIndexMulEquiv`.
- **Subgroup lattice helpers and internal recognition**:
  `PaperLib.Subgroup.mem_iSup_iff_exists_finset` and
  `PaperLib.Subgroup.exists_finset_le_biSup_of_fg` extract finite subfamilies from indexed joins
  (especially for finitely generated subgroups), `PaperLib.Subgroup.commute_sup_right`,
  `PaperLib.Subgroup.commute_iSup_right`, and `PaperLib.Subgroup.commute_biSup_right` extend
  elementwise commutation across subgroup joins, `PaperLib.Subgroup.coeRestrictedHom` maps
  `Πʳ i, [H i, (⊥ : Subgroup (H i))]` into an ambient group `G` for a pairwise-commuting family
  `H : ι → Subgroup G` (with exact kernel/range and bijectivity criteria
  `PaperLib.Subgroup.coeRestrictedHom_injective_iff` and
  `PaperLib.Subgroup.coeRestrictedHom_bijective_iff`), and `PaperLib.Subgroup.restrictedMulEquiv`
  packages internal restricted-product recognition `(Πʳ i, [H i, (⊥ : Subgroup (H i))]) ≃* G`.
- **Non-abelian witnesses**: positive and negative `[Nontrivial]` witnesses built from
  `Equiv.Perm (Fin 3)` (including infinite-index decompositions, failure of injectivity without
  `iSupIndep`, failure of `noncommCoprod` without pairwise commutation, and failure of finite
  subfamily exhaustion without `Subgroup.FG`).

## Main declarations

- `PaperLib.RestrictedProduct.finite_ne_one`, `PaperLib.RestrictedProduct.noncommCoprod`,
  `PaperLib.RestrictedProduct.noncommCoprod_def`,
  `PaperLib.RestrictedProduct.noncommCoprod_mulSingle`,
  `PaperLib.RestrictedProduct.noncommCoprod_range`,
  `PaperLib.RestrictedProduct.commute_noncommCoprod`,
  `PaperLib.RestrictedProduct.injective_noncommCoprod_of_iSupIndep`,
  `PaperLib.RestrictedProduct.injective_noncommCoprod_iff`,
  `PaperLib.RestrictedProduct.comp_noncommCoprod`,
  `PaperLib.RestrictedProduct.noncommCoprodEquiv`.
- `PaperLib.RestrictedProduct.summand`, `PaperLib.RestrictedProduct.commute_summand`,
  `PaperLib.RestrictedProduct.pairwise_commute_summand`,
  `PaperLib.RestrictedProduct.iSupIndep_summand`,
  `PaperLib.RestrictedProduct.iSup_summand_eq_top`.
- `PaperLib.RestrictedProduct.equivPiOfFinite`, `PaperLib.RestrictedProduct.subprodMulEquiv`,
  `PaperLib.RestrictedProduct.congrIndexMulEquiv`.
- `PaperLib.Subgroup.mem_iSup_iff_exists_finset`,
  `PaperLib.Subgroup.exists_finset_le_biSup_of_fg`, `PaperLib.Subgroup.commute_sup_right`,
  `PaperLib.Subgroup.commute_iSup_right`, `PaperLib.Subgroup.commute_biSup_right`.
- `PaperLib.Subgroup.coeRestrictedHom`, `PaperLib.Subgroup.coeRestrictedHom_mulSingle`,
  `PaperLib.Subgroup.coeRestrictedHom_range`,
  `PaperLib.Subgroup.coeRestrictedHom_injective_iff`,
  `PaperLib.Subgroup.coeRestrictedHom_bijective_iff`, `PaperLib.Subgroup.restrictedMulEquiv`.
- `PaperLib.RestrictedProduct.restrictedMulEquiv_perm_fin_three_prod`,
  `PaperLib.RestrictedProduct.injective_coeRestrictedHom_nat_perm_fin_three`,
  `PaperLib.RestrictedProduct.not_injective_coeRestrictedHom_zpowers_perm_fin_three`,
  `PaperLib.RestrictedProduct.not_pairwise_commute_perm_fin_three`,
  `PaperLib.RestrictedProduct.not_exists_finset_top_le_biSup_summand_nat_perm_fin_three`.

## References

* George M. Bergman, *An elementary result on infinite and finite direct sums of modules*,
  arXiv:2208.06511 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped RestrictedProduct

namespace PaperLib

/-! ### Subgroup lattice finiteness and commutation helpers -/

namespace Subgroup

section LatticeCommute

variable {G : Type*} [Group G]

/-- An element $x \in G$ lies in the indexed join $\bigsqcup_{i \in \iota} H_i$ if and only if
it already lies in the join $\bigsqcup_{i \in s} H_i$ over some finite subset $s \subseteq \iota$.
-/
theorem mem_iSup_iff_exists_finset {ι : Type*} (H : ι → Subgroup G) {x : G} :
    x ∈ ⨆ i, H i ↔ ∃ s : Finset ι, x ∈ ⨆ i ∈ s, H i := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨s, hs⟩ ↦ (iSup₂_le fun i _ ↦ le_iSup H i) hs⟩
  let K : Subgroup G :=
    { carrier := {y : G | ∃ s : Finset ι, y ∈ ⨆ i ∈ s, H i}
      one_mem' := ⟨∅, one_mem _⟩
      mul_mem' := by
        rintro a b ⟨s, hs⟩ ⟨t, ht⟩
        refine ⟨s ∪ t, mul_mem ?_ ?_⟩
        · exact (iSup₂_le fun i hi ↦
            le_iSup₂ (f := fun i _ ↦ H i) i (Finset.mem_union_left t hi)) hs
        · exact (iSup₂_le fun i hi ↦
            le_iSup₂ (f := fun i _ ↦ H i) i (Finset.mem_union_right s hi)) ht
      inv_mem' := by
        rintro a ⟨s, hs⟩
        exact ⟨s, inv_mem hs⟩ }
  have hle : ⨆ i, H i ≤ K := iSup_le fun i y hy ↦
    ⟨{i}, le_iSup₂ (f := fun j _ ↦ H j) i (Finset.mem_singleton_self i) hy⟩
  exact hle hx

/-- Any finitely generated subgroup $K \le \bigsqcup_{i \in \iota} H_i$ is contained in the join
$\bigsqcup_{i \in s} H_i$ over a finite subset $s \subseteq \iota$. -/
theorem exists_finset_le_biSup_of_fg {ι : Type*} (H : ι → Subgroup G) {K : Subgroup G}
    (hK : K.FG) (hKle : K ≤ ⨆ i, H i) :
    ∃ s : Finset ι, K ≤ ⨆ i ∈ s, H i := by
  classical
  obtain ⟨S, rfl, hS⟩ := (_root_.Subgroup.fg_iff K).mp hK
  have hmem : ∀ g ∈ hS.toFinset, ∃ sg : Finset ι, g ∈ ⨆ i ∈ sg, H i := fun g hg ↦
    (mem_iSup_iff_exists_finset H).mp (hKle (Subgroup.subset_closure ((hS.mem_toFinset).mp hg)))
  choose sg hsg using hmem
  refine ⟨hS.toFinset.biUnion fun g ↦ if hg : g ∈ hS.toFinset then sg g hg else ∅,
    (Subgroup.closure_le _).mpr fun g hgS ↦ ?_⟩
  have hgFin : g ∈ hS.toFinset := hS.mem_toFinset.mpr hgS
  refine (iSup₂_le fun i hi ↦ le_iSup₂ (f := fun j _ ↦ H j) i ?_) (hsg g hgFin)
  refine Finset.mem_biUnion.mpr ⟨g, hgFin, ?_⟩
  simp [hgFin, hi]

/-- If every element of $H$ commutes with every element of $K_1$ and with every element of $K_2$,
then every element of $H$ commutes with every element of $K_1 \sqcup K_2$. -/
theorem commute_sup_right {H K₁ K₂ : Subgroup G}
    (h₁ : ∀ x ∈ H, ∀ y ∈ K₁, Commute x y)
    (h₂ : ∀ x ∈ H, ∀ z ∈ K₂, Commute x z) :
    ∀ x ∈ H, ∀ y ∈ K₁ ⊔ K₂, Commute x y := by
  intro x hx y hy
  have hle : K₁ ⊔ K₂ ≤ Subgroup.centralizer {x} :=
    sup_le
      (fun a ha ↦ Subgroup.mem_centralizer_singleton_iff.mpr (h₁ x hx a ha).symm.eq)
      (fun b hb ↦ Subgroup.mem_centralizer_singleton_iff.mpr (h₂ x hx b hb).symm.eq)
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hle hy)).symm

/-- If every element of $H_1$ and every element of $H_2$ commute with every element of $K$, then
every element of $H_1 \sqcup H_2$ commutes with every element of $K$. -/
theorem commute_sup_left {H₁ H₂ K : Subgroup G}
    (h₁ : ∀ x ∈ H₁, ∀ y ∈ K, Commute x y)
    (h₂ : ∀ x ∈ H₂, ∀ y ∈ K, Commute x y) :
    ∀ x ∈ H₁ ⊔ H₂, ∀ y ∈ K, Commute x y :=
  fun x hx y hy ↦ (commute_sup_right (fun y hy x hx ↦ (h₁ x hx y hy).symm)
    (fun y hy x hx ↦ (h₂ x hx y hy).symm) y hy x hx).symm

/-- If every element of $H$ commutes with every element of each $K_i$, then every element of $H$
commutes with every element of $\bigsqcup_i K_i$. -/
theorem commute_iSup_right {ι : Sort*} {H : Subgroup G} {K : ι → Subgroup G}
    (h : ∀ i, ∀ x ∈ H, ∀ y ∈ K i, Commute x y) :
    ∀ x ∈ H, ∀ y ∈ ⨆ i, K i, Commute x y := by
  intro x hx y hy
  have hle : ⨆ i, K i ≤ Subgroup.centralizer {x} :=
    iSup_le fun i z hz ↦ Subgroup.mem_centralizer_singleton_iff.mpr (h i x hx z hz).symm.eq
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hle hy)).symm

/-- If every element of each $H_i$ commutes with every element of $K$, then every element of
$\bigsqcup_i H_i$ commutes with every element of $K$. -/
theorem commute_iSup_left {ι : Sort*} {H : ι → Subgroup G} {K : Subgroup G}
    (h : ∀ i, ∀ x ∈ H i, ∀ y ∈ K, Commute x y) :
    ∀ x ∈ ⨆ i, H i, ∀ y ∈ K, Commute x y :=
  fun x hx y hy ↦ (commute_iSup_right (fun i y hy x hx ↦ (h i x hx y hy).symm) y hy x hx).symm

/-- If every element of $H$ commutes with every element of $K_i$ whenever $p(i)$ holds, then every
element of $H$ commutes with every element of $\bigsqcup_{i : p(i)} K_i$. -/
theorem commute_biSup_right {ι : Sort*} {p : ι → Prop} {H : Subgroup G} {K : ι → Subgroup G}
    (h : ∀ i, p i → ∀ x ∈ H, ∀ y ∈ K i, Commute x y) :
    ∀ x ∈ H, ∀ y ∈ ⨆ (i) (_ : p i), K i, Commute x y :=
  fun x hx y hy ↦
    commute_iSup_right (K := fun i ↦ ⨆ (_ : p i), K i)
      (fun i x hx y hy ↦ commute_iSup_right (fun hi ↦ h i hi) x hx y hy) x hx y hy

/-- If every element of $H_i$ commutes with every element of $K$ whenever $p(i)$ holds, then every
element of $\bigsqcup_{i : p(i)} H_i$ commutes with every element of $K$. -/
theorem commute_biSup_left {ι : Sort*} {p : ι → Prop} {H : ι → Subgroup G} {K : Subgroup G}
    (h : ∀ i, p i → ∀ x ∈ H i, ∀ y ∈ K, Commute x y) :
    ∀ x ∈ ⨆ (i) (_ : p i), H i, ∀ y ∈ K, Commute x y :=
  fun x hx y hy ↦
    (commute_biSup_right (fun i hi y hy x hx ↦ (h i hi x hx y hy).symm) y hy x hx).symm

end LatticeCommute

end Subgroup

/-! ### Finite support, restricted coproducts, and canonical summands -/

namespace RestrictedProduct

open _root_.RestrictedProduct

section NoncommCoprod

open scoped Function

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- Every element of the restricted direct product $\prod'_{i \in \iota} G_i$ has only finitely many
non-identity coordinates. -/
theorem finite_ne_one (x : Πʳ i, [G i, (⊥ : Subgroup (G i))]) :
    {i | x i ≠ 1}.Finite := by
  simpa only [SetLike.mem_coe, Subgroup.mem_bot] using Filter.eventually_cofinite.mp x.eventually

/-- Shrinking a `Finset.noncommProd` to a subset outside which all factors equal `1`. -/
private theorem finset_noncommProd_eq_of_subset {M : Type*} [Monoid M]
    {s t : Finset ι} (hst : s ⊆ t) (f : ι → M)
    (ht : ∀ i ∈ t, i ∉ s → f i = 1) (comm : (t : Set ι).Pairwise (Commute on f)) :
    t.noncommProd f comm = s.noncommProd f (comm.mono hst) := by
  classical
  have hEq : (t \ s) ∪ s = t := Finset.sdiff_union_of_subset hst
  have hdisj : Disjoint (t \ s) s := Finset.sdiff_disjoint
  have hcomm' : ((t \ s ∪ s : Finset ι) : Set ι).Pairwise (Commute on f) :=
    fun i hi j hj hij ↦ comm (hEq ▸ hi) (hEq ▸ hj) hij
  have hsplit := Finset.noncommProd_union_of_disjoint hdisj f hcomm'
  have hleft : t.noncommProd f comm = ((t \ s) ∪ s).noncommProd f hcomm' :=
    Finset.noncommProd_congr hEq.symm (fun _ _ ↦ rfl) comm
  rw [hleft, hsplit]
  have hprod_one :
      (t \ s).noncommProd f (hcomm'.mono (Finset.coe_subset.2 Finset.subset_union_left)) = 1 := by
    rw [Finset.noncommProd_eq_pow_card _ f _ 1]
    · exact one_pow _
    · intro i hi
      rw [Finset.mem_sdiff] at hi
      exact ht i hi.1 hi.2
  rw [hprod_one, one_mul]

section MonoidTarget

variable {M : Type*} [Monoid M]

/-- The canonical homomorphism from the restricted direct product
$\prod'_{i \in \iota} G_i$ into a monoid $M$, induced by a family of homomorphisms
$\varphi_i : G_i \to M$ whose images commute pairwise. -/
noncomputable def noncommCoprod (φ : ∀ i, G i →* M)
    (hcomm : Pairwise fun i j ↦ ∀ x y, Commute (φ i x) (φ j y)) :
    (Πʳ i, [G i, (⊥ : Subgroup (G i))]) →* M where
  toFun x :=
    (finite_ne_one x).toFinset.noncommProd (fun i ↦ φ i (x i)) fun _ _ _ _ hij ↦ hcomm hij _ _
  map_one' := by
    have hsub : (finite_ne_one (1 : Πʳ i, [G i, (⊥ : Subgroup (G i))])).toFinset = ∅ := by
      ext i
      simp
    simp only [hsub, Finset.noncommProd_empty]
  map_mul' x y := by
    classical
    let s := (finite_ne_one x).toFinset ∪ (finite_ne_one y).toFinset
    have hx_eq :
        (finite_ne_one x).toFinset.noncommProd (fun i ↦ φ i (x i))
          (fun _ _ _ _ hij ↦ hcomm hij _ _) =
        s.noncommProd (fun i ↦ φ i (x i)) (fun _ _ _ _ hij ↦ hcomm hij _ _) := by
      symm
      refine finset_noncommProd_eq_of_subset Finset.subset_union_left _ (fun i _ hi ↦ ?_) _
      have hxi : x i = 1 := by
        by_contra hne
        exact hi ((finite_ne_one x).mem_toFinset.mpr hne)
      rw [hxi, map_one]
    have hy_eq :
        (finite_ne_one y).toFinset.noncommProd (fun i ↦ φ i (y i))
          (fun _ _ _ _ hij ↦ hcomm hij _ _) =
        s.noncommProd (fun i ↦ φ i (y i)) (fun _ _ _ _ hij ↦ hcomm hij _ _) := by
      symm
      refine finset_noncommProd_eq_of_subset Finset.subset_union_right _ (fun i _ hi ↦ ?_) _
      have hyi : y i = 1 := by
        by_contra hne
        exact hi ((finite_ne_one y).mem_toFinset.mpr hne)
      rw [hyi, map_one]
    have hxy_sub : (finite_ne_one (x * y)).toFinset ⊆ s := by
      intro i hi
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mul_apply] at hi
      by_contra hnis
      have hxi : x i = 1 := by
        by_contra hne
        exact hnis (Finset.mem_union_left (finite_ne_one y).toFinset
          ((finite_ne_one x).mem_toFinset.mpr hne))
      have hyi : y i = 1 := by
        by_contra hne
        exact hnis (Finset.mem_union_right (finite_ne_one x).toFinset
          ((finite_ne_one y).mem_toFinset.mpr hne))
      exact hi (by rw [hxi, hyi, mul_one])
    have hxy_eq' :
        (finite_ne_one (x * y)).toFinset.noncommProd (fun i ↦ φ i ((x * y) i))
          (fun _ _ _ _ hij ↦ hcomm hij _ _) =
        s.noncommProd ((fun i ↦ φ i (x i)) * (fun i ↦ φ i (y i)))
          (Finset.noncommProd_mul_distrib_aux
            (fun _ _ _ _ hij ↦ hcomm hij _ _)
            (fun _ _ _ _ hij ↦ hcomm hij _ _)
            (fun _ _ _ _ hij ↦ hcomm hij _ _)) := by
      refine (finset_noncommProd_eq_of_subset hxy_sub (fun i ↦ φ i ((x * y) i)) (fun i _ hi ↦ ?_)
        (fun _ _ _ _ hij ↦ hcomm hij _ _)).symm.trans ?_
      · have hxyi : (x * y) i = 1 := by
          by_contra hne
          exact hi ((finite_ne_one (x * y)).mem_toFinset.mpr hne)
        rw [hxyi, map_one]
      · refine Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _
        rw [Pi.mul_apply, mul_apply, map_mul]
    rw [hxy_eq', hx_eq, hy_eq]
    exact Finset.noncommProd_mul_distrib (fun i ↦ φ i (x i)) (fun i ↦ φ i (y i))
      (fun _ _ _ _ hij ↦ hcomm hij _ _) (fun _ _ _ _ hij ↦ hcomm hij _ _)
      (fun _ _ _ _ hij ↦ hcomm hij _ _)

/-- Definitional equation for `PaperLib.RestrictedProduct.noncommCoprod`. -/
theorem noncommCoprod_def (φ : ∀ i, G i →* M)
    (hcomm : Pairwise fun i j ↦ ∀ x y, Commute (φ i x) (φ j y))
    (x : Πʳ i, [G i, (⊥ : Subgroup (G i))]) :
    noncommCoprod φ hcomm x =
      (finite_ne_one x).toFinset.noncommProd (fun i ↦ φ i (x i))
        fun _ _ _ _ hij ↦ hcomm hij _ _ := by
  rfl

/-- Evaluating `noncommCoprod` using any finite superset of the non-identity coordinates of `x`. -/
theorem noncommCoprod_eq_noncommProd (φ : ∀ i, G i →* M)
    {hcomm : Pairwise fun i j ↦ ∀ x y, Commute (φ i x) (φ j y)}
    {x : Πʳ i, [G i, (⊥ : Subgroup (G i))]} {s : Finset ι}
    (hs : ∀ i, x i ≠ 1 → i ∈ s) :
    noncommCoprod φ hcomm x =
      s.noncommProd (fun i ↦ φ i (x i)) fun _ _ _ _ hij ↦ hcomm hij _ _ := by
  have hsub : (finite_ne_one x).toFinset ⊆ s := fun i hi ↦
    hs i (((finite_ne_one x).mem_toFinset).mp hi)
  rw [noncommCoprod_def]
  refine (finset_noncommProd_eq_of_subset hsub (fun i ↦ φ i (x i)) (fun i _ hi ↦ ?_)
    (fun _ _ _ _ hij ↦ hcomm hij _ _)).symm
  have hxi : x i = 1 := by
    by_contra hne
    exact hi ((finite_ne_one x).mem_toFinset.mpr hne)
  rw [hxi, map_one]

/-- On a single-coordinate element `mulSingle _ i y`, `noncommCoprod` reduces to `φ i y`. -/
@[simp, grind =]
theorem noncommCoprod_mulSingle [DecidableEq ι] (φ : ∀ i, G i →* M)
    {hcomm : Pairwise fun i j ↦ ∀ x y, Commute (φ i x) (φ j y)}
    (i : ι) (y : G i) :
    noncommCoprod φ hcomm (mulSingle (fun j ↦ (⊥ : Subgroup (G j))) i y) = φ i y := by
  rw [noncommCoprod_eq_noncommProd φ (s := {i}) fun j hj ↦ ?_]
  · rw [Finset.noncommProd_singleton, mulSingle_eq_same]
  · by_contra hji
    exact hj (mulSingle_eq_of_ne _ y (Finset.mem_singleton.not.mp hji))

/-- Any element `m : M` commuting with every image `φ i y` commutes with `noncommCoprod φ hcomm x`.
-/
theorem commute_noncommCoprod (φ : ∀ i, G i →* M)
    {hcomm : Pairwise fun i j ↦ ∀ x y, Commute (φ i x) (φ j y)}
    {m : M} (comm : ∀ i (y : G i), Commute m (φ i y))
    (x : Πʳ i, [G i, (⊥ : Subgroup (G i))]) :
    Commute m (noncommCoprod φ hcomm x) := by
  rw [noncommCoprod_def]
  exact Finset.noncommProd_induction _ _ _ (Commute m) (fun _ _ ↦ Commute.mul_right)
    (Commute.one_right _) fun i _ ↦ comm i (x i)

/-- Functoriality of `noncommCoprod` under post-composition with a monoid homomorphism `f : M →* P`.
-/
theorem comp_noncommCoprod {P : Type*} [Monoid P] {f : M →* P} (φ : ∀ i, G i →* M)
    {hcomm : Pairwise fun i j ↦ ∀ x y, Commute (φ i x) (φ j y)}
    (hcomm' : Pairwise fun i j ↦ ∀ x y, Commute (f.comp (φ i) x) (f.comp (φ j) y) :=
      Pairwise.mono hcomm fun _ _ h x y ↦ (h x y).map f) :
    f.comp (noncommCoprod φ hcomm) = noncommCoprod (fun i ↦ f.comp (φ i)) hcomm' := by
  ext x
  rw [MonoidHom.comp_apply, noncommCoprod_def, noncommCoprod_def]
  exact ((finite_ne_one x).toFinset.map_noncommProd (fun i ↦ φ i (x i))
    (fun _ _ _ _ hij ↦ hcomm hij _ _) f).trans
      (Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _)

/-- The submonoid range of `noncommCoprod φ hcomm` is the supremum of the submonoid ranges of the
`φ i`. -/
theorem noncommCoprod_mrange (φ : ∀ i, G i →* M)
    {hcomm : Pairwise fun i j ↦ ∀ x y, Commute (φ i x) (φ j y)} :
    MonoidHom.mrange (noncommCoprod φ hcomm) = ⨆ i : ι, MonoidHom.mrange (φ i) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [noncommCoprod_def]
    refine Submonoid.noncommProd_mem _ _ _ (fun _ _ _ _ hij ↦ hcomm hij _ _) fun i _ ↦ ?_
    exact Submonoid.mem_iSup_of_mem i ⟨x i, rfl⟩
  · refine iSup_le ?_
    rintro i _ ⟨y, rfl⟩
    exact ⟨mulSingle (fun j ↦ (⊥ : Subgroup (G j))) i y, noncommCoprod_mulSingle φ i y⟩

/-- Single-coordinate elements at distinct indices `i ≠ j` commute in the restricted direct
product. -/
theorem mulSingle_commute [DecidableEq ι] {i j : ι} (hij : i ≠ j) (a : G i) (b : G j) :
    Commute (mulSingle (fun k ↦ (⊥ : Subgroup (G k))) i a)
      (mulSingle (fun k ↦ (⊥ : Subgroup (G k))) j b) := by
  ext k
  simp only [mul_apply, coe_mulSingle_apply]
  exact congrFun (Pi.mulSingle_commute hij a b).eq k

/-- Distinct coordinates of `x` yield commuting single-coordinate elements in the restricted
product. -/
theorem mulSingle_apply_commute [DecidableEq ι]
    (x : Πʳ i, [G i, (⊥ : Subgroup (G i))]) :
    ((finite_ne_one x).toFinset : Set ι).Pairwise
      (Commute on fun i ↦ mulSingle (fun j ↦ (⊥ : Subgroup (G j))) i (x i)) :=
  fun i _ j _ hij ↦ mulSingle_commute hij (x i) (x j)

/-- Every element of `Πʳ i, [G i, (⊥ : Subgroup (G i))]` is the finite noncommutative product of
its single-coordinate components over its non-identity support. -/
theorem noncommProd_mulSingle [DecidableEq ι] (x : Πʳ i, [G i, (⊥ : Subgroup (G i))]) :
    (finite_ne_one x).toFinset.noncommProd
      (fun i ↦ mulSingle (fun j ↦ (⊥ : Subgroup (G j))) i (x i))
      (mulSingle_apply_commute x) = x := by
  have hcomm :
      Pairwise fun i j ↦
        ∀ (a : G i) (b : G j),
          Commute (mulSingleMonoidHom (fun k ↦ (⊥ : Subgroup (G k))) i a)
            (mulSingleMonoidHom (fun k ↦ (⊥ : Subgroup (G k))) j b) :=
    fun _ _ hij a b ↦ mulSingle_commute hij a b
  have hid :
      noncommCoprod (fun i ↦ mulSingleMonoidHom (fun k ↦ (⊥ : Subgroup (G k))) i) hcomm =
        MonoidHom.id _ := by
    ext z k
    have hs : ∀ i, z i ≠ 1 → i ∈ insert k (finite_ne_one z).toFinset := fun i hi ↦
      Finset.mem_insert_of_mem ((finite_ne_one z).mem_toFinset.mpr hi)
    rw [noncommCoprod_eq_noncommProd
      (fun i ↦ mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (G j))) i) hs]
    let e : (Πʳ j, [G j, (⊥ : Subgroup (G j))]) →* G k := evalMonoidHom G k
    change (insert k (finite_ne_one z).toFinset).noncommProd
      (fun i ↦ mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (G j))) i (z i))
      (fun _ _ _ _ hij ↦ hcomm hij _ _) k = z k
    have hmap := Finset.map_noncommProd (insert k (finite_ne_one z).toFinset)
      (fun i ↦ mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (G j))) i (z i))
      (fun _ _ _ _ hij ↦ hcomm hij _ _) e
    simp only [e, evalMonoidHom_apply] at hmap
    rw [hmap]
    by_cases hk : k ∈ (finite_ne_one z).toFinset
    · have hins : insert k (finite_ne_one z).toFinset = (finite_ne_one z).toFinset :=
        Finset.insert_eq_of_mem hk
      have hcongr :
          Finset.noncommProd (insert k (finite_ne_one z).toFinset)
              (fun i ↦ (mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (G j))) i (z i)) k)
              (fun i _ j _ hij ↦ (hcomm hij (z i) (z j)).map e) =
            Finset.noncommProd (insert k ((finite_ne_one z).toFinset.erase k))
              (fun i ↦ (mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (G j))) i (z i)) k)
              (fun i _ j _ hij ↦ (hcomm hij (z i) (z j)).map e) :=
        Finset.noncommProd_congr (by rw [hins, Finset.insert_erase hk]) (fun _ _ ↦ rfl) _
      rw [hcongr]
      refine (Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase k _)).trans ?_
      have hrest :
          ((finite_ne_one z).toFinset.erase k).noncommProd
            (fun i ↦ (mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (G j))) i (z i)) k)
            (fun i _ j _ hij ↦ (hcomm hij (z i) (z j)).map e) = 1 := by
        refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun j hj ↦ ?_).trans (one_pow _)
        simp only [Finset.mem_erase, mulSingleMonoidHom_apply] at hj ⊢
        exact mulSingle_eq_of_ne' _ (z j) hj.1
      rw [hrest, mul_one, mulSingleMonoidHom_apply, mulSingle_eq_same]
    · refine (Finset.noncommProd_insert_of_notMem _ _ _ _ hk).trans ?_
      have hrest :
          (finite_ne_one z).toFinset.noncommProd
            (fun i ↦ (mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (G j))) i (z i)) k)
            (fun i _ j _ hij ↦ (hcomm hij (z i) (z j)).map e) = 1 := by
        refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun j hj ↦ ?_).trans (one_pow _)
        have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
        rw [mulSingleMonoidHom_apply]
        exact mulSingle_eq_of_ne' _ (z j) hjk
      rw [hrest, mul_one, mulSingleMonoidHom_apply, mulSingle_eq_same]
  simpa [noncommCoprod_def, mulSingleMonoidHom_apply] using DFunLike.congr_fun hid x

/-- Uniqueness half of the universal property: two monoid homomorphisms out of
`Πʳ i, [G i, (⊥ : Subgroup (G i))]` that agree on all single-coordinate elements are equal. -/
theorem monoidHom_ext [DecidableEq ι]
    {f g : (Πʳ i, [G i, (⊥ : Subgroup (G i))]) →* M}
    (h : ∀ i y,
      f (mulSingle (fun j ↦ (⊥ : Subgroup (G j))) i y) =
        g (mulSingle (fun j ↦ (⊥ : Subgroup (G j))) i y)) :
    f = g := by
  ext x
  have hx := noncommProd_mulSingle x
  have hf := Finset.map_noncommProd (finite_ne_one x).toFinset
    (fun i ↦ mulSingle (fun j ↦ (⊥ : Subgroup (G j))) i (x i))
    (mulSingle_apply_commute x) f
  have hg := Finset.map_noncommProd (finite_ne_one x).toFinset
    (fun i ↦ mulSingle (fun j ↦ (⊥ : Subgroup (G j))) i (x i))
    (mulSingle_apply_commute x) g
  rw [← hx, hf, hg]
  exact Finset.noncommProd_congr rfl (fun i _ ↦ h i (x i)) _

/-- Universal property of `PaperLib.RestrictedProduct.noncommCoprod`: monoid homomorphisms from
`Πʳ i, [G i, (⊥ : Subgroup (G i))]` into `M` correspond bijectively to families of homomorphisms
`G i →* M` with pairwise commuting images. -/
noncomputable def noncommCoprodEquiv [DecidableEq ι] :
    { φ : ∀ i, G i →* M // Pairwise fun i j ↦ ∀ x y, Commute (φ i x) (φ j y) } ≃
      ((Πʳ i, [G i, (⊥ : Subgroup (G i))]) →* M) where
  toFun φ := noncommCoprod φ.val φ.property
  invFun f :=
    ⟨fun i ↦ f.comp (mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (G j))) i),
      fun _ _ hij x y ↦ (mulSingle_commute hij x y).map f⟩
  left_inv φ := by
    ext i x
    simp
  right_inv f := by
    refine monoidHom_ext fun i y ↦ ?_
    simp

end MonoidTarget

section GroupTarget

variable {M : Type*} [Group M]

/-- The subgroup range of `noncommCoprod φ hcomm` is the join $\bigsqcup_i \mathrm{im}(\varphi_i)$.
-/
theorem noncommCoprod_range (φ : ∀ i, G i →* M)
    {hcomm : Pairwise fun i j ↦ ∀ x y, Commute (φ i x) (φ j y)} :
    (noncommCoprod φ hcomm).range = ⨆ i : ι, (φ i).range := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [noncommCoprod_def]
    refine Subgroup.noncommProd_mem _ (fun _ _ _ _ hij ↦ hcomm hij _ _) fun i _ ↦ ?_
    exact Subgroup.mem_iSup_of_mem i ⟨x i, rfl⟩
  · refine iSup_le ?_
    rintro i _ ⟨y, rfl⟩
    exact ⟨mulSingle (fun j ↦ (⊥ : Subgroup (G j))) i y, noncommCoprod_mulSingle φ i y⟩

/-- `noncommCoprod φ hcomm` is injective if each `φ i` is injective and their ranges are
supremum-independent. -/
theorem injective_noncommCoprod_of_iSupIndep (φ : ∀ i, G i →* M)
    {hcomm : Pairwise fun i j ↦ ∀ x y, Commute (φ i x) (φ j y)}
    (hind : iSupIndep fun i ↦ (φ i).range)
    (hinj : ∀ i, Function.Injective (φ i)) :
    Function.Injective (noncommCoprod φ hcomm) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  rw [MonoidHom.mem_ker, noncommCoprod_def] at hx
  have h1 : ∀ i ∈ (finite_ne_one x).toFinset, φ i (x i) = 1 :=
    Subgroup.eq_one_of_noncommProd_eq_one_of_iSupIndep _ _
      (fun _ _ _ _ hij ↦ hcomm hij _ _) _ hind (fun i _ ↦ ⟨x i, rfl⟩) hx
  ext i
  rw [one_apply]
  by_cases hi : x i = 1
  · exact hi
  · exact hinj i ((h1 i ((finite_ne_one x).mem_toFinset.mpr hi)).trans (φ i).map_one.symm)

/-- `noncommCoprod φ hcomm` is injective if and only if the ranges `(φ i).range` are
supremum-independent and every component homomorphism `φ i` is injective. -/
theorem injective_noncommCoprod_iff (φ : ∀ i, G i →* M)
    {hcomm : Pairwise fun i j ↦ ∀ x y, Commute (φ i x) (φ j y)} :
    Function.Injective (noncommCoprod φ hcomm) ↔
      iSupIndep (fun i ↦ (φ i).range) ∧ ∀ i, Function.Injective (φ i) := by
  classical
  refine ⟨fun hinj ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨hind, hinj⟩ ↦ injective_noncommCoprod_of_iSupIndep φ hind hinj⟩
  · rw [Subgroup.disjoint_def]
    intro m hmi hmne
    obtain ⟨a, rfl⟩ := hmi
    have hle :
        ⨆ (j) (_ : j ≠ i), (φ j).range ≤
          ((evalMonoidHom G i).ker).map (noncommCoprod φ hcomm) := by
      refine iSup₂_le ?_
      rintro j hji _ ⟨y, rfl⟩
      refine ⟨mulSingle (fun k ↦ (⊥ : Subgroup (G k))) j y, ?_,
        noncommCoprod_mulSingle φ j y⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, evalMonoidHom_apply]
      exact mulSingle_eq_of_ne _ y hji.symm
    obtain ⟨z, hzK, hzm⟩ := hle hmne
    have hsingle : noncommCoprod φ hcomm (mulSingle (fun k ↦ (⊥ : Subgroup (G k))) i a) =
        noncommCoprod φ hcomm z := by
      rw [noncommCoprod_mulSingle, hzm]
    have heq := hinj hsingle
    have hai : a = 1 := by
      have hcoord := DFunLike.congr_fun heq i
      rw [mulSingle_eq_same] at hcoord
      rw [SetLike.mem_coe, MonoidHom.mem_ker, evalMonoidHom_apply] at hzK
      exact hcoord.trans hzK
    rw [hai, map_one]
  · intro a b hab
    have hsingle :
        noncommCoprod φ hcomm (mulSingle (fun k ↦ (⊥ : Subgroup (G k))) i a) =
          noncommCoprod φ hcomm (mulSingle (fun k ↦ (⊥ : Subgroup (G k))) i b) := by
      simpa only [noncommCoprod_mulSingle] using hab
    exact mulSingle_injective _ i (hinj hsingle)

end GroupTarget

end NoncommCoprod

/-! ### Canonical summand subgroups -/

section Summand

variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] [DecidableEq ι]

/-- The `i`-th canonical summand subgroup of `Πʳ j, [G j, (⊥ : Subgroup (G j))]`, consisting of
elements supported at the single coordinate `i`. -/
def summand (i : ι) : Subgroup (Πʳ j, [G j, (⊥ : Subgroup (G j))]) :=
  (mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (G j))) i).range

/-- Definitional equation for `PaperLib.RestrictedProduct.summand`. -/
theorem summand_def (i : ι) :
    summand G i = (mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (G j))) i).range := by
  rfl

/-- Membership in `PaperLib.RestrictedProduct.summand G i` via `mulSingle`. -/
theorem mem_summand_iff {i : ι} {x : Πʳ j, [G j, (⊥ : Subgroup (G j))]} :
    x ∈ summand G i ↔ ∃ g : G i, mulSingle (fun j ↦ (⊥ : Subgroup (G j))) i g = x :=
  Iff.rfl

/-- Membership in `PaperLib.RestrictedProduct.summand G i` as vanishing outside coordinate `i`. -/
theorem mem_summand_iff_forall_ne {i : ι} {x : Πʳ j, [G j, (⊥ : Subgroup (G j))]} :
    x ∈ summand G i ↔ ∀ j, j ≠ i → x j = 1 := by
  refine ⟨?_, fun hx ↦ ⟨x i, ?_⟩⟩
  · rintro ⟨g, rfl⟩ j hji
    exact mulSingle_eq_of_ne _ g hji
  · ext j
    rcases eq_or_ne j i with rfl | hji
    · exact mulSingle_eq_same _ j (x j)
    · exact (mulSingle_eq_of_ne _ (x i) hji).trans (hx j hji).symm

/-- Elements in distinct canonical summands `summand G i` and `summand G j` ($i \neq j$) commute.
-/
theorem commute_summand {i j : ι} (hij : i ≠ j)
    {x y : Πʳ k, [G k, (⊥ : Subgroup (G k))]} (hx : x ∈ summand G i) (hy : y ∈ summand G j) :
    Commute x y := by
  rw [mem_summand_iff_forall_ne] at hx hy
  ext k
  simp only [mul_apply]
  rcases eq_or_ne k i with rfl | hki
  · rw [hy k hij, mul_one, one_mul]
  · rw [hx k hki, one_mul, mul_one]

/-- Distinct canonical summands `summand G i` and `summand G j` ($i \neq j$) commute
elementwise. -/
theorem pairwise_commute_summand :
    Pairwise fun i j ↦ ∀ x ∈ summand G i, ∀ y ∈ summand G j, Commute x y :=
  fun _ _ hij _ hx _ hy ↦ commute_summand G hij hx hy

/-- The canonical summand subgroups `summand G` are supremum-independent. -/
theorem iSupIndep_summand : iSupIndep (summand G) := by
  intro i
  rw [Subgroup.disjoint_def]
  intro x hxi hxne
  have hle : ⨆ (j) (_ : j ≠ i), summand G j ≤ (evalMonoidHom G i).ker := by
    refine iSup₂_le fun j hji y hy ↦ ?_
    rw [MonoidHom.mem_ker, evalMonoidHom_apply]
    exact (mem_summand_iff_forall_ne G).mp hy i hji.symm
  have hxi_one : x i = 1 := by
    simpa [MonoidHom.mem_ker, evalMonoidHom_apply] using hle hxne
  ext j
  rcases eq_or_ne j i with rfl | hji
  · exact hxi_one
  · exact (mem_summand_iff_forall_ne G).mp hxi j hji

/-- The canonical summand subgroups `summand G i` generate the entire restricted product. -/
theorem iSup_summand_eq_top : ⨆ i, summand G i = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  rw [← noncommProd_mulSingle x]
  refine Subgroup.noncommProd_mem _ (fun i _ j _ hij ↦ ?_) (fun i _ ↦ ?_)
  · exact commute_summand G hij ⟨x i, rfl⟩ ⟨x j, rfl⟩
  · exact Subgroup.mem_iSup_of_mem i ⟨x i, rfl⟩

end Summand

/-! ### Finite collapse, splitting, and index reindexing equivalences -/

section Equivalences

variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]

/-- Over a finite index type `ι`, the restricted direct product `Πʳ i, [G i, (⊥ : Subgroup (G i))]`
is canonically isomorphic to the full direct product `Π i, G i`. -/
def equivPiOfFinite [Finite ι] :
    (Πʳ i, [G i, (⊥ : Subgroup (G i))]) ≃* (∀ i, G i) where
  toFun x := x
  invFun x := ⟨x, Filter.eventually_cofinite.mpr (Set.toFinite _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `equivPiOfFinite` at a coordinate. -/
@[simp, grind =]
theorem equivPiOfFinite_apply [Finite ι]
    (x : Πʳ i, [G i, (⊥ : Subgroup (G i))]) (i : ι) :
    equivPiOfFinite G x i = x i := by
  rfl

/-- Evaluation of the inverse of `equivPiOfFinite` at a coordinate. -/
@[simp, grind =]
theorem equivPiOfFinite_symm_apply [Finite ι] (x : ∀ i, G i) (i : ι) :
    (equivPiOfFinite G).symm x i = x i := by
  rfl

/-- `equivPiOfFinite` carries `RestrictedProduct.mulSingle` to `Pi.mulSingle`. -/
@[simp, grind =]
theorem equivPiOfFinite_mulSingle [Finite ι] [DecidableEq ι] (i : ι) (y : G i) :
    equivPiOfFinite G (mulSingle (fun j ↦ (⊥ : Subgroup (G j))) i y) = Pi.mulSingle i y := by
  rfl

/-- The inverse of `equivPiOfFinite` carries `Pi.mulSingle` to `RestrictedProduct.mulSingle`. -/
@[simp, grind =]
theorem equivPiOfFinite_symm_mulSingle [Finite ι] [DecidableEq ι] (i : ι) (y : G i) :
    (equivPiOfFinite G).symm (Pi.mulSingle i y) =
      mulSingle (fun j ↦ (⊥ : Subgroup (G j))) i y := by
  rfl

/-- Over a `Fintype` index type, `PaperLib.RestrictedProduct.noncommCoprod` composed with
`(equivPiOfFinite G).symm` equals Mathlib's `MonoidHom.noncommPiCoprod`. -/
theorem noncommCoprod_comp_equivPiOfFinite_symm [Fintype ι] {M : Type*} [Monoid M]
    (φ : ∀ i, G i →* M) (hcomm : Pairwise fun i j ↦ ∀ x y, Commute (φ i x) (φ j y)) :
    (noncommCoprod φ hcomm).comp (equivPiOfFinite G).symm.toMonoidHom =
      MonoidHom.noncommPiCoprod φ hcomm := by
  classical
  refine MonoidHom.pi_ext fun i y ↦ ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, equivPiOfFinite_symm_mulSingle,
    noncommCoprod_mulSingle, MonoidHom.noncommPiCoprod_mulSingle]

/-- Splitting a restricted direct product along a predicate `p : ι → Prop` into the direct product
of the restricted products over `{i // p i}` and `{i // ¬ p i}`. -/
noncomputable def subprodMulEquiv (p : ι → Prop) :
    (Πʳ i, [G i, (⊥ : Subgroup (G i))]) ≃*
      (Πʳ i : {i // p i}, [G i.val, (⊥ : Subgroup (G i.val))]) ×
        (Πʳ i : {i // ¬ p i}, [G i.val, (⊥ : Subgroup (G i.val))]) where
  toFun x :=
    (mk (fun i ↦ x i.val) (by
        rw [Filter.eventually_cofinite]
        exact ((finite_ne_one x).preimage Subtype.coe_injective.injOn)),
      mk (fun i ↦ x i.val) (by
        rw [Filter.eventually_cofinite]
        exact ((finite_ne_one x).preimage Subtype.coe_injective.injOn)))
  invFun y :=
    let _ : DecidablePred p := Classical.decPred p
    mk (fun i ↦ if h : p i then y.1 ⟨i, h⟩ else y.2 ⟨i, h⟩) (by
      rw [Filter.eventually_cofinite]
      have hsub : {i | (if h : p i then y.1 ⟨i, h⟩ else y.2 ⟨i, h⟩) ≠ 1} ⊆
          (Subtype.val '' {j : {i // p i} | y.1 j ≠ 1}) ∪
            (Subtype.val '' {j : {i // ¬ p i} | y.2 j ≠ 1}) := by
        intro i hi
        by_cases hp : p i
        · left
          refine ⟨⟨i, hp⟩, ?_, rfl⟩
          simpa [hp] using hi
        · right
          refine ⟨⟨i, hp⟩, ?_, rfl⟩
          simpa [hp] using hi
      exact (((finite_ne_one y.1).image Subtype.val).union
        ((finite_ne_one y.2).image Subtype.val)).subset hsub)
  left_inv x := by
    ext i
    simp
  right_inv y := by
    ext i
    · simp only [mk_apply]
      split_ifs with h
      · rfl
      · exact absurd i.property h
    · simp only [mk_apply]
      split_ifs with h
      · exact absurd h i.property
      · rfl
  map_mul' _ _ := by
    ext <;> rfl

/-- The first component of `subprodMulEquiv` restricts coordinates to `{i // p i}`. -/
@[simp, grind =]
theorem subprodMulEquiv_apply_fst (p : ι → Prop)
    (x : Πʳ i, [G i, (⊥ : Subgroup (G i))]) (i : {i // p i}) :
    (subprodMulEquiv G p x).1 i = x i.val := by
  rfl

/-- The second component of `subprodMulEquiv` restricts coordinates to `{i // ¬ p i}`. -/
@[simp, grind =]
theorem subprodMulEquiv_apply_snd (p : ι → Prop)
    (x : Πʳ i, [G i, (⊥ : Subgroup (G i))]) (i : {i // ¬ p i}) :
    (subprodMulEquiv G p x).2 i = x i.val := by
  rfl

/-- The inverse of `subprodMulEquiv` at `i` with `p i` reads off the first factor. -/
@[simp, grind =]
theorem subprodMulEquiv_symm_apply_of_pos (p : ι → Prop)
    (y : (Πʳ i : {i // p i}, [G i.val, (⊥ : Subgroup (G i.val))]) ×
      (Πʳ i : {i // ¬ p i}, [G i.val, (⊥ : Subgroup (G i.val))]))
    {i : ι} (hi : p i) :
    (subprodMulEquiv G p).symm y i = y.1 ⟨i, hi⟩ := by
  have h := subprodMulEquiv_apply_fst G p ((subprodMulEquiv G p).symm y) ⟨i, hi⟩
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

/-- The inverse of `subprodMulEquiv` at `i` with `¬ p i` reads off the second factor. -/
@[simp, grind =]
theorem subprodMulEquiv_symm_apply_of_neg (p : ι → Prop)
    (y : (Πʳ i : {i // p i}, [G i.val, (⊥ : Subgroup (G i.val))]) ×
      (Πʳ i : {i // ¬ p i}, [G i.val, (⊥ : Subgroup (G i.val))]))
    {i : ι} (hi : ¬ p i) :
    (subprodMulEquiv G p).symm y i = y.2 ⟨i, hi⟩ := by
  have h := subprodMulEquiv_apply_snd G p ((subprodMulEquiv G p).symm y) ⟨i, hi⟩
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

/-- Reindexing a restricted direct product along an equivalence `e : ι' ≃ ι` of index types. -/
def congrIndexMulEquiv {ι' : Type*} (e : ι' ≃ ι) :
    (Πʳ j, [G (e j), (⊥ : Subgroup (G (e j)))]) ≃*
      (Πʳ i, [G i, (⊥ : Subgroup (G i))]) where
  toFun y := mk (Equiv.piCongrLeft G e y) (by
    rw [Filter.eventually_cofinite]
    have hsub : {i | Equiv.piCongrLeft G e y i ≠ 1} ⊆ e '' {j | y j ≠ 1} := by
      intro i hi
      obtain ⟨j, rfl⟩ := e.surjective i
      refine ⟨j, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, Equiv.piCongrLeft_apply_apply] at hi
      exact hi
    exact ((finite_ne_one y).image e).subset hsub)
  invFun x := mk (fun j ↦ x (e j)) (by
    rw [Filter.eventually_cofinite]
    exact (finite_ne_one x).preimage e.injective.injOn)
  left_inv y := by
    ext j
    simp
  right_inv x := by
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp
  map_mul' y z := by
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [mk_apply, Equiv.piCongrLeft_apply_apply, mul_apply]

/-- Evaluating `congrIndexMulEquiv` at `e j` gives `y j`. -/
@[simp, grind =]
theorem congrIndexMulEquiv_apply_apply {ι' : Type*} (e : ι' ≃ ι)
    (y : Πʳ j, [G (e j), (⊥ : Subgroup (G (e j)))]) (j : ι') :
    congrIndexMulEquiv G e y (e j) = y j :=
  Equiv.piCongrLeft_apply_apply G e y j

/-- The inverse of `congrIndexMulEquiv` evaluates `x` along `e`. -/
@[simp, grind =]
theorem congrIndexMulEquiv_symm_apply {ι' : Type*} (e : ι' ≃ ι)
    (x : Πʳ i, [G i, (⊥ : Subgroup (G i))]) (j : ι') :
    (congrIndexMulEquiv G e).symm x j = x (e j) := by
  rfl

/-- Reindexing along the identity equivalence is the identity isomorphism. -/
@[simp]
theorem congrIndexMulEquiv_refl :
    congrIndexMulEquiv G (Equiv.refl ι) = MulEquiv.refl _ := by
  ext x i
  exact congrIndexMulEquiv_apply_apply G (Equiv.refl ι) x i

/-- `congrIndexMulEquiv` maps `mulSingle` at `j` to `mulSingle` at `e j`. -/
@[simp]
theorem congrIndexMulEquiv_mulSingle {ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (e : ι' ≃ ι) (j : ι') (y : G (e j)) :
    congrIndexMulEquiv G e (mulSingle (fun k ↦ (⊥ : Subgroup (G (e k)))) j y) =
      mulSingle (fun i ↦ (⊥ : Subgroup (G i))) (e j) y := by
  ext i
  obtain ⟨k, rfl⟩ := e.surjective i
  rw [congrIndexMulEquiv_apply_apply]
  rcases eq_or_ne k j with rfl | hkj
  · simp
  · rw [mulSingle_eq_of_ne _ _ hkj, mulSingle_eq_of_ne _ _ (e.injective.ne hkj)]

end Equivalences

end RestrictedProduct

/-! ### Internal restricted-product decompositions of subgroups -/

namespace Subgroup

section RestrictedDecomposition

variable {G : Type*} [Group G] {ι : Type*} {H : ι → Subgroup G}

/-- The canonical homomorphism from the external restricted product
$\prod'_{i \in \iota} H_i$ into $G$ induced by the subgroup embeddings $H_i \hookrightarrow G$,
given pairwise commutativity of distinct subgroups $H_i$ and $H_j$. -/
noncomputable def coeRestrictedHom
    (hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y) :
    (Πʳ i, [H i, (⊥ : Subgroup (H i))]) →* G :=
  RestrictedProduct.noncommCoprod (fun i ↦ (H i).subtype) fun _ _ hij x y ↦
    hcomm hij x.val x.property y.val y.property

/-- Definitional equation for `PaperLib.Subgroup.coeRestrictedHom`. -/
theorem coeRestrictedHom_def
    (hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y) :
    coeRestrictedHom hcomm =
      RestrictedProduct.noncommCoprod (fun i ↦ (H i).subtype) fun _ _ hij x y ↦
        hcomm hij x.val x.property y.val y.property := by
  rfl

/-- Evaluating `PaperLib.Subgroup.coeRestrictedHom` on a single-coordinate element recovers the
element's coercion into $G$. -/
@[simp, grind =]
theorem coeRestrictedHom_mulSingle [DecidableEq ι]
    {hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y}
    (i : ι) (y : H i) :
    coeRestrictedHom hcomm
      (RestrictedProduct.mulSingle (fun j ↦ (⊥ : Subgroup (H j))) i y) = y := by
  rw [coeRestrictedHom_def hcomm]
  exact RestrictedProduct.noncommCoprod_mulSingle (fun j ↦ (H j).subtype) i y

/-- The image of `PaperLib.Subgroup.coeRestrictedHom` is the subgroup join
$\bigsqcup_{i \in \iota} H_i$. -/
theorem coeRestrictedHom_range
    {hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y} :
    (coeRestrictedHom hcomm).range = ⨆ i : ι, H i := by
  rw [coeRestrictedHom_def hcomm]
  exact (RestrictedProduct.noncommCoprod_range (fun i ↦ (H i).subtype)).trans (by
    simp only [Subgroup.range_subtype])

/-- `PaperLib.Subgroup.coeRestrictedHom` is injective if the subgroups $H_i$ are
supremum-independent. -/
theorem injective_coeRestrictedHom_of_iSupIndep
    {hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y}
    (hind : iSupIndep H) :
    Function.Injective (coeRestrictedHom hcomm) := by
  refine RestrictedProduct.injective_noncommCoprod_of_iSupIndep _ ?_ fun _ ↦ Subtype.coe_injective
  simpa only [Subgroup.range_subtype] using hind

/-- `PaperLib.Subgroup.coeRestrictedHom` is injective if and only if the family $H$ is
supremum-independent. -/
theorem coeRestrictedHom_injective_iff
    {hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y} :
    Function.Injective (coeRestrictedHom hcomm) ↔ iSupIndep H := by
  rw [coeRestrictedHom_def hcomm]
  exact (RestrictedProduct.injective_noncommCoprod_iff (fun i ↦ (H i).subtype)).trans (by
    simp only [Subgroup.range_subtype]
    exact and_iff_left fun _ ↦ Subtype.coe_injective)

/-- `PaperLib.Subgroup.coeRestrictedHom` is surjective if and only if the family $H$ generates $G$.
-/
theorem coeRestrictedHom_surjective_iff
    {hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y} :
    Function.Surjective (coeRestrictedHom hcomm) ↔ ⨆ i : ι, H i = ⊤ := by
  rw [← MonoidHom.range_eq_top, coeRestrictedHom_range]

/-- `PaperLib.Subgroup.coeRestrictedHom` is bijective if and only if the family $H$ is
supremum-independent and generates $G$. -/
theorem coeRestrictedHom_bijective_iff
    {hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y} :
    Function.Bijective (coeRestrictedHom hcomm) ↔ iSupIndep H ∧ ⨆ i : ι, H i = ⊤ := by
  rw [Function.Bijective, coeRestrictedHom_injective_iff, coeRestrictedHom_surjective_iff]

/-- Internal restricted-product recognition: if $H : \iota \to \mathrm{Subgroup}(G)$ is a
pairwise-commuting, supremum-independent family generating $G$, then
$\prod'_{i \in \iota} H_i \simeq G$. -/
noncomputable def restrictedMulEquiv
    (hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y)
    (hind : iSupIndep H) (htop : ⨆ i : ι, H i = ⊤) :
    (Πʳ i, [H i, (⊥ : Subgroup (H i))]) ≃* G :=
  MulEquiv.ofBijective (coeRestrictedHom hcomm)
    (coeRestrictedHom_bijective_iff.mpr ⟨hind, htop⟩)

/-- Definitional equation for `PaperLib.Subgroup.restrictedMulEquiv`. -/
theorem restrictedMulEquiv_def
    (hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y)
    (hind : iSupIndep H) (htop : ⨆ i : ι, H i = ⊤) :
    restrictedMulEquiv hcomm hind htop =
      MulEquiv.ofBijective (coeRestrictedHom hcomm)
        (coeRestrictedHom_bijective_iff.mpr ⟨hind, htop⟩) := by
  rfl

/-- As a monoid homomorphism, `PaperLib.Subgroup.restrictedMulEquiv` equals
`PaperLib.Subgroup.coeRestrictedHom`. -/
theorem restrictedMulEquiv_toMonoidHom
    (hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y)
    (hind : iSupIndep H) (htop : ⨆ i : ι, H i = ⊤) :
    (restrictedMulEquiv hcomm hind htop : (Πʳ i, [H i, (⊥ : Subgroup (H i))]) →* G) =
      coeRestrictedHom hcomm := by
  ext x
  rfl

/-- Application of `PaperLib.Subgroup.restrictedMulEquiv` agrees with
`PaperLib.Subgroup.coeRestrictedHom`. -/
@[simp, grind =]
theorem restrictedMulEquiv_apply
    (hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y)
    (hind : iSupIndep H) (htop : ⨆ i : ι, H i = ⊤)
    (x : Πʳ i, [H i, (⊥ : Subgroup (H i))]) :
    restrictedMulEquiv hcomm hind htop x = coeRestrictedHom hcomm x := by
  rfl

/-- `PaperLib.Subgroup.restrictedMulEquiv` maps single-coordinate elements to their coercions in
$G$. -/
theorem restrictedMulEquiv_mulSingle [DecidableEq ι]
    (hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y)
    (hind : iSupIndep H) (htop : ⨆ i : ι, H i = ⊤)
    (i : ι) (y : H i) :
    restrictedMulEquiv hcomm hind htop
      (RestrictedProduct.mulSingle (fun j ↦ (⊥ : Subgroup (H j))) i y) = y := by
  rw [restrictedMulEquiv_apply, coeRestrictedHom_mulSingle]

/-- The inverse of `PaperLib.Subgroup.restrictedMulEquiv` sends an element of $H_i$ to its
single-coordinate embedding at $i$. -/
@[simp, grind =]
theorem restrictedMulEquiv_symm_coe [DecidableEq ι]
    (hcomm : Pairwise fun i j : ι ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y)
    (hind : iSupIndep H) (htop : ⨆ i : ι, H i = ⊤)
    (i : ι) (y : H i) :
    (restrictedMulEquiv hcomm hind htop).symm (y : G) =
      RestrictedProduct.mulSingle (fun j ↦ (⊥ : Subgroup (H j))) i y := by
  apply (restrictedMulEquiv hcomm hind htop).injective
  rw [MulEquiv.apply_symm_apply, restrictedMulEquiv_mulSingle]

end RestrictedDecomposition

end Subgroup

/-! ### Non-abelian positive and negative witnesses -/

namespace RestrictedProduct

open _root_.RestrictedProduct

section Witnesses

private lemma not_commute_swap01_swap12 :
    ¬ Commute (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2) := by
  intro h
  exact absurd h.eq (by decide)

private lemma not_commute_threeCycle_swap12 :
    ¬ Commute (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)
      (Equiv.swap (1 : Fin 3) 2) := by
  intro h
  exact absurd h.eq (by decide)

/-- The symmetric group `Equiv.Perm (Fin 3)` is nontrivial and non-abelian. -/
theorem not_isMulCommutative_perm_fin_three :
    ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
  intro hcomm
  exact not_commute_swap01_swap12
    (hcomm.is_comm.comm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2))

/-- On the direct product `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)`, the two coordinate factor
subgroups are non-abelian, pairwise commuting, supremum-independent, and generate the whole group,
so `PaperLib.Subgroup.coeRestrictedHom` is bijective and yields an explicit
`PaperLib.Subgroup.restrictedMulEquiv`. -/
theorem restrictedMulEquiv_perm_fin_three_prod :
    let G := Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)
    let H : Bool → Subgroup G := fun b ↦
      if b then (MonoidHom.inl (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).range
      else (MonoidHom.inr (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).range
    Nontrivial G ∧ ¬ IsMulCommutative G ∧ (∀ b, ¬ IsMulCommutative (H b)) ∧
      ∃ (hcomm : Pairwise fun i j ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y),
        Function.Bijective (Subgroup.coeRestrictedHom hcomm) := by
  intro G H
  have hnot_G : ¬ IsMulCommutative G := by
    intro hcomm
    have hc := hcomm.is_comm.comm (Equiv.swap (0 : Fin 3) 1, (1 : Equiv.Perm (Fin 3)))
      (Equiv.swap (1 : Fin 3) 2, (1 : Equiv.Perm (Fin 3)))
    exact not_commute_swap01_swap12 (congrArg Prod.fst hc)
  have hnot_H : ∀ b, ¬ IsMulCommutative (H b) := by
    intro b hcomm
    cases b
    · let x : H false := ⟨(1, Equiv.swap 0 1), ⟨Equiv.swap 0 1, rfl⟩⟩
      let y : H false := ⟨(1, Equiv.swap 1 2), ⟨Equiv.swap 1 2, rfl⟩⟩
      have hc := congrArg (fun p : H false ↦ p.val.2) (hcomm.is_comm.comm x y)
      exact not_commute_swap01_swap12 hc
    · let x : H true := ⟨(Equiv.swap 0 1, 1), ⟨Equiv.swap 0 1, rfl⟩⟩
      let y : H true := ⟨(Equiv.swap 1 2, 1), ⟨Equiv.swap 1 2, rfl⟩⟩
      have hc := congrArg (fun p : H true ↦ p.val.1) (hcomm.is_comm.comm x y)
      exact not_commute_swap01_swap12 hc
  have hcomm : Pairwise fun i j ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y := by
    rintro (_ | _) (_ | _) hij x hx y hy
    · exact (hij rfl).elim
    · rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      exact (MonoidHom.commute_inl_inr b a).symm
    · rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      exact MonoidHom.commute_inl_inr a b
    · exact (hij rfl).elim
  have hind : iSupIndep H := by
    rw [iSupIndep_pair (show true ≠ false by decide) (fun k ↦ by cases k <;> simp)]
    rw [Subgroup.disjoint_def]
    rintro ⟨a, b⟩ ⟨x, hx⟩ ⟨y, hy⟩
    have hx2 : b = 1 := (congrArg Prod.snd hx).symm
    have hy1 : a = 1 := (congrArg Prod.fst hy).symm
    exact Prod.ext hy1 hx2
  have htop : ⨆ b, H b = ⊤ := by
    rw [Subgroup.eq_top_iff']
    rintro ⟨a, b⟩
    have ha : (a, (1 : Equiv.Perm (Fin 3))) ∈ ⨆ i, H i :=
      Subgroup.mem_iSup_of_mem true ⟨a, rfl⟩
    have hb : ((1 : Equiv.Perm (Fin 3)), b) ∈ ⨆ i, H i :=
      Subgroup.mem_iSup_of_mem false ⟨b, rfl⟩
    simpa using mul_mem ha hb
  exact ⟨inferInstance, hnot_G, hnot_H, hcomm,
    Subgroup.coeRestrictedHom_bijective_iff.mpr ⟨hind, htop⟩⟩

/-- Positive infinite-index witness: the coordinate subgroups `MonoidHom.mulSingle _ i` inside
`ℕ → Equiv.Perm (Fin 3)` are pairwise commuting, non-abelian, and supremum-independent, so
`PaperLib.Subgroup.coeRestrictedHom` is injective (even though `ℕ` is infinite and the map is not
surjective onto the full product). -/
theorem injective_coeRestrictedHom_nat_perm_fin_three :
    let G := ∀ _ : ℕ, Equiv.Perm (Fin 3)
    let H : ℕ → Subgroup G := fun i ↦
      (MonoidHom.mulSingle (fun _ : ℕ ↦ Equiv.Perm (Fin 3)) i).range
    Nontrivial G ∧ ¬ IsMulCommutative G ∧ (∀ i, ¬ IsMulCommutative (H i)) ∧
      ∃ (hcomm : Pairwise fun i j ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y),
        Function.Injective (Subgroup.coeRestrictedHom hcomm) ∧
          ¬ Function.Surjective (Subgroup.coeRestrictedHom hcomm) := by
  intro G H
  have hnot_G : ¬ IsMulCommutative G := by
    intro hcomm
    have hc := congrFun
      (hcomm.is_comm.comm (fun _ ↦ Equiv.swap (0 : Fin 3) 1) (fun _ ↦ Equiv.swap (1 : Fin 3) 2)) 0
    exact not_commute_swap01_swap12 hc
  have hnot_H : ∀ i, ¬ IsMulCommutative (H i) := by
    intro i hcomm
    let x : H i := ⟨Pi.mulSingle i (Equiv.swap 0 1), ⟨Equiv.swap 0 1, rfl⟩⟩
    let y : H i := ⟨Pi.mulSingle i (Equiv.swap 1 2), ⟨Equiv.swap 1 2, rfl⟩⟩
    have hc := congrFun (congrArg Subtype.val (hcomm.is_comm.comm x y)) i
    simp only [Subgroup.coe_mul, Pi.mul_apply, x, y, Pi.mulSingle_eq_same] at hc
    exact not_commute_swap01_swap12 hc
  have hcomm : Pairwise fun i j ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y := by
    rintro i j hij _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact Pi.mulSingle_commute (f := fun _ : ℕ ↦ Equiv.Perm (Fin 3)) hij a b
  have hind : iSupIndep H := by
    intro i
    rw [Subgroup.disjoint_def]
    intro x hxi hxne
    have hle : ⨆ (j) (_ : j ≠ i), H j ≤
        (Pi.evalMonoidHom (fun _ : ℕ ↦ Equiv.Perm (Fin 3)) i).ker := by
      refine iSup₂_le ?_
      rintro j hji _ ⟨y, rfl⟩
      rw [MonoidHom.mem_ker, Pi.evalMonoidHom_apply, MonoidHom.mulSingle_apply,
        Pi.mulSingle_eq_of_ne hji.symm]
    have hxi0 : x i = 1 :=
      (MonoidHom.mem_ker.mp (hle hxne))
    rcases hxi with ⟨a, rfl⟩
    have ha : a = 1 := by simpa using hxi0
    simp [ha]
  have hnsurj : ¬ Function.Surjective (Subgroup.coeRestrictedHom hcomm) := by
    rw [Subgroup.coeRestrictedHom_surjective_iff]
    intro htop
    have hmem : (fun _ : ℕ ↦ Equiv.swap (0 : Fin 3) 1) ∈ ⨆ i, H i := htop ▸ Subgroup.mem_top _
    obtain ⟨s, hs⟩ := (Subgroup.mem_iSup_iff_exists_finset H).mp hmem
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset s
    have hle : ⨆ i ∈ s, H i ≤ (Pi.evalMonoidHom (fun _ : ℕ ↦ Equiv.Perm (Fin 3)) k).ker := by
      refine iSup₂_le ?_
      rintro i his _ ⟨y, rfl⟩
      have hik : k ≠ i := fun h ↦ hk (h ▸ his)
      rw [MonoidHom.mem_ker, Pi.evalMonoidHom_apply, MonoidHom.mulSingle_apply,
        Pi.mulSingle_eq_of_ne hik]
    have hswap : Equiv.swap (0 : Fin 3) 1 = 1 :=
      MonoidHom.mem_ker.mp (hle hs)
    exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) hswap
  exact ⟨inferInstance, hnot_G, hnot_H, hcomm,
    Subgroup.coeRestrictedHom_injective_iff.mpr hind, hnsurj⟩

/-- Negative witness (failure of `iSupIndep`): on the nontrivial non-abelian group
`Equiv.Perm (Fin 3)`, taking two copies of the nontrivial cyclic subgroup generated by the
3-cycle `(0 1 2)` gives a pairwise-commuting family of nontrivial subgroups for which
`iSupIndep` fails and `PaperLib.Subgroup.coeRestrictedHom` is not injective. -/
theorem not_injective_coeRestrictedHom_zpowers_perm_fin_three :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let K : Bool → Subgroup (Equiv.Perm (Fin 3)) := fun _ ↦ Subgroup.zpowers c
    Nontrivial (Equiv.Perm (Fin 3)) ∧ ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      (∀ b, Nontrivial (K b)) ∧ ¬ iSupIndep K ∧
      ∃ (hcomm : Pairwise fun i j ↦ ∀ x ∈ K i, ∀ y ∈ K j, Commute x y),
        ¬ Function.Injective (Subgroup.coeRestrictedHom hcomm) := by
  intro c K
  have hc1 : c ≠ 1 := by decide
  have hKnt : ∀ b, Nontrivial (K b) := fun b ↦ by
    rw [Subgroup.nontrivial_iff_exists_ne_one]
    exact ⟨c, Subgroup.mem_zpowers c, hc1⟩
  have hnind : ¬ iSupIndep K := by
    intro hind
    have hdisj : Disjoint (K true) (K false) := hind.pairwiseDisjoint (by decide : true ≠ false)
    exact hc1 (Subgroup.disjoint_def.mp hdisj (Subgroup.mem_zpowers c) (Subgroup.mem_zpowers c))
  have hcomm : Pairwise fun i j ↦ ∀ x ∈ K i, ∀ y ∈ K j, Commute x y := by
    intro _ _ _ x hx y hy
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact Commute.zpow_zpow_self c m n
  refine ⟨inferInstance, not_isMulCommutative_perm_fin_three, hKnt, hnind, hcomm, ?_⟩
  rw [Subgroup.coeRestrictedHom_injective_iff]
  exact hnind

/-- Negative witness (failure of pairwise commutation): on `Equiv.Perm (Fin 3)`, the cyclic
subgroups generated by the 3-cycle `c = (0 1) * (1 2)` (order 3) and the transposition `(1 2)`
(order 2) are nontrivial, supremum-independent, and generate `Equiv.Perm (Fin 3)`, yet fail
pairwise commutation; consequently no monoid homomorphism from `Πʳ b, [L b, ⊥]` to
`Equiv.Perm (Fin 3)` can restrict to the inclusion on both summands. -/
theorem not_pairwise_commute_perm_fin_three :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let L : Bool → Subgroup (Equiv.Perm (Fin 3)) :=
      fun b ↦ if b then Subgroup.zpowers c else Subgroup.zpowers (Equiv.swap 1 2)
    Nontrivial (Equiv.Perm (Fin 3)) ∧ ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      (∀ b, Nontrivial (L b)) ∧ iSupIndep L ∧ (⨆ b, L b = ⊤) ∧
      ¬ Pairwise (fun i j ↦ ∀ x ∈ L i, ∀ y ∈ L j, Commute x y) ∧
      ¬ ∃ f : (Πʳ b, [L b, (⊥ : Subgroup (L b))]) →* Equiv.Perm (Fin 3),
        ∀ b (y : L b), f (mulSingle (fun k ↦ (⊥ : Subgroup (L k))) b y) = y := by
  intro c L
  have hc_pow3 : c ^ 3 = 1 := by decide
  have hs_pow2 : Equiv.swap (1 : Fin 3) 2 ^ 2 = 1 := by decide
  have hLnt : ∀ b, Nontrivial (L b) := by
    intro b
    rw [Subgroup.nontrivial_iff_exists_ne_one]
    cases b
    · exact ⟨Equiv.swap 1 2, Subgroup.mem_zpowers _, by decide⟩
    · exact ⟨c, Subgroup.mem_zpowers c, by decide⟩
  have hind : iSupIndep L := by
    rw [iSupIndep_pair (show true ≠ false by decide) (fun k ↦ by cases k <;> simp)]
    rw [Subgroup.disjoint_def]
    rintro x ⟨m, rfl⟩ ⟨n, hn⟩
    dsimp only at hn
    have hx3 : (c ^ m) ^ 3 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc_pow3, one_zpow]
    have hx2 : (c ^ m) ^ 2 = 1 := by
      calc (c ^ m) ^ 2 = ((Equiv.swap (1 : Fin 3) 2) ^ n) ^ 2 := by rw [hn]
        _ = ((Equiv.swap (1 : Fin 3) 2) ^ 2) ^ n := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        _ = 1 := by rw [hs_pow2, one_zpow]
    have hpow : c ^ m = (c ^ m) ^ 3 * ((c ^ m) ^ 2)⁻¹ := by
      have h3 : (c ^ m) ^ 3 = c ^ m * (c ^ m) ^ 2 := by rw [pow_succ']
      rw [h3, mul_inv_cancel_right]
    change c ^ m = 1
    rw [hpow, hx3, hx2, inv_one, mul_one]
  have htop : ⨆ b, L b = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    have hc_mem : c ∈ ⨆ b, L b := Subgroup.mem_iSup_of_mem true (Subgroup.mem_zpowers c)
    have hs_mem : Equiv.swap (1 : Fin 3) 2 ∈ ⨆ b, L b :=
      Subgroup.mem_iSup_of_mem false (Subgroup.mem_zpowers _)
    have hcases :
        g = 1 ∨ g = c ∨ g = c⁻¹ ∨ g = Equiv.swap 1 2 ∨
          g = c * Equiv.swap 1 2 ∨ g = c⁻¹ * Equiv.swap 1 2 := by
      dsimp only [c]
      revert g
      decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact hc_mem
    · exact inv_mem hc_mem
    · exact hs_mem
    · exact mul_mem hc_mem hs_mem
    · exact mul_mem (inv_mem hc_mem) hs_mem
  have hnot_comm : ¬ Pairwise fun i j ↦ ∀ x ∈ L i, ∀ y ∈ L j, Commute x y := by
    intro hcomm
    exact not_commute_threeCycle_swap12
      (hcomm (by decide : true ≠ false) c (Subgroup.mem_zpowers c)
        (Equiv.swap 1 2) (Subgroup.mem_zpowers _))
  have hno_hom :
      ¬ ∃ f : (Πʳ b, [L b, (⊥ : Subgroup (L b))]) →* Equiv.Perm (Fin 3),
        ∀ b (y : L b), f (mulSingle (fun k ↦ (⊥ : Subgroup (L k))) b y) = y := by
    rintro ⟨f, hf⟩
    let u : Πʳ b, [L b, (⊥ : Subgroup (L b))] :=
      mulSingle (fun k ↦ (⊥ : Subgroup (L k))) true ⟨c, Subgroup.mem_zpowers c⟩
    let v : Πʳ b, [L b, (⊥ : Subgroup (L b))] :=
      mulSingle (fun k ↦ (⊥ : Subgroup (L k))) false ⟨Equiv.swap 1 2, Subgroup.mem_zpowers _⟩
    have huv : Commute u v := by
      rw [commute_iff_eq]
      apply RestrictedProduct.ext
      intro k
      apply Subtype.ext
      simp only [u, v, mul_apply]
      rw [coe_mulSingle_apply (fun b ↦ (⊥ : Subgroup (L b))),
        coe_mulSingle_apply (fun b ↦ (⊥ : Subgroup (L b)))]
      have h := congrFun (Pi.mulSingle_commute (f := fun b ↦ L b) (by decide : true ≠ false)
        (⟨c, Subgroup.mem_zpowers c⟩ : L true)
        (⟨Equiv.swap 1 2, Subgroup.mem_zpowers _⟩ : L false)).eq k
      exact congrArg (fun p : L k ↦ (p : Equiv.Perm (Fin 3))) h
    have hfc : Commute (f u) (f v) := huv.map f
    rw [hf true ⟨c, Subgroup.mem_zpowers c⟩,
      hf false ⟨Equiv.swap 1 2, Subgroup.mem_zpowers _⟩] at hfc
    exact not_commute_threeCycle_swap12 hfc
  exact ⟨inferInstance, not_isMulCommutative_perm_fin_three, hLnt, hind, htop, hnot_comm, hno_hom⟩

/-- Sharpness witness for `PaperLib.Subgroup.exists_finset_le_biSup_of_fg`: on the nontrivial
non-abelian restricted product
`G := Πʳ _ : ℕ, [Equiv.Perm (Fin 3), (⊥ : Subgroup (Equiv.Perm (Fin 3)))]`,
`⊤` equals `⨆ i, summand _ i`, yet no finite subset `s : Finset ℕ` satisfies
`⊤ ≤ ⨆ i ∈ s, summand _ i` (and in particular `(⊤ : Subgroup G)` is not finitely generated). -/
theorem not_exists_finset_top_le_biSup_summand_nat_perm_fin_three :
    let G := Πʳ _ : ℕ, [Equiv.Perm (Fin 3), (⊥ : Subgroup (Equiv.Perm (Fin 3)))]
    let H := summand (fun _ : ℕ ↦ Equiv.Perm (Fin 3))
    Nontrivial G ∧ ¬ IsMulCommutative G ∧ (⨆ i, H i = ⊤) ∧
      (¬ ∃ s : Finset ℕ, (⊤ : Subgroup G) ≤ ⨆ i ∈ s, H i) ∧ ¬ (⊤ : Subgroup G).FG := by
  intro G H
  have hnt : Nontrivial G := by
    refine ⟨⟨mulSingle (fun _ : ℕ ↦ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) 0 (Equiv.swap 0 1), 1, ?_⟩⟩
    intro h
    have h0 := DFunLike.congr_fun h 0
    rw [mulSingle_eq_same (fun _ : ℕ ↦ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) 0
      (Equiv.swap (0 : Fin 3) 1), one_apply] at h0
    exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) h0
  have hnot_comm : ¬ IsMulCommutative G := by
    intro hcomm
    have hc := DFunLike.congr_fun
      (hcomm.is_comm.comm
        (mulSingle (fun _ : ℕ ↦ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) 0 (Equiv.swap 0 1))
        (mulSingle (fun _ : ℕ ↦ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) 0 (Equiv.swap 1 2))) 0
    rw [mul_apply, mul_apply,
      mulSingle_eq_same (fun _ : ℕ ↦ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) 0,
      mulSingle_eq_same (fun _ : ℕ ↦ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) 0] at hc
    exact not_commute_swap01_swap12 hc
  have htop : ⨆ i, H i = ⊤ := iSup_summand_eq_top (fun _ : ℕ ↦ Equiv.Perm (Fin 3))
  have hnofin : ¬ ∃ s : Finset ℕ, (⊤ : Subgroup G) ≤ ⨆ i ∈ s, H i := by
    rintro ⟨s, hs⟩
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset s
    have hle : ⨆ i ∈ s, H i ≤ (evalMonoidHom (fun _ : ℕ ↦ Equiv.Perm (Fin 3)) k).ker := by
      refine iSup₂_le fun i his y hy ↦ ?_
      have hki : k ≠ i := fun h ↦ hk (h ▸ his)
      rw [MonoidHom.mem_ker, evalMonoidHom_apply]
      exact (mem_summand_iff_forall_ne _).mp hy k hki
    have hmem : mulSingle (fun _ ↦ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) k (Equiv.swap 0 1) ∈
        (evalMonoidHom (fun _ : ℕ ↦ Equiv.Perm (Fin 3)) k).ker :=
      hle (hs (Subgroup.mem_top _))
    rw [MonoidHom.mem_ker, evalMonoidHom_apply, mulSingle_eq_same] at hmem
    exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) hmem
  have hnofg : ¬ (⊤ : Subgroup G).FG := fun hfg ↦
    hnofin (Subgroup.exists_finset_le_biSup_of_fg H hfg htop.symm.le)
  exact ⟨hnt, hnot_comm, htop, hnofin, hnofg⟩

/-- Existential summary witness: there exists a nontrivial non-abelian group admitting a bijective
internal restricted-product decomposition over nontrivial non-abelian subgroups. -/
theorem exists_noncomm_bijective_coeRestrictedHom :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (ι : Type) (H : ι → Subgroup G),
      ¬ IsMulCommutative G ∧ (∀ i, ¬ IsMulCommutative (H i)) ∧
      ∃ (hcomm : Pairwise fun i j ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y),
        Function.Bijective (Subgroup.coeRestrictedHom hcomm) := by
  obtain ⟨hnt, hnot_G, hnot_H, hcomm, hbij⟩ := restrictedMulEquiv_perm_fin_three_prod
  exact ⟨_, _, hnt, Bool, _, hnot_G, hnot_H, hcomm, hbij⟩

/-- Existential summary witness: there exists a nontrivial non-abelian group with a
pairwise-commuting family of nontrivial subgroups for which `PaperLib.Subgroup.coeRestrictedHom`
fails to be injective because `iSupIndep` fails. -/
theorem exists_noncomm_not_injective_coeRestrictedHom :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (ι : Type) (H : ι → Subgroup G),
      ¬ IsMulCommutative G ∧ (∀ i, Nontrivial (H i)) ∧ ¬ iSupIndep H ∧
      ∃ (hcomm : Pairwise fun i j ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y),
        ¬ Function.Injective (Subgroup.coeRestrictedHom hcomm) := by
  obtain ⟨hnt, hnot_G, hKnt, hnind, hcomm, hninj⟩ :=
    not_injective_coeRestrictedHom_zpowers_perm_fin_three
  exact ⟨Equiv.Perm (Fin 3), inferInstance, hnt, Bool, _, hnot_G, hKnt, hnind, hcomm, hninj⟩

/-- Existential summary witness: there exists a nontrivial non-abelian group generated by a
supremum-independent family of nontrivial subgroups whose elements fail to commute pairwise. -/
theorem exists_noncomm_iSupIndep_iSup_eq_top_not_commute :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (ι : Type) (H : ι → Subgroup G),
      ¬ IsMulCommutative G ∧ (∀ i, Nontrivial (H i)) ∧ iSupIndep H ∧ (⨆ i, H i = ⊤) ∧
      ¬ Pairwise fun i j ↦ ∀ x ∈ H i, ∀ y ∈ H j, Commute x y := by
  obtain ⟨hnt, hnot_G, hLnt, hind, htop, hnot_comm, _⟩ := not_pairwise_commute_perm_fin_three
  exact ⟨Equiv.Perm (Fin 3), inferInstance, hnt, Bool, _, hnot_G, hLnt, hind, htop, hnot_comm⟩

end Witnesses

end RestrictedProduct

end PaperLib
