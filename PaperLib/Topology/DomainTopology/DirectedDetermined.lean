module

public import PaperLib.Topology.CompactOpen.CoreCompact
public import PaperLib.Topology.DomainTopology.Rudin
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Order.Directed
import Mathlib.Topology.Constructions

/-!
# Directed-Determined Spaces, Product Sobriety, and Categories of DCPOs

This module develops foundational domain-theoretic topology and order-categorical infrastructure:

1. **Product sobriety (`QuasiSober.prod`)**: the binary topological product of two quasi-sober
   spaces is quasi-sober (Gierz et al. Exercise 0-5.16).
2. **Product Scott closedness by slices (`Order.dirSupClosed_prod_of_slices`)**: a lower subset of a
   product preorder `P × Q` is closed under directed suprema if and only if every horizontal and
   vertical slice is closed under directed suprema (together with its `Topology.IsScott` form).
3. **Sobriety of Scott-topological join-semilattices (`quasiSober_of_continuous_sup`)**: Gierz
   et al. Corollary II-1.12 — a directed-complete semilattice `S` whose binary join is jointly
   Scott-continuous is sober in the Scott topology.
4. **Directed-determined spaces (`TopologicalSpace.IsDirectedDetermined`)**: Kou's generalization
   of Scott spaces on dcpos, characterized by openness of specialization upper sets via directed
   closures, together with unconditional membership for every `Topology.WithScott P` and
   `[Nontrivial]` positive (`Topology.WithScott ℕ`) and negative (`ℝ`) witnesses.
5. **Countable open-lattice Scott-product coincidence**: for countable directed-determined spaces
   `X` and `Y` (and in particular for `Topology.WithScott L` and `Topology.WithScott P` of
   arbitrary countable posets `L, P`), the Scott topology on `Opens X × Opens Y` coincides with the
   product of the Scott topologies on `Opens X` and `Opens Y`, yielding sobriety of
   `WithScott (Opens X)` and `WithScott (Opens X × Opens Y)`.
6. **Category of dcpos and sober dcpos (`Order.DcpoCat`, `Order.SoberDcpoCat`)**: the concrete
   category of directed-complete partial orders and Scott-continuous maps, its binary products,
   and the full subcategory of sober dcpos (showing that any reflective full subcategory of dcpos
   containing two dcpos must contain their order product).

## Main declarations

- `QuasiSober.prod`
- `Order.dirSupClosed_prod_of_slices`, `Order.dirSupClosed_prod_iff_of_slices`,
  `Topology.IsScott.isClosed_prod_of_slices`, `Topology.IsScott.isClosed_prod_iff_of_slices`
- `Topology.IsScott.quasiSober_of_continuous_sup`, `Topology.WithScott.quasiSober_of_continuous_sup`
- `TopologicalSpace.IsDirectedDetermined`, `TopologicalSpace.isDirectedDetermined_iff`,
  `TopologicalSpace.IsDirectedDetermined.isOpen_iff_of_stableUnderGeneralization`,
  `TopologicalSpace.isDirectedDetermined_withScott`,
  `TopologicalSpace.isDirectedDetermined_withScott_nat`,
  `TopologicalSpace.not_isDirectedDetermined_real`
- `TopologicalSpace.Opens.scott_prod_eq_prod_scott_of_countable`,
  `TopologicalSpace.Opens.withScottProdHomeomorph`,
  `TopologicalSpace.Opens.quasiSober_withScott_of_countable`,
  `TopologicalSpace.Opens.quasiSober_withScott_prod_of_countable`
- `Order.DcpoCat`, `Order.DcpoCat.Hom`, `Order.DcpoCat.prod`, `Order.DcpoCat.prodIsLimit`,
  `Order.soberDcpoProperty`, `Order.SoberDcpoCat`,
  `Order.SoberDcpoCat.soberDcpoProperty_prod_of_reflective`

## References

* Hualin Miao, Xiaoyong Xi, Xiaodong Jia, Qingguo Li, Dongsheng Zhao, *Products of two sober
  dcpo's need not be sober*, arXiv:2408.08587 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Filter Function Set Topology

universe u

/-! ### 1. Binary Products of Quasi-Sober Spaces -/

section QuasiSoberProd

/-- The binary product of two quasi-sober spaces is quasi-sober. -/
theorem QuasiSober.prod {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [QuasiSober α] [QuasiSober β] : QuasiSober (α × β) where
  sober {S} hSirr hScl := by
    have h₁ : IsIrreducible (Prod.fst '' S) := hSirr.image Prod.fst continuous_fst.continuousOn
    have h₂ : IsIrreducible (Prod.snd '' S) := hSirr.image Prod.snd continuous_snd.continuousOn
    obtain ⟨x, hx⟩ := QuasiSober.sober h₁.closure isClosed_closure
    obtain ⟨y, hy⟩ := QuasiSober.sober h₂.closure isClosed_closure
    have hxy_cl : (x, y) ∈ closure S := by
      rw [mem_closure_iff]
      intro W hW hxyW
      obtain ⟨U, V, hU, hV, hxU, hyV, hUVsub⟩ := isOpen_prod_iff.mp hW x y hxyW
      have hx_cl : x ∈ closure (Prod.fst '' S) := hx.def ▸ subset_closure (mem_singleton x)
      have hy_cl : y ∈ closure (Prod.snd '' S) := hy.def ▸ subset_closure (mem_singleton y)
      obtain ⟨u₁, hu₁U, hu₁S⟩ := mem_closure_iff.mp hx_cl U hU hxU
      obtain ⟨p, hpS, rfl⟩ := hu₁S
      obtain ⟨u₂, hu₂V, hu₂S⟩ := mem_closure_iff.mp hy_cl V hV hyV
      obtain ⟨q, hqS, rfl⟩ := hu₂S
      obtain ⟨r, hrS, hrU, hrV⟩ := hSirr.isPreirreducible (Prod.fst ⁻¹' U) (Prod.snd ⁻¹' V)
        (hU.preimage continuous_fst) (hV.preimage continuous_snd) ⟨p, hpS, hu₁U⟩ ⟨q, hqS, hu₂V⟩
      exact ⟨r, hUVsub ⟨hrU, hrV⟩, hrS⟩
    refine ⟨(x, y), Subset.antisymm (closure_minimal
      (singleton_subset_iff.mpr (hScl.closure_eq ▸ hxy_cl)) hScl) ?_⟩
    intro ⟨a, b⟩ habS
    rw [← singleton_prod_singleton, closure_prod_eq, mem_prod]
    have ha : a ∈ closure ({x} : Set α) :=
      hx.def ▸ subset_closure (mem_image_of_mem Prod.fst habS)
    have hb : b ∈ closure ({y} : Set β) :=
      hy.def ▸ subset_closure (mem_image_of_mem Prod.snd habS)
    exact ⟨ha, hb⟩

end QuasiSoberProd

/-! ### 2. Product Lower-Set Directed-Join Criterion and Continuous-Join Sobriety -/

namespace Order

/-- A lower subset `A` of a product preorder `P × Q` is closed under directed suprema
(`DirSupClosed`) if every horizontal and vertical slice of `A` is closed under directed
suprema. -/
theorem dirSupClosed_prod_of_slices {P Q : Type*} [Preorder P] [Preorder Q] {A : Set (P × Q)}
    (hAlow : IsLowerSet A)
    (hleft : ∀ (y₀ : Q) ⦃D : Set P⦄, (D ×ˢ {y₀}) ⊆ A → D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃a : P⦄, IsLUB D a → (a, y₀) ∈ A)
    (hright : ∀ (x₀ : P) ⦃E : Set Q⦄, ({x₀} ×ˢ E) ⊆ A → E.Nonempty → DirectedOn (· ≤ ·) E →
      ∀ ⦃b : Q⦄, IsLUB E b → (x₀, b) ∈ A) :
    DirSupClosed A := by
  intro D hDA hDne hDdir ⟨a₁, a₂⟩ hDlub
  have hD₁_ne : (Prod.fst '' D).Nonempty := hDne.image Prod.fst
  have hD₁_dir : DirectedOn (· ≤ ·) (Prod.fst '' D) :=
    directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.1)
  have hD₁_lub : IsLUB (Prod.fst '' D) a₁ := (isLUB_prod.mp hDlub).1
  have hD₂_ne : (Prod.snd '' D).Nonempty := hDne.image Prod.snd
  have hD₂_dir : DirectedOn (· ≤ ·) (Prod.snd '' D) :=
    directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.2)
  have hD₂_lub : IsLUB (Prod.snd '' D) a₂ := (isLUB_prod.mp hDlub).2
  have hslice_row : ∀ q ∈ Prod.snd '' D, (a₁, q) ∈ A := by
    rintro q ⟨⟨x₀, y₀⟩, hxy₀D, hq⟩
    have hDsub : (Prod.fst '' D) ×ˢ {q} ⊆ A := by
      rintro ⟨x, y⟩ ⟨⟨p, hpD, rfl⟩, hy⟩
      rw [mem_singleton_iff] at hy
      subst hy
      obtain ⟨⟨r₁, r₂⟩, hrD, hpr, hxy₀r⟩ := hDdir p hpD (x₀, y₀) hxy₀D
      exact hAlow ⟨hpr.1, hq ▸ hxy₀r.2⟩ (hDA hrD)
    exact hleft q hDsub hD₁_ne hD₁_dir hD₁_lub
  refine hright a₁ ?_ hD₂_ne hD₂_dir hD₂_lub
  rintro ⟨x, q⟩ ⟨hx, hq⟩
  rw [mem_singleton_iff] at hx
  subst hx
  exact hslice_row q hq

private lemma isLUB_slice_left {P Q : Type*} [Preorder P] [Preorder Q] {D : Set P}
    (hDne : D.Nonempty) (y₀ : Q) {a : P} (ha : IsLUB D a) :
    IsLUB ((fun x : P ↦ (x, y₀)) '' D) (a, y₀) := by
  rw [isLUB_prod]
  refine ⟨?_, ?_⟩
  · convert ha using 1
    ext x
    simp
  · have himg : Prod.snd '' ((fun x : P ↦ (x, y₀)) '' D) = {y₀} :=
      Set.ext fun y ↦ ⟨fun ⟨_, ⟨_, _, rfl⟩, hy⟩ ↦ hy.symm,
        fun hy ↦ ⟨(hDne.some, y₀), ⟨hDne.some, hDne.some_mem, rfl⟩, hy.symm⟩⟩
    rw [himg]
    exact isLUB_singleton

private lemma isLUB_slice_right {P Q : Type*} [Preorder P] [Preorder Q] {E : Set Q}
    (hEne : E.Nonempty) (x₀ : P) {b : Q} (hb : IsLUB E b) :
    IsLUB ((fun y : Q ↦ (x₀, y)) '' E) (x₀, b) := by
  rw [isLUB_prod]
  refine ⟨?_, ?_⟩
  · have himg : Prod.fst '' ((fun y : Q ↦ (x₀, y)) '' E) = {x₀} :=
      Set.ext fun x ↦ ⟨fun ⟨_, ⟨_, _, rfl⟩, hx⟩ ↦ hx.symm,
        fun hx ↦ ⟨(x₀, hEne.some), ⟨hEne.some, hEne.some_mem, rfl⟩, hx.symm⟩⟩
    rw [himg]
    exact isLUB_singleton
  · convert hb using 1
    ext y
    simp

/-- A lower subset `A` of a product preorder `P × Q` is closed under directed suprema
(`DirSupClosed`) if and only if every horizontal and vertical slice of `A` is closed under directed
suprema. -/
theorem dirSupClosed_prod_iff_of_slices {P Q : Type*} [Preorder P] [Preorder Q]
    {A : Set (P × Q)} (hAlow : IsLowerSet A) :
    DirSupClosed A ↔
      (∀ (y₀ : Q) ⦃D : Set P⦄, (D ×ˢ {y₀}) ⊆ A → D.Nonempty → DirectedOn (· ≤ ·) D →
        ∀ ⦃a : P⦄, IsLUB D a → (a, y₀) ∈ A) ∧
      (∀ (x₀ : P) ⦃E : Set Q⦄, ({x₀} ×ˢ E) ⊆ A → E.Nonempty → DirectedOn (· ≤ ·) E →
        ∀ ⦃b : Q⦄, IsLUB E b → (x₀, b) ∈ A) := by
  refine ⟨fun hAdsc ↦ ⟨fun y₀ D hDsub hDne hDdir a ha ↦ ?_,
      fun x₀ E hEsub hEne hEdir b hb ↦ ?_⟩,
    fun ⟨hleft, hright⟩ ↦ dirSupClosed_prod_of_slices hAlow hleft hright⟩
  · have hDsub' : (fun x : P ↦ (x, y₀)) '' D ⊆ A := by
      rintro _ ⟨x, hx, rfl⟩
      exact hDsub ⟨hx, rfl⟩
    have hDdir' : DirectedOn (· ≤ ·) ((fun x : P ↦ (x, y₀)) '' D) := by
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      obtain ⟨x₃, hx₃, hx₁₃, hx₂₃⟩ := hDdir x₁ hx₁ x₂ hx₂
      exact ⟨(x₃, y₀), ⟨x₃, hx₃, rfl⟩, ⟨hx₁₃, le_rfl⟩, ⟨hx₂₃, le_rfl⟩⟩
    exact hAdsc hDsub' (hDne.image _) hDdir' (isLUB_slice_left hDne y₀ ha)
  · have hEsub' : (fun y : Q ↦ (x₀, y)) '' E ⊆ A := by
      rintro _ ⟨y, hy, rfl⟩
      exact hEsub ⟨rfl, hy⟩
    have hEdir' : DirectedOn (· ≤ ·) ((fun y : Q ↦ (x₀, y)) '' E) := by
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      obtain ⟨y₃, hy₃, hy₁₃, hy₂₃⟩ := hEdir y₁ hy₁ y₂ hy₂
      exact ⟨(x₀, y₃), ⟨y₃, hy₃, rfl⟩, ⟨le_rfl, hy₁₃⟩, ⟨le_rfl, hy₂₃⟩⟩
    exact hAdsc hEsub' (hEne.image _) hEdir' (isLUB_slice_right hEne x₀ hb)

end Order

namespace Topology

namespace IsScott

/-- Slice criterion for Scott closedness of lower sets in a product of preorders:
a lower subset `A ⊆ P × Q` is Scott-closed if every horizontal directed slice
`{(xᵢ, y₀)}` and every vertical directed slice `{(x₀, yⱼ)}` contained in `A` has its supremum
in `A`. -/
theorem isClosed_prod_of_slices {P Q : Type*} [Preorder P] [Preorder Q]
    {t : TopologicalSpace (P × Q)} (ht : @IsScott (P × Q) univ _ t) {A : Set (P × Q)}
    (hAlow : IsLowerSet A)
    (hleft : ∀ ⦃D : Set (P × Q)⦄ ⦃y₀ : Q⦄, D ⊆ A → D.Nonempty → DirectedOn (· ≤ ·) D →
      (∀ p ∈ D, p.2 = y₀) → ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ A)
    (hright : ∀ ⦃D : Set (P × Q)⦄ ⦃x₀ : P⦄, D ⊆ A → D.Nonempty → DirectedOn (· ≤ ·) D →
      (∀ p ∈ D, p.1 = x₀) → ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ A) :
    @IsClosed (P × Q) t A := by
  let _ := t
  have _ := ht
  rw [isClosed_iff_isLowerSet_and_dirSupClosed]
  refine ⟨hAlow, Order.dirSupClosed_prod_of_slices hAlow ?_ ?_⟩
  · intro y₀ D hDsub hDne hDdir a ha
    have hDsub' : (fun x : P ↦ (x, y₀)) '' D ⊆ A := by
      rintro _ ⟨x, hx, rfl⟩
      exact hDsub ⟨hx, rfl⟩
    have hDdir' : DirectedOn (· ≤ ·) ((fun x : P ↦ (x, y₀)) '' D) := by
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      obtain ⟨x₃, hx₃, hx₁₃, hx₂₃⟩ := hDdir x₁ hx₁ x₂ hx₂
      exact ⟨(x₃, y₀), ⟨x₃, hx₃, rfl⟩, ⟨hx₁₃, le_rfl⟩, ⟨hx₂₃, le_rfl⟩⟩
    exact hleft hDsub' (hDne.image _) hDdir' (by rintro _ ⟨x, _, rfl⟩; rfl)
      (Order.isLUB_slice_left hDne y₀ ha)
  · intro x₀ E hEsub hEne hEdir b hb
    have hEsub' : (fun y : Q ↦ (x₀, y)) '' E ⊆ A := by
      rintro _ ⟨y, hy, rfl⟩
      exact hEsub ⟨rfl, hy⟩
    have hEdir' : DirectedOn (· ≤ ·) ((fun y : Q ↦ (x₀, y)) '' E) := by
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      obtain ⟨y₃, hy₃, hy₁₃, hy₂₃⟩ := hEdir y₁ hy₁ y₂ hy₂
      exact ⟨(x₀, y₃), ⟨y₃, hy₃, rfl⟩, ⟨le_rfl, hy₁₃⟩, ⟨le_rfl, hy₂₃⟩⟩
    exact hright hEsub' (hEne.image _) hEdir' (by rintro _ ⟨y, _, rfl⟩; rfl)
      (Order.isLUB_slice_right hEne x₀ hb)

/-- Full slice characterization for Scott closedness of lower sets in a product of preorders:
a lower subset `A ⊆ P × Q` is Scott-closed if and only if every horizontal directed slice
`{(xᵢ, y₀)}` and every vertical directed slice `{(x₀, yⱼ)}` contained in `A` has its supremum
in `A`. -/
theorem isClosed_prod_iff_of_slices {P Q : Type*} [Preorder P] [Preorder Q]
    {t : TopologicalSpace (P × Q)} (ht : @IsScott (P × Q) univ _ t) {A : Set (P × Q)}
    (hAlow : IsLowerSet A) :
    @IsClosed (P × Q) t A ↔
      (∀ ⦃D : Set (P × Q)⦄ ⦃y₀ : Q⦄, D ⊆ A → D.Nonempty → DirectedOn (· ≤ ·) D →
        (∀ p ∈ D, p.2 = y₀) → ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ A) ∧
      (∀ ⦃D : Set (P × Q)⦄ ⦃x₀ : P⦄, D ⊆ A → D.Nonempty → DirectedOn (· ≤ ·) D →
        (∀ p ∈ D, p.1 = x₀) → ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ A) := by
  let _ := t
  have _ := ht
  refine ⟨fun hAcl ↦ ?_, fun ⟨hleft, hright⟩ ↦ isClosed_prod_of_slices ht hAlow hleft hright⟩
  have hAdsc : DirSupClosed A := dirSupClosed_of_isClosed hAcl
  exact ⟨fun D y₀ hDA hDne hDdir _ u hu ↦ hAdsc hDA hDne hDdir hu,
    fun D x₀ hDA hDne hDdir _ u hu ↦ hAdsc hDA hDne hDdir hu⟩

/-- **Gierz et al. Corollary II-1.12**: if a directed-complete join-semilattice `S` equipped with
the Scott topology has a jointly continuous binary join `(x, y) ↦ x ⊔ y` on `S × S` (with the
product topology), then `S` is quasi-sober (hence sober if `S` is a partial order). -/
theorem quasiSober_of_continuous_sup {S : Type*} [SemilatticeSup S] [Order.IsDirectedComplete S]
    [TopologicalSpace S] [IsScott S univ] (hsup : Continuous fun p : S × S ↦ p.1 ⊔ p.2) :
    QuasiSober S where
  sober {A} hAirr hAcl := by
    have hAlow : IsLowerSet A := isLowerSet_of_isClosed hAcl
    have hAdsc : DirSupClosed A := dirSupClosed_of_isClosed hAcl
    have hAsup : ∀ x ∈ A, ∀ y ∈ A, x ⊔ y ∈ A := by
      intro x hxA y hyA
      by_contra hnot
      have hopen : IsOpen ((fun p : S × S ↦ p.1 ⊔ p.2) ⁻¹' Aᶜ) :=
        hAcl.isOpen_compl.preimage hsup
      obtain ⟨U, V, hU, hV, hxU, hyV, hUVsub⟩ := isOpen_prod_iff.mp hopen x y hnot
      obtain ⟨z, hzA, hzU, hzV⟩ :=
        hAirr.isPreirreducible U V hU hV ⟨x, hxA, hxU⟩ ⟨y, hyA, hyV⟩
      have hzz : (z, z) ∈ (fun p : S × S ↦ p.1 ⊔ p.2) ⁻¹' Aᶜ := hUVsub ⟨hzU, hzV⟩
      change z ⊔ z ∈ Aᶜ at hzz
      rw [sup_idem] at hzz
      exact hzz hzA
    have hAdir : DirectedOn (· ≤ ·) A :=
      fun x hx y hy ↦ ⟨x ⊔ y, hAsup x hx y hy, le_sup_left, le_sup_right⟩
    obtain ⟨u, hulub⟩ := Order.IsDirectedComplete.exists_isLUB hAirr.nonempty hAdir
    have huA : u ∈ A := hAdsc Subset.rfl hAirr.nonempty hAdir hulub
    refine ⟨u, Subset.antisymm (closure_minimal (singleton_subset_iff.mpr huA) hAcl) ?_⟩
    intro a haA
    rw [closure_singleton, mem_Iic]
    exact hulub.1 haA

end IsScott

namespace WithScott

/-- `Topology.WithScott S` is quasi-sober whenever `S` is a directed-complete join-semilattice
whose binary join is jointly continuous for the product topology on `WithScott S × WithScott S`. -/
theorem quasiSober_of_continuous_sup {S : Type*} [SemilatticeSup S] [Order.IsDirectedComplete S]
    (hsup : Continuous fun p : WithScott S × WithScott S ↦
      WithScott.toScott (WithScott.ofScott p.1 ⊔ WithScott.ofScott p.2)) :
    QuasiSober (WithScott S) :=
  let _ : SemilatticeSup (WithScott S) := ‹SemilatticeSup S›
  IsScott.quasiSober_of_continuous_sup hsup

end WithScott

end Topology

/-! ### 3. Directed-Determined Spaces (Kou) -/

namespace TopologicalSpace

/-- A topological space `X` is *directed-determined* (in the sense of Kou) if it is $T_0$ and
every upper set `U` in the specialization order is open whenever for every specialization-directed
subset `D ⊆ X`, `(closure D ∩ U).Nonempty` implies `(D ∩ U).Nonempty`. -/
class IsDirectedDetermined (X : Type*) [TopologicalSpace X] : Prop where
  /-- A directed-determined space is $T_0$. -/
  to_t0Space : T0Space X
  /-- An upper set in the specialization order is open if its intersection with the closure of any
  directed set forces it to meet that directed set. -/
  isOpen_of_dirSupInacc : ∀ ⦃U : Set X⦄, StableUnderGeneralization U →
    (∀ ⦃D : Set X⦄, IsDirectedSet D → (closure D ∩ U).Nonempty → (D ∩ U).Nonempty) → IsOpen U

attribute [instance] IsDirectedDetermined.to_t0Space

section DirectedDeterminedAPI

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- Unfolding characterization of `TopologicalSpace.IsDirectedDetermined`. -/
@[simp, grind =]
theorem isDirectedDetermined_iff :
    IsDirectedDetermined X ↔
      T0Space X ∧ ∀ ⦃U : Set X⦄, StableUnderGeneralization U →
        (∀ ⦃D : Set X⦄, IsDirectedSet D → (closure D ∩ U).Nonempty → (D ∩ U).Nonempty) →
          IsOpen U :=
  ⟨fun h ↦ ⟨h.to_t0Space, h.isOpen_of_dirSupInacc⟩, fun ⟨h₀, h⟩ ↦ ⟨h₀, h⟩⟩

/-- In a directed-determined space `X`, a subset `U` stable under generalization (an upper set in
the specialization order) is open if and only if `(closure D ∩ U).Nonempty → (D ∩ U).Nonempty` for
every specialization-directed subset `D ⊆ X`. -/
theorem IsDirectedDetermined.isOpen_iff_of_stableUnderGeneralization [IsDirectedDetermined X]
    {U : Set X} (hU : StableUnderGeneralization U) :
    IsOpen U ↔ ∀ ⦃D : Set X⦄, IsDirectedSet D → (closure D ∩ U).Nonempty → (D ∩ U).Nonempty := by
  refine ⟨fun hUopen D _ ⟨x, hxcl, hxU⟩ ↦ ?_,
    IsDirectedDetermined.isOpen_of_dirSupInacc hU⟩
  obtain ⟨d, hdU, hdD⟩ := mem_closure_iff.mp hxcl U hUopen hxU
  exact ⟨d, hdD, hdU⟩

/-- Every partial order equipped with the Scott topology (`Topology.IsScott P Set.univ`) is
directed-determined. -/
theorem isDirectedDetermined_of_isScott {P : Type*} [PartialOrder P] [TopologicalSpace P]
    [IsScott P univ] : IsDirectedDetermined P := by
  refine ⟨inferInstance, fun U hUgen hUdir ↦ ?_⟩
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
  have hUup : IsUpperSet U := fun a b hab ha ↦
    hUgen (specializes_iff_mem_closure.mpr (by rwa [IsScott.closure_singleton, mem_Iic])) ha
  refine ⟨hUup, fun D hDne hDdir u hDlub huU ↦ ?_⟩
  have hDspec : IsDirectedSet D := by
    refine isDirectedSet_iff.mpr ⟨hDne, fun x hx y hy ↦ ?_⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hDdir x hx y hy
    exact ⟨z, hz, specializes_iff_mem_closure.mpr (by rwa [IsScott.closure_singleton, mem_Iic]),
      specializes_iff_mem_closure.mpr (by rwa [IsScott.closure_singleton, mem_Iic])⟩
  have hucl : u ∈ closure D := by
    by_contra hucl
    have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
    rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ] at hopen
    obtain ⟨d, hdD, hdnot⟩ := hopen.2 hDne hDdir hDlub hucl
    exact hdnot (subset_closure hdD)
  exact hUdir hDspec ⟨u, hucl, huU⟩

/-- `Topology.WithScott P` is directed-determined for every partial order `P`. -/
instance isDirectedDetermined_withScott {P : Type*} [PartialOrder P] :
    IsDirectedDetermined (WithScott P) :=
  isDirectedDetermined_of_isScott

/-- Positive `[Nontrivial]` witness: `Topology.WithScott ℕ` is directed-determined. -/
theorem isDirectedDetermined_withScott_nat : IsDirectedDetermined (WithScott ℕ) :=
  inferInstance

/-- Negative `[Nontrivial]` witness: `ℝ` with the Euclidean topology is not directed-determined
because every directed set in a $T_1$ space is a singleton, yet `{(0 : ℝ)}` is not open. -/
theorem not_isDirectedDetermined_real : ¬ IsDirectedDetermined ℝ := by
  intro hDD
  have hopen : IsOpen ({(0 : ℝ)} : Set ℝ) := by
    refine IsDirectedDetermined.isOpen_of_dirSupInacc
      (fun x y hxy hx ↦ hxy.eq ▸ hx) fun D hD ⟨x, hxcl, hx0⟩ ↦ ?_
    obtain ⟨d₀, hd₀D⟩ := hD.nonempty
    have hDeq : D = {d₀} := by
      ext y
      refine ⟨fun hy ↦ ?_, fun hy ↦ (mem_singleton_iff.mp hy) ▸ hd₀D⟩
      obtain ⟨z, _, hzd, hzy⟩ := hD.directedOn d₀ hd₀D y hy
      rw [← hzy.eq, hzd.eq]
      exact mem_singleton d₀
    rw [hDeq, isClosed_singleton.closure_eq] at hxcl
    exact ⟨x, hDeq ▸ hxcl, hx0⟩
  have hmem : ({(0 : ℝ)} : Set ℝ) ∈ 𝓝 (0 : ℝ) := hopen.mem_nhds rfl
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hmem
  have hpt : min (ε / 2) 1 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hεpos) zero_lt_one)]
    exact (min_le_left _ _).trans_lt (half_lt_self hεpos)
  have hzero : min (ε / 2) 1 = 0 := mem_singleton_iff.mp (hεsub hpt)
  exact (lt_min (half_pos hεpos) zero_lt_one).ne' hzero

end DirectedDeterminedAPI

/-! ### 4. Countable Open-Lattice Scott-Product Coincidence -/

namespace Opens

section CountableDirectedDetermined

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma scott_prod_le_prod_scott_aux (P Q : Type*) [Preorder P] [Preorder Q] :
    Topology.scott (P × Q) univ ≤
      (@instTopologicalSpaceProd (WithScott P) (WithScott Q) _ _) := by
  let _ : TopologicalSpace (WithScott P) := inferInstance
  let _ : TopologicalSpace (WithScott Q) := inferInstance
  intro S hS
  have hS' : IsOpen[(@instTopologicalSpaceProd (WithScott P) (WithScott Q) _ _)]
      ((fun p : WithScott P × WithScott Q ↦
        (WithScott.ofScott p.1, WithScott.ofScott p.2)) ⁻¹' S) := hS
  rw [isOpen_prod_iff] at hS'
  let _ : TopologicalSpace (P × Q) := Topology.scott (P × Q) univ
  have _ : Topology.IsScott (P × Q) univ := ⟨rfl⟩
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
  refine ⟨?_, ?_⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩ hmem
    obtain ⟨U, V, hUo, hVo, haU, hbV, hUVsub⟩ :=
      hS' (WithScott.toScott a₁) (WithScott.toScott b₁) hmem
    exact hUVsub ⟨Topology.IsScott.isUpperSet_of_isOpen (D := univ) hUo ha haU,
      Topology.IsScott.isUpperSet_of_isOpen (D := univ) hVo hb hbV⟩
  · intro D hDne hDdir ⟨u₁, u₂⟩ hDlub huS
    obtain ⟨U, V, hUo, hVo, hu₁U, hu₂V, hUVsub⟩ :=
      hS' (WithScott.toScott u₁) (WithScott.toScott u₂) huS
    have hD₁_lub : IsLUB (Prod.fst '' D) u₁ := (isLUB_prod.mp hDlub).1
    have hD₂_lub : IsLUB (Prod.snd '' D) u₂ := (isLUB_prod.mp hDlub).2
    have hUo_inacc : DirSupInacc (WithScott.toScott ⁻¹' U) :=
      dirSupInaccOn_univ.mp ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (α := WithScott P) (D := univ)).mp hUo).2
    have hVo_inacc : DirSupInacc (WithScott.toScott ⁻¹' V) :=
      dirSupInaccOn_univ.mp ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (α := WithScott Q) (D := univ)).mp hVo).2
    obtain ⟨_, ⟨p₁, hp₁D, rfl⟩, hp₁U⟩ := hUo_inacc (hDne.image Prod.fst)
      (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.1)) hD₁_lub hu₁U
    obtain ⟨_, ⟨p₂, hp₂D, rfl⟩, hp₂V⟩ := hVo_inacc (hDne.image Prod.snd)
      (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.2)) hD₂_lub hu₂V
    obtain ⟨p, hpD, hp₁p, hp₂p⟩ := hDdir p₁ hp₁D p₂ hp₂D
    have hpU : WithScott.toScott p.1 ∈ U :=
      Topology.IsScott.isUpperSet_of_isOpen (D := univ) hUo hp₁p.1 hp₁U
    have hpV : WithScott.toScott p.2 ∈ V :=
      Topology.IsScott.isUpperSet_of_isOpen (D := univ) hVo hp₂p.2 hp₂V
    exact ⟨p, hpD, hUVsub ⟨hpU, hpV⟩⟩

private lemma isOpen_seqTail_of_isDirectedDetermined [IsDirectedDetermined X]
    {U : Opens X} {xseq : ℕ → X} (hxcov : ∀ x ∈ U, ∃ n, xseq n = x)
    (Wseq : ℕ → Opens X) (hWcov : ∀ k n, n ≤ k → xseq n ∈ Wseq k) (m : ℕ) :
    IsOpen ((⋂ k ∈ Ici m, (Wseq k : Set X)) ∩ (U : Set X)) := by
  let S : Set X := (⋂ k ∈ Ici m, (Wseq k : Set X)) ∩ (U : Set X)
  have hSgen : StableUnderGeneralization S := by
    intro a b hab ⟨haW, haU⟩
    refine ⟨mem_iInter₂.mpr fun k hk ↦ ?_, U.isOpen.stableUnderGeneralization hab haU⟩
    exact (Wseq k).isOpen.stableUnderGeneralization hab (mem_iInter₂.mp haW k hk)
  refine IsDirectedDetermined.isOpen_of_dirSupInacc hSgen fun D hD ⟨u, hucl, huW, huU⟩ ↦ ?_
  obtain ⟨d₀, hd₀U, hd₀D⟩ := mem_closure_iff.mp hucl (U : Set X) U.isOpen huU
  obtain ⟨n₀, hn₀⟩ := hxcov d₀ hd₀U
  rcases le_or_gt n₀ m with hm | hmlt
  · refine ⟨d₀, hd₀D, mem_iInter₂.mpr fun k hk ↦ ?_, hd₀U⟩
    rw [← hn₀]
    exact hWcov k n₀ (hm.trans (mem_Ici.mp hk))
  · let T : Set X := (⋂ k ∈ Ico m n₀, (Wseq k : Set X)) ∩ (U : Set X)
    have hTopen : IsOpen T := by
      refine IsOpen.inter ?_ U.isOpen
      exact (finite_Ico m n₀).isOpen_biInter fun k _ ↦ (Wseq k).isOpen
    have huT : u ∈ T := ⟨mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp huW k hk.1, huU⟩
    obtain ⟨d₁, hd₁T, hd₁D⟩ := mem_closure_iff.mp hucl T hTopen huT
    obtain ⟨d, hdD, hd₀d, hd₁d⟩ := hD.directedOn d₀ hd₀D d₁ hd₁D
    refine ⟨d, hdD, mem_iInter₂.mpr fun k hk ↦ ?_,
      U.isOpen.stableUnderGeneralization hd₀d hd₀U⟩
    rcases lt_or_ge k n₀ with hklt | hkn₀
    · exact (Wseq k).isOpen.stableUnderGeneralization hd₁d
        (mem_iInter₂.mp hd₁T.1 k ⟨mem_Ici.mp hk, hklt⟩)
    · refine (Wseq k).isOpen.stableUnderGeneralization hd₀d ?_
      rw [← hn₀]
      exact hWcov k n₀ hkn₀

private lemma isDirected_seqTail_pair
    {U : Opens X} {V : Opens Y} {Wseq : ℕ → Opens X} {W'seq : ℕ → Opens Y}
    (U_seq : ℕ → Opens X) (V_seq : ℕ → Opens Y)
    (hU_eq : ∀ n, (U_seq n : Set X) = (⋂ k ∈ Ici n, (Wseq k : Set X)) ∩ (U : Set X))
    (hV_eq : ∀ n, (V_seq n : Set Y) = (⋂ k ∈ Ici n, (W'seq k : Set Y)) ∩ (V : Set Y)) :
    DirectedOn (· ≤ ·) (Set.range fun n : ℕ ↦ (U_seq n, V_seq n)) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  refine ⟨(U_seq (max m n), V_seq (max m n)), ⟨max m n, rfl⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x hx
    dsimp only at hx ⊢
    rw [← SetLike.mem_coe, hU_eq] at hx ⊢
    exact ⟨mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hx.1 k ((le_max_left m n).trans hk), hx.2⟩
  · intro y hy
    dsimp only at hy ⊢
    rw [← SetLike.mem_coe, hV_eq] at hy ⊢
    exact ⟨mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hy.1 k ((le_max_left m n).trans hk), hy.2⟩
  · intro x hx
    dsimp only at hx ⊢
    rw [← SetLike.mem_coe, hU_eq] at hx ⊢
    exact ⟨mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hx.1 k ((le_max_right m n).trans hk), hx.2⟩
  · intro y hy
    dsimp only at hy ⊢
    rw [← SetLike.mem_coe, hV_eq] at hy ⊢
    exact ⟨mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hy.1 k ((le_max_right m n).trans hk), hy.2⟩

private lemma isLUB_seqTail_of_mem
    {U : Opens X} {xseq : ℕ → X} (hxcov : ∀ x ∈ U, ∃ n, xseq n = x)
    {Wseq : ℕ → Opens X} (hWcov : ∀ k n, n ≤ k → xseq n ∈ Wseq k)
    (U_seq : ℕ → Opens X)
    (hU_eq : ∀ n, (U_seq n : Set X) = (⋂ k ∈ Ici n, (Wseq k : Set X)) ∩ (U : Set X)) :
    IsLUB (Set.range U_seq) U := by
  refine ⟨?_, fun B hB x hxU ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩ x hx
    rw [← SetLike.mem_coe, hU_eq] at hx
    exact hx.2
  · obtain ⟨n, rfl⟩ := hxcov x hxU
    have hxUn : xseq n ∈ U_seq n := by
      rw [← SetLike.mem_coe, hU_eq]
      exact ⟨mem_iInter₂.mpr fun k hk ↦ hWcov k n hk, hxU⟩
    exact hB (mem_range_self n) hxUn

private lemma isScott_open_principalUpperFinset
    {Z : Type*} [TopologicalSpace Z] (s : Finset Z) :
    IsOpen[Topology.scott (Opens Z) univ] {W : Opens Z | ∀ z ∈ s, z ∈ W} := by
  rw [@PaperLib.Topology.isOpen_scott_univ_iff (Opens Z) _]
  refine ⟨fun W₁ W₂ hle hW₁ z hz ↦ hle (hW₁ z hz), fun D hDne hDdir hsup ↦ ?_⟩
  have hsup_mem : ∀ z ∈ s, ∃ W ∈ D, z ∈ W := by
    intro z hz
    have hzs : z ∈ sSup D := hsup z hz
    rwa [Opens.mem_sSup] at hzs
  choose W hWD hzW using fun z : s ↦ hsup_mem z.val z.property
  have hfin : ∀ t : Finset s, ∃ W ∈ D, ∀ z ∈ t, z.val ∈ W := by
    intro t
    classical
    induction t using Finset.induction with
    | empty =>
      obtain ⟨W₀, hW₀⟩ := hDne
      exact ⟨W₀, hW₀, fun z hz ↦ False.elim (Finset.notMem_empty z hz)⟩
    | insert a t' _ ih =>
      obtain ⟨W₁, hW₁, hW₁cov⟩ := ih
      obtain ⟨W₂, hW₂D, hle₁, hle₂⟩ := hDdir W₁ hW₁ (W a) (hWD a)
      refine ⟨W₂, hW₂D, fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hzt'
      · exact hle₂ (hzW z)
      · exact hle₁ (hW₁cov z hzt')
  obtain ⟨W_top, hW_topD, hW_topcov⟩ := hfin Finset.univ
  exact ⟨W_top, hW_topD, fun z hz ↦ hW_topcov ⟨z, hz⟩ (Finset.mem_univ _)⟩

private lemma opens_seq_of_nonempty {Z : Type*} [TopologicalSpace Z] [Countable Z]
    {U : Opens Z} (hne : (U : Set Z).Nonempty) :
    ∃ xseq : ℕ → Z, (∀ n, xseq n ∈ U) ∧ ∀ z ∈ U, ∃ n, xseq n = z := by
  obtain ⟨g, hg⟩ := (Set.to_countable (U : Set Z)).exists_surjective hne
  refine ⟨fun n ↦ (g n).val, fun n ↦ (g n).property, fun z hzU ↦ ?_⟩
  obtain ⟨n, hn⟩ := hg ⟨z, hzU⟩
  exact ⟨n, congrArg Subtype.val hn⟩

private lemma exists_prod_scott_nbhd_of_scott_open
    [Countable X] [Countable Y] [IsDirectedDetermined X] [IsDirectedDetermined Y]
    {𝒰 : Set (Opens X × Opens Y)} (h𝒰 : IsOpen[Topology.scott (Opens X × Opens Y) univ] 𝒰)
    {U : Opens X} {V : Opens Y} (hUV : (U, V) ∈ 𝒰) :
    ∃ (A : Set (Opens X)) (B : Set (Opens Y)),
      IsOpen[Topology.scott (Opens X) univ] A ∧
      IsOpen[Topology.scott (Opens Y) univ] B ∧
      U ∈ A ∧ V ∈ B ∧ A ×ˢ B ⊆ 𝒰 := by
  classical
  let _ : TopologicalSpace (Opens X) := Topology.scott (Opens X) univ
  let _ : TopologicalSpace (Opens Y) := Topology.scott (Opens Y) univ
  let _ : TopologicalSpace (Opens X × Opens Y) := Topology.scott (Opens X × Opens Y) univ
  have hIsScott : Topology.IsScott (Opens X × Opens Y) univ := ⟨rfl⟩
  have h𝒰upper : IsUpperSet 𝒰 := Topology.IsScott.isUpperSet_of_isOpen (D := univ) h𝒰
  have h𝒰inacc : DirSupInacc 𝒰 :=
    dirSupInaccOn_univ.mp ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (D := univ)).mp h𝒰).2
  by_contra! hnone
  rcases eq_empty_or_nonempty (U : Set X) with hUempty | hUne
  · have hUbot : U = ⊥ := Opens.ext hUempty
    rcases eq_empty_or_nonempty (V : Set Y) with hVempty | hVne
    · have hVbot : V = ⊥ := Opens.ext hVempty
      refine hnone univ univ isOpen_univ isOpen_univ trivial trivial ?_
      rintro ⟨A, B⟩ _
      exact h𝒰upper ⟨hUbot ▸ bot_le, hVbot ▸ bot_le⟩ hUV
    · obtain ⟨yseq, hymem, hycov⟩ := opens_seq_of_nonempty hVne
      let 𝒱 : ℕ → Set (Opens Y) :=
        fun n ↦ {W : Opens Y | ∀ y ∈ (Finset.range (n + 1)).image yseq, y ∈ W}
      have h𝒱open : ∀ n, IsOpen[Topology.scott (Opens Y) univ] (𝒱 n) :=
        fun n ↦ isScott_open_principalUpperFinset _
      have hVmem : ∀ n, V ∈ 𝒱 n := fun n y hy ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        exact hymem k
      have hfail : ∀ n, ∃ W' : Opens Y, W' ∈ 𝒱 n ∧ (⊥, W') ∉ 𝒰 := by
        intro n
        by_contra! hall
        refine hnone univ (𝒱 n) isOpen_univ (h𝒱open n) trivial (hVmem n) ?_
        rintro ⟨A, B⟩ ⟨_, hB⟩
        exact h𝒰upper ⟨(bot_le : (⊥ : Opens X) ≤ A), (le_rfl : B ≤ B)⟩ (hall B hB)
      choose W'seq hW'mem hW'not using hfail
      have hW'cov : ∀ k n, n ≤ k → yseq n ∈ W'seq k := fun k n hnk ↦
        hW'mem k (yseq n) (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnk),
          rfl⟩)
      let V_seq : ℕ → Opens Y := fun n ↦
        ⟨(⋂ k ∈ Ici n, (W'seq k : Set Y)) ∩ (V : Set Y),
          isOpen_seqTail_of_isDirectedDetermined hycov W'seq hW'cov n⟩
      have hpair_dir : DirectedOn (· ≤ ·) (Set.range fun n : ℕ ↦ (U, V_seq n)) := by
        rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
        refine ⟨(U, V_seq (max m n)), ⟨max m n, rfl⟩, ⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩
        · intro y hy
          exact ⟨mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hy.1 k ((le_max_left m n).trans hk),
            hy.2⟩
        · intro y hy
          exact ⟨mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hy.1 k ((le_max_right m n).trans hk),
            hy.2⟩
      have hpair_lub : IsLUB (Set.range fun n : ℕ ↦ (U, V_seq n)) (U, V) := by
        rw [isLUB_prod]
        refine ⟨?_, ?_⟩
        · have himg : Prod.fst '' (Set.range fun n : ℕ ↦ (U, V_seq n)) = {U} :=
            Set.ext fun A ↦ ⟨fun ⟨_, ⟨_, rfl⟩, hA⟩ ↦ hA.symm,
              fun hA ↦ ⟨(U, V_seq 0), ⟨0, rfl⟩, hA.symm⟩⟩
          rw [himg]
          exact isLUB_singleton
        · convert isLUB_seqTail_of_mem hycov hW'cov V_seq (fun _ ↦ rfl) using 1
          ext B
          simp
      obtain ⟨_, ⟨n, rfl⟩, hn𝒰⟩ := h𝒰inacc (range_nonempty _) hpair_dir hpair_lub hUV
      have hle : (U, V_seq n) ≤ (⊥, W'seq n) := by
        refine ⟨hUbot.le, fun y hy ↦ ?_⟩
        exact mem_iInter₂.mp hy.1 n (mem_Ici.mpr le_rfl)
      exact hW'not n (h𝒰upper hle hn𝒰)
  · rcases eq_empty_or_nonempty (V : Set Y) with hVempty | hVne
    · have hVbot : V = ⊥ := Opens.ext hVempty
      obtain ⟨xseq, hxmem, hxcov⟩ := opens_seq_of_nonempty hUne
      let 𝒰ₙ : ℕ → Set (Opens X) :=
        fun n ↦ {W : Opens X | ∀ x ∈ (Finset.range (n + 1)).image xseq, x ∈ W}
      have h𝒰ₙopen : ∀ n, IsOpen[Topology.scott (Opens X) univ] (𝒰ₙ n) :=
        fun n ↦ isScott_open_principalUpperFinset _
      have hUmem : ∀ n, U ∈ 𝒰ₙ n := fun n x hx ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact hxmem k
      have hfail : ∀ n, ∃ W : Opens X, W ∈ 𝒰ₙ n ∧ (W, ⊥) ∉ 𝒰 := by
        intro n
        by_contra! hall
        refine hnone (𝒰ₙ n) univ (h𝒰ₙopen n) isOpen_univ (hUmem n) trivial ?_
        rintro ⟨A, B⟩ ⟨hA, _⟩
        exact h𝒰upper ⟨(le_rfl : A ≤ A), (bot_le : (⊥ : Opens Y) ≤ B)⟩ (hall A hA)
      choose Wseq hWmem hWnot using hfail
      have hWcov : ∀ k n, n ≤ k → xseq n ∈ Wseq k := fun k n hnk ↦
        hWmem k (xseq n) (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnk),
          rfl⟩)
      let U_seq : ℕ → Opens X := fun n ↦
        ⟨(⋂ k ∈ Ici n, (Wseq k : Set X)) ∩ (U : Set X),
          isOpen_seqTail_of_isDirectedDetermined hxcov Wseq hWcov n⟩
      have hpair_dir : DirectedOn (· ≤ ·) (Set.range fun n : ℕ ↦ (U_seq n, V)) := by
        rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
        refine ⟨(U_seq (max m n), V), ⟨max m n, rfl⟩, ⟨?_, le_rfl⟩, ⟨?_, le_rfl⟩⟩
        · intro x hx
          exact ⟨mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hx.1 k ((le_max_left m n).trans hk),
            hx.2⟩
        · intro x hx
          exact ⟨mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hx.1 k ((le_max_right m n).trans hk),
            hx.2⟩
      have hpair_lub : IsLUB (Set.range fun n : ℕ ↦ (U_seq n, V)) (U, V) := by
        rw [isLUB_prod]
        refine ⟨?_, ?_⟩
        · convert isLUB_seqTail_of_mem hxcov hWcov U_seq (fun _ ↦ rfl) using 1
          ext A
          simp
        · have himg : Prod.snd '' (Set.range fun n : ℕ ↦ (U_seq n, V)) = {V} :=
            Set.ext fun B ↦ ⟨fun ⟨_, ⟨_, rfl⟩, hB⟩ ↦ hB.symm,
              fun hB ↦ ⟨(U_seq 0, V), ⟨0, rfl⟩, hB.symm⟩⟩
          rw [himg]
          exact isLUB_singleton
      obtain ⟨_, ⟨n, rfl⟩, hn𝒰⟩ := h𝒰inacc (range_nonempty _) hpair_dir hpair_lub hUV
      have hle : (U_seq n, V) ≤ (Wseq n, ⊥) := by
        refine ⟨fun x hx ↦ ?_, hVbot.le⟩
        exact mem_iInter₂.mp hx.1 n (mem_Ici.mpr le_rfl)
      exact hWnot n (h𝒰upper hle hn𝒰)
    · obtain ⟨xseq, hxmem, hxcov⟩ := opens_seq_of_nonempty hUne
      obtain ⟨yseq, hymem, hycov⟩ := opens_seq_of_nonempty hVne
      let 𝒰ₙ : ℕ → Set (Opens X) :=
        fun n ↦ {W : Opens X | ∀ x ∈ (Finset.range (n + 1)).image xseq, x ∈ W}
      let 𝒱ₙ : ℕ → Set (Opens Y) :=
        fun n ↦ {W : Opens Y | ∀ y ∈ (Finset.range (n + 1)).image yseq, y ∈ W}
      have h𝒰ₙopen : ∀ n, IsOpen[Topology.scott (Opens X) univ] (𝒰ₙ n) :=
        fun n ↦ isScott_open_principalUpperFinset _
      have h𝒱ₙopen : ∀ n, IsOpen[Topology.scott (Opens Y) univ] (𝒱ₙ n) :=
        fun n ↦ isScott_open_principalUpperFinset _
      have hUmem : ∀ n, U ∈ 𝒰ₙ n := fun n x hx ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact hxmem k
      have hVmem : ∀ n, V ∈ 𝒱ₙ n := fun n y hy ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        exact hymem k
      have hfail : ∀ n, ∃ p : Opens X × Opens Y, p.1 ∈ 𝒰ₙ n ∧ p.2 ∈ 𝒱ₙ n ∧ p ∉ 𝒰 := by
        intro n
        by_contra! hall
        exact hnone (𝒰ₙ n) (𝒱ₙ n) (h𝒰ₙopen n) (h𝒱ₙopen n) (hUmem n) (hVmem n)
          fun p ⟨hp₁, hp₂⟩ ↦ hall p hp₁ hp₂
      choose Wpair hW₁ hW₂ hWnot using hfail
      let Wseq : ℕ → Opens X := fun k ↦ (Wpair k).1
      let W'seq : ℕ → Opens Y := fun k ↦ (Wpair k).2
      have hWcov : ∀ k n, n ≤ k → xseq n ∈ Wseq k := fun k n hnk ↦
        hW₁ k (xseq n) (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnk),
          rfl⟩)
      have hW'cov : ∀ k n, n ≤ k → yseq n ∈ W'seq k := fun k n hnk ↦
        hW₂ k (yseq n) (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnk),
          rfl⟩)
      let U_seq : ℕ → Opens X := fun n ↦
        ⟨(⋂ k ∈ Ici n, (Wseq k : Set X)) ∩ (U : Set X),
          isOpen_seqTail_of_isDirectedDetermined hxcov Wseq hWcov n⟩
      let V_seq : ℕ → Opens Y := fun n ↦
        ⟨(⋂ k ∈ Ici n, (W'seq k : Set Y)) ∩ (V : Set Y),
          isOpen_seqTail_of_isDirectedDetermined hycov W'seq hW'cov n⟩
      have hpair_dir : DirectedOn (· ≤ ·) (Set.range fun n : ℕ ↦ (U_seq n, V_seq n)) :=
        isDirected_seqTail_pair U_seq V_seq (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hpair_lub : IsLUB (Set.range fun n : ℕ ↦ (U_seq n, V_seq n)) (U, V) := by
        rw [isLUB_prod]
        constructor
        · convert isLUB_seqTail_of_mem hxcov hWcov U_seq (fun _ ↦ rfl) using 1
          ext A
          simp
        · convert isLUB_seqTail_of_mem hycov hW'cov V_seq (fun _ ↦ rfl) using 1
          ext B
          simp
      obtain ⟨_, ⟨n, rfl⟩, hn𝒰⟩ := h𝒰inacc (range_nonempty _) hpair_dir hpair_lub hUV
      have hle : (U_seq n, V_seq n) ≤ Wpair n := by
        refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
        · exact mem_iInter₂.mp hx.1 n (mem_Ici.mpr le_rfl)
        · exact mem_iInter₂.mp hy.1 n (mem_Ici.mpr le_rfl)
      exact hWnot n (h𝒰upper hle hn𝒰)

/-- For countable directed-determined spaces `X` and `Y`, the Scott topology on `Opens X × Opens Y`
coincides with the product topology on `WithScott (Opens X) × WithScott (Opens Y)`. -/
theorem scott_prod_eq_prod_scott_of_countable [Countable X] [Countable Y]
    [IsDirectedDetermined X] [IsDirectedDetermined Y] :
    Topology.scott (Opens X × Opens Y) univ =
      (@instTopologicalSpaceProd (WithScott (Opens X)) (WithScott (Opens Y)) _ _) := by
  refine le_antisymm (scott_prod_le_prod_scott_aux (Opens X) (Opens Y)) ?_
  let _ : TopologicalSpace (WithScott (Opens X)) := inferInstance
  let _ : TopologicalSpace (WithScott (Opens Y)) := inferInstance
  intro 𝒰 h𝒰
  have h𝒰' : IsOpen[(@instTopologicalSpaceProd (WithScott (Opens X))
      (WithScott (Opens Y)) _ _)]
      ((fun p : WithScott (Opens X) × WithScott (Opens Y) ↦
        (WithScott.ofScott p.1, WithScott.ofScott p.2)) ⁻¹' 𝒰) := by
    rw [isOpen_prod_iff]
    intro U V hUV
    obtain ⟨A, B, hAo, hBo, hUA, hVB, hABsub⟩ := exists_prod_scott_nbhd_of_scott_open h𝒰 hUV
    exact ⟨WithScott.ofScott ⁻¹' A, WithScott.ofScott ⁻¹' B, hAo, hBo, hUA, hVB, hABsub⟩
  exact h𝒰'

/-- Canonical homeomorphism
`WithScott (Opens X × Opens Y) ≃ₜ WithScott (Opens X) × WithScott (Opens Y)` for countable
directed-determined spaces `X` and `Y`. -/
def withScottProdHomeomorph [Countable X] [Countable Y]
    [IsDirectedDetermined X] [IsDirectedDetermined Y] :
    WithScott (Opens X × Opens Y) ≃ₜ WithScott (Opens X) × WithScott (Opens Y) where
  toEquiv := WithScott.ofScott.trans (Equiv.prodCongr WithScott.toScott WithScott.toScott)
  continuous_toFun := by
    rw [continuous_def]
    intro s hs
    have hEq := scott_prod_eq_prod_scott_of_countable (X := X) (Y := Y)
    exact (TopologicalSpace.ext_iff.mp hEq _).mpr hs
  continuous_invFun := by
    rw [continuous_def]
    intro s hs
    have hEq := scott_prod_eq_prod_scott_of_countable (X := X) (Y := Y)
    exact (TopologicalSpace.ext_iff.mp hEq _).mp hs

/-- For any countable directed-determined space `X` (in particular `WithScott P` of any countable
poset `P`), the Scott space `WithScott (Opens X)` is quasi-sober (hence sober). -/
theorem quasiSober_withScott_of_countable [Countable X] [IsDirectedDetermined X] :
    QuasiSober (WithScott (Opens X)) := by
  refine Topology.WithScott.quasiSober_of_continuous_sup ?_
  let e := (withScottProdHomeomorph (X := X) (Y := X)).symm
  have hcomp :
      (fun p : WithScott (Opens X) × WithScott (Opens X) ↦
        WithScott.toScott (WithScott.ofScott p.1 ⊔ WithScott.ofScott p.2)) =
      (fun q : WithScott (Opens X × Opens X) ↦
        WithScott.toScott (WithScott.ofScott q.1 ⊔ WithScott.ofScott q.2)) ∘ e := by
    funext p
    rfl
  rw [hcomp]
  refine Continuous.comp ?_ e.continuous
  let _ : TopologicalSpace (WithScott (Opens X × Opens X)) := inferInstance
  have hscott : UpperScottContinuous (fun q : Opens X × Opens X ↦ q.1 ⊔ q.2) :=
    UpperScottContinuous.sup
  exact (IsScott.upperScottContinuousOn_iff_continuous (D := univ)
    (fun _ _ _ ↦ mem_univ _)).mp (upperScottContinuousOn_univ.mpr hscott)

/-- For countable directed-determined spaces `X` and `Y`, the Scott space
`WithScott (Opens X × Opens Y)` is quasi-sober (hence sober). -/
theorem quasiSober_withScott_prod_of_countable [Countable X] [Countable Y]
    [IsDirectedDetermined X] [IsDirectedDetermined Y] :
    QuasiSober (WithScott (Opens X × Opens Y)) := by
  let _ : QuasiSober (WithScott (Opens X)) := quasiSober_withScott_of_countable (X := X)
  let _ : QuasiSober (WithScott (Opens Y)) := quasiSober_withScott_of_countable (X := Y)
  let _ : QuasiSober (WithScott (Opens X) × WithScott (Opens Y)) := QuasiSober.prod
  exact (withScottProdHomeomorph (X := X) (Y := Y)).isClosedEmbedding.quasiSober

end CountableDirectedDetermined

end Opens

end TopologicalSpace

/-! ### 5. Categories of DCPOs and Sober DCPOs -/

namespace Order

/-- A Scott-continuous map between preorders `P` and `Q`, bundled as a morphism type for
`Order.DcpoCat`. -/
@[ext]
structure ScottContinuousHom (P Q : Type*) [Preorder P] [Preorder Q] where
  /-- The underlying function of a Scott-continuous map. -/
  toFun : P → Q
  /-- Proof that `toFun` is Scott-continuous (`ScottContinuous toFun`). -/
  scottContinuous' : UpperScottContinuous toFun

namespace ScottContinuousHom

instance {P Q : Type*} [Preorder P] [Preorder Q] : FunLike (ScottContinuousHom P Q) P Q where
  coe := ScottContinuousHom.toFun
  coe_injective := fun f g h ↦ by cases f; cases g; cases h; rfl

@[simp]
theorem coe_mk {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) (hf : UpperScottContinuous f) :
    (⟨f, hf⟩ : ScottContinuousHom P Q) = f :=
  rfl

/-- Scott-continuity of a bundled `ScottContinuousHom`. -/
theorem scottContinuous {P Q : Type*} [Preorder P] [Preorder Q] (f : ScottContinuousHom P Q) :
    UpperScottContinuous f :=
  f.scottContinuous'

/-- Monotonicity of a bundled `ScottContinuousHom`. -/
theorem monotone {P Q : Type*} [Preorder P] [Preorder Q] (f : ScottContinuousHom P Q) :
    Monotone f :=
  f.scottContinuous'.monotone

/-- Identity Scott-continuous map. -/
def id (P : Type*) [Preorder P] : ScottContinuousHom P P where
  toFun := _root_.id
  scottContinuous' := UpperScottContinuous.id

@[simp]
theorem id_apply {P : Type*} [Preorder P] (x : P) : id P x = x :=
  rfl

/-- Composition of Scott-continuous maps. -/
def comp {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    (g : ScottContinuousHom Q R) (f : ScottContinuousHom P Q) : ScottContinuousHom P R where
  toFun := g ∘ f
  scottContinuous' := f.scottContinuous'.comp g.scottContinuous'

@[simp]
theorem comp_apply {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    (g : ScottContinuousHom Q R) (f : ScottContinuousHom P Q) (x : P) :
    comp g f x = g (f x) :=
  rfl

end ScottContinuousHom

/-- The category of directed-complete partial orders (dcpos) and Scott-continuous maps. -/
structure DcpoCat : Type (u + 1) where
  /-- Construct a bundled `DcpoCat` object from a type with `[PartialOrder]` and
  `[Order.IsDirectedComplete]`. -/
  of ::
  /-- The underlying directed-complete partial order. -/
  carrier : Type u
  [partialOrder : PartialOrder carrier]
  [directedComplete : IsDirectedComplete carrier]

attribute [instance] DcpoCat.partialOrder DcpoCat.directedComplete

namespace DcpoCat

instance : CoeSort DcpoCat.{u} (Type u) :=
  ⟨DcpoCat.carrier⟩

@[simp]
theorem coe_of (P : Type u) [PartialOrder P] [IsDirectedComplete P] :
    ((of P : DcpoCat.{u}) : Type u) = P :=
  rfl

instance : Inhabited DcpoCat.{u} :=
  ⟨of PUnit.{u + 1}⟩

/-- Morphisms in `Order.DcpoCat` are Scott-continuous maps. -/
@[ext]
structure Hom (P Q : DcpoCat.{u}) where
  /-- The underlying `ScottContinuousHom`. -/
  hom' : ScottContinuousHom P Q

instance : Category DcpoCat.{u} where
  Hom P Q := Hom P Q
  id _ := ⟨ScottContinuousHom.id _⟩
  comp f g := ⟨ScottContinuousHom.comp g.hom' f.hom'⟩

instance : ConcreteCategory DcpoCat.{u} (ScottContinuousHom · ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Recover the underlying `ScottContinuousHom` of a morphism in `Order.DcpoCat`. -/
abbrev Hom.hom {P Q : DcpoCat.{u}} (f : P ⟶ Q) : ScottContinuousHom P Q :=
  ConcreteCategory.hom (C := DcpoCat.{u}) f

/-- Bundle a `ScottContinuousHom` as a morphism in `Order.DcpoCat`. -/
abbrev ofHom {P Q : Type u} [PartialOrder P] [IsDirectedComplete P]
    [PartialOrder Q] [IsDirectedComplete Q] (f : ScottContinuousHom P Q) : of P ⟶ of Q :=
  ConcreteCategory.ofHom (C := DcpoCat.{u}) f

@[ext]
theorem hom_ext {P Q : DcpoCat.{u}} {f g : P ⟶ Q} (h : ∀ x : P, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

@[simp]
theorem hom_id (P : DcpoCat.{u}) : (𝟙 P : P ⟶ P).hom = ScottContinuousHom.id P :=
  rfl

@[simp]
theorem hom_comp {P Q R : DcpoCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = ScottContinuousHom.comp g.hom f.hom :=
  rfl

@[simp]
theorem ofHom_apply {P Q : Type u} [PartialOrder P] [IsDirectedComplete P]
    [PartialOrder Q] [IsDirectedComplete Q] (f : ScottContinuousHom P Q) (x : P) :
    (ofHom f) x = f x :=
  rfl

/-- Construct an isomorphism in `DcpoCat` from an order isomorphism between carriers. -/
def isoMk {P Q : DcpoCat.{u}} (e : P ≃o Q) : P ≅ Q where
  hom := ofHom ⟨e, fun _ _ _ _ hDlub ↦ e.isLUB_image'.mpr hDlub⟩
  inv := ofHom ⟨e.symm, fun _ _ _ _ hDlub ↦ e.symm.isLUB_image'.mpr hDlub⟩
  hom_inv_id := hom_ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := hom_ext fun y ↦ e.apply_symm_apply y

/-- The order-product binary fan for two dcpos `P` and `Q` in `Order.DcpoCat`. -/
def prod (P Q : DcpoCat.{u}) : BinaryFan P Q :=
  BinaryFan.mk (P := of (P × Q))
    (ofHom ⟨Prod.fst, UpperScottContinuous.fst⟩)
    (ofHom ⟨Prod.snd, UpperScottContinuous.snd⟩)

/-- The order product `of (P × Q)` is a categorical binary product of `P` and `Q` in
`Order.DcpoCat`. -/
def prodIsLimit (P Q : DcpoCat.{u}) : IsLimit (prod P Q) :=
  BinaryFan.isLimitMk
    (fun s ↦ ofHom ⟨fun x ↦ (s.fst x, s.snd x),
      UpperScottContinuous.prodMk s.fst.hom.scottContinuous s.snd.hom.scottContinuous⟩)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun s _m hm₁ hm₂ ↦ hom_ext fun x ↦ Prod.ext
      (congrArg (fun k : s.pt ⟶ P ↦ k x) hm₁)
      (congrArg (fun k : s.pt ⟶ Q ↦ k x) hm₂))

instance hasBinaryProduct (P Q : DcpoCat.{u}) : HasBinaryProduct P Q :=
  ⟨⟨prod P Q, prodIsLimit P Q⟩⟩

instance hasBinaryProducts : HasBinaryProducts DcpoCat.{u} :=
  hasBinaryProducts_of_hasLimit_pair DcpoCat.{u}

end DcpoCat

/-- Object property on `Order.DcpoCat.{u}` cutting out the *sober dcpos*, i.e. dcpos whose Scott
topology `Topology.WithScott P` is quasi-sober (equivalently sober since partial orders have $T_0$
Scott topology). -/
def soberDcpoProperty : ObjectProperty DcpoCat.{u} :=
  fun P ↦ QuasiSober (Topology.WithScott P)

theorem soberDcpoProperty_def (P : DcpoCat.{u}) :
    soberDcpoProperty P = QuasiSober (Topology.WithScott P) :=
  rfl

@[simp, grind =]
theorem soberDcpoProperty_apply (P : DcpoCat.{u}) :
    soberDcpoProperty P ↔ QuasiSober (Topology.WithScott P) :=
  Iff.rfl

/-- An isomorphism in `Order.DcpoCat` induces a homeomorphism on `Topology.WithScott`. -/
def DcpoCat.withScottHomeomorphOfIso {P Q : DcpoCat.{u}} (e : P ≅ Q) :
    Topology.WithScott P ≃ₜ Topology.WithScott Q where
  toFun x := Topology.WithScott.toScott (e.hom (Topology.WithScott.ofScott x))
  invFun y := Topology.WithScott.toScott (e.inv (Topology.WithScott.ofScott y))
  left_inv x := Topology.WithScott.toScott_inj.mpr
    (congrArg (fun f : P ⟶ P ↦ f (Topology.WithScott.ofScott x)) e.hom_inv_id)
  right_inv y := Topology.WithScott.toScott_inj.mpr
    (congrArg (fun g : Q ⟶ Q ↦ g (Topology.WithScott.ofScott y)) e.inv_hom_id)
  continuous_toFun := (IsScott.upperScottContinuousOn_iff_continuous (D := univ)
    (fun _ _ _ ↦ mem_univ _)).mp (upperScottContinuousOn_univ.mpr e.hom.hom.scottContinuous)
  continuous_invFun := (IsScott.upperScottContinuousOn_iff_continuous (D := univ)
    (fun _ _ _ ↦ mem_univ _)).mp (upperScottContinuousOn_univ.mpr e.inv.hom.scottContinuous)

instance instIsClosedUnderIsomorphismsSoberDcpoProperty :
    soberDcpoProperty.{u}.IsClosedUnderIsomorphisms where
  of_iso e hP := by
    let _ : QuasiSober (Topology.WithScott _) := hP
    exact (DcpoCat.withScottHomeomorphOfIso e).symm.isClosedEmbedding.quasiSober

/-- The full subcategory of `Order.DcpoCat.{u}` consisting of sober dcpos. -/
abbrev SoberDcpoCat : Type (u + 1) :=
  soberDcpoProperty.{u}.FullSubcategory

namespace SoberDcpoCat

/-- If the inclusion `soberDcpoProperty.ι : SoberDcpoCat.{u} ⥤ DcpoCat.{u}` were reflective,
then the essential image of `soberDcpoProperty` would be closed under categorical binary products,
so for any two sober dcpos `P` and `Q`, their order product `P × Q` would also be a sober dcpo. -/
theorem soberDcpoProperty_prod_of_reflective
    (hRefl : Reflective soberDcpoProperty.{u}.ι)
    {P Q : Type u} [PartialOrder P] [IsDirectedComplete P] [PartialOrder Q] [IsDirectedComplete Q]
    (hP : QuasiSober (Topology.WithScott P)) (hQ : QuasiSober (Topology.WithScott Q)) :
    QuasiSober (Topology.WithScott (P × Q)) := by
  let _ := hRefl
  let i := soberDcpoProperty.{u}.ι
  let adj := reflectorAdjunction i
  let Z : SoberDcpoCat.{u} := (reflector i).obj (DcpoCat.of (P × Q))
  let η : DcpoCat.of (P × Q) ⟶ i.obj Z := adj.unit.app (DcpoCat.of (P × Q))
  let π₁ : DcpoCat.of (P × Q) ⟶ i.obj ⟨DcpoCat.of P, hP⟩ :=
    DcpoCat.ofHom ⟨Prod.fst, UpperScottContinuous.fst⟩
  let π₂ : DcpoCat.of (P × Q) ⟶ i.obj ⟨DcpoCat.of Q, hQ⟩ :=
    DcpoCat.ofHom ⟨Prod.snd, UpperScottContinuous.snd⟩
  let p₁ : i.obj Z ⟶ DcpoCat.of P := i.map ((adj.homEquiv (DcpoCat.of (P × Q)) _).symm π₁)
  let p₂ : i.obj Z ⟶ DcpoCat.of Q := i.map ((adj.homEquiv (DcpoCat.of (P × Q)) _).symm π₂)
  have hp₁ : η ≫ p₁ = π₁ := by
    dsimp [η, p₁]
    rw [← Adjunction.homEquiv_unit]
    exact (adj.homEquiv (DcpoCat.of (P × Q)) _).right_inv π₁
  have hp₂ : η ≫ p₂ = π₂ := by
    dsimp [η, p₂]
    rw [← Adjunction.homEquiv_unit]
    exact (adj.homEquiv (DcpoCat.of (P × Q)) _).right_inv π₂
  let m : i.obj Z ⟶ DcpoCat.of (P × Q) :=
    DcpoCat.ofHom ⟨fun z ↦ (p₁ z, p₂ z),
      UpperScottContinuous.prodMk p₁.hom.scottContinuous p₂.hom.scottContinuous⟩
  have hηm : η ≫ m = 𝟙 (DcpoCat.of (P × Q)) := by
    refine DcpoCat.hom_ext fun x ↦ Prod.ext ?_ ?_
    · exact congrArg (fun f : DcpoCat.of (P × Q) ⟶ DcpoCat.of P ↦ f x) hp₁
    · exact congrArg (fun f : DcpoCat.of (P × Q) ⟶ DcpoCat.of Q ↦ f x) hp₂
  have hmη : m ≫ η = 𝟙 (i.obj Z) := by
    let ψ : (Z ⟶ Z) ≃ (DcpoCat.of (P × Q) ⟶ i.obj Z) := adj.homEquiv (DcpoCat.of (P × Q)) Z
    let mZ : Z ⟶ Z := ObjectProperty.homMk (m ≫ η)
    have him : i.map mZ = m ≫ η := rfl
    rw [← him, ← i.map_id]
    refine congrArg i.map (ψ.injective ?_)
    have heq : ∀ g : Z ⟶ Z, ψ g = η ≫ i.map g := fun g ↦ adj.homEquiv_unit (DcpoCat.of (P × Q)) Z g
    rw [heq mZ, heq (𝟙 Z), him, i.map_id, Category.comp_id, ← Category.assoc, hηm, Category.id_comp]
  let e : i.obj Z ≅ DcpoCat.of (P × Q) := ⟨m, η, hmη, hηm⟩
  exact soberDcpoProperty.prop_of_iso e Z.property

end SoberDcpoCat

end Order
