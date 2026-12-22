module

public import PaperLib.Order.Filter.DirectedDensity
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Module.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Statistical Convergence of Nets and the Statistical Filter

This module defines the statistical filter `PaperLib.Filter.statFilter` on any preorder with finite
principal downsets and develops the theory of statistical convergence `PaperLib.Filter.TendstoStat`
for nets in topological spaces, finite products, and algebraic-topological structures, together with
the spine-with-leaves counterexample showing that ordinary convergence fails to imply statistical
convergence when principal upsets have density `0`.

## Main definitions

- `PaperLib.Filter.statFilter`: the proper filter of subsets of a preorder `D` with finite
  principal downsets whose complement has asymptotic density `0` (equivalently, density `1`).
- `PaperLib.Filter.TendstoStat`: statistical convergence of a net `x : D → X` to `l : X`, defined
  as filter convergence along `PaperLib.Filter.statFilter D`.
- `PaperLib.Order.SpineWithLeaves`, `PaperLib.Order.SpineWithLeaves.level`,
  `PaperLib.Order.SpineWithLeaves.leRel`: the spine-with-leaves directed poset equipped with its
  partial order, directedness, finite principal downsets, and infinite principal upsets.

## Main results

- `PaperLib.Filter.mem_statFilter_iff`, `PaperLib.Filter.mem_statFilter_iff_density_one`,
  `PaperLib.Filter.statFilter.neBot`, `PaperLib.Filter.Ici_mem_statFilter_iff`,
  `PaperLib.Filter.statFilter_le_atTop_iff`: filter characterizations, properness, and comparison
  with `Filter.atTop`.
- `PaperLib.Filter.tendstoStat_iff`, `PaperLib.Filter.tendstoStat_iff_forall_isOpen`,
  `PaperLib.Filter.tendstoStat_iff_forall_nhds`, `PaperLib.Filter.TendstoStat.of_tendsto`,
  `PaperLib.Filter.TendstoStat.of_tendsto_of_linearOrder`, `PaperLib.Filter.TendstoStat.unique`,
  `PaperLib.ContinuousAt.tendstoStat`: open/neighborhood criteria, comparison with ordinary
  convergence, Hausdorff uniqueness, and preservation under continuity at the limit.
- `PaperLib.Filter.tendstoStat_prodMk_prod_iff`, `PaperLib.Filter.tendstoStat_pi_prod_iff`,
  `PaperLib.Filter.tendstoStat_prodMk_iff`, `PaperLib.Filter.tendstoStat_pi_iff`: product criteria
  over binary/finite product directed sets and over a common directed set.
- `PaperLib.Filter.TendstoStat.mul`, `PaperLib.Filter.TendstoStat.add`,
  `PaperLib.Filter.TendstoStat.inv`, `PaperLib.Filter.TendstoStat.neg`,
  `PaperLib.Filter.TendstoStat.div`, `PaperLib.Filter.TendstoStat.sub`,
  `PaperLib.Filter.TendstoStat.smul`, plus binary-product variants `mul_prod`, `add_prod`,
  `smul_prod`: compatibility with continuous algebraic operations in topological groups, rings, and
  modules.
- `PaperLib.Order.hasAsymptoticDensity_Ici_zero_spineWithLeaves`,
  `PaperLib.Order.not_hasPosUpperUpsetDensity_spineWithLeaves`,
  `PaperLib.Order.spineWithLeaves_tendsto_not_tendstoStat`: counterexample showing failure of
  condition (*) and separation of ordinary and statistical limits.

## References

- N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann, Paris;
  Addison-Wesley, Reading, MA, 1966. DOI: 10.1007/978-3-642-61701-0.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989.
  ISBN: 3-88538-006-4.
- H. Fast, *Sur la convergence statistique*, Colloq. Math. 2 (1951), 241–244.
  DOI: 10.4064/cm-2-3-4-241-244.
- J. A. Fridy, *On statistical convergence*, Analysis 5 (1985), 301–313.
  DOI: 10.1524/anly.1985.5.4.301.
- G. Di Maio and L. D. R. Kočinac, *Statistical convergence in topology*,
  Topology and its Applications (2008). DOI: 10.1016/j.topol.2008.01.015.
* AR. Murugan, J. Dianavinnarasi, C. Ganesa Moorthy, *Statistical convergence of nets through
  directed sets*, arXiv:1907.00777 (2019) (source licensed under CC BY 4.0).
-/

public section

open _root_.Filter _root_.Order Set PaperLib.Order
open scoped Topology _root_.Order PaperLib.Order

namespace PaperLib

/-! ### The statistical filter and statistical convergence -/

namespace Filter

section StatFilter

/-- The statistical filter on a preorder `D` with finite principal downsets: a subset `S ⊆ D` lies
in `PaperLib.Filter.statFilter D` if and only if its complement `Sᶜ` has asymptotic density `0`
in `D`. -/
@[expose] def statFilter (D : Type*) [Preorder D] [HasFiniteIic D] : _root_.Filter D where
  sets := {S : Set D | PaperLib.Order.HasAsymptoticDensity D Sᶜ 0}
  univ_sets := by
    rw [Set.mem_ofPred_eq, Set.compl_univ]
    exact PaperLib.Order.hasAsymptoticDensity_empty
  sets_of_superset {S T} hS hST :=
    hS.mono_zero (Set.compl_subset_compl.mpr hST)
  inter_sets {S T} hS hT := by
    rw [Set.mem_ofPred_eq, Set.compl_inter]
    exact hS.union_zero hT

/-- Unfolding characterization for membership in `PaperLib.Filter.statFilter D`. -/
@[simp, grind =]
lemma mem_statFilter_iff {D : Type*} [Preorder D] [HasFiniteIic D] (S : Set D) :
    S ∈ statFilter D ↔ PaperLib.Order.HasAsymptoticDensity D Sᶜ 0 :=
  Iff.rfl

/-- Complementarity characterization for membership in `PaperLib.Filter.statFilter D`. -/
lemma mem_statFilter_iff_density_one {D : Type*} [Preorder D] [HasFiniteIic D] (S : Set D) :
    S ∈ statFilter D ↔ PaperLib.Order.HasAsymptoticDensity D S 1 := by
  rw [mem_statFilter_iff]
  have h := PaperLib.Order.HasAsymptoticDensity.compl_iff (D := D) (A := S) (d := 1)
  rw [show (1 : ℝ) - 1 = 0 by norm_num] at h
  exact h

/-- On a nonempty directed preorder with finite principal downsets, `PaperLib.Filter.statFilter D`
is a proper filter (`NeBot`). -/
instance statFilter.neBot (D : Type*) [Preorder D] [Nonempty D] [IsDirectedOrder D]
    [HasFiniteIic D] : NeBot (statFilter D) := by
  rw [_root_.Filter.neBot_iff]
  intro hbot
  have hmem : (∅ : Set D) ∈ statFilter D := hbot ▸ _root_.Filter.empty_mem_iff_bot.mpr rfl
  rw [mem_statFilter_iff, Set.compl_empty] at hmem
  have h01 : (0 : ℝ) = 1 := hmem.unique PaperLib.Order.hasAsymptoticDensity_univ
  norm_num at h01

/-- A principal upset `Set.Ici γ` belongs to `PaperLib.Filter.statFilter D` if and only if it has
asymptotic density `1`. -/
lemma Ici_mem_statFilter_iff {D : Type*} [Preorder D] [HasFiniteIic D] (γ : D) :
    Set.Ici γ ∈ statFilter D ↔ PaperLib.Order.HasAsymptoticDensity D (Set.Ici γ) 1 :=
  mem_statFilter_iff_density_one (D := D) (Set.Ici γ)

/-- `PaperLib.Filter.statFilter D ≤ Filter.atTop` if and only if every principal upset has
asymptotic density `1`. -/
lemma statFilter_le_atTop_iff {D : Type*} [Preorder D] [IsDirectedOrder D] [HasFiniteIic D] :
    statFilter D ≤ _root_.Filter.atTop ↔
      ∀ γ : D, PaperLib.Order.HasAsymptoticDensity D (Set.Ici γ) 1 := by
  refine ⟨fun h γ ↦ (Ici_mem_statFilter_iff (D := D) γ).mp (h (_root_.Filter.Ici_mem_atTop γ)),
    fun h S hS ↦ ?_⟩
  rcases isEmpty_or_nonempty D with hE | _
  · have hSu : S = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ hE.elim x
    exact hSu ▸ _root_.Filter.univ_mem
  · obtain ⟨γ, hγ⟩ := _root_.Filter.eventually_atTop.mp hS
    exact _root_.Filter.mem_of_superset ((Ici_mem_statFilter_iff (D := D) γ).mpr (h γ)) hγ

end StatFilter

section TendstoStat

/-- Statistical convergence of a net `x : D → X` to `l : X`:
`Filter.Tendsto x (PaperLib.Filter.statFilter D) (𝓝 l)`. -/
@[expose] def TendstoStat {D X : Type*} [Preorder D] [HasFiniteIic D] [TopologicalSpace X]
    (x : D → X) (l : X) : Prop :=
  _root_.Filter.Tendsto x (statFilter D) (𝓝 l)

/-- Filter characterization of `PaperLib.Filter.TendstoStat`. -/
@[simp, grind =]
lemma tendstoStat_iff {D X : Type*} [Preorder D] [HasFiniteIic D] [TopologicalSpace X]
    (x : D → X) (l : X) :
    TendstoStat x l ↔ _root_.Filter.Tendsto x (statFilter D) (𝓝 l) :=
  Iff.rfl

/-- Open-neighborhood criterion for statistical convergence of nets:
`TendstoStat x l` holds if and only if `{α | x α ∉ U}` has density `0` for every open neighborhood
`U` of `l`. -/
theorem tendstoStat_iff_forall_isOpen {D X : Type*} [Preorder D] [HasFiniteIic D]
    [TopologicalSpace X] (x : D → X) (l : X) :
    TendstoStat x l ↔
      ∀ U : Set X, IsOpen U → l ∈ U →
        PaperLib.Order.HasAsymptoticDensity D {α : D | x α ∉ U} 0 := by
  rw [tendstoStat_iff, (nhds_basis_opens l).tendsto_right_iff]
  constructor
  · intro h U hUo hlU
    exact (mem_statFilter_iff (D := D) (x ⁻¹' U)).mp (h U ⟨hlU, hUo⟩)
  · intro h U ⟨hlU, hUo⟩
    exact (mem_statFilter_iff (D := D) (x ⁻¹' U)).mpr (h U hUo hlU)

/-- Neighborhood criterion for statistical convergence of nets. -/
theorem tendstoStat_iff_forall_nhds {D X : Type*} [Preorder D] [HasFiniteIic D]
    [TopologicalSpace X] (x : D → X) (l : X) :
    TendstoStat x l ↔
      ∀ U ∈ 𝓝 l, PaperLib.Order.HasAsymptoticDensity D {α : D | x α ∉ U} 0 := by
  rw [tendstoStat_iff, _root_.Filter.tendsto_def]
  refine forall₂_congr fun U _ ↦ ?_
  rw [mem_statFilter_iff]
  rfl

/-- Ordinary net convergence implies statistical convergence whenever every principal upset has
asymptotic density `1`. -/
theorem TendstoStat.of_tendsto {D X : Type*} [Preorder D] [IsDirectedOrder D] [HasFiniteIic D]
    [TopologicalSpace X] {x : D → X} {l : X}
    (hIci : ∀ γ : D, PaperLib.Order.HasAsymptoticDensity D (Set.Ici γ) 1)
    (hx : _root_.Filter.Tendsto x _root_.Filter.atTop (𝓝 l)) : TendstoStat x l :=
  hx.mono_left ((statFilter_le_atTop_iff (D := D)).mpr hIci)

/-- On any linear order with finite downsets and infinite upsets, ordinary convergence implies
statistical convergence. -/
theorem TendstoStat.of_tendsto_of_linearOrder {D X : Type*} [LinearOrder D] [HasFiniteIic D]
    [HasInfiniteIci D] [TopologicalSpace X] {x : D → X} {l : X}
    (hx : _root_.Filter.Tendsto x _root_.Filter.atTop (𝓝 l)) : TendstoStat x l :=
  TendstoStat.of_tendsto PaperLib.Order.hasAsymptoticDensity_Ici_one_of_linearOrder hx

/-- Uniqueness of statistical limits in Hausdorff spaces. -/
theorem TendstoStat.unique {D X : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    [HasFiniteIic D] [TopologicalSpace X] [T2Space X] {x : D → X} {l₁ l₂ : X}
    (h₁ : TendstoStat x l₁) (h₂ : TendstoStat x l₂) : l₁ = l₂ :=
  tendsto_nhds_unique ((tendstoStat_iff x l₁).mp h₁) ((tendstoStat_iff x l₂).mp h₂)

end TendstoStat

end Filter

namespace ContinuousAt

/-- Continuous functions at a statistical limit preserve statistical convergence. -/
theorem tendstoStat {D X Y : Type*} [Preorder D] [HasFiniteIic D]
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {x : D → X} {l : X}
    (hf : _root_.ContinuousAt f l) (hx : PaperLib.Filter.TendstoStat x l) :
    PaperLib.Filter.TendstoStat (fun α ↦ f (x α)) (f l) :=
  hf.tendsto.comp ((PaperLib.Filter.tendstoStat_iff x l).mp hx)

end ContinuousAt

namespace Filter

/-! ### Product criteria for statistical convergence -/

section ProductCriteria

/-- Statistical convergence of a product net `((x α, y β))` over `D₁ × D₂` is equivalent to
coordinatewise statistical convergence. -/
theorem tendstoStat_prodMk_prod_iff {D₁ D₂ X Y : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [TopologicalSpace X] [TopologicalSpace Y]
    (x : D₁ → X) (y : D₂ → Y) (lx : X) (ly : Y) :
    TendstoStat (fun p : D₁ × D₂ ↦ (x p.1, y p.2)) (lx, ly) ↔
      TendstoStat x lx ∧ TendstoStat y ly := by
  constructor
  · intro h
    rw [tendstoStat_iff_forall_isOpen] at h
    refine ⟨(tendstoStat_iff_forall_isOpen x lx).2 fun U hUo hxU ↦ ?_,
      (tendstoStat_iff_forall_isOpen y ly).2 fun V hVo hyV ↦ ?_⟩
    · have hprod : PaperLib.Order.HasAsymptoticDensity (D₁ × D₂)
          ({α | x α ∉ U} ×ˢ Set.univ) 0 := by
        simpa [Set.prod_univ] using h (U ×ˢ Set.univ) (hUo.prod isOpen_univ) ⟨hxU, trivial⟩
      exact hprod.of_prod_univ
    · have hprod : PaperLib.Order.HasAsymptoticDensity (D₁ × D₂)
          (Set.univ ×ˢ {β | y β ∉ V}) 0 := by
        simpa [Set.univ_prod] using h (Set.univ ×ˢ V) (isOpen_univ.prod hVo) ⟨trivial, hyV⟩
      exact hprod.of_univ_prod
  · rintro ⟨hx, hy⟩
    rw [tendstoStat_iff, nhds_prod_eq, _root_.Filter.tendsto_prod_iff']
    rw [tendstoStat_iff] at hx hy
    have hfst : _root_.Filter.Tendsto (Prod.fst : D₁ × D₂ → D₁)
        (statFilter (D₁ × D₂)) (statFilter D₁) := by
      rw [_root_.Filter.tendsto_def]
      intro S hS
      rw [mem_statFilter_iff] at hS ⊢
      have hpre : (Prod.fst ⁻¹' S : Set (D₁ × D₂))ᶜ = Sᶜ ×ˢ Set.univ := by
        ext ⟨a, b⟩
        simp
      rw [hpre]
      exact hS.prod_univ (D₂ := D₂)
    have hsnd : _root_.Filter.Tendsto (Prod.snd : D₁ × D₂ → D₂)
        (statFilter (D₁ × D₂)) (statFilter D₂) := by
      rw [_root_.Filter.tendsto_def]
      intro T hT
      rw [mem_statFilter_iff] at hT ⊢
      have hpre : (Prod.snd ⁻¹' T : Set (D₁ × D₂))ᶜ = Set.univ ×ˢ Tᶜ := by
        ext ⟨a, b⟩
        simp
      rw [hpre]
      exact hT.univ_prod (D₁ := D₁)
    exact ⟨hx.comp hfst, hy.comp hsnd⟩

/-- Statistical convergence of a finite product net `((x i (f i))_i)` over `∀ i, D i` is equivalent
to coordinatewise statistical convergence in every factor. -/
theorem tendstoStat_pi_prod_iff {ι : Type*} [Finite ι]
    {D : ι → Type*} [∀ i, Preorder (D i)] [∀ i, Nonempty (D i)]
    [∀ i, IsDirectedOrder (D i)] [∀ i, HasFiniteIic (D i)]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (x : ∀ i, D i → X i) (l : ∀ i, X i) :
    TendstoStat (fun f : ∀ i, D i ↦ fun i ↦ x i (f i)) l ↔
      ∀ i, TendstoStat (x i) (l i) := by
  classical
  constructor
  · intro h i
    rw [tendstoStat_iff_forall_isOpen] at h ⊢
    intro U hUo hlU
    have hcyl : PaperLib.Order.HasAsymptoticDensity (∀ j, D j)
        {f : ∀ j, D j | f i ∈ {α | x i α ∉ U}} 0 := by
      simpa using h (Function.eval i ⁻¹' U) (hUo.preimage (continuous_apply i)) hlU
    exact hcyl.of_pi_preimage_eval
  · intro h
    rw [tendstoStat_iff, tendsto_pi_nhds]
    intro i
    have hi := (tendstoStat_iff (x i) (l i)).mp (h i)
    have heval : _root_.Filter.Tendsto (fun f : ∀ j, D j ↦ f i)
        (statFilter (∀ j, D j)) (statFilter (D i)) := by
      rw [_root_.Filter.tendsto_def]
      intro S hS
      rw [mem_statFilter_iff] at hS ⊢
      have hpre : ((fun f : ∀ j, D j ↦ f i) ⁻¹' S)ᶜ = {f : ∀ j, D j | f i ∈ Sᶜ} := rfl
      rw [hpre]
      exact hS.pi_preimage_eval i
    exact hi.comp heval

/-- Statistical convergence of a paired net `α ↦ (x α, y α)` over a common directed set `D` is
equivalent to statistical convergence of `x` and `y`. -/
theorem tendstoStat_prodMk_iff {D X Y : Type*} [Preorder D] [HasFiniteIic D]
    [TopologicalSpace X] [TopologicalSpace Y] (x : D → X) (y : D → Y) (lx : X) (ly : Y) :
    TendstoStat (fun α ↦ (x α, y α)) (lx, ly) ↔ TendstoStat x lx ∧ TendstoStat y ly := by
  simp only [tendstoStat_iff, nhds_prod_eq, _root_.Filter.tendsto_prod_iff']

/-- Statistical convergence of a finite family of nets over a common directed set `D` is equivalent
to coordinatewise statistical convergence. -/
theorem tendstoStat_pi_iff {ι D : Type*} [Preorder D] [HasFiniteIic D]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] (x : ∀ i, D → X i) (l : ∀ i, X i) :
    TendstoStat (fun α i ↦ x i α) l ↔ ∀ i, TendstoStat (x i) (l i) := by
  simp only [tendstoStat_iff, tendsto_pi_nhds]

end ProductCriteria

/-! ### Algebraic compatibility of statistical convergence -/

section AlgebraicCompatibility

/-- Product-net multiplication preserves statistical convergence in topological groups/monoids. -/
theorem TendstoStat.mul_prod {D₁ D₂ G : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [Mul G] [TopologicalSpace G] [ContinuousMul G]
    {x : D₁ → G} {y : D₂ → G} {lx ly : G}
    (hx : TendstoStat x lx) (hy : TendstoStat y ly) :
    TendstoStat (fun p : D₁ × D₂ ↦ x p.1 * y p.2) (lx * ly) := by
  have hpair : _root_.Filter.Tendsto (fun p : D₁ × D₂ ↦ (x p.1, y p.2))
      (statFilter (D₁ × D₂)) (𝓝 (lx, ly)) :=
    (tendstoStat_prodMk_prod_iff x y lx ly).mpr ⟨hx, hy⟩
  exact (continuous_mul.tendsto (lx, ly)).comp hpair

/-- Product-net addition preserves statistical convergence in additive topological
groups/monoids. -/
theorem TendstoStat.add_prod {D₁ D₂ G : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [Add G] [TopologicalSpace G] [ContinuousAdd G]
    {x : D₁ → G} {y : D₂ → G} {lx ly : G}
    (hx : TendstoStat x lx) (hy : TendstoStat y ly) :
    TendstoStat (fun p : D₁ × D₂ ↦ x p.1 + y p.2) (lx + ly) := by
  have hpair : _root_.Filter.Tendsto (fun p : D₁ × D₂ ↦ (x p.1, y p.2))
      (statFilter (D₁ × D₂)) (𝓝 (lx, ly)) :=
    (tendstoStat_prodMk_prod_iff x y lx ly).mpr ⟨hx, hy⟩
  exact (continuous_add.tendsto (lx, ly)).comp hpair

/-- Common-index multiplication preserves statistical convergence. -/
theorem TendstoStat.mul {D G : Type*} [Preorder D] [HasFiniteIic D]
    [Mul G] [TopologicalSpace G] [ContinuousMul G]
    {x y : D → G} {lx ly : G} (hx : TendstoStat x lx) (hy : TendstoStat y ly) :
    TendstoStat (fun α ↦ x α * y α) (lx * ly) :=
  ((tendstoStat_iff _ _).mp hx).mul ((tendstoStat_iff _ _).mp hy)

/-- Common-index addition preserves statistical convergence. -/
theorem TendstoStat.add {D G : Type*} [Preorder D] [HasFiniteIic D]
    [Add G] [TopologicalSpace G] [ContinuousAdd G]
    {x y : D → G} {lx ly : G} (hx : TendstoStat x lx) (hy : TendstoStat y ly) :
    TendstoStat (fun α ↦ x α + y α) (lx + ly) :=
  ((tendstoStat_iff _ _).mp hx).add ((tendstoStat_iff _ _).mp hy)

/-- Inversion preserves statistical convergence in a topological group/division monoid. -/
theorem TendstoStat.inv {D G : Type*} [Preorder D] [HasFiniteIic D]
    [Inv G] [TopologicalSpace G] [ContinuousInv G]
    {x : D → G} {lx : G} (hx : TendstoStat x lx) :
    TendstoStat (fun α ↦ (x α)⁻¹) lx⁻¹ :=
  ((tendstoStat_iff _ _).mp hx).inv

/-- Negation preserves statistical convergence in an additive topological group. -/
theorem TendstoStat.neg {D G : Type*} [Preorder D] [HasFiniteIic D]
    [Neg G] [TopologicalSpace G] [ContinuousNeg G]
    {x : D → G} {lx : G} (hx : TendstoStat x lx) :
    TendstoStat (fun α ↦ -x α) (-lx) :=
  ((tendstoStat_iff _ _).mp hx).neg

/-- Common-index division preserves statistical convergence in a topological group. -/
theorem TendstoStat.div {D G : Type*} [Preorder D] [HasFiniteIic D]
    [Div G] [TopologicalSpace G] [ContinuousDiv G]
    {x y : D → G} {lx ly : G} (hx : TendstoStat x lx) (hy : TendstoStat y ly) :
    TendstoStat (fun α ↦ x α / y α) (lx / ly) :=
  (continuous_div'.tendsto (lx, ly)).comp ((tendstoStat_prodMk_iff x y lx ly).mpr ⟨hx, hy⟩)

/-- Common-index subtraction preserves statistical convergence in an additive topological group. -/
theorem TendstoStat.sub {D G : Type*} [Preorder D] [HasFiniteIic D]
    [Sub G] [TopologicalSpace G] [ContinuousSub G]
    {x y : D → G} {lx ly : G} (hx : TendstoStat x lx) (hy : TendstoStat y ly) :
    TendstoStat (fun α ↦ x α - y α) (lx - ly) :=
  (continuous_sub.tendsto (lx, ly)).comp ((tendstoStat_prodMk_iff x y lx ly).mpr ⟨hx, hy⟩)

/-- Product-net scalar multiplication preserves statistical convergence under joint continuity. -/
theorem TendstoStat.smul_prod {D₁ D₂ R M : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [SMul R M] [TopologicalSpace R] [TopologicalSpace M] [ContinuousSMul R M]
    {a : D₁ → R} {y : D₂ → M} {la : R} {ly : M}
    (ha : TendstoStat a la) (hy : TendstoStat y ly) :
    TendstoStat (fun p : D₁ × D₂ ↦ a p.1 • y p.2) (la • ly) := by
  have hpair : _root_.Filter.Tendsto (fun p : D₁ × D₂ ↦ (a p.1, y p.2))
      (statFilter (D₁ × D₂)) (𝓝 (la, ly)) :=
    (tendstoStat_prodMk_prod_iff a y la ly).mpr ⟨ha, hy⟩
  exact (continuous_smul.tendsto (la, ly)).comp hpair

/-- Common-index scalar multiplication preserves statistical convergence under joint continuity. -/
theorem TendstoStat.smul {D R M : Type*} [Preorder D] [HasFiniteIic D]
    [SMul R M] [TopologicalSpace R] [TopologicalSpace M] [ContinuousSMul R M]
    {a : D → R} {y : D → M} {la : R} {ly : M}
    (ha : TendstoStat a la) (hy : TendstoStat y ly) :
    TendstoStat (fun α ↦ a α • y α) (la • ly) :=
  ((tendstoStat_iff _ _).mp ha).smul ((tendstoStat_iff _ _).mp hy)

end AlgebraicCompatibility

end Filter

/-! ### Spine-with-leaves directed base and counterexample to ordinary → statistical convergence -/

namespace Order

/-- The spine-with-leaves poset `D_sp`: spine elements `spine n` (`n : ℕ`) together with `n`
incomparable leaves `leaf n j` (`n : ℕ`, `j : Fin n`) below `spine m` for `n ≤ m`. -/
inductive SpineWithLeaves : Type
  /-- The `n`-th spine element. -/
  | spine (n : ℕ) : SpineWithLeaves
  /-- The `j`-th leaf attached at level `n`. -/
  | leaf (n : ℕ) (j : Fin n) : SpineWithLeaves
  deriving DecidableEq

namespace SpineWithLeaves

/-- The first-coordinate index of an element of `PaperLib.Order.SpineWithLeaves`. -/
@[expose] def level : SpineWithLeaves → ℕ
  | spine n => n
  | leaf n _ => n

/-- The level of a spine element `spine n` is `n`. -/
@[simp] lemma level_spine (n : ℕ) : (spine n).level = n := rfl

/-- The level of a leaf element `leaf n j` is `n`. -/
@[simp] lemma level_leaf (n : ℕ) (j : Fin n) : (leaf n j).level = n := rfl

/-- Order relation on `PaperLib.Order.SpineWithLeaves`. -/
@[expose] def leRel : SpineWithLeaves → SpineWithLeaves → Prop
  | spine n, spine m => n ≤ m
  | leaf n _, spine m => n ≤ m
  | spine _, leaf _ _ => False
  | leaf n j, leaf n' j' => ∃ h : n = n', h ▸ j = j'

/-- Reflexivity of `PaperLib.Order.SpineWithLeaves.leRel`. -/
lemma leRel_refl (x : SpineWithLeaves) : leRel x x := by
  cases x with
  | spine n => exact le_rfl
  | leaf n j => exact ⟨rfl, rfl⟩

/-- Transitivity of `PaperLib.Order.SpineWithLeaves.leRel`. -/
lemma leRel_trans {x y z : SpineWithLeaves} (hxy : leRel x y) (hyz : leRel y z) :
    leRel x z := by
  cases x with
  | spine n =>
    cases y with
    | spine m =>
      cases z with
      | spine k => exact Nat.le_trans hxy hyz
      | leaf _ _ => exact False.elim hyz
    | leaf _ _ => exact False.elim hxy
  | leaf n j =>
    cases y with
    | spine m =>
      cases z with
      | spine k => exact Nat.le_trans hxy hyz
      | leaf _ _ => exact False.elim hyz
    | leaf n' j' =>
      obtain ⟨hn, hj⟩ := hxy
      subst hn hj
      cases z with
      | spine k => exact hyz
      | leaf n'' j'' => exact hyz

/-- Antisymmetry of `PaperLib.Order.SpineWithLeaves.leRel`. -/
lemma leRel_antisymm {x y : SpineWithLeaves} (hxy : leRel x y) (hyx : leRel y x) :
    x = y := by
  cases x with
  | spine n =>
    cases y with
    | spine m => exact congrArg spine (le_antisymm hxy hyx)
    | leaf _ _ => exact False.elim hxy
  | leaf n j =>
    cases y with
    | spine _ => exact False.elim hyx
    | leaf n' j' =>
      obtain ⟨hn, hj⟩ := hxy
      subst hn hj
      rfl

/-- Partial order instance on `PaperLib.Order.SpineWithLeaves`. -/
instance instPartialOrder : PartialOrder SpineWithLeaves where
  le := leRel
  le_refl := leRel_refl
  le_trans _ _ _ := leRel_trans
  le_antisymm _ _ := leRel_antisymm

/-- `PaperLib.Order.SpineWithLeaves` is nonempty (`spine 0`). -/
instance instNonempty : Nonempty SpineWithLeaves := ⟨spine 0⟩

private lemma le_spine_iff (x : SpineWithLeaves) (m : ℕ) : x ≤ spine m ↔ x.level ≤ m := by
  cases x <;> exact Iff.rfl

private lemma spine_le_leaf_false (n m : ℕ) (j : Fin m) : ¬ spine n ≤ leaf m j :=
  fun h ↦ h

private lemma le_leaf_iff (x : SpineWithLeaves) (n : ℕ) (j : Fin n) :
    x ≤ leaf n j ↔ x = leaf n j := by
  cases x with
  | spine k =>
    refine ⟨fun h ↦ False.elim (spine_le_leaf_false k n j h), fun h ↦ by cases h⟩
  | leaf k i =>
    constructor
    · intro h
      obtain ⟨hk, hi⟩ := h
      subst hk hi
      rfl
    · intro h
      cases h
      exact ⟨rfl, rfl⟩

/-- `PaperLib.Order.SpineWithLeaves` is upward directed, with `spine (max x.level y.level)`
bounding `x` and `y`. -/
instance instIsDirectedOrder : IsDirectedOrder SpineWithLeaves where
  directed x y :=
    ⟨spine (max x.level y.level),
      (le_spine_iff x _).mpr (Nat.le_max_left _ _),
      (le_spine_iff y _).mpr (Nat.le_max_right _ _)⟩

private def spineFinset (m : ℕ) : Finset SpineWithLeaves :=
  (Finset.range (m + 1)).map ⟨spine, fun _ _ h ↦ SpineWithLeaves.spine.inj h⟩

private def leavesUpToFinset (m : ℕ) : Finset SpineWithLeaves :=
  (Finset.range (m + 1)).biUnion fun n ↦
    (Finset.univ : Finset (Fin n)).map
      ⟨fun j ↦ leaf n j, fun _ _ h ↦ eq_of_heq (SpineWithLeaves.leaf.inj h).2⟩

/-- Explicit finite enumeration of the principal downset `Set.Iic (spine m)`. -/
private def spineDownsetFinset (m : ℕ) : Finset SpineWithLeaves :=
  spineFinset m ∪ leavesUpToFinset m

private lemma mem_spineFinset_iff (m : ℕ) (x : SpineWithLeaves) :
    x ∈ spineFinset m ↔ ∃ n ≤ m, x = spine n := by
  rw [spineFinset, Finset.mem_map]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  exact exists_congr fun n ↦ ⟨fun ⟨hn, hx⟩ ↦ ⟨hn, hx.symm⟩, fun ⟨hn, hx⟩ ↦ ⟨hn, hx.symm⟩⟩

private lemma mem_leavesUpToFinset_iff (m : ℕ) (x : SpineWithLeaves) :
    x ∈ leavesUpToFinset m ↔ ∃ n ≤ m, ∃ j : Fin n, x = leaf n j := by
  rw [leavesUpToFinset, Finset.mem_biUnion]
  simp only [Finset.mem_range, Nat.lt_succ_iff, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun n ↦ ⟨fun ⟨hn, j, hx⟩ ↦ ⟨hn, j, hx.symm⟩,
    fun ⟨hn, j, hx⟩ ↦ ⟨hn, j, hx.symm⟩⟩

private lemma mem_spineDownsetFinset_iff (m : ℕ) (x : SpineWithLeaves) :
    x ∈ spineDownsetFinset m ↔ x ≤ spine m := by
  rw [spineDownsetFinset, Finset.mem_union, mem_spineFinset_iff, mem_leavesUpToFinset_iff,
    le_spine_iff]
  cases x with
  | spine n =>
    simp only [level_spine]
    constructor
    · rintro (⟨k, hk, h⟩ | ⟨k, _, j, h⟩)
      · cases h
        exact hk
      · cases h
    · intro hn
      exact Or.inl ⟨n, hn, rfl⟩
  | leaf n j =>
    simp only [level_leaf]
    constructor
    · rintro (⟨k, _, h⟩ | ⟨k, hk, i, h⟩)
      · cases h
      · cases h
        exact hk
    · intro hn
      exact Or.inr ⟨n, hn, j, rfl⟩

/-- Every principal downset in `PaperLib.Order.SpineWithLeaves` is finite. -/
instance instHasFiniteIic : HasFiniteIic SpineWithLeaves where
  finite_Iic x := by
    cases x with
    | spine m =>
      have heq : Set.Iic (spine m) = (spineDownsetFinset m : Set SpineWithLeaves) := by
        ext y
        rw [Set.mem_Iic, Finset.mem_coe, mem_spineDownsetFinset_iff]
      rw [heq]
      exact (spineDownsetFinset m).finite_toSet
    | leaf n j =>
      have heq : Set.Iic (leaf n j) = {leaf n j} := by
        ext y
        simp only [Set.mem_Iic, Set.mem_singleton_iff, le_leaf_iff]
      rw [heq]
      exact Set.finite_singleton _

/-- Every principal upset in `PaperLib.Order.SpineWithLeaves` is infinite. -/
instance instHasInfiniteIci : HasInfiniteIci SpineWithLeaves where
  infinite_Ici x := Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ spine (x.level + k))
    (fun _ _ h ↦ Nat.add_left_cancel (SpineWithLeaves.spine.inj h))
    fun k ↦ (le_spine_iff x _).mpr (Nat.le_add_right _ k)

private lemma two_mul_sum_range (m : ℕ) :
    2 * ∑ n ∈ Finset.range (m + 1), n = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

private lemma card_spineDownsetFinset (m : ℕ) :
    2 * (spineDownsetFinset m).card = (m + 1) * (m + 2) := by
  have hdisj : Disjoint (spineFinset m) (leavesUpToFinset m) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_spineFinset_iff] at hx₁
    rw [mem_leavesUpToFinset_iff] at hx₂
    obtain ⟨_, _, rfl⟩ := hx₁
    obtain ⟨_, _, _, h⟩ := hx₂
    cases h
  have hpair : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint fun n ↦
      (Finset.univ : Finset (Fin n)).map
        ⟨fun j ↦ leaf n j, fun _ _ h ↦ eq_of_heq (SpineWithLeaves.leaf.inj h).2⟩ := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_map] at hxa hxb
    obtain ⟨ja, _, rfl⟩ := hxa
    obtain ⟨jb, _, hb⟩ := hxb
    exact hab (SpineWithLeaves.leaf.inj hb).1.symm
  rw [spineDownsetFinset, Finset.card_union_of_disjoint hdisj, spineFinset, Finset.card_map,
    Finset.card_range, leavesUpToFinset, Finset.card_biUnion hpair]
  have hsum : ∑ n ∈ Finset.range (m + 1),
      ((Finset.univ : Finset (Fin n)).map
        ⟨fun j ↦ leaf n j, fun _ _ h ↦ eq_of_heq (SpineWithLeaves.leaf.inj h).2⟩).card =
      ∑ n ∈ Finset.range (m + 1), n :=
    Finset.sum_congr rfl fun n _ ↦ by
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hsum, Nat.mul_add, two_mul_sum_range]
  ring

private lemma ncard_Iic_spine (m : ℕ) :
    2 * (Set.Iic (spine m)).ncard = (m + 1) * (m + 2) := by
  have heq : Set.Iic (spine m) = (spineDownsetFinset m : Set SpineWithLeaves) := by
    ext y
    rw [Set.mem_Iic, Finset.mem_coe, mem_spineDownsetFinset_iff]
  rw [heq, Set.ncard_coe_finset, card_spineDownsetFinset]

private lemma empiricalDensity_Ici_zero_spine (m : ℕ) :
    empiricalDensity SpineWithLeaves (Set.Ici (spine 0)) (spine m) =
      (2 : ℝ) / ((m : ℝ) + 2) := by
  have hinter : Set.Ici (spine 0) ∩ Set.Iic (spine m) =
      (spineFinset m : Set SpineWithLeaves) := by
    ext y
    rw [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic, Finset.mem_coe, mem_spineFinset_iff]
    cases y with
    | spine n =>
      simp [le_spine_iff]
    | leaf n j =>
      simp only [spine_le_leaf_false, false_and, false_iff, not_exists, not_and]
      intro _ _ h
      cases h
  have hnum : (Set.Ici (spine 0) ∩ Set.Iic (spine m)).ncard = m + 1 := by
    rw [hinter, Set.ncard_coe_finset, spineFinset, Finset.card_map, Finset.card_range]
  have hden : ((Set.Iic (spine m)).ncard : ℝ) = ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 := by
    have h := ncard_Iic_spine m
    have hR : (2 : ℝ) * ((Set.Iic (spine m)).ncard : ℝ) = ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
      exact_mod_cast h
    linarith
  rw [empiricalDensity_def, hnum, hden]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp

end SpineWithLeaves

/-- The principal upset `Set.Ici (SpineWithLeaves.spine 0)` has asymptotic density `0` in
`PaperLib.Order.SpineWithLeaves`. -/
theorem hasAsymptoticDensity_Ici_zero_spineWithLeaves :
    HasAsymptoticDensity SpineWithLeaves (Set.Ici (SpineWithLeaves.spine 0)) 0 := by
  rw [hasAsymptoticDensity_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine _root_.Filter.eventually_atTop.mpr ⟨SpineWithLeaves.spine N, fun α hα ↦ ?_⟩
  cases α with
  | spine m =>
    have hm : N ≤ m := (SpineWithLeaves.le_spine_iff (SpineWithLeaves.spine N) m).mp hα
    rw [SpineWithLeaves.empiricalDensity_Ici_zero_spine m, Real.dist_eq, sub_zero, abs_of_nonneg]
    · have hNm : (2 / ε : ℝ) < (m : ℝ) + 2 :=
        hN.trans_le (le_add_of_le_of_nonneg (Nat.cast_le.mpr hm) (by norm_num))
      exact (div_lt_iff₀ (by positivity)).mpr <|
        (mul_comm ((m : ℝ) + 2) ε) ▸ ((div_lt_iff₀ hε).mp hNm)
    · positivity
  | leaf n j => exact False.elim (SpineWithLeaves.spine_le_leaf_false N n j hα)

/-- `PaperLib.Order.SpineWithLeaves` fails condition (*)
(`PaperLib.Order.HasPosUpperUpsetDensity`). -/
theorem not_hasPosUpperUpsetDensity_spineWithLeaves :
    ¬ HasPosUpperUpsetDensity SpineWithLeaves := by
  intro hstar
  have hpos : 0 < upperAsymptoticDensity SpineWithLeaves (Set.Ici (SpineWithLeaves.spine 0)) :=
    hstar.pos_upperDensity_Ici (SpineWithLeaves.spine 0)
  have hzero : upperAsymptoticDensity SpineWithLeaves (Set.Ici (SpineWithLeaves.spine 0)) = 0 :=
    ((hasAsymptoticDensity_iff_lower_eq_upper _ 0).mp
      hasAsymptoticDensity_Ici_zero_spineWithLeaves).2
  linarith

/-- On `PaperLib.Order.SpineWithLeaves`, the net sending spine elements to `0` and leaves to `1`
converges ordinarily to `0` (`Filter.Tendsto`), converges statistically to `1`
(`PaperLib.Filter.TendstoStat`), and does not converge statistically to `0`. -/
theorem spineWithLeaves_tendsto_not_tendstoStat :
    let x : SpineWithLeaves → ℝ := fun
      | .spine _ => 0
      | .leaf _ _ => 1
    _root_.Filter.Tendsto x _root_.Filter.atTop (𝓝 0) ∧
      PaperLib.Filter.TendstoStat x 1 ∧ ¬ PaperLib.Filter.TendstoStat x 0 := by
  intro x
  have hord : _root_.Filter.Tendsto x _root_.Filter.atTop (𝓝 0) := by
    refine tendsto_nhds.2 fun U hUo h0U ↦
      _root_.Filter.eventually_atTop.2 ⟨.spine 0, fun α hα ↦ ?_⟩
    cases α with
    | spine n => simpa only [x] using h0U
    | leaf n j => exact False.elim (SpineWithLeaves.spine_le_leaf_false 0 n j hα)
  have hstat1 : PaperLib.Filter.TendstoStat x 1 := by
    rw [PaperLib.Filter.tendstoStat_iff_forall_isOpen]
    intro U _ h1U
    have hsub : {α : SpineWithLeaves | x α ∉ U} ⊆ Set.Ici (SpineWithLeaves.spine 0) := by
      intro α hα
      cases α with
      | spine n =>
        change (0 : ℕ) ≤ n
        exact Nat.zero_le n
      | leaf n j => exact absurd h1U hα
    exact hasAsymptoticDensity_Ici_zero_spineWithLeaves.mono_zero hsub
  have hnot0 : ¬ PaperLib.Filter.TendstoStat x 0 := by
    intro hstat0
    have h01 : (1 : ℝ) = 0 := hstat1.unique hstat0
    norm_num at h01
  exact ⟨hord, hstat1, hnot0⟩

end Order

end PaperLib
