module

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Metrizable.Submetrizable
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Diagonal Degree and Šneider's Compactness Theorems

This module introduces the *diagonal degree* (diagonal number) $\Delta(X)$
(`TopologicalSpace.diagonalDegree`) via the family `TopologicalSpace.openDiagonalNhds X` of open
neighborhoods of the diagonal $\Delta_X \subseteq X \times X$ from
`PaperLib.Topology.Metrizable.Submetrizable`, together with explicit `BddBelow` and `Nonempty`
guards on the defining cardinal set, minimal-family attainment, the characterization
$\Delta(X) \le \aleph_0 \leftrightarrow$ `TopologicalSpace.HasGDeltaDiagonal X` for $T_1$ spaces,
and the nontrivial bound $\Delta(\mathbb{R}) \le \aleph_0$.

It then proves Šneider's diagonal, network-weight, metrization, and square theorems for compact
Hausdorff spaces $K$:

1. $w(K) \le \max(\aleph_0, nw(K))$, $w(K) \le \#K$, and $w(K) = nw(K)$ when $K$ is infinite;
2. $w(K) \le \max(\aleph_0, \Delta(K))$, $\Delta(K) \le \max(\aleph_0, w(K))$ (for any $T_3$
   space), $\Delta(K) = w(K)$ when $K$ is infinite, and Šneider's metrization theorem that every
   compact Hausdorff space with a $G_\delta$-diagonal is second-countable and metrizable;
3. $w(X \times X) = w(X)$ for infinite $T_1$ spaces, $\Delta(X) \le hl(X \times X)$ for $T_3$
   spaces, $hl(K \times K) = w(K)$ for infinite compact Hausdorff spaces, and
   $\aleph_0 < hl(K \times K)$ whenever a compact Hausdorff space $K$ is nonmetrizable.

## Main declarations

- `TopologicalSpace.diagonalDegree`, `TopologicalSpace.diagonalDegree_def`,
  `TopologicalSpace.bddBelow_diagonalDegree_set`, `TopologicalSpace.nonempty_diagonalDegree_set`,
  `TopologicalSpace.diagonalDegree_le_of_sInter_eq_biInter`,
  `TopologicalSpace.diagonalDegree_le_of_sInter_eq_diagonal`,
  `TopologicalSpace.exists_diagonal_family_card_eq`: the diagonal degree $\Delta(X)$ and its
  defining-set guards and attainment.
- `TopologicalSpace.hasGDeltaDiagonal_iff_diagonalDegree_le_aleph0`,
  `TopologicalSpace.diagonalDegree_real_le_aleph0`: cardinal characterization of
  $G_\delta$-diagonals in $T_1$ spaces against `TopologicalSpace.HasGDeltaDiagonal` and its
  witness on $\mathbb{R}$.
- `TopologicalSpace.topologicalWeight_le_max_aleph0_networkWeight`,
  `TopologicalSpace.topologicalWeight_eq_networkWeight`,
  `TopologicalSpace.topologicalWeight_le_mk`: compact Hausdorff weight-network bounds.
- `TopologicalSpace.topologicalWeight_le_max_aleph0_diagonalDegree`,
  `TopologicalSpace.diagonalDegree_le_max_aleph0_topologicalWeight`,
  `TopologicalSpace.aleph0_le_diagonalDegree`,
  `TopologicalSpace.diagonalDegree_eq_topologicalWeight`,
  `TopologicalSpace.secondCountableTopology_of_hasGDeltaDiagonal`,
  `TopologicalSpace.metrizableSpace_of_hasGDeltaDiagonal`: Šneider's diagonal-weight equality and
  metrization theorem.
- `TopologicalSpace.topologicalWeight_prod_self_eq`,
  `TopologicalSpace.diagonalDegree_le_hereditaryLindelofDegree_prod_self`,
  `TopologicalSpace.hereditaryLindelofDegree_prod_self_eq_topologicalWeight`,
  `TopologicalSpace.aleph0_lt_hereditaryLindelofDegree_prod_self_of_not_metrizable`: square weight,
  hereditary Lindelöf degree of $K \times K$, and the uncountable $hl(K \times K)$ criterion for
  nonmetrizable compacta.
-/

@[expose] public section

namespace TopologicalSpace

section DiagonalDegree

open Cardinal Set Topology

universe u

variable (X : Type u) [TopologicalSpace X]

/-- The *diagonal degree* (diagonal number) $\Delta(X)$ of a topological space $X$, defined as the
infimum of the cardinalities of subfamilies $\mathcal{G} \subseteq \mathcal{N}(\Delta_X)$ of open
neighborhoods of the diagonal in $X \times X$ satisfying
$\bigcap \mathcal{G} = \bigcap \mathcal{N}(\Delta_X)$. -/
noncomputable def diagonalDegree : Cardinal.{u} :=
  sInf {#𝒢 | (𝒢 : Set (Set (X × X))) (_ : 𝒢 ⊆ openDiagonalNhds X)
    (_ : ⋂₀ 𝒢 = ⋂ V ∈ openDiagonalNhds X, V)}

/-- Definitional unfolding of `TopologicalSpace.diagonalDegree`. -/
lemma diagonalDegree_def :
    diagonalDegree X =
      sInf {#𝒢 | (𝒢 : Set (Set (X × X))) (_ : 𝒢 ⊆ openDiagonalNhds X)
        (_ : ⋂₀ 𝒢 = ⋂ V ∈ openDiagonalNhds X, V)} :=
  rfl

/-- The defining cardinal set for `TopologicalSpace.diagonalDegree` is bounded below. -/
theorem bddBelow_diagonalDegree_set :
    BddBelow
      {#𝒢 | (𝒢 : Set (Set (X × X))) (_ : 𝒢 ⊆ openDiagonalNhds X)
        (_ : ⋂₀ 𝒢 = ⋂ V ∈ openDiagonalNhds X, V)} :=
  OrderBot.bddBelow _

/-- For every topological space $X$, the defining cardinal set for `TopologicalSpace.diagonalDegree`
is nonempty, witnessed by `openDiagonalNhds X` itself. -/
theorem nonempty_diagonalDegree_set :
    {#𝒢 | (𝒢 : Set (Set (X × X))) (_ : 𝒢 ⊆ openDiagonalNhds X)
      (_ : ⋂₀ 𝒢 = ⋂ V ∈ openDiagonalNhds X, V)}.Nonempty :=
  ⟨#(openDiagonalNhds X), openDiagonalNhds X, Subset.rfl, sInter_eq_biInter, rfl⟩

variable {X} in
/-- Any subfamily $\mathcal{G} \subseteq \mathcal{N}(\Delta_X)$ with
$\bigcap \mathcal{G} = \bigcap \mathcal{N}(\Delta_X)$ yields $\Delta(X) \le \#\mathcal{G}$. -/
theorem diagonalDegree_le_of_sInter_eq_biInter {𝒢 : Set (Set (X × X))}
    (hsub : 𝒢 ⊆ openDiagonalNhds X) (hinter : ⋂₀ 𝒢 = ⋂ V ∈ openDiagonalNhds X, V) :
    diagonalDegree X ≤ #𝒢 :=
  csInf_le (bddBelow_diagonalDegree_set X) ⟨𝒢, hsub, hinter, rfl⟩

variable {X} in
/-- Any family $\mathcal{G}$ of open subsets of $X \times X$ with $\bigcap \mathcal{G} = \Delta_X$
yields $\Delta(X) \le \#\mathcal{G}$. -/
theorem diagonalDegree_le_of_sInter_eq_diagonal {𝒢 : Set (Set (X × X))}
    (hopen : ∀ G ∈ 𝒢, IsOpen G) (hinter : ⋂₀ 𝒢 = Set.diagonal X) :
    diagonalDegree X ≤ #𝒢 := by
  have hsub : 𝒢 ⊆ openDiagonalNhds X := fun G hG ↦
    ⟨hopen G hG, hinter ▸ sInter_subset_of_mem hG⟩
  refine diagonalDegree_le_of_sInter_eq_biInter hsub ?_
  refine Subset.antisymm (hinter ▸ diagonal_subset_biInter_openDiagonalNhds) ?_
  intro p hp
  exact mem_sInter.mpr fun G hG ↦ mem_iInter₂.mp hp G (hsub hG)

/-- Every $T_1$ topological space $X$ admits a family $\mathcal{G}$ of open subsets of $X \times X$
with $\bigcap \mathcal{G} = \Delta_X$ and $\#\mathcal{G} = \Delta(X)$. -/
theorem exists_diagonal_family_card_eq [T1Space X] :
    ∃ 𝒢 : Set (Set (X × X)),
      (∀ G ∈ 𝒢, IsOpen G) ∧ ⋂₀ 𝒢 = Set.diagonal X ∧ #𝒢 = diagonalDegree X := by
  obtain ⟨𝒢, hsub, hinter, hcard⟩ := csInf_mem (nonempty_diagonalDegree_set X)
  exact ⟨𝒢, fun G hG ↦ (hsub hG).1, hinter.trans (biInter_openDiagonalNhds_eq_diagonal X), hcard⟩

/-- A $T_1$ topological space $X$ has a $G_\delta$-diagonal if and only if $\Delta(X) \le \aleph_0$.
-/
theorem hasGDeltaDiagonal_iff_diagonalDegree_le_aleph0 [T1Space X] :
    HasGDeltaDiagonal X ↔ diagonalDegree X ≤ Cardinal.aleph0 := by
  constructor
  · rintro ⟨U, hU, hinter⟩
    have hopen : ∀ G ∈ range U, IsOpen G := by
      rintro _ ⟨n, rfl⟩
      exact (hU n).1
    have hsinter : ⋂₀ range U = Set.diagonal X := by
      simpa only [sInter_range] using hinter
    exact (diagonalDegree_le_of_sInter_eq_diagonal hopen hsinter).trans
      (le_aleph0_iff_set_countable.mpr (countable_range U))
  · intro hle
    obtain ⟨𝒢, hopen, hinter, hcard⟩ := exists_diagonal_family_card_eq X
    have hcnt : 𝒢.Countable := le_aleph0_iff_set_countable.mp (hcard.trans_le hle)
    by_cases hne : 𝒢.Nonempty
    · obtain ⟨U, hU⟩ := hcnt.exists_eq_range hne
      refine ⟨U, fun n ↦ ⟨hopen (U n) (hU ▸ mem_range_self n), ?_⟩, ?_⟩
      · rw [← hinter]
        exact sInter_subset_of_mem (hU ▸ mem_range_self n)
      · rw [← sInter_range, ← hU, hinter]
    · rw [not_nonempty_iff_eq_empty] at hne
      have hdiag : Set.diagonal X = Set.univ := by
        rw [← hinter, hne, sInter_empty]
      exact ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨isOpen_univ, subset_univ _⟩, by rw [iInter_const, hdiag]⟩

/-- The diagonal degree of $\mathbb{R}$ is at most $\aleph_0$. -/
theorem diagonalDegree_real_le_aleph0 : diagonalDegree ℝ ≤ Cardinal.aleph0 :=
  (hasGDeltaDiagonal_iff_diagonalDegree_le_aleph0 ℝ).mp hasGDeltaDiagonal_real

end DiagonalDegree

section CompactSneider

open Cardinal Set Topology

universe u

/-- Compactness basis criterion: if a family $\mathcal{U}$ of open subsets of a compact space $K$
separates every pair of distinct points $x \neq y$ by some $U \in \mathcal{U}$ with $x \in U$ and
$y \notin \overline{U}$, then finite intersections of members of $\mathcal{U}$ form a topological
basis of $K$, so $w(K) \le \max(\aleph_0, \#\mathcal{U})$. -/
private lemma topologicalWeight_le_max_aleph0_of_open_separating {K : Type u} [TopologicalSpace K]
    [CompactSpace K] {𝒰 : Set (Set K)} (h𝒰open : ∀ U ∈ 𝒰, IsOpen U)
    (hsep : ∀ x y : K, x ≠ y → ∃ U ∈ 𝒰, x ∈ U ∧ y ∉ closure U) :
    topologicalWeight K ≤ max Cardinal.aleph0 #𝒰 := by
  let f : List ↥𝒰 → Set K := fun l ↦ ⋂ U ∈ l, U.val
  have hB : IsTopologicalBasis (range f) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨l, rfl⟩
      have heq : f l = ⋂ U ∈ l.toFinset, U.val := by
        ext x
        simp [f]
      rw [heq]
      exact isOpen_biInter_finset fun U _ ↦ h𝒰open U.val U.property
    · intro x W hxW hWopen
      have hcomp : IsCompact (Wᶜ : Set K) := hWopen.isClosed_compl.isCompact
      have hcov : ∀ y ∈ Wᶜ, ∃ U ∈ 𝒰, x ∈ U ∧ y ∉ closure U := fun y hy ↦
        hsep x y fun hxy ↦ hy (hxy ▸ hxW)
      choose U hU𝒰 hxU hyU using fun y : ↥(Wᶜ : Set K) ↦ hcov y.val y.property
      have hopenV : ∀ y : ↥(Wᶜ : Set K), IsOpen (closure (U y))ᶜ := fun _ ↦
        isClosed_closure.isOpen_compl
      have hsubV : (Wᶜ : Set K) ⊆ ⋃ y : ↥(Wᶜ : Set K), (closure (U y))ᶜ := fun z hz ↦
        mem_iUnion.mpr ⟨⟨z, hz⟩, hyU ⟨z, hz⟩⟩
      obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun y : ↥(Wᶜ : Set K) ↦ (closure (U y))ᶜ)
        hopenV hsubV
      let l : List ↥𝒰 := t.toList.map fun y ↦ ⟨U y, hU𝒰 y⟩
      refine ⟨f l, mem_range_self l, ?_, ?_⟩
      · simp only [f, l, mem_iInter, List.mem_map]
        rintro _ ⟨y, -, rfl⟩
        exact hxU y
      · intro z hz
        by_contra hzW
        obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.mp (ht hzW)
        have hmem : (⟨U y, hU𝒰 y⟩ : ↥𝒰) ∈ l :=
          List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hyt, rfl⟩
        exact hzy (subset_closure (mem_iInter₂.mp hz ⟨U y, hU𝒰 y⟩ hmem))
  exact (topologicalWeight_le_card_of_isTopologicalBasis hB).trans
    (mk_range_le.trans (Cardinal.mk_list_le_max ↥𝒰))

/-- For any compact Hausdorff space $K$, $w(K) \le \max(\aleph_0, nw(K))$. -/
theorem topologicalWeight_le_max_aleph0_networkWeight (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] :
    topologicalWeight K ≤ max Cardinal.aleph0 (networkWeight K) := by
  obtain ⟨𝒩, h𝒩net, h𝒩card⟩ := exists_isTopologicalNetwork_card_le K
  let P : Set (↥𝒩 × ↥𝒩) := {p | Disjoint (closure p.1.val) (closure p.2.val)}
  choose U V hUo hVo hsubU hsubV hdisj using fun p : P ↦
    normal_separation (isClosed_closure (s := p.val.1.val)) (isClosed_closure (s :=
        p.val.2.val)) p.property
  have hsep : ∀ x y : K, x ≠ y → ∃ W ∈ range U, x ∈ W ∧ y ∉ closure W := by
    intro x y hxy
    obtain ⟨W₁, W₂, hW₁o, hW₂o, hxW₁, hyW₂, hW₁₂⟩ := t2_separation hxy
    obtain ⟨A₁, ⟨hxA₁, hA₁o⟩, hclA₁⟩ := (hasBasis_opens_closure x).mem_iff.mp (hW₁o.mem_nhds hxW₁)
    obtain ⟨A₂, ⟨hyA₂, hA₂o⟩, hclA₂⟩ := (hasBasis_opens_closure y).mem_iff.mp (hW₂o.mem_nhds hyW₂)
    obtain ⟨N₁, hN₁, hxN₁, hN₁A₁⟩ := h𝒩net.exists_mem_subset hA₁o hxA₁
    obtain ⟨N₂, hN₂, hyN₂, hN₂A₂⟩ := h𝒩net.exists_mem_subset hA₂o hyA₂
    have hclDisj : Disjoint (closure N₁) (closure N₂) :=
      hW₁₂.mono ((closure_mono hN₁A₁).trans hclA₁) ((closure_mono hN₂A₂).trans hclA₂)
    let p : P := ⟨(⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩), hclDisj⟩
    refine ⟨U p, mem_range_self p, hsubU p (subset_closure hxN₁), fun hycl ↦ ?_⟩
    exact ((hdisj p).closure_left (hVo p)).le_bot
      ⟨hycl, hsubV p (subset_closure hyN₂)⟩
  have hUcard : #(range U) ≤ max Cardinal.aleph0 (networkWeight K) := by
    calc #(range U) ≤ #P := mk_range_le
      _ ≤ #(↥𝒩 × ↥𝒩) := mk_set_le P
      _ = #↥𝒩 * #↥𝒩 := by rw [Cardinal.mk_prod, Cardinal.lift_id]
      _ ≤ max Cardinal.aleph0 (networkWeight K) * max Cardinal.aleph0 (networkWeight K) :=
        mul_le_mul' (h𝒩card.trans (le_max_right _ _)) (h𝒩card.trans (le_max_right _ _))
      _ = max Cardinal.aleph0 (networkWeight K) := Cardinal.mul_eq_self (le_max_left _ _)
  exact (topologicalWeight_le_max_aleph0_of_open_separating
    (by rintro _ ⟨p, rfl⟩; exact hUo p) hsep).trans
    (max_le (le_max_left _ _) hUcard)

/-- For any infinite compact Hausdorff space $K$, $w(K) = nw(K)$. -/
theorem topologicalWeight_eq_networkWeight (K : Type u) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Infinite K] :
    topologicalWeight K = networkWeight K := by
  have haleph : Cardinal.aleph0 ≤ networkWeight K :=
    aleph0_le_topologicalDensity.trans (topologicalDensity_le_networkWeight K)
  exact le_antisymm
    ((topologicalWeight_le_max_aleph0_networkWeight K).trans_eq (max_eq_right haleph))
    (networkWeight_le_topologicalWeight K)

/-- For any compact Hausdorff space $K$, $w(K) \le \#K$. -/
theorem topologicalWeight_le_mk (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    topologicalWeight K ≤ #K := by
  by_cases hinf : Infinite K
  · exact (topologicalWeight_eq_networkWeight K).trans_le (networkWeight_le_mk K)
  · have : Finite K := not_infinite_iff_finite.mp hinf
    have : DiscreteTopology K := inferInstance
    have hB : IsTopologicalBasis (range fun x : K ↦ ({x} : Set K)) :=
      isTopologicalBasis_iff_isOpen_and_isTopologicalNetwork.mpr
        ⟨by rintro _ ⟨x, rfl⟩; exact isOpen_discrete _, isTopologicalNetwork_range_singleton⟩
    exact (topologicalWeight_le_card_of_isTopologicalBasis hB).trans mk_range_le

/-- For any compact Hausdorff space $K$, $w(K) \le \max(\aleph_0, \Delta(K))$. -/
theorem topologicalWeight_le_max_aleph0_diagonalDegree (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] :
    topologicalWeight K ≤ max Cardinal.aleph0 (diagonalDegree K) := by
  obtain ⟨𝒢, h𝒢open, h𝒢inter, h𝒢card⟩ := exists_diagonal_family_card_eq K
  have hcovG : ∀ G : ↥𝒢, ∃ F : Finset (Set K),
      (∀ O ∈ F, IsOpen O ∧ closure O ×ˢ closure O ⊆ G.val) ∧ ∀ x : K, ∃ O ∈ F, x ∈ O := by
    intro G
    have hpt : ∀ x : K, ∃ O : Set K, IsOpen O ∧ x ∈ O ∧ closure O ×ˢ closure O ⊆ G.val := by
      intro x
      have hxx : (x, x) ∈ G.val := mem_sInter.mp (h𝒢inter.symm ▸ rfl) G.val G.property
      obtain ⟨U₁, U₂, hU₁o, hU₂o, hxU₁, hxU₂, hU₁₂⟩ :=
          isOpen_prod_iff.mp (h𝒢open G.val G.property) x x hxx
      obtain ⟨O, ⟨hxO, hOo⟩, hclO⟩ :=
        (hasBasis_opens_closure x).mem_iff.mp ((hU₁o.inter hU₂o).mem_nhds ⟨hxU₁, hxU₂⟩)
      exact ⟨O, hOo, hxO,
        (Set.prod_mono (hclO.trans inter_subset_left) (hclO.trans inter_subset_right)).trans hU₁₂⟩
    choose O hOo hxO hOsub using hpt
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hOo
      (fun x _ ↦ mem_iUnion.mpr ⟨x, hxO x⟩)
    classical
    refine ⟨t.image O, ?_, ?_⟩
    · intro U hU
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hU
      exact ⟨hOo x, hOsub x⟩
    · intro x
      obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact ⟨O y, Finset.mem_image_of_mem O hyt, hxy⟩
  choose F hFprop hFcov using hcovG
  let 𝒰 : Set (Set K) := ⋃ G : ↥𝒢, (F G : Set (Set K))
  have h𝒰open : ∀ O ∈ 𝒰, IsOpen O := by
    intro O hO
    obtain ⟨G, hOG⟩ := mem_iUnion.mp hO
    exact (hFprop G O hOG).1
  have hsep : ∀ x y : K, x ≠ y → ∃ O ∈ 𝒰, x ∈ O ∧ y ∉ closure O := by
    intro x y hxy
    have hnot : (x, y) ∉ ⋂₀ 𝒢 := by
      rw [h𝒢inter]
      exact hxy
    simp only [mem_sInter, not_forall] at hnot
    obtain ⟨G, hG, hxyG⟩ := hnot
    obtain ⟨O, hOF, hxO⟩ := hFcov ⟨G, hG⟩ x
    refine ⟨O, mem_iUnion.mpr ⟨⟨G, hG⟩, hOF⟩, hxO, fun hycl ↦ ?_⟩
    exact hxyG ((hFprop ⟨G, hG⟩ O hOF).2 ⟨subset_closure hxO, hycl⟩)
  have h𝒰card : #𝒰 ≤ max Cardinal.aleph0 (diagonalDegree K) := by
    calc #𝒰 ≤ Cardinal.sum (fun G : ↥𝒢 ↦ #(F G : Set (Set K))) := mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : ↥𝒢 ↦ Cardinal.aleph0.{u}) :=
        Cardinal.sum_le_sum _ _ fun G ↦
          le_aleph0_iff_set_countable.mpr (F G).finite_toSet.countable
      _ = #↥𝒢 * Cardinal.aleph0 := Cardinal.sum_const' _ _
      _ ≤ max Cardinal.aleph0 (diagonalDegree K) * max Cardinal.aleph0 (diagonalDegree K) :=
        mul_le_mul' (h𝒢card.trans_le (le_max_right _ _)) (le_max_left _ _)
      _ = max Cardinal.aleph0 (diagonalDegree K) := Cardinal.mul_eq_self (le_max_left _ _)
  exact (topologicalWeight_le_max_aleph0_of_open_separating h𝒰open hsep).trans
    (max_le (le_max_left _ _) h𝒰card)

/-- For any $T_3$ topological space $X$, $\Delta(X) \le \max(\aleph_0, w(X))$. -/
theorem diagonalDegree_le_max_aleph0_topologicalWeight (X : Type u) [TopologicalSpace X]
    [T3Space X] :
    diagonalDegree X ≤ max Cardinal.aleph0 (topologicalWeight X) := by
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  let P : Set (↥ℬ × ↥ℬ) := {p | Disjoint (closure p.1.val) (closure p.2.val)}
  let g : P → Set (X × X) := fun p ↦ (closure p.val.1.val ×ˢ closure p.val.2.val)ᶜ
  have hgopen : ∀ G ∈ range g, IsOpen G := by
    rintro _ ⟨p, rfl⟩
    exact (isClosed_closure.prod isClosed_closure).isOpen_compl
  have hginter : ⋂₀ range g = Set.diagonal X := by
    refine Subset.antisymm (fun ⟨x, y⟩ hxy ↦ ?_) (subset_sInter ?_)
    · by_contra hne
      obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hne
      obtain ⟨B₁, hB₁, hxB₁, hclB₁⟩ := hℬbasis.exists_closure_subset (hUo.mem_nhds hxU)
      obtain ⟨B₂, hB₂, hyB₂, hclB₂⟩ := hℬbasis.exists_closure_subset (hVo.mem_nhds hyV)
      have hdisj : Disjoint (closure B₁) (closure B₂) := hUV.mono hclB₁ hclB₂
      let p : P := ⟨(⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩), hdisj⟩
      exact (mem_sInter.mp hxy (g p) (mem_range_self p)) ⟨subset_closure hxB₁, subset_closure hyB₂⟩
    · rintro _ ⟨p, rfl⟩ ⟨x, y⟩ hxy hmem
      have hxeq : x = y := hxy
      subst hxeq
      exact p.property.le_bot hmem
  calc diagonalDegree X ≤ #(range g) := diagonalDegree_le_of_sInter_eq_diagonal hgopen hginter
    _ ≤ #P := mk_range_le
    _ ≤ #(↥ℬ × ↥ℬ) := mk_set_le P
    _ = #↥ℬ * #↥ℬ := by rw [Cardinal.mk_prod, Cardinal.lift_id]
    _ ≤ max Cardinal.aleph0 (topologicalWeight X) * max Cardinal.aleph0 (topologicalWeight X) :=
      mul_le_mul' (hℬcard.trans_le (le_max_right _ _)) (hℬcard.trans_le (le_max_right _ _))
    _ = max Cardinal.aleph0 (topologicalWeight X) := Cardinal.mul_eq_self (le_max_left _ _)

/-- Every infinite compact $T_1$ space $K$ satisfies $\aleph_0 \le \Delta(K)$. -/
theorem aleph0_le_diagonalDegree (K : Type u) [TopologicalSpace K] [CompactSpace K] [T1Space K]
    [Infinite K] :
    Cardinal.aleph0 ≤ diagonalDegree K := by
  by_contra! hlt
  obtain ⟨𝒢, h𝒢open, h𝒢inter, h𝒢card⟩ := exists_diagonal_family_card_eq K
  have hfin : 𝒢.Finite := mk_set_lt_aleph0_iff.mp (h𝒢card.trans_lt hlt)
  have hdiagOpen : IsOpen (Set.diagonal K) := h𝒢inter ▸ hfin.isOpen_sInter h𝒢open
  have hdisc : DiscreteTopology K := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
    have heq : ({x} : Set K) = (fun y : K ↦ (x, y)) ⁻¹' Set.diagonal K := by
      ext y
      simp [eq_comm]
    rw [heq]
    exact hdiagOpen.preimage (continuous_const.prodMk continuous_id)
  have : Finite K := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  exact not_finite K

/-- For any infinite compact Hausdorff space $K$, $\Delta(K) = w(K)$. -/
theorem diagonalDegree_eq_topologicalWeight (K : Type u) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Infinite K] :
    diagonalDegree K = topologicalWeight K := by
  have hw : Cardinal.aleph0 ≤ topologicalWeight K :=
    aleph0_le_piWeight.trans (piWeight_le_topologicalWeight K)
  have hd : Cardinal.aleph0 ≤ diagonalDegree K := aleph0_le_diagonalDegree K
  exact le_antisymm
    ((diagonalDegree_le_max_aleph0_topologicalWeight K).trans_eq (max_eq_right hw))
    ((topologicalWeight_le_max_aleph0_diagonalDegree K).trans_eq (max_eq_right hd))

/-- Šneider's second-countability theorem: every compact Hausdorff space with a $G_\delta$-diagonal
is second-countable. -/
theorem secondCountableTopology_of_hasGDeltaDiagonal {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (h : HasGDeltaDiagonal K) :
    SecondCountableTopology K := by
  have hd : diagonalDegree K ≤ Cardinal.aleph0 :=
    (hasGDeltaDiagonal_iff_diagonalDegree_le_aleph0 K).mp h
  have hw : topologicalWeight K ≤ Cardinal.aleph0 :=
    (topologicalWeight_le_max_aleph0_diagonalDegree K).trans (max_le le_rfl hd)
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight K
  exact ⟨⟨ℬ, le_aleph0_iff_set_countable.mp (hℬcard.trans_le hw), hℬbasis.eq_generateFrom⟩⟩

/-- Šneider's metrization theorem: every compact Hausdorff space with a $G_\delta$-diagonal is
metrizable. -/
theorem metrizableSpace_of_hasGDeltaDiagonal {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (h : HasGDeltaDiagonal K) :
    MetrizableSpace K := by
  have : SecondCountableTopology K := secondCountableTopology_of_hasGDeltaDiagonal h
  exact metrizableSpace_of_t3_secondCountable K

/-- For any infinite $T_1$ space $X$, the topological weight of the square $X \times X$ equals
$w(X)$. -/
theorem topologicalWeight_prod_self_eq (X : Type u) [TopologicalSpace X] [T1Space X] [Infinite X] :
    topologicalWeight (X × X) = topologicalWeight X := by
  have hw : Cardinal.aleph0 ≤ topologicalWeight X :=
    aleph0_le_piWeight.trans (piWeight_le_topologicalWeight X)
  have hle : topologicalWeight X ≤ topologicalWeight (X × X) := by
    have hli : Function.LeftInverse (Prod.fst : X × X → X) (fun x : X ↦ (x, x)) := fun _ ↦ rfl
    have hemb : IsEmbedding (fun x : X ↦ (x, x)) :=
      hli.isEmbedding continuous_fst (continuous_id.prodMk continuous_id)
    exact topologicalWeight_le_of_isEmbedding hemb
  refine le_antisymm ?_ hle
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  have hprod : IsTopologicalBasis (image2 (· ×ˢ ·) ℬ ℬ) := hℬbasis.prod hℬbasis
  have himg : #(image2 (· ×ˢ ·) ℬ ℬ) ≤ #↥ℬ * #↥ℬ := by
    have heq : image2 (· ×ˢ ·) ℬ ℬ = range (fun p : ↥ℬ × ↥ℬ ↦ p.1.val ×ˢ p.2.val) := by
      ext s
      simp [mem_image2]
    rw [heq]
    exact mk_range_le.trans (by rw [Cardinal.mk_prod, Cardinal.lift_id])
  exact (topologicalWeight_le_card_of_isTopologicalBasis hprod).trans
    (himg.trans (by rw [hℬcard, Cardinal.mul_eq_self hw]))

/-- For any $T_3$ topological space $X$, $\Delta(X) \le hl(X \times X)$. -/
theorem diagonalDegree_le_hereditaryLindelofDegree_prod_self (X : Type u) [TopologicalSpace X]
    [T3Space X] :
    diagonalDegree X ≤ hereditaryLindelofDegree (X × X) := by
  let Y : Set (X × X) := (Set.diagonal X)ᶜ
  have hle : lindelofDegree ↥Y ≤ hereditaryLindelofDegree (X × X) :=
    le_csSup (bddAbove_hereditaryLindelofDegree_range (X × X)) ⟨Y, rfl⟩
  let ℱ : Set (Set (X × X)) := {U : Set (X × X) | IsOpen U ∧ Disjoint (closure U) (Set.diagonal X)}
  let proj : ↥ℱ → Set ↥Y := fun U ↦ (Subtype.val : ↥Y → X × X) ⁻¹' U.val
  have hcov : (range proj).IsOpenCover := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨U, rfl⟩
      exact U.property.1.preimage continuous_subtypeVal
    · ext ⟨p, hp⟩
      simp only [mem_sUnion, mem_range, exists_exists_eq_and, mem_univ, iff_true, proj,
        mem_preimage]
      have hYo : IsOpen Y := isClosed_diagonal.isOpen_compl
      obtain ⟨U, ⟨hpU, hUo⟩, hclU⟩ := (hasBasis_opens_closure p).mem_iff.mp (hYo.mem_nhds hp)
      exact ⟨⟨U, hUo, subset_compl_iff_disjoint_right.mp hclU⟩, hpU⟩
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱univ⟩ := lindelofDegree_spec hcov
  choose pick hpick using fun V : ↥𝒱 ↦ h𝒱sub V.property
  let 𝒢 : Set (Set (X × X)) := range fun V : ↥𝒱 ↦ (closure (pick V).val)ᶜ
  have h𝒢open : ∀ G ∈ 𝒢, IsOpen G := by
    rintro _ ⟨V, rfl⟩
    exact isClosed_closure.isOpen_compl
  have h𝒢inter : ⋂₀ 𝒢 = Set.diagonal X := by
    refine Subset.antisymm (fun p hp ↦ ?_) (subset_sInter ?_)
    · by_contra hpdiag
      have hmemY : (⟨p, hpdiag⟩ : ↥Y) ∈ ⋃₀ 𝒱 := h𝒱univ.symm ▸ mem_univ _
      obtain ⟨V, hV, hpV⟩ := mem_sUnion.mp hmemY
      have hpU : p ∈ (pick ⟨V, hV⟩).val := by
        have hVeq : proj (pick ⟨V, hV⟩) = V := hpick ⟨V, hV⟩
        have : (⟨p, hpdiag⟩ : ↥Y) ∈ proj (pick ⟨V, hV⟩) := hVeq.symm ▸ hpV
        exact this
      exact (mem_sInter.mp hp (closure (pick ⟨V, hV⟩).val)ᶜ
        (mem_range_self (f := fun W : ↥𝒱 ↦ (closure (pick W).val)ᶜ) ⟨V, hV⟩))
        (subset_closure hpU)
    · rintro _ ⟨V, rfl⟩
      exact (pick V).property.2.subset_compl_left
  exact (diagonalDegree_le_of_sInter_eq_diagonal h𝒢open h𝒢inter).trans
    (mk_range_le.trans (h𝒱card.trans hle))

/-- For any infinite compact Hausdorff space $K$, $hl(K \times K) = w(K)$. -/
theorem hereditaryLindelofDegree_prod_self_eq_topologicalWeight (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] :
    hereditaryLindelofDegree (K × K) = topologicalWeight K := by
  refine le_antisymm ?_ ?_
  · calc hereditaryLindelofDegree (K × K)
        ≤ networkWeight (K × K) := hereditaryLindelofDegree_le_networkWeight (K × K)
      _ ≤ topologicalWeight (K × K) := networkWeight_le_topologicalWeight (K × K)
      _ = topologicalWeight K := topologicalWeight_prod_self_eq K
  · rw [← diagonalDegree_eq_topologicalWeight K]
    exact diagonalDegree_le_hereditaryLindelofDegree_prod_self K

/-- If a compact Hausdorff space $K$ is not metrizable, then $\aleph_0 < hl(K \times K)$. -/
theorem aleph0_lt_hereditaryLindelofDegree_prod_self_of_not_metrizable {K : Type u}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] (hnm : ¬ MetrizableSpace K) :
    Cardinal.aleph0 < hereditaryLindelofDegree (K × K) := by
  have hinf : Infinite K := by
    by_contra hnotinf
    have : Finite K := not_infinite_iff_finite.mp hnotinf
    have : DiscreteTopology K := inferInstance
    have hdiag : HasGDeltaDiagonal K :=
      ⟨fun _ ↦ Set.diagonal K, fun _ ↦ ⟨isOpen_discrete _, Subset.rfl⟩, iInter_const _⟩
    exact hnm (metrizableSpace_of_hasGDeltaDiagonal hdiag)
  rw [hereditaryLindelofDegree_prod_self_eq_topologicalWeight K]
  by_contra! hle
  have hd : diagonalDegree K ≤ Cardinal.aleph0 :=
    (diagonalDegree_eq_topologicalWeight K).trans_le hle
  exact hnm (metrizableSpace_of_hasGDeltaDiagonal
    ((hasGDeltaDiagonal_iff_diagonalDegree_le_aleph0 K).mpr hd))

end CompactSneider

end TopologicalSpace
