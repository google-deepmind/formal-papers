module

public import PaperLib.Combinatorics.CentralSet.IdealKernel

/-!
# Smallest Ideal of a Compact Hausdorff Right-Topological Semigroup

This module develops two-sided semigroup ideals, the smallest two-sided ideal $K(S)$, and the
structure of $K(S)$ and $\overline{K(S)}$ in compact Hausdorff right-topological semigroups,
building on `PaperLib.Combinatorics.CentralSet.IdealKernel`:

1. **Two-sided ideals and $K(S)$**: nonempty two-sided ideals (`Semigroup.IsNonemptyIdeal`),
   closure under intersections and nonempty unions, principal two-sided ideals, and the smallest
   ideal `Semigroup.smallestIdeal S = ⋂₀ {I : Set S | IsNonemptyIdeal S I}`, together with its
   characterization via minimality among ideals and simplicity ($K(S) = S$ iff
   `Semigroup.IsSimple S`).
2. **Minimal left ideals and right translates**: every minimal left ideal lies inside $K(S)$ and
   right-translation by $y \in L'$ surjects $L$ onto $L'$.
3. **Compact Hausdorff right-topological semigroups**: identification
   `Semigroup.smallestIdeal_eq_minimalIdeal` ($K(S) = \mathrm{minimalIdeal}\ S$), ideal closure
   and nonemptiness of $K(S)$, existence of idempotents in $K(S)$, equivalence between minimal
   idempotents and idempotents in $K(S)$, and existence of a minimal idempotent two-sided identity
   in $K(S)$ for each element of $K(S)$.
4. **Closure of $K(S)$**: $\overline{K(S)}$ is right-multiplicatively invariant under $S$ (hence a
   compact subsemigroup containing an idempotent).
5. **`[Nontrivial]` separation witnesses** on `RightZeroSemigroup (Fin 2)` (where $K(S) = S$
   contains two distinct idempotents) and `Option (ZMod 2)` with zero-extended addition and the
   discrete topology (where $K(S) = \{\mathrm{none}\} \neq S$).

## Main declarations

- `Semigroup.IsNonemptyIdeal`, `Semigroup.isNonemptyIdeal_def`, `Semigroup.isNonemptyIdeal_iff`,
  `Semigroup.IsNonemptyIdeal.nonempty`, `Semigroup.IsNonemptyIdeal.isTwoSidedIdeal`,
  `Semigroup.IsNonemptyIdeal.mul_left`, `Semigroup.IsNonemptyIdeal.mul_right`,
  `Semigroup.IsNonemptyIdeal.isLeftIdeal`, `Semigroup.isNonemptyIdeal_univ`,
  `Semigroup.IsNonemptyIdeal.inter_nonempty`, `Semigroup.IsNonemptyIdeal.inter`: nonempty
  two-sided ideals.
- `Semigroup.smallestIdeal`, `Semigroup.smallestIdeal_def`, `Semigroup.mem_smallestIdeal_iff`,
  `Semigroup.smallestIdeal_subset_of_isNonemptyIdeal`,
  `Semigroup.smallestIdeal_eq_of_isNonemptyIdeal_of_forall_subset`,
  `Semigroup.isTwoSidedIdeal_smallestIdeal`, `Semigroup.smallestIdeal_eq_univ_iff_isSimple`:
  the smallest two-sided ideal $K(S)$.
- `Semigroup.isMinimalLeftIdeal_subset_smallestIdeal`,
  `Semigroup.IsMinimalLeftIdeal.mul_right_eq_of_mem`,
  `Semigroup.smallestIdeal_eq_minimalIdeal`,
  `Semigroup.smallestIdeal_eq_sUnion_isMinimalLeftIdeal`, `Semigroup.isNonemptyIdeal_smallestIdeal`,
  `Semigroup.smallestIdeal_nonempty`, `Semigroup.exists_isIdempotentElem_mem_smallestIdeal`,
  `Semigroup.isMinimalIdempotentElem_iff_isIdempotentElem_and_mem_smallestIdeal`,
  `Semigroup.exists_isMinimalIdempotentElem_mul_eq_self`: structure of $K(S)$ in compact
  Hausdorff right-topological semigroups.
- `Semigroup.mul_mem_closure_smallestIdeal_right`,
  `Semigroup.closureSmallestIdealSubsemigroup`, `Semigroup.mul_mem_closure_smallestIdeal`,
  `Semigroup.isCompact_closure_smallestIdeal`,
  `Semigroup.exists_isIdempotentElem_mem_closure_smallestIdeal`: properties of $\overline{K(S)}$.
- `Semigroup.smallestIdeal_rightZeroSemigroup`,
  `Semigroup.exists_nontrivial_smallestIdeal_witnesses`: `[Nontrivial]` separation witnesses.

## References

* John H. Johnson, *A dynamical characterization of C sets*, arXiv:1112.0715 (2011) (source
  licensed under CC BY 3.0).
-/

public section

open Set Topology

namespace Semigroup

/-! ### 1. Two-Sided Ideals and the Smallest Ideal -/

section Ideals

variable {S : Type*} [Semigroup S]

variable (S) in
/-- A subset $I \subseteq S$ of a semigroup $S$ is an *ideal* if $I$ is nonempty and closed under
both left and right multiplication by elements of $S$. -/
def IsNonemptyIdeal (I : Set S) : Prop :=
  I.Nonempty ∧ IsTwoSidedIdeal I

variable (S) in
/-- Definitional unfolding of `Semigroup.IsNonemptyIdeal`. -/
theorem isNonemptyIdeal_def (I : Set S) :
    IsNonemptyIdeal S I = (I.Nonempty ∧ IsTwoSidedIdeal I) := by rfl

/-- Characterization of `Semigroup.IsNonemptyIdeal` as nonemptiness together with two-sided ideal
closure. -/
@[simp, grind =]
theorem isNonemptyIdeal_iff {I : Set S} :
    IsNonemptyIdeal S I ↔ I.Nonempty ∧ IsTwoSidedIdeal I := by rfl

/-- Every ideal of a semigroup $S$ is nonempty. -/
theorem IsNonemptyIdeal.nonempty {I : Set S} (hI : IsNonemptyIdeal S I) : I.Nonempty := hI.1

/-- Every ideal of a semigroup $S$ is a two-sided ideal (`Semigroup.IsTwoSidedIdeal`). -/
theorem IsNonemptyIdeal.isTwoSidedIdeal {I : Set S} (hI : IsNonemptyIdeal S I) :
    IsTwoSidedIdeal I := hI.2

/-- Left multiplication by any element $s \in S$ preserves membership in an ideal $I$. -/
theorem IsNonemptyIdeal.mul_left {I : Set S} (hI : IsNonemptyIdeal S I) (s : S) {x : S}
    (hx : x ∈ I) : s * x ∈ I := hI.2.mul_left s hx

/-- Right multiplication by any element $s \in S$ preserves membership in an ideal $I$. -/
theorem IsNonemptyIdeal.mul_right {I : Set S} (hI : IsNonemptyIdeal S I) {x : S} (hx : x ∈ I)
    (s : S) : x * s ∈ I := hI.2.mul_right hx s

/-- Every ideal of a semigroup $S$ is a left ideal (`Semigroup.IsLeftIdeal`). -/
theorem IsNonemptyIdeal.isLeftIdeal {I : Set S} (hI : IsNonemptyIdeal S I) : IsLeftIdeal S I :=
  ⟨hI.nonempty, fun s _ hx ↦ hI.mul_left s hx⟩

/-- The ambient semigroup `Set.univ` is an ideal whenever $S$ is nonempty. -/
theorem isNonemptyIdeal_univ [Nonempty S] : IsNonemptyIdeal S (Set.univ : Set S) :=
  ⟨Set.univ_nonempty, isTwoSidedIdeal_univ⟩

/-- The intersection of any two ideals $I, J \subseteq S$ is nonempty. -/
theorem IsNonemptyIdeal.inter_nonempty {I J : Set S} (hI : IsNonemptyIdeal S I)
    (hJ : IsNonemptyIdeal S J) : (I ∩ J).Nonempty := by
  obtain ⟨a, ha⟩ := hI.nonempty
  obtain ⟨b, hb⟩ := hJ.nonempty
  exact ⟨a * b, hI.mul_right ha b, hJ.mul_left a hb⟩

/-- The intersection of two ideals $I, J \subseteq S$ is again an ideal. -/
theorem IsNonemptyIdeal.inter {I J : Set S} (hI : IsNonemptyIdeal S I) (hJ : IsNonemptyIdeal S J) :
    IsNonemptyIdeal S (I ∩ J) :=
  ⟨hI.inter_nonempty hJ, hI.isTwoSidedIdeal.inter hJ.isTwoSidedIdeal⟩

/-- The union of two ideals $I, J \subseteq S$ is again an ideal. -/
theorem IsNonemptyIdeal.union {I J : Set S} (hI : IsNonemptyIdeal S I) (hJ : IsNonemptyIdeal S J) :
    IsNonemptyIdeal S (I ∪ J) :=
  ⟨hI.nonempty.mono Set.subset_union_left, hI.isTwoSidedIdeal.union hJ.isTwoSidedIdeal⟩

/-- The union of a nonempty family of ideals of $S$ is again an ideal. -/
theorem isNonemptyIdeal_sUnion {𝒞 : Set (Set S)} (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ I ∈ 𝒞, IsNonemptyIdeal S I) : IsNonemptyIdeal S (⋃₀ 𝒞) := by
  obtain ⟨I, hI𝒞⟩ := h𝒞ne
  obtain ⟨x, hxI⟩ := (h𝒞 I hI𝒞).nonempty
  exact ⟨⟨x, Set.mem_sUnion.mpr ⟨I, hI𝒞, hxI⟩⟩,
    isTwoSidedIdeal_sUnion fun J hJ ↦ (h𝒞 J hJ).isTwoSidedIdeal⟩

/-- Every principal two-sided ideal `Semigroup.twoSidedPrincipalIdeal a` is an ideal. -/
theorem isNonemptyIdeal_twoSidedPrincipalIdeal (a : S) :
    IsNonemptyIdeal S (twoSidedPrincipalIdeal a) :=
  ⟨⟨a, GreenJLE.refl a⟩, isTwoSidedIdeal_twoSidedPrincipalIdeal a⟩

/-- If $I$ is an ideal containing $a$, then `twoSidedPrincipalIdeal a ⊆ I`. -/
theorem IsNonemptyIdeal.twoSidedPrincipalIdeal_subset {I : Set S} (hI : IsNonemptyIdeal S I) {a : S}
    (ha : a ∈ I) : twoSidedPrincipalIdeal a ⊆ I :=
  hI.isTwoSidedIdeal.twoSidedPrincipalIdeal_subset ha

end Ideals

section SmallestIdeal

variable {S : Type*} [Semigroup S]

variable (S) in
/-- The *smallest ideal* $K(S)$ of a semigroup $S$, defined as the intersection of all ideals
(`Semigroup.IsNonemptyIdeal`) of $S$. -/
def smallestIdeal : Set S :=
  ⋂₀ {I : Set S | IsNonemptyIdeal S I}

variable (S) in
/-- Definitional unfolding of `Semigroup.smallestIdeal`. -/
theorem smallestIdeal_def :
    smallestIdeal S = ⋂₀ {I : Set S | IsNonemptyIdeal S I} := by rfl

/-- An element $x \in S$ belongs to `Semigroup.smallestIdeal S` if and only if it belongs to
every ideal of $S$. -/
theorem mem_smallestIdeal_iff {x : S} :
    x ∈ smallestIdeal S ↔ ∀ I : Set S, IsNonemptyIdeal S I → x ∈ I :=
  Set.mem_sInter

/-- `Semigroup.smallestIdeal S` is contained in every ideal $I$ of $S$. -/
theorem smallestIdeal_subset_of_isNonemptyIdeal {I : Set S} (hI : IsNonemptyIdeal S I) :
    smallestIdeal S ⊆ I :=
  Set.sInter_subset_of_mem hI

/-- Any ideal $I \subseteq S$ contained in every ideal of $S$ equals `Semigroup.smallestIdeal S`. -/
theorem smallestIdeal_eq_of_isNonemptyIdeal_of_forall_subset {I : Set S} (hI : IsNonemptyIdeal S I)
    (hsub : ∀ J : Set S, IsNonemptyIdeal S J → I ⊆ J) : smallestIdeal S = I :=
  Set.Subset.antisymm (smallestIdeal_subset_of_isNonemptyIdeal hI) (Set.subset_sInter hsub)

/-- `Semigroup.smallestIdeal S` is always closed under left and right multiplication
(`Semigroup.IsTwoSidedIdeal`). -/
theorem isTwoSidedIdeal_smallestIdeal : IsTwoSidedIdeal (smallestIdeal S) :=
  isTwoSidedIdeal_sInter fun _ hI ↦ hI.isTwoSidedIdeal

/-- Left multiplication by any element $s \in S$ preserves `Semigroup.smallestIdeal S`. -/
theorem mul_mem_smallestIdeal_left (s : S) {x : S} (hx : x ∈ smallestIdeal S) :
    s * x ∈ smallestIdeal S :=
  isTwoSidedIdeal_smallestIdeal.mul_left s hx

/-- Right multiplication by any element $s \in S$ preserves `Semigroup.smallestIdeal S`. -/
theorem mul_mem_smallestIdeal_right {x : S} (hx : x ∈ smallestIdeal S) (s : S) :
    x * s ∈ smallestIdeal S :=
  isTwoSidedIdeal_smallestIdeal.mul_right hx s

/-- `Semigroup.smallestIdeal S` is an ideal (`Semigroup.IsNonemptyIdeal`) if and only if it is
nonempty. -/
theorem isNonemptyIdeal_smallestIdeal_iff :
    IsNonemptyIdeal S (smallestIdeal S) ↔ (smallestIdeal S).Nonempty :=
  ⟨IsNonemptyIdeal.nonempty, fun hne ↦ ⟨hne, isTwoSidedIdeal_smallestIdeal⟩⟩

/-- Any minimal ideal $I$ of $S$ (having no proper ideal subsets) equals
`Semigroup.smallestIdeal S`. -/
theorem smallestIdeal_eq_of_minimal_isNonemptyIdeal {I : Set S} (hI : IsNonemptyIdeal S I)
    (hmin : ∀ J : Set S, IsNonemptyIdeal S J → J ⊆ I → J = I) : smallestIdeal S = I :=
  smallestIdeal_eq_of_isNonemptyIdeal_of_forall_subset hI fun J hJ ↦
    (hmin (I ∩ J) (hI.inter hJ) Set.inter_subset_left) ▸ Set.inter_subset_right

/-- A nonempty semigroup $S$ is simple (`Semigroup.IsSimple S`) if and only if
`Semigroup.smallestIdeal S = Set.univ`. -/
theorem smallestIdeal_eq_univ_iff_isSimple [Nonempty S] :
    smallestIdeal S = Set.univ ↔ IsSimple S := by
  rw [isSimple_iff_forall_isTwoSidedIdeal_eq_univ]
  refine ⟨fun h I hI hIne ↦ Set.eq_univ_of_univ_subset (h ▸ smallestIdeal_subset_of_isNonemptyIdeal
    ⟨hIne, hI⟩), fun h ↦ ?_⟩
  exact smallestIdeal_eq_of_isNonemptyIdeal_of_forall_subset isNonemptyIdeal_univ fun J hJ ↦
    (h J hJ.isTwoSidedIdeal hJ.nonempty).symm.subset

end SmallestIdeal

/-! ### 2. Minimal Left Ideals and Smallest Ideal -/

section MinimalLeftIdealsAlgebra

variable {S : Type*} [Semigroup S]

/-- Every minimal left ideal $L$ of a semigroup $S$ is contained in
`Semigroup.smallestIdeal S`. -/
theorem isMinimalLeftIdeal_subset_smallestIdeal {L : Set S} (hL : IsMinimalLeftIdeal S L) :
    L ⊆ smallestIdeal S :=
  Set.subset_sInter fun _ hI ↦ hL.subset_of_isTwoSidedIdeal hI.isTwoSidedIdeal hI.nonempty

/-- If $L$ and $L'$ are minimal left ideals of $S$ and $y \in L'$, then `(· * y) '' L = L'`. -/
theorem IsMinimalLeftIdeal.mul_right_eq_of_mem {L L' : Set S} (hL : IsMinimalLeftIdeal S L)
    (hL' : IsMinimalLeftIdeal S L') {y : S} (hy : y ∈ L') : (· * y) '' L = L' :=
  hL'.eq_of_subset (by rintro _ ⟨x, _, rfl⟩; exact hL'.mul_mem x hy)
    (hL.image_mul_right y).isLeftIdeal

end MinimalLeftIdealsAlgebra

/-! ### 3. Smallest Ideal of a Compact Hausdorff Right-Topological Semigroup -/

section CompactHausdorffRTS

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [IsRightTopologicalSemigroup S]

/-- In a nonempty compact Hausdorff right-topological semigroup $S$, `Semigroup.smallestIdeal S`
coincides with `Semigroup.minimalIdeal S`. -/
theorem smallestIdeal_eq_minimalIdeal [Nonempty S] : smallestIdeal S = minimalIdeal S :=
  smallestIdeal_eq_of_isNonemptyIdeal_of_forall_subset
    ⟨minimalIdeal_nonempty, isTwoSidedIdeal_minimalIdeal⟩
    fun _ hI ↦ minimalIdeal_subset_of_isTwoSidedIdeal hI.isTwoSidedIdeal hI.nonempty

/-- In a nonempty compact Hausdorff right-topological semigroup $S$, `Semigroup.smallestIdeal S`
coincides with the union of all minimal left ideals of $S$. -/
theorem smallestIdeal_eq_sUnion_isMinimalLeftIdeal [Nonempty S] :
    smallestIdeal S = ⋃₀ {L : Set S | IsMinimalLeftIdeal S L} :=
  smallestIdeal_eq_minimalIdeal.trans (minimalIdeal_def S)

/-- In a nonempty compact Hausdorff right-topological semigroup $S$, `Semigroup.smallestIdeal S`
is an ideal (`Semigroup.IsNonemptyIdeal`). -/
theorem isNonemptyIdeal_smallestIdeal [Nonempty S] : IsNonemptyIdeal S (smallestIdeal S) :=
  smallestIdeal_eq_minimalIdeal (S := S) ▸
    ⟨minimalIdeal_nonempty (S := S), isTwoSidedIdeal_minimalIdeal⟩

/-- In a nonempty compact Hausdorff right-topological semigroup $S$, `Semigroup.smallestIdeal S`
is nonempty. -/
theorem smallestIdeal_nonempty [Nonempty S] : (smallestIdeal S).Nonempty :=
  isNonemptyIdeal_smallestIdeal.nonempty

/-- In a compact Hausdorff right-topological semigroup $S$, an element $x \in S$ belongs to
`Semigroup.smallestIdeal S` if and only if $x$ belongs to some minimal left ideal of $S$. -/
theorem mem_smallestIdeal_iff_exists_isMinimalLeftIdeal {x : S} :
    x ∈ smallestIdeal S ↔ ∃ L : Set S, IsMinimalLeftIdeal S L ∧ x ∈ L := by
  have _ : Nonempty S := ⟨x⟩
  rw [smallestIdeal_eq_minimalIdeal, mem_minimalIdeal_iff]

/-- For any minimal left ideal $L$ of a compact Hausdorff right-topological semigroup $S$,
`Semigroup.smallestIdeal S` equals the union of all right translates `(· * s) '' L`. -/
theorem smallestIdeal_eq_iUnion_mul_right {L : Set S} (hL : IsMinimalLeftIdeal S L) :
    smallestIdeal S = ⋃ s : S, (· * s) '' L := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.iUnion_subset fun s ↦
    isMinimalLeftIdeal_subset_smallestIdeal (hL.image_mul_right s))
  obtain ⟨L', hL', hyL'⟩ := mem_smallestIdeal_iff_exists_isMinimalLeftIdeal.mp hy
  rw [← hL.mul_right_eq_of_mem hL' hyL'] at hyL'
  exact Set.mem_iUnion.mpr ⟨y, hyL'⟩

/-- If $x$ belongs to `Semigroup.smallestIdeal S` in a compact Hausdorff right-topological
semigroup $S$, then its principal left ideal `Semigroup.principalLeftIdeal x` is a minimal left
ideal. -/
theorem isMinimalLeftIdeal_principalLeftIdeal_of_mem_smallestIdeal {x : S}
    (hx : x ∈ smallestIdeal S) : IsMinimalLeftIdeal S (principalLeftIdeal x) := by
  obtain ⟨L, hL, hxL⟩ := mem_smallestIdeal_iff_exists_isMinimalLeftIdeal.mp hx
  rwa [principalLeftIdeal_eq_of_isMinimalLeftIdeal hL hxL]

/-- If $x$ belongs to `Semigroup.smallestIdeal S` in a compact Hausdorff right-topological
semigroup $S$, then $x$ belongs to `Semigroup.principalLeftIdeal x`. -/
theorem mem_principalLeftIdeal_of_mem_smallestIdeal {x : S} (hx : x ∈ smallestIdeal S) :
    x ∈ principalLeftIdeal x := by
  obtain ⟨L, hL, hxL⟩ := mem_smallestIdeal_iff_exists_isMinimalLeftIdeal.mp hx
  rwa [principalLeftIdeal_eq_of_isMinimalLeftIdeal hL hxL]

/-- Every nonempty compact Hausdorff right-topological semigroup $S$ contains an idempotent
element in `Semigroup.smallestIdeal S`. -/
theorem exists_isIdempotentElem_mem_smallestIdeal [Nonempty S] :
    ∃ e ∈ smallestIdeal S, IsIdempotentElem e := by
  obtain ⟨e, he⟩ := exists_isMinimalIdempotentElem (S := S)
  obtain ⟨heK, he_idem⟩ := isMinimalIdempotentElem_iff_mem_minimalIdeal.mp he
  exact ⟨e, (smallestIdeal_eq_minimalIdeal (S := S)).symm ▸ heK, he_idem⟩

/-- Every minimal idempotent of a compact Hausdorff right-topological semigroup $S$ belongs to
`Semigroup.smallestIdeal S`. -/
theorem IsMinimalIdempotentElem.mem_smallestIdeal {e : S} (he : IsMinimalIdempotentElem e) :
    e ∈ smallestIdeal S := by
  have _ : Nonempty S := ⟨e⟩
  exact (smallestIdeal_eq_minimalIdeal (S := S)).symm ▸
    (isMinimalIdempotentElem_iff_mem_minimalIdeal.mp he).1

/-- Every idempotent belonging to `Semigroup.smallestIdeal S` in a compact Hausdorff
right-topological semigroup $S$ is a minimal idempotent. -/
theorem isMinimalIdempotentElem_of_isIdempotentElem_of_mem_smallestIdeal {e : S}
    (he : IsIdempotentElem e) (heK : e ∈ smallestIdeal S) : IsMinimalIdempotentElem e := by
  have _ : Nonempty S := ⟨e⟩
  exact isMinimalIdempotentElem_iff_mem_minimalIdeal.mpr
    ⟨smallestIdeal_eq_minimalIdeal (S := S) ▸ heK, he⟩

/-- In a compact Hausdorff right-topological semigroup $S$, an element $e \in S$ is a minimal
idempotent if and only if $e$ is idempotent and belongs to `Semigroup.smallestIdeal S`. -/
theorem isMinimalIdempotentElem_iff_isIdempotentElem_and_mem_smallestIdeal {e : S} :
    IsMinimalIdempotentElem e ↔ IsIdempotentElem e ∧ e ∈ smallestIdeal S :=
  ⟨fun h ↦ ⟨h.isIdempotentElem, h.mem_smallestIdeal⟩,
   fun ⟨h1, h2⟩ ↦ isMinimalIdempotentElem_of_isIdempotentElem_of_mem_smallestIdeal h1 h2⟩

/-- In a compact Hausdorff right-topological semigroup $S$, every element `x ∈ smallestIdeal S`
admits a minimal idempotent `e ∈ smallestIdeal S` acting as a two-sided identity on `x`
(`e * x = x` and `x * e = x`). -/
theorem exists_isMinimalIdempotentElem_mul_eq_self {x : S} (hx : x ∈ smallestIdeal S) :
    ∃ e ∈ smallestIdeal S, IsMinimalIdempotentElem e ∧ e * x = x ∧ x * e = x := by
  obtain ⟨L, hL, hxL⟩ := mem_smallestIdeal_iff_exists_isMinimalLeftIdeal.mp hx
  obtain ⟨e, heL, he_idem, hex⟩ :=
    exists_isIdempotentElem_and_mul_eq_self_of_mem_isMinimalLeftIdeal hL hxL
  have heK : e ∈ smallestIdeal S := isMinimalLeftIdeal_subset_smallestIdeal hL heL
  exact ⟨e, heK, isMinimalIdempotentElem_of_isIdempotentElem_of_mem_smallestIdeal he_idem heK,
    hex, mul_eq_self_of_mem_isMinimalLeftIdeal_of_isIdempotentElem hL hxL heL he_idem⟩

end CompactHausdorffRTS

/-! ### 4. Closure of the Smallest Ideal -/

section ClosureSmallestIdeal

/-- In a right-topological semigroup $S$, the topological closure of any two-sided ideal $I$ is
closed under right multiplication by arbitrary elements of $S$. -/
theorem IsTwoSidedIdeal.mul_mem_closure_right {S : Type*} [Semigroup S] [TopologicalSpace S]
    [IsRightTopologicalSemigroup S] {I : Set S} (hI : IsTwoSidedIdeal I) {p : S}
    (hp : p ∈ closure I) (q : S) : p * q ∈ closure I := by
  have himg : p * q ∈ closure ((· * q) '' I) :=
    image_closure_subset_closure_image (IsRightTopologicalSemigroup.continuous_mul_right q)
      (Set.mem_image_of_mem (· * q) hp)
  exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hI.mul_right hx q) himg

/-- In a right-topological semigroup $S$, $\overline{K(S)}$ is closed under right multiplication
by arbitrary elements of $S$: $p \in \overline{K(S)} \implies p \cdot q \in \overline{K(S)}$ for
all $q \in S$. -/
theorem mul_mem_closure_smallestIdeal_right {S : Type*} [Semigroup S] [TopologicalSpace S]
    [IsRightTopologicalSemigroup S] {p : S} (hp : p ∈ closure (smallestIdeal S)) (q : S) :
    p * q ∈ closure (smallestIdeal S) :=
  isTwoSidedIdeal_smallestIdeal.mul_mem_closure_right hp q

/-- The closure $\overline{K(S)}$ of `Semigroup.smallestIdeal S` in a right-topological
semigroup $S$, bundled as a `Subsemigroup S`. -/
@[expose] def closureSmallestIdealSubsemigroup (S : Type*) [Semigroup S] [TopologicalSpace S]
    [IsRightTopologicalSemigroup S] : Subsemigroup S where
  carrier := closure (smallestIdeal S)
  mul_mem' {_ q} hp _ := mul_mem_closure_smallestIdeal_right hp q

/-- Underlying carrier set of `Semigroup.closureSmallestIdealSubsemigroup`. -/
@[simp, grind =]
theorem coe_closureSmallestIdealSubsemigroup (S : Type*) [Semigroup S] [TopologicalSpace S]
    [IsRightTopologicalSemigroup S] :
    (closureSmallestIdealSubsemigroup S : Set S) = closure (smallestIdeal S) := rfl

/-- Membership in `Semigroup.closureSmallestIdealSubsemigroup S`. -/
@[simp, grind =]
theorem mem_closureSmallestIdealSubsemigroup_iff {S : Type*} [Semigroup S] [TopologicalSpace S]
    [IsRightTopologicalSemigroup S] {p : S} :
    p ∈ closureSmallestIdealSubsemigroup S ↔ p ∈ closure (smallestIdeal S) := Iff.rfl

/-- In a right-topological semigroup $S$, $\overline{K(S)}$ is closed under multiplication. -/
theorem mul_mem_closure_smallestIdeal {S : Type*} [Semigroup S] [TopologicalSpace S]
    [IsRightTopologicalSemigroup S] {p q : S} (hp : p ∈ closure (smallestIdeal S))
    (hq : q ∈ closure (smallestIdeal S)) : p * q ∈ closure (smallestIdeal S) :=
  (closureSmallestIdealSubsemigroup S).mul_mem hp hq

/-- In a compact semigroup $S$, the closure $\overline{K(S)}$ is compact. -/
theorem isCompact_closure_smallestIdeal {S : Type*} [Semigroup S] [TopologicalSpace S]
    [CompactSpace S] : IsCompact (closure (smallestIdeal S)) :=
  isClosed_closure.isCompact

/-- In a nonempty compact Hausdorff right-topological semigroup $S$, $\overline{K(S)}$ is
nonempty. -/
theorem closure_smallestIdeal_nonempty {S : Type*} [Semigroup S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsRightTopologicalSemigroup S] [Nonempty S] :
    (closure (smallestIdeal S)).Nonempty :=
  smallestIdeal_nonempty.closure

/-- Every nonempty compact Hausdorff right-topological semigroup $S$ contains an idempotent in
$\overline{K(S)}$. -/
theorem exists_isIdempotentElem_mem_closure_smallestIdeal {S : Type*} [Semigroup S]
    [TopologicalSpace S] [CompactSpace S] [T2Space S] [IsRightTopologicalSemigroup S]
    [Nonempty S] : ∃ e ∈ closure (smallestIdeal S), IsIdempotentElem e := by
  obtain ⟨e, he, hidem⟩ := exists_isIdempotentElem_mem_smallestIdeal (S := S)
  exact ⟨e, subset_closure he, hidem⟩

end ClosureSmallestIdeal

/-! ### 5. Concrete `[Nontrivial]` Separation Witnesses -/

section Witnesses

/-- In a nonempty right-zero semigroup `RightZeroSemigroup α`, the only ideal is `Set.univ`. -/
theorem isNonemptyIdeal_iff_eq_univ_rightZeroSemigroup {α : Type*} [Nonempty α]
    {I : Set (RightZeroSemigroup α)} :
    IsNonemptyIdeal (RightZeroSemigroup α) I ↔ I = Set.univ := by
  refine ⟨fun hI ↦ Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun h ↦ h ▸ isNonemptyIdeal_univ⟩
  obtain ⟨a, ha⟩ := hI.nonempty
  simpa only [RightZeroSemigroup.mul_eq] using hI.mul_right ha x

/-- In a nonempty right-zero semigroup `RightZeroSemigroup α`, the smallest ideal is
`Set.univ`. -/
theorem smallestIdeal_rightZeroSemigroup {α : Type*} [Nonempty α] :
    smallestIdeal (RightZeroSemigroup α) = Set.univ :=
  smallestIdeal_eq_of_isNonemptyIdeal_of_forall_subset isNonemptyIdeal_univ fun _ hI ↦
    (isNonemptyIdeal_iff_eq_univ_rightZeroSemigroup.mp hI).symm.subset

/-- `[Nontrivial]` separation witnesses for `Semigroup.IsNonemptyIdeal` and
`Semigroup.smallestIdeal`:
1. On `RightZeroSemigroup (Fin 2)`, `smallestIdeal = Set.univ`, `{⟨0⟩}` is not an ideal, and two
   distinct idempotents `⟨0⟩ ≠ ⟨1⟩` lie in `smallestIdeal`.
2. There exists a nontrivial compact Hausdorff right-topological semigroup (witnessed by
   `Option (ZMod 2)` with zero-extended addition and the discrete topology) having a proper ideal
   `I ≠ Set.univ` equal to `smallestIdeal`, an idempotent `e ∈ smallestIdeal`, and an idempotent
   `x ∉ smallestIdeal`. -/
theorem exists_nontrivial_smallestIdeal_witnesses :
    (smallestIdeal (RightZeroSemigroup (Fin 2)) = Set.univ ∧
        (⟨0⟩ : RightZeroSemigroup (Fin 2)) ≠ ⟨1⟩ ∧
        IsIdempotentElem (⟨0⟩ : RightZeroSemigroup (Fin 2)) ∧
        IsIdempotentElem (⟨1⟩ : RightZeroSemigroup (Fin 2)) ∧
        (⟨0⟩ : RightZeroSemigroup (Fin 2)) ∈ smallestIdeal (RightZeroSemigroup (Fin 2)) ∧
        (⟨1⟩ : RightZeroSemigroup (Fin 2)) ∈ smallestIdeal (RightZeroSemigroup (Fin 2)) ∧
        ¬ IsNonemptyIdeal (RightZeroSemigroup (Fin 2))
            ({⟨0⟩} : Set (RightZeroSemigroup (Fin 2)))) ∧
      (∃ (S : Type) (_ : Semigroup S) (_ : TopologicalSpace S) (_ : CompactSpace S)
          (_ : T2Space S) (_ : IsRightTopologicalSemigroup S) (_ : Nontrivial S) (I : Set S)
          (e x : S),
          IsNonemptyIdeal S I ∧ I ≠ Set.univ ∧ smallestIdeal S = I ∧ smallestIdeal S ≠ Set.univ ∧
            e ∈ smallestIdeal S ∧ IsIdempotentElem e ∧
            IsIdempotentElem x ∧ x ∉ smallestIdeal S) := by
  have hrz_univ : smallestIdeal (RightZeroSemigroup (Fin 2)) = Set.univ :=
    smallestIdeal_rightZeroSemigroup
  have h01 : (⟨0⟩ : RightZeroSemigroup (Fin 2)) ≠ ⟨1⟩ :=
    fun h ↦ absurd (congrArg RightZeroSemigroup.val h) (by decide)
  have hrz_not : ¬ IsNonemptyIdeal (RightZeroSemigroup (Fin 2)) ({⟨0⟩} : Set _) := fun h ↦ by
    have heq := isNonemptyIdeal_iff_eq_univ_rightZeroSemigroup.mp h
    have h1 : (⟨1⟩ : RightZeroSemigroup (Fin 2)) ∈ ({⟨0⟩} : Set _) := heq ▸ Set.mem_univ _
    exact h01 (Set.mem_singleton_iff.mp h1).symm
  let _ : Semigroup (Option (ZMod 2)) :=
    { mul := fun x y ↦ match x, y with
        | some a, some b => some (a + b)
        | _, _ => none
      mul_assoc := fun x y z ↦ by
        cases x <;> cases y <;> cases z <;> first | rfl | exact congrArg some (add_assoc _ _ _) }
  let _ : TopologicalSpace (Option (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Option (ZMod 2)) := ⟨rfl⟩
  have _ : CompactSpace (Option (ZMod 2)) := Finite.compactSpace
  have _ : IsRightTopologicalSemigroup (Option (ZMod 2)) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have hnone_mul : ∀ x : Option (ZMod 2), none * x = none := fun _ ↦ rfl
  have hmul_none : ∀ x : Option (ZMod 2), x * none = none := fun x ↦ by cases x <;> rfl
  have hI_none : IsNonemptyIdeal (Option (ZMod 2)) ({none} : Set (Option (ZMod 2))) := by
    refine ⟨Set.singleton_nonempty none, fun s _ hx ↦ ?_, fun _ s hx ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hx, hmul_none s]
      exact Set.mem_singleton none
    · rw [Set.mem_singleton_iff.mp hx, hnone_mul s]
      exact Set.mem_singleton none
  have hI_ne : ({none} : Set (Option (ZMod 2))) ≠ Set.univ := fun heq ↦ by
    have hmem : some (0 : ZMod 2) ∈ ({none} : Set (Option (ZMod 2))) := heq ▸ Set.mem_univ _
    exact Option.some_ne_none 0 (Set.mem_singleton_iff.mp hmem)
  have hK_eq : smallestIdeal (Option (ZMod 2)) = {none} := by
    refine smallestIdeal_eq_of_isNonemptyIdeal_of_forall_subset hI_none fun J hJ ↦ ?_
    obtain ⟨x, hxJ⟩ := hJ.nonempty
    exact Set.singleton_subset_iff.mpr (hnone_mul x ▸ hJ.mul_left none hxJ)
  refine ⟨⟨hrz_univ, h01, rfl, rfl, hrz_univ ▸ Set.mem_univ _, hrz_univ ▸ Set.mem_univ _, hrz_not⟩,
    Option (ZMod 2), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, {none}, none, some (0 : ZMod 2), hI_none, hI_ne, hK_eq, hK_eq ▸ hI_ne,
    hK_eq ▸ Set.mem_singleton none, rfl, congrArg some (zero_add (0 : ZMod 2)),
    fun h ↦ Option.some_ne_none 0 (Set.mem_singleton_iff.mp (hK_eq ▸ h))⟩

end Witnesses

end Semigroup

end
