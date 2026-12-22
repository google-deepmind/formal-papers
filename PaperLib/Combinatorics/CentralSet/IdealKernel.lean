module

public import PaperLib.Topology.Algebra.CompactRightTopological

import Mathlib.Topology.Algebra.Semigroup

/-!
# Right Ideals, Two-Sided Ideals, Maximal Subgroups, and the Minimal Kernel

This module develops the ideal--kernel structure theory for semigroups and compact Hausdorff right
topological semigroups (along with additive transport), complementing
`PaperLib.Topology.Algebra.CompactRightTopological`:

1. Right ideals, principal right ideals `x * S`, minimal right ideals (`Semigroup.IsRightIdeal`,
   `Semigroup.principalRightIdeal`, `Semigroup.IsMinimalRightIdeal`, with `@[to_additive]`),
   nonempty two-sided ideals `Semigroup.IsIdeal` (with `Semigroup.IsIdeal.mul_subset_inter` and
   `Semigroup.IsIdeal.inter`), and minimal two-sided ideals `Semigroup.IsMinimalIdeal`.
2. Additive two-sided ideals (`AddSemigroup.IsTwoSidedIdeal`) and minimal additive idempotents
   (`AddSemigroup.IsMinimalIdempotentElem`), with `Multiplicative` transport.
3. Ideal--kernel structure theory: right translates `(· * s) '' L`, minimality of
   `principalRightIdeal e`, `Group` structures on `principalRightIdeal e ∩ L` and `R ∩ L`,
   `MulEquiv` isomorphisms `R₁ ∩ L₁ ≃* R₂ ∩ L₂`, the minimal kernel
   `K(S) = ⋃₀ {L | IsMinimalLeftIdeal S L}` (`Semigroup.minimalIdeal`, `AddSemigroup.minimalIdeal`),
   minimal idempotents `Semigroup.minimalIdempotents`, and the Hindman--Strauss minimal ideal
   theorems (`Semigroup.isIdeal_minimalIdeal_of_exists_isMinimalLeftIdeal`,
   `Semigroup.isMinimalIdeal_minimalIdeal_of_exists_isMinimalLeftIdeal`,
   `Semigroup.IsMinimalIdeal.eq_minimalIdeal_of_exists_isMinimalLeftIdeal`,
   `Semigroup.isMinimalIdeal_minimalIdeal`, `Semigroup.isMinimalIdempotentElem_of_mem_minimalIdeal`,
   `Semigroup.exists_isMinimalLeftIdeal_of_isRightTopologicalSemigroup`,
   `Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdempotents`,
   `Semigroup.exists_mem_minimalIdempotents`).
4. `[Nontrivial]` witnesses on `RightZeroSemigroup (Fin 2)`, `ZMod 2`, and `ℤ`
   (`Semigroup.exists_nontrivial_idealKernel_witnesses`,
   `Semigroup.exists_nontrivial_minimalIdeal_witnesses`).

## Main declarations

- `Semigroup.IsRightIdeal`, `Semigroup.principalRightIdeal`, `Semigroup.IsMinimalRightIdeal`
  (with `@[to_additive]` counterparts and `.eq_or_disjoint`).
- `Semigroup.IsIdeal`, `Semigroup.isIdeal_def`, `Semigroup.isIdeal_iff`,
  `Semigroup.IsIdeal.isLeftIdeal`, `Semigroup.IsIdeal.isRightIdeal`, `Semigroup.IsIdeal.nonempty`,
  `Semigroup.IsIdeal.mul_left`, `Semigroup.IsIdeal.mul_right`, `Semigroup.isIdeal_univ`,
  `Semigroup.IsIdeal.mul_subset_inter`, `Semigroup.IsIdeal.inter`.
- `Semigroup.IsMinimalIdeal`, `Semigroup.isMinimalIdeal_def`, `Semigroup.isMinimalIdeal_iff`,
  `Semigroup.IsMinimalIdeal.isIdeal`, `Semigroup.IsMinimalIdeal.nonempty`,
  `Semigroup.IsMinimalIdeal.mul_left`, `Semigroup.IsMinimalIdeal.mul_right`,
  `Semigroup.IsMinimalIdeal.eq_of_subset`, `Semigroup.IsMinimalIdeal.subset_of_isIdeal`,
  `Semigroup.IsMinimalIdeal.eq_of_isMinimalIdeal`, `Semigroup.IsMinimalLeftIdeal.subset_of_isIdeal`.
- `AddSemigroup.IsTwoSidedIdeal`, `AddSemigroup.isTwoSidedIdeal_multiplicative_iff`,
  `AddSemigroup.IsMinimalIdempotentElem`,
  `AddSemigroup.isMinimalIdempotentElem_multiplicative_iff`,
  `AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative`.
- `Semigroup.minimalIdeal`, `AddSemigroup.minimalIdeal`,
  `Semigroup.minimalIdempotents`, `Semigroup.minimalIdempotents_def`,
  `Semigroup.mem_minimalIdempotents_iff`, `Semigroup.IsMinimalLeftIdeal.image_mul_right`,
  `Semigroup.isIdeal_minimalIdeal_of_exists_isMinimalLeftIdeal`,
  `Semigroup.isMinimalIdeal_minimalIdeal_of_exists_isMinimalLeftIdeal`,
  `Semigroup.IsMinimalIdeal.eq_minimalIdeal_of_exists_isMinimalLeftIdeal`,
  `Semigroup.isMinimalIdempotentElem_of_mem_minimalIdeal`,
  `Semigroup.IsMinimalLeftIdeal.exists_left_inv_inter_principalRightIdeal`,
  `Semigroup.IsMinimalLeftIdeal.interPrincipalRightIdealGroup`,
  `Semigroup.IsMinimalLeftIdeal.isMinimalRightIdeal_principalRightIdeal`,
  `Semigroup.exists_isMinimalLeftIdeal_subset`,
  `Semigroup.exists_isMinimalLeftIdeal_of_isRightTopologicalSemigroup`,
  `Semigroup.exists_isMinimalRightIdeal_subset`,
  `Semigroup.exists_isIdempotentElem_mem_of_isMinimalRightIdeal`,
  `Semigroup.isMinimalRightIdeal_iff_exists_principalRightIdeal`,
  `Semigroup.IsMinimalRightIdeal.inter_isMinimalLeftIdeal_nonempty`,
  `Semigroup.IsMinimalRightIdeal.interMinimalLeftIdealGroup`,
  `Semigroup.IsMinimalRightIdeal.interMinimalLeftIdealMulEquiv`,
  `Semigroup.isTwoSidedIdeal_minimalIdeal`, `Semigroup.minimalIdeal_nonempty`,
  `Semigroup.minimalIdeal_subset_of_isTwoSidedIdeal`,
  `Semigroup.minimalIdeal_eq_sUnion_isMinimalRightIdeal`,
  `Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal`,
  `Semigroup.isMinimalIdeal_minimalIdeal`,
  `Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdempotents`,
  `Semigroup.exists_mem_minimalIdempotents`.
- `Semigroup.exists_nontrivial_idealKernel_witnesses`,
  `Semigroup.isMinimalLeftIdeal_singleton_rightZero`,
  `Semigroup.not_isRightIdeal_singleton_rightZero`, `Semigroup.minimalIdeal_rightZero`,
  `Semigroup.minimalIdempotents_rightZero`, `Semigroup.isMinimalIdeal_singleton_zero_int`,
  `Semigroup.minimalIdeal_int`, `Semigroup.zero_mem_minimalIdempotents_int`,
  `Semigroup.one_notMem_minimalIdeal_int`, `Semigroup.exists_nontrivial_minimalIdeal_witnesses`.

## References

* Sayan Goswami, *An infinitary Zero sum theorem*, arXiv:2202.01070 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Pointwise

/-! ### 1. Right Ideals, Principal Right Ideals, and Minimal Right Ideals -/

namespace Semigroup

section RightIdeals

variable {S : Type*}

variable (S) in
/-- A subset $R \subseteq S$ is a *right ideal* if $R \neq \emptyset$ and $p \cdot s \in R$ for
all $p \in R, s \in S$. -/
@[expose, to_additive /-- A subset $R \subseteq S$ is an *additive right ideal* if
$R \neq \emptyset$ and $p + s \in R$ for all $p \in R, s \in S$. -/]
def IsRightIdeal [Mul S] (R : Set S) : Prop := R.Nonempty ∧ ∀ p ∈ R, ∀ s : S, p * s ∈ R

variable (S) in
@[to_additive]
theorem isRightIdeal_def [Mul S] (R : Set S) :
    IsRightIdeal S R = (R.Nonempty ∧ ∀ p ∈ R, ∀ s : S, p * s ∈ R) := rfl

@[to_additive (attr := grind =)]
theorem isRightIdeal_iff [Mul S] {R : Set S} :
    IsRightIdeal S R ↔ R.Nonempty ∧ ∀ p ∈ R, ∀ s : S, p * s ∈ R := Iff.rfl

@[to_additive]
theorem IsRightIdeal.nonempty [Mul S] {R : Set S} (hR : IsRightIdeal S R) : R.Nonempty := hR.1

@[to_additive]
theorem IsRightIdeal.mul_mem [Mul S] {R : Set S} (hR : IsRightIdeal S R) {p : S} (hp : p ∈ R)
    (s : S) : p * s ∈ R := hR.2 p hp s

/-- The ambient carrier `Set.univ` is a right ideal whenever $S$ is nonempty. -/
@[to_additive /-- `Set.univ` is an additive right ideal whenever $S$ is nonempty. -/]
theorem isRightIdeal_univ [Mul S] [Nonempty S] : IsRightIdeal S Set.univ :=
  ⟨Set.univ_nonempty, fun _ _ _ ↦ Set.mem_univ _⟩

/-- Every right ideal and every left ideal have nonempty intersection. -/
@[to_additive /-- Every additive right ideal and additive left ideal have nonempty intersection. -/]
theorem IsRightIdeal.inter_isLeftIdeal_nonempty [Mul S] {R L : Set S} (hR : IsRightIdeal S R)
    (hL : IsLeftIdeal S L) : (R ∩ L).Nonempty :=
  let ⟨r, hr⟩ := hR.nonempty; let ⟨l, hl⟩ := hL.nonempty
  ⟨r * l, hR.mul_mem hr l, hL.mul_mem r hl⟩

/-- The *principal right ideal* $x \cdot S = \{x \cdot s \mid s \in S\}$ generated by $x : S$. -/
@[expose, to_additive /-- The *principal additive right ideal* $x + S$ generated by $x : S$. -/]
def principalRightIdeal [Mul S] (x : S) : Set S := Set.range (x * ·)

@[to_additive]
theorem principalRightIdeal_def [Mul S] (x : S) : principalRightIdeal x = Set.range (x * ·) := rfl

@[to_additive (attr := simp, grind =)]
theorem mem_principalRightIdeal_iff [Mul S] {x y : S} :
    y ∈ principalRightIdeal x ↔ ∃ s : S, x * s = y := Iff.rfl

/-- An idempotent `e` belongs to its own principal right ideal `e * S`. -/
theorem mem_principalRightIdeal_self [Mul S] {e : S} (he : IsIdempotentElem e) :
    e ∈ principalRightIdeal e := ⟨e, he.eq⟩

/-- Every element `y ∈ e * S` with `e` idempotent satisfies `e * y = y`. -/
theorem mul_eq_self_of_mem_principalRightIdeal [Semigroup S] {e y : S} (he : IsIdempotentElem e)
    (hy : y ∈ principalRightIdeal e) : e * y = y := by
  rcases mem_principalRightIdeal_iff.mp hy with ⟨s, rfl⟩; rw [← mul_assoc, he.eq]

/-- In a nonempty semigroup `S`, every principal right ideal `x * S` is a right ideal. -/
@[to_additive /-- In a nonempty additive semigroup, every `x + S` is an additive right ideal. -/]
theorem isRightIdeal_principalRightIdeal [Nonempty S] [Semigroup S] (x : S) :
    IsRightIdeal S (principalRightIdeal x) :=
  ⟨⟨x * Classical.arbitrary S, Classical.arbitrary S, rfl⟩,
    fun _ ⟨t, ht⟩ s ↦ ⟨t * s, (mul_assoc x t s).symm.trans (congrArg (· * s) ht)⟩⟩

variable (S) in
/-- A subset $R \subseteq S$ is a *minimal right ideal* of $S$ if $R$ is a right ideal and every
right ideal $J \subseteq R$ equals $R$. -/
@[expose, to_additive /-- A subset $R \subseteq S$ is a *minimal additive right ideal* of $S$ if
$R$ is an additive right ideal and every additive right ideal $J \subseteq R$ equals $R$. -/]
def IsMinimalRightIdeal [Mul S] (R : Set S) : Prop :=
  IsRightIdeal S R ∧ ∀ ⦃J : Set S⦄, J ⊆ R → IsRightIdeal S J → J = R

variable (S) in
@[to_additive]
theorem isMinimalRightIdeal_def [Mul S] (R : Set S) :
    IsMinimalRightIdeal S R =
      (IsRightIdeal S R ∧ ∀ ⦃J : Set S⦄, J ⊆ R → IsRightIdeal S J → J = R) := rfl

@[to_additive (attr := grind =)]
theorem isMinimalRightIdeal_iff [Mul S] {R : Set S} :
    IsMinimalRightIdeal S R ↔
      IsRightIdeal S R ∧ ∀ ⦃J : Set S⦄, J ⊆ R → IsRightIdeal S J → J = R := Iff.rfl

@[to_additive]
theorem IsMinimalRightIdeal.isRightIdeal [Mul S] {R : Set S} (hR : IsMinimalRightIdeal S R) :
    IsRightIdeal S R := hR.1

@[to_additive]
theorem IsMinimalRightIdeal.nonempty [Mul S] {R : Set S} (hR : IsMinimalRightIdeal S R) :
    R.Nonempty := hR.1.nonempty

@[to_additive]
theorem IsMinimalRightIdeal.mul_mem [Mul S] {R : Set S} (hR : IsMinimalRightIdeal S R) {p : S}
    (hp : p ∈ R) (s : S) : p * s ∈ R := hR.1.mul_mem hp s

@[to_additive]
theorem IsMinimalRightIdeal.eq_of_subset [Mul S] {R J : Set S} (hR : IsMinimalRightIdeal S R)
    (hJR : J ⊆ R) (hJ : IsRightIdeal S J) : J = R := hR.2 hJR hJ

/-- Two minimal right ideals $R_1, R_2 \subseteq S$ are either equal or disjoint. -/
@[to_additive /-- Two minimal additive right ideals are either equal or disjoint. -/]
theorem IsMinimalRightIdeal.eq_or_disjoint [Mul S] {R₁ R₂ : Set S}
    (hR₁ : IsMinimalRightIdeal S R₁) (hR₂ : IsMinimalRightIdeal S R₂) :
    R₁ = R₂ ∨ Disjoint R₁ R₂ := by
  by_cases hdisj : Disjoint R₁ R₂
  · exact Or.inr hdisj
  · rw [Set.not_disjoint_iff_nonempty_inter] at hdisj
    have hinter : IsRightIdeal S (R₁ ∩ R₂) :=
      ⟨hdisj, fun _ hp s ↦ ⟨hR₁.mul_mem hp.1 s, hR₂.mul_mem hp.2 s⟩⟩
    exact Or.inl <|
      (hR₁.eq_of_subset Set.inter_subset_left hinter).symm.trans
        (hR₂.eq_of_subset Set.inter_subset_right hinter)

/-- Every nonempty two-sided ideal is a left ideal. -/
theorem IsTwoSidedIdeal.isLeftIdeal [Semigroup S] {I : Set S} (hI : IsTwoSidedIdeal I)
    (hne : I.Nonempty) : IsLeftIdeal S I := ⟨hne, hI.mul_left⟩

/-- Every nonempty two-sided ideal is a right ideal. -/
theorem IsTwoSidedIdeal.isRightIdeal [Semigroup S] {I : Set S} (hI : IsTwoSidedIdeal I)
    (hne : I.Nonempty) : IsRightIdeal S I := ⟨hne, fun _ hp s ↦ hI.mul_right hp s⟩

/-- A nonempty subset of a semigroup is two-sided iff it is both a left and a right ideal. -/
theorem isTwoSidedIdeal_iff_isLeftIdeal_and_isRightIdeal [Semigroup S] {I : Set S}
    (hne : I.Nonempty) : IsTwoSidedIdeal I ↔ IsLeftIdeal S I ∧ IsRightIdeal S I :=
  ⟨fun h ↦ ⟨h.isLeftIdeal hne, h.isRightIdeal hne⟩,
    fun ⟨hL, hR⟩ ↦ isTwoSidedIdeal_iff.mpr ⟨hL.mul_mem, fun _ s hx ↦ hR.mul_mem hx s⟩⟩

/-- Every minimal left ideal is contained in every nonempty two-sided ideal. -/
theorem IsMinimalLeftIdeal.subset_of_isTwoSidedIdeal [Semigroup S] {L I : Set S}
    (hL : IsMinimalLeftIdeal S L) (hI : IsTwoSidedIdeal I) (hne : I.Nonempty) : L ⊆ I :=
  have hinter : IsLeftIdeal S (I ∩ L) :=
    ⟨(hI.isRightIdeal hne).inter_isLeftIdeal_nonempty hL.isLeftIdeal,
      fun s _ hp ↦ ⟨hI.mul_left s hp.1, hL.mul_mem s hp.2⟩⟩
  (hL.eq_of_subset Set.inter_subset_right hinter) ▸ Set.inter_subset_left

/-- Every minimal right ideal is contained in every nonempty two-sided ideal. -/
theorem IsMinimalRightIdeal.subset_of_isTwoSidedIdeal [Semigroup S] {R I : Set S}
    (hR : IsMinimalRightIdeal S R) (hI : IsTwoSidedIdeal I) (hne : I.Nonempty) : R ⊆ I :=
  have hinter : IsRightIdeal S (R ∩ I) :=
    ⟨hR.isRightIdeal.inter_isLeftIdeal_nonempty (hI.isLeftIdeal hne),
      fun _ hp s ↦ ⟨hR.mul_mem hp.1 s, hI.mul_right hp.2 s⟩⟩
  (hR.eq_of_subset Set.inter_subset_left hinter) ▸ Set.inter_subset_right

end RightIdeals

section TwoSidedAndMinimalIdeals

variable {S : Type*} [Mul S]

variable (S) in
/-- A subset `I ⊆ S` of a multiplicative carrier `S` is a (nonempty two-sided) *ideal* if `I` is
both a left ideal and a right ideal of `S`. -/
@[expose]
def IsIdeal (I : Set S) : Prop :=
  IsLeftIdeal S I ∧ IsRightIdeal S I

variable (S) in
/-- Definitional unfolding of `Semigroup.IsIdeal`. -/
theorem isIdeal_def (I : Set S) :
    IsIdeal S I = (IsLeftIdeal S I ∧ IsRightIdeal S I) := rfl

/-- Equivalence characterization of `Semigroup.IsIdeal`. -/
@[grind =]
theorem isIdeal_iff {I : Set S} :
    IsIdeal S I ↔ IsLeftIdeal S I ∧ IsRightIdeal S I := Iff.rfl

/-- Every ideal is a left ideal. -/
theorem IsIdeal.isLeftIdeal {I : Set S} (hI : IsIdeal S I) : IsLeftIdeal S I := hI.1

/-- Every ideal is a right ideal. -/
theorem IsIdeal.isRightIdeal {I : Set S} (hI : IsIdeal S I) : IsRightIdeal S I := hI.2

/-- Every ideal of `S` is nonempty. -/
theorem IsIdeal.nonempty {I : Set S} (hI : IsIdeal S I) : I.Nonempty := hI.1.nonempty

/-- Left multiplication by any element `s : S` preserves membership in an ideal `I`. -/
theorem IsIdeal.mul_left {I : Set S} (hI : IsIdeal S I) (s : S) {p : S} (hp : p ∈ I) :
    s * p ∈ I := hI.1.mul_mem s hp

/-- Right multiplication by any element `s : S` preserves membership in an ideal `I`. -/
theorem IsIdeal.mul_right {I : Set S} (hI : IsIdeal S I) {p : S} (hp : p ∈ I) (s : S) :
    p * s ∈ I := hI.2.mul_mem hp s

/-- The ambient carrier `Set.univ` is an ideal whenever `S` is nonempty. -/
theorem isIdeal_univ [Nonempty S] : IsIdeal S Set.univ :=
  ⟨isLeftIdeal_univ, isRightIdeal_univ⟩

/-- For any two ideals `I, J ⊆ S`, the pointwise product `I * J` is contained in `I ∩ J`. -/
theorem IsIdeal.mul_subset_inter {I J : Set S} (hI : IsIdeal S I) (hJ : IsIdeal S J) :
    I * J ⊆ I ∩ J :=
  Set.mul_subset_iff.mpr fun x hx y hy ↦ ⟨hI.mul_right hx y, hJ.mul_left x hy⟩

/-- The intersection `I ∩ J` of two ideals `I, J ⊆ S` is an ideal of `S`. -/
theorem IsIdeal.inter {I J : Set S} (hI : IsIdeal S I) (hJ : IsIdeal S J) :
    IsIdeal S (I ∩ J) := by
  obtain ⟨x, hx⟩ := hI.nonempty
  obtain ⟨y, hy⟩ := hJ.nonempty
  have hxy : x * y ∈ I ∩ J := hI.mul_subset_inter hJ (Set.mul_mem_mul hx hy)
  exact ⟨⟨⟨x * y, hxy⟩, fun s _ hp ↦ ⟨hI.mul_left s hp.1, hJ.mul_left s hp.2⟩⟩,
    ⟨⟨x * y, hxy⟩, fun _ hp s ↦ ⟨hI.mul_right hp.1 s, hJ.mul_right hp.2 s⟩⟩⟩

variable (S) in
/-- A subset `K ⊆ S` is a *minimal ideal* of `S` if `K` is an ideal of `S` and every ideal
`J ⊆ K` equals `K`. -/
@[expose]
def IsMinimalIdeal (K : Set S) : Prop :=
  IsIdeal S K ∧ ∀ ⦃J : Set S⦄, J ⊆ K → IsIdeal S J → J = K

variable (S) in
/-- Definitional unfolding of `Semigroup.IsMinimalIdeal`. -/
theorem isMinimalIdeal_def (K : Set S) :
    IsMinimalIdeal S K = (IsIdeal S K ∧ ∀ ⦃J : Set S⦄, J ⊆ K → IsIdeal S J → J = K) := rfl

/-- Equivalence characterization of `Semigroup.IsMinimalIdeal`. -/
@[grind =]
theorem isMinimalIdeal_iff {K : Set S} :
    IsMinimalIdeal S K ↔ IsIdeal S K ∧ ∀ ⦃J : Set S⦄, J ⊆ K → IsIdeal S J → J = K := Iff.rfl

/-- Every minimal ideal is an ideal. -/
theorem IsMinimalIdeal.isIdeal {K : Set S} (hK : IsMinimalIdeal S K) : IsIdeal S K := hK.1

/-- Every minimal ideal is nonempty. -/
theorem IsMinimalIdeal.nonempty {K : Set S} (hK : IsMinimalIdeal S K) : K.Nonempty :=
  hK.1.nonempty

/-- Left multiplication by any element `s : S` maps a minimal ideal into itself. -/
theorem IsMinimalIdeal.mul_left {K : Set S} (hK : IsMinimalIdeal S K) (s : S) {p : S}
    (hp : p ∈ K) : s * p ∈ K := hK.1.mul_left s hp

/-- Right multiplication by any element `s : S` maps a minimal ideal into itself. -/
theorem IsMinimalIdeal.mul_right {K : Set S} (hK : IsMinimalIdeal S K) {p : S} (hp : p ∈ K)
    (s : S) : p * s ∈ K := hK.1.mul_right hp s

/-- Any ideal `J ⊆ K` contained in a minimal ideal `K` equals `K`. -/
theorem IsMinimalIdeal.eq_of_subset {K J : Set S} (hK : IsMinimalIdeal S K) (hJK : J ⊆ K)
    (hJ : IsIdeal S J) : J = K := hK.2 hJK hJ

/-- Every minimal ideal `K` is contained in every ideal `I` of `S`. -/
theorem IsMinimalIdeal.subset_of_isIdeal {K I : Set S} (hK : IsMinimalIdeal S K)
    (hI : IsIdeal S I) : K ⊆ I :=
  (hK.eq_of_subset Set.inter_subset_left (hK.isIdeal.inter hI)).symm ▸ Set.inter_subset_right

/-- Any two minimal ideals of `S` are equal. -/
theorem IsMinimalIdeal.eq_of_isMinimalIdeal {K₁ K₂ : Set S} (hK₁ : IsMinimalIdeal S K₁)
    (hK₂ : IsMinimalIdeal S K₂) : K₁ = K₂ :=
  Set.Subset.antisymm (hK₁.subset_of_isIdeal hK₂.isIdeal)
    (hK₂.subset_of_isIdeal hK₁.isIdeal)

/-- Every minimal left ideal `L` is contained in every ideal `I` of `S`. -/
theorem IsMinimalLeftIdeal.subset_of_isIdeal {L I : Set S} (hL : IsMinimalLeftIdeal S L)
    (hI : IsIdeal S I) : L ⊆ I := by
  obtain ⟨y, hy⟩ := hI.nonempty
  obtain ⟨z, hz⟩ := hL.nonempty
  have hinter : IsLeftIdeal S (I ∩ L) :=
    ⟨⟨y * z, hI.mul_right hy z, hL.mul_mem y hz⟩,
      fun s _ hp ↦ ⟨hI.mul_left s hp.1, hL.mul_mem s hp.2⟩⟩
  exact (hL.eq_of_subset Set.inter_subset_right hinter).symm ▸ Set.inter_subset_left

end TwoSidedAndMinimalIdeals

end Semigroup

/-! ### 2. Additive Counterparts for Two-Sided Ideals and Minimal Idempotents -/

namespace AddSemigroup

section AdditiveCounterparts

variable {S : Type*}

/-- A subset $I \subseteq S$ of an additive semigroup $S$ is an *additive two-sided ideal* if
$s + x \in I$ and $x + s \in I$ for all $x \in I$ and $s \in S$. -/
@[expose]
def IsTwoSidedIdeal [AddSemigroup S] (I : Set S) : Prop :=
  (∀ s x, x ∈ I → s + x ∈ I) ∧ (∀ x s, x ∈ I → x + s ∈ I)

theorem isTwoSidedIdeal_def [AddSemigroup S] (I : Set S) :
    IsTwoSidedIdeal I = ((∀ s x, x ∈ I → s + x ∈ I) ∧ (∀ x s, x ∈ I → x + s ∈ I)) := rfl

@[grind =]
theorem isTwoSidedIdeal_iff [AddSemigroup S] {I : Set S} :
    IsTwoSidedIdeal I ↔ (∀ s x, x ∈ I → s + x ∈ I) ∧ (∀ x s, x ∈ I → x + s ∈ I) := Iff.rfl

theorem IsTwoSidedIdeal.add_left [AddSemigroup S] {I : Set S} (h : IsTwoSidedIdeal I) (s : S)
    {x : S} (hx : x ∈ I) : s + x ∈ I := h.1 s x hx

theorem IsTwoSidedIdeal.add_right [AddSemigroup S] {I : Set S} (h : IsTwoSidedIdeal I) {x : S}
    (hx : x ∈ I) (s : S) : x + s ∈ I := h.2 x s hx

theorem isTwoSidedIdeal_empty [AddSemigroup S] : IsTwoSidedIdeal (∅ : Set S) :=
  ⟨fun _ _ ↦ False.elim, fun _ _ ↦ False.elim⟩

theorem isTwoSidedIdeal_univ [AddSemigroup S] : IsTwoSidedIdeal (Set.univ : Set S) :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- Transport between `Semigroup.IsTwoSidedIdeal` on `Multiplicative S` and
`AddSemigroup.IsTwoSidedIdeal` on `S`. -/
theorem isTwoSidedIdeal_multiplicative_iff [AddSemigroup S] {I : Set S} :
    Semigroup.IsTwoSidedIdeal (Multiplicative.toAdd ⁻¹' I) ↔ AddSemigroup.IsTwoSidedIdeal I := by
  rw [Semigroup.isTwoSidedIdeal_iff, isTwoSidedIdeal_iff]
  exact ⟨fun ⟨hL, hR⟩ ↦ ⟨fun s x hx ↦ by
      simpa using hL (Multiplicative.ofAdd s) (Multiplicative.ofAdd x) (by simpa using hx),
      fun x s hx ↦ by
        simpa using hR (Multiplicative.ofAdd x) (Multiplicative.ofAdd s) (by simpa using hx)⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun s x hx ↦ by simpa using hL s.toAdd x.toAdd hx,
      fun x s hx ↦ by simpa using hR x.toAdd s.toAdd hx⟩⟩

/-- Transport between `Semigroup.IsLeftIdeal` on `Multiplicative S` and
`AddSemigroup.IsLeftIdeal` on `S`. -/
theorem isLeftIdeal_multiplicative_iff [Add S] {L : Set S} :
    Semigroup.IsLeftIdeal (Multiplicative S) (Multiplicative.toAdd ⁻¹' L) ↔
      AddSemigroup.IsLeftIdeal S L := by
  rw [Semigroup.isLeftIdeal_iff, isLeftIdeal_iff]
  exact ⟨fun ⟨⟨x, hx⟩, hL⟩ ↦ ⟨⟨x.toAdd, hx⟩, fun s p hp ↦ by
      simpa using hL (Multiplicative.ofAdd s) (Multiplicative.ofAdd p) (by simpa using hp)⟩,
    fun ⟨⟨x, hx⟩, hL⟩ ↦ ⟨⟨Multiplicative.ofAdd x, by simpa using hx⟩,
      fun s p hp ↦ by simpa using hL s.toAdd p.toAdd hp⟩⟩

/-- Transport between `Semigroup.IsRightIdeal` on `Multiplicative S` and
`AddSemigroup.IsRightIdeal` on `S`. -/
theorem isRightIdeal_multiplicative_iff [Add S] {R : Set S} :
    Semigroup.IsRightIdeal (Multiplicative S) (Multiplicative.toAdd ⁻¹' R) ↔
      AddSemigroup.IsRightIdeal S R := by
  rw [Semigroup.isRightIdeal_iff, isRightIdeal_iff]
  exact ⟨fun ⟨⟨x, hx⟩, hR⟩ ↦ ⟨⟨x.toAdd, hx⟩, fun p hp s ↦ by
      simpa using hR (Multiplicative.ofAdd p) (by simpa using hp) (Multiplicative.ofAdd s)⟩,
    fun ⟨⟨x, hx⟩, hR⟩ ↦ ⟨⟨Multiplicative.ofAdd x, by simpa using hx⟩,
      fun p hp s ↦ by simpa using hR p.toAdd hp s.toAdd⟩⟩

private lemma preimage_toAdd_eq {S : Type*} (A : Set (Multiplicative S)) :
    (Multiplicative.toAdd ⁻¹' (Multiplicative.ofAdd ⁻¹' A) : Set (Multiplicative S)) = A := rfl

private lemma preimage_ofAdd_eq {S : Type*} (A : Set S) :
    (Multiplicative.ofAdd ⁻¹' (Multiplicative.toAdd ⁻¹' A) : Set S) = A := rfl

/-- Transport between `Semigroup.IsMinimalLeftIdeal` on `Multiplicative S` and
`AddSemigroup.IsMinimalLeftIdeal` on `S`. -/
theorem isMinimalLeftIdeal_multiplicative_iff [Add S] {L : Set S} :
    Semigroup.IsMinimalLeftIdeal (Multiplicative S) (Multiplicative.toAdd ⁻¹' L) ↔
      AddSemigroup.IsMinimalLeftIdeal S L := by
  rw [Semigroup.isMinimalLeftIdeal_iff, isMinimalLeftIdeal_iff, isLeftIdeal_multiplicative_iff]
  refine and_congr Iff.rfl ⟨fun h J hJL hJ ↦ (preimage_ofAdd_eq J).symm.trans
      ((congrArg (Multiplicative.ofAdd ⁻¹' ·)
        (h (Set.preimage_mono hJL) (isLeftIdeal_multiplicative_iff.mpr hJ))).trans
        (preimage_ofAdd_eq L)),
    fun h J hJL hJ ↦ (preimage_toAdd_eq J).symm.trans (congrArg (Multiplicative.toAdd ⁻¹' ·)
      (h (fun _ hx ↦ hJL hx)
        (isLeftIdeal_multiplicative_iff.mp ((preimage_toAdd_eq J).symm ▸ hJ))))⟩

/-- Transport between `Semigroup.IsMinimalRightIdeal` on `Multiplicative S` and
`AddSemigroup.IsMinimalRightIdeal` on `S`. -/
theorem isMinimalRightIdeal_multiplicative_iff [Add S] {R : Set S} :
    Semigroup.IsMinimalRightIdeal (Multiplicative S) (Multiplicative.toAdd ⁻¹' R) ↔
      AddSemigroup.IsMinimalRightIdeal S R := by
  rw [Semigroup.isMinimalRightIdeal_iff, isMinimalRightIdeal_iff, isRightIdeal_multiplicative_iff]
  refine and_congr Iff.rfl ⟨fun h J hJR hJ ↦ (preimage_ofAdd_eq J).symm.trans
      ((congrArg (Multiplicative.ofAdd ⁻¹' ·)
        (h (Set.preimage_mono hJR) (isRightIdeal_multiplicative_iff.mpr hJ))).trans
        (preimage_ofAdd_eq R)),
    fun h J hJR hJ ↦ (preimage_toAdd_eq J).symm.trans (congrArg (Multiplicative.toAdd ⁻¹' ·)
      (h (fun _ hx ↦ hJR hx)
        (isRightIdeal_multiplicative_iff.mp ((preimage_toAdd_eq J).symm ▸ hJ))))⟩

/-- An element `e : S` is a *minimal additive idempotent* if `e + e = e` and every additive
idempotent `f` with `f + e = f` and `e + f = f` equals `e`. -/
@[expose]
def IsMinimalIdempotentElem [Add S] (e : S) : Prop :=
  e + e = e ∧ ∀ f : S, f + f = f → f + e = f → e + f = f → f = e

theorem isMinimalIdempotentElem_def [Add S] (e : S) :
    IsMinimalIdempotentElem e =
      (e + e = e ∧ ∀ f : S, f + f = f → f + e = f → e + f = f → f = e) := rfl

@[grind =]
theorem isMinimalIdempotentElem_iff [Add S] {e : S} :
    IsMinimalIdempotentElem e ↔
      e + e = e ∧ ∀ f : S, f + f = f → f + e = f → e + f = f → f = e := Iff.rfl

theorem IsMinimalIdempotentElem.add_self [Add S] {e : S} (he : IsMinimalIdempotentElem e) :
    e + e = e := he.1

theorem IsMinimalIdempotentElem.eq_of_add_eq [Add S] {e f : S}
    (he : IsMinimalIdempotentElem e) (hf : f + f = f) (hfe : f + e = f) (hef : e + f = f) :
    f = e := he.2 f hf hfe hef

/-- Transport between `Semigroup.IsMinimalIdempotentElem` on `Multiplicative S` and
`AddSemigroup.IsMinimalIdempotentElem` on `S`. -/
theorem isMinimalIdempotentElem_multiplicative_iff [Add S] {e : S} :
    Semigroup.IsMinimalIdempotentElem (Multiplicative.ofAdd e) ↔
      AddSemigroup.IsMinimalIdempotentElem e := by
  rw [Semigroup.isMinimalIdempotentElem_iff, isMinimalIdempotentElem_iff]
  refine ⟨fun ⟨he, hmin⟩ ↦ ⟨?_, fun f hf hfe hef ↦ ?_⟩,
      fun ⟨he, hmin⟩ ↦ ⟨?_, fun f hf hle ↦ ?_⟩⟩
  · exact Multiplicative.ofAdd.injective (by simpa [isIdempotentElem_iff] using he)
  · have hle : Semigroup.IdempotentLE (Multiplicative.ofAdd f) (Multiplicative.ofAdd e) :=
      Semigroup.idempotentLE_iff.mpr ⟨by rw [← ofAdd_add, hfe], by rw [← ofAdd_add, hef]⟩
    exact Multiplicative.ofAdd.injective
      (hmin (Multiplicative.ofAdd f) (by rw [isIdempotentElem_iff, ← ofAdd_add, hf]) hle)
  · rw [isIdempotentElem_iff, ← ofAdd_add, he]
  · rw [Semigroup.idempotentLE_iff] at hle
    exact Multiplicative.toAdd.injective <| hmin f.toAdd
      (by simpa [isIdempotentElem_iff] using congrArg Multiplicative.toAdd hf.eq)
      (by simpa using congrArg Multiplicative.toAdd hle.1)
      (by simpa using congrArg Multiplicative.toAdd hle.2)

private lemma t2Space_multiplicative {S : Type*} [TopologicalSpace S] [T2Space S] :
    T2Space (Multiplicative S) := (Homeomorph.ofAdd (X := S)).symm.isEmbedding.t2Space

/-- Existence of a minimal additive idempotent in any nonempty compact Hausdorff additive semigroup
whose multiplicative envelope is a right topological semigroup. -/
theorem exists_isMinimalIdempotentElem_of_multiplicative {S : Type*} [Nonempty S] [AddSemigroup S]
    [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [IsRightTopologicalSemigroup (Multiplicative S)] :
    ∃ e : S, IsMinimalIdempotentElem e := by
  have _ : T2Space (Multiplicative S) := t2Space_multiplicative
  have _ : Nonempty (Multiplicative S) := ⟨Multiplicative.ofAdd (Classical.arbitrary S)⟩
  obtain ⟨e, he⟩ := Semigroup.exists_isMinimalIdempotentElem (S := Multiplicative S)
  exact ⟨e.toAdd, isMinimalIdempotentElem_multiplicative_iff.mp (by simpa using he)⟩

end AdditiveCounterparts

end AddSemigroup

/-! ### 3. Ideal--Kernel Structure Theory for Compact Hausdorff Right Topological Semigroups -/

namespace Semigroup

section MinimalKernelBasic

variable (S : Type*) in
/-- The *minimal kernel* $K(S)$ of $S$, defined as the union of all minimal left ideals of $S$. -/
@[expose, to_additive /-- The *additive minimal kernel* $K(S)$ of $S$, the union of all minimal
additive left ideals of $S$. -/]
def minimalIdeal [Mul S] : Set S := ⋃₀ {L : Set S | IsMinimalLeftIdeal S L}

variable (S : Type*) in
@[to_additive]
theorem minimalIdeal_def [Mul S] :
    minimalIdeal S = ⋃₀ {L : Set S | IsMinimalLeftIdeal S L} := rfl

variable {S : Type*}
@[to_additive (attr := simp, grind =)]
theorem mem_minimalIdeal_iff [Mul S] {x : S} :
    x ∈ minimalIdeal S ↔ ∃ L : Set S, IsMinimalLeftIdeal S L ∧ x ∈ L := by
  rw [minimalIdeal_def, Set.mem_sUnion]; simp only [Set.mem_ofPred_eq]

/-- Every minimal left ideal is contained in `Semigroup.minimalIdeal S`. -/
@[to_additive /-- Every minimal additive left ideal is contained in `AddSemigroup.minimalIdeal`. -/]
theorem IsMinimalLeftIdeal.subset_minimalIdeal [Mul S] {L : Set S} (hL : IsMinimalLeftIdeal S L) :
    L ⊆ minimalIdeal S := fun _ hx ↦ mem_minimalIdeal_iff.mpr ⟨L, hL, hx⟩

variable (S) in
/-- The set of idempotents lying in `Semigroup.minimalIdeal S`. -/
@[expose]
def minimalIdempotents [Mul S] : Set S := {e : S | e ∈ minimalIdeal S ∧ IsIdempotentElem e}

variable (S) in
/-- Definitional unfolding of `Semigroup.minimalIdempotents`. -/
theorem minimalIdempotents_def [Mul S] :
    minimalIdempotents S = {e : S | e ∈ minimalIdeal S ∧ IsIdempotentElem e} := rfl

/-- Membership in `Semigroup.minimalIdempotents S`. -/
@[simp, grind =]
theorem mem_minimalIdempotents_iff [Mul S] {e : S} :
    e ∈ minimalIdempotents S ↔ e ∈ minimalIdeal S ∧ IsIdempotentElem e := Iff.rfl

end MinimalKernelBasic

section AlgebraicIdealKernel

variable {S : Type*} [Semigroup S]

/-- Every minimal left ideal `L` satisfies `principalLeftIdeal x = L` for every `x ∈ L`. -/
theorem IsMinimalLeftIdeal.principalLeftIdeal_eq_of_mem {L : Set S} (hL : IsMinimalLeftIdeal S L)
    {x : S} (hx : x ∈ L) : principalLeftIdeal x = L :=
  have : Nonempty S := ⟨x⟩
  hL.eq_of_subset (by rintro _ ⟨s, rfl⟩; exact hL.mul_mem s hx) (isLeftIdeal_principalLeftIdeal x)

/-- Every minimal right ideal `R` satisfies `principalRightIdeal x = R` for every `x ∈ R`. -/
theorem IsMinimalRightIdeal.principalRightIdeal_eq_of_mem {R : Set S} (hR : IsMinimalRightIdeal S R)
    {x : S} (hx : x ∈ R) : principalRightIdeal x = R :=
  have : Nonempty S := ⟨x⟩
  hR.eq_of_subset (by rintro _ ⟨s, rfl⟩; exact hR.mul_mem hx s) (isRightIdeal_principalRightIdeal x)

/-- If `L` is a minimal left ideal of `S` and `s : S`, then `(· * s) '' L` is a minimal left
ideal of `S`. -/
theorem IsMinimalLeftIdeal.image_mul_right {L : Set S} (hL : IsMinimalLeftIdeal S L) (s : S) :
    IsMinimalLeftIdeal S ((· * s) '' L) := by
  refine ⟨⟨?_, ?_⟩, fun J hJsub hJ ↦ Set.Subset.antisymm hJsub ?_⟩
  · obtain ⟨x, hx⟩ := hL.nonempty; exact ⟨x * s, x, hx, rfl⟩
  · rintro t _ ⟨x, hx, rfl⟩; exact ⟨t * x, hL.mul_mem t hx, mul_assoc t x s⟩
  · let K : Set S := {x ∈ L | x * s ∈ J}
    have hKne : K.Nonempty := by
      obtain ⟨y, hyJ⟩ := hJ.nonempty; rcases hJsub hyJ with ⟨x, hxL, rfl⟩; exact ⟨x, hxL, hyJ⟩
    have hKL : K = L := hL.eq_of_subset (fun _ hx ↦ hx.1)
      ⟨hKne, fun t _ ⟨hxL, hxsJ⟩ ↦ ⟨hL.mul_mem t hxL, by rw [mul_assoc]; exact hJ.mul_mem t hxsJ⟩⟩
    rintro _ ⟨x, hxL, rfl⟩; exact (hKL ▸ hxL).2

/-- The minimal kernel `K(S)` is a two-sided ideal in any semigroup `S`. -/
theorem isTwoSidedIdeal_minimalIdeal : IsTwoSidedIdeal (minimalIdeal S) :=
  ⟨fun s _ hx ↦ let ⟨L, hL, hxL⟩ := mem_minimalIdeal_iff.mp hx
      mem_minimalIdeal_iff.mpr ⟨L, hL, hL.mul_mem s hxL⟩,
    fun _ s hx ↦ let ⟨L, hL, hxL⟩ := mem_minimalIdeal_iff.mp hx
      mem_minimalIdeal_iff.mpr ⟨(· * s) '' L, hL.image_mul_right s, ⟨_, hxL, rfl⟩⟩⟩

/-- In any semigroup `S`, `minimalIdeal S` is contained in every nonempty two-sided ideal `I`. -/
theorem minimalIdeal_subset_of_isTwoSidedIdeal {I : Set S} (hI : IsTwoSidedIdeal I)
    (hne : I.Nonempty) : minimalIdeal S ⊆ I := fun _ hx ↦
  let ⟨_, hL, hxL⟩ := mem_minimalIdeal_iff.mp hx
  hL.subset_of_isTwoSidedIdeal hI hne hxL

/-- Every minimal right ideal `R` and minimal left ideal `L` have nonempty intersection. -/
theorem IsMinimalRightIdeal.inter_isMinimalLeftIdeal_nonempty {R L : Set S}
    (hR : IsMinimalRightIdeal S R) (hL : IsMinimalLeftIdeal S L) : (R ∩ L).Nonempty :=
  hR.isRightIdeal.inter_isLeftIdeal_nonempty hL.isLeftIdeal

/-- Every element `u ∈ principalRightIdeal e ∩ L` (for a minimal left ideal `L` and an idempotent
`e ∈ L`) admits a left inverse `v ∈ principalRightIdeal e ∩ L` satisfying `v * u = e`. -/
theorem IsMinimalLeftIdeal.exists_left_inv_inter_principalRightIdeal {L : Set S}
    (hL : IsMinimalLeftIdeal S L) {e : S} (heL : e ∈ L) (he : IsIdempotentElem e) {u : S}
    (hu : u ∈ principalRightIdeal e ∩ L) :
    ∃ v ∈ principalRightIdeal e ∩ L, v * u = e := by
  have : Nonempty S := ⟨e⟩
  obtain ⟨s, hs⟩ := mem_principalLeftIdeal_iff.mp
    ((hL.principalLeftIdeal_eq_of_mem hu.2).symm ▸ heL)
  refine ⟨e * s * e, ⟨mem_principalRightIdeal_iff.mpr ⟨s * e, (mul_assoc e s e).symm⟩,
      hL.mul_mem (e * s) heL⟩, ?_⟩
  have heu : e * u = u := mul_eq_self_of_mem_principalRightIdeal he hu.1
  calc (e * s * e) * u = e * s * (e * u) := mul_assoc (e * s) e u
    _ = e * (s * u) := by rw [heu, mul_assoc]
    _ = e := by rw [hs, he.eq]

/-- Every element `u ∈ R ∩ L` admits a left inverse `v ∈ R ∩ L` at any idempotent `e ∈ R ∩ L`. -/
theorem IsMinimalRightIdeal.exists_left_inv_inter {R L : Set S} (hR : IsMinimalRightIdeal S R)
    (hL : IsMinimalLeftIdeal S L) {e : S} (he : e ∈ R ∩ L) (he_idem : IsIdempotentElem e)
    {u : S} (hu : u ∈ R ∩ L) : ∃ v ∈ R ∩ L, v * u = e := by
  have hR_eq : R = principalRightIdeal e := (hR.principalRightIdeal_eq_of_mem he.1).symm
  obtain ⟨v, hv, hvu⟩ := hL.exists_left_inv_inter_principalRightIdeal he.2 he_idem
    ⟨hR_eq ▸ hu.1, hu.2⟩
  exact ⟨v, ⟨hR_eq.symm ▸ hv.1, hv.2⟩, hvu⟩

/-- Bundled `Group` structure on `{x : S // x ∈ principalRightIdeal e ∩ L}` when `L` is a minimal
left ideal and `e ∈ L` is idempotent. -/
@[expose, instance_reducible]
noncomputable def IsMinimalLeftIdeal.interPrincipalRightIdealGroup {L : Set S}
    (hL : IsMinimalLeftIdeal S L) {e : S} (heL : e ∈ L) (he : IsIdempotentElem e) :
    Group {x : S // x ∈ principalRightIdeal e ∩ L} :=
  have : Nonempty S := ⟨e⟩
  have hR := isRightIdeal_principalRightIdeal e
  have hprinL : principalLeftIdeal e = L := hL.principalLeftIdeal_eq_of_mem heL
  have hinv := fun (u : {x : S // x ∈ principalRightIdeal e ∩ L}) ↦
    hL.exists_left_inv_inter_principalRightIdeal heL he u.property
  { mul := fun a b ↦ ⟨a.val * b.val, hR.mul_mem a.property.1 b.val, hL.mul_mem a.val b.property.2⟩
    mul_assoc := fun _ _ _ ↦ Subtype.ext (mul_assoc _ _ _)
    one := ⟨e, mem_principalRightIdeal_self he, heL⟩
    one_mul := fun x ↦ Subtype.ext (mul_eq_self_of_mem_principalRightIdeal he x.property.1)
    mul_one := fun x ↦
      Subtype.ext (mul_eq_self_of_mem_principalLeftIdeal he (hprinL.symm ▸ x.property.2))
    inv := fun u ↦ ⟨Classical.choose (hinv u), (Classical.choose_spec (hinv u)).1⟩
    inv_mul_cancel := fun u ↦ Subtype.ext (Classical.choose_spec (hinv u)).2 }

theorem IsMinimalLeftIdeal.coe_one_interPrincipalRightIdeal {L : Set S}
    (hL : IsMinimalLeftIdeal S L) {e : S} (heL : e ∈ L) (he : IsIdempotentElem e) :
    (let _ := hL.interPrincipalRightIdealGroup heL he;
      ((1 : {x : S // x ∈ principalRightIdeal e ∩ L}) : S)) = e := rfl

theorem IsMinimalLeftIdeal.coe_mul_interPrincipalRightIdeal {L : Set S}
    (hL : IsMinimalLeftIdeal S L) {e : S} (heL : e ∈ L) (he : IsIdempotentElem e)
    (a b : {x : S // x ∈ principalRightIdeal e ∩ L}) :
    (let _ := hL.interPrincipalRightIdealGroup heL he;
      ((a * b : {x : S // x ∈ principalRightIdeal e ∩ L}) : S)) = a.val * b.val := rfl

/-- If `L` is a minimal left ideal of `S` and `e ∈ L` is idempotent, then `principalRightIdeal e`
is a minimal right ideal of `S`. -/
theorem IsMinimalLeftIdeal.isMinimalRightIdeal_principalRightIdeal {L : Set S}
    (hL : IsMinimalLeftIdeal S L) {e : S} (heL : e ∈ L) (he : IsIdempotentElem e) :
    IsMinimalRightIdeal S (principalRightIdeal e) := by
  have : Nonempty S := ⟨e⟩
  refine ⟨isRightIdeal_principalRightIdeal e, fun R hRe hR ↦ Set.Subset.antisymm hRe ?_⟩
  let _ := hL.interPrincipalRightIdealGroup heL he
  obtain ⟨x, hxR⟩ := hR.nonempty
  have hex : e * x = x := mul_eq_self_of_mem_principalRightIdeal he (hRe hxR)
  let y : {z : S // z ∈ principalRightIdeal e ∩ L} := ⟨x * e,
    mem_principalRightIdeal_iff.mpr ⟨x * e, (mul_assoc e x e).symm.trans (congrArg (· * e) hex)⟩,
    hL.mul_mem x heL⟩
  have he_eq : x * e * (y⁻¹ : {z : S // z ∈ principalRightIdeal e ∩ L}).val = e := by
    have hyinv := congrArg Subtype.val (mul_inv_cancel y)
    rwa [hL.coe_mul_interPrincipalRightIdeal heL he, hL.coe_one_interPrincipalRightIdeal heL he]
      at hyinv
  have heR : e ∈ R := he_eq ▸ hR.mul_mem (hR.mul_mem hxR e) _
  rintro _ ⟨s, rfl⟩; exact hR.mul_mem heR s

/-- Whenever `S` admits at least one minimal left ideal, `Semigroup.minimalIdeal S` is a two-sided
ideal of `S`. -/
theorem isIdeal_minimalIdeal_of_exists_isMinimalLeftIdeal
    (h : ∃ L : Set S, IsMinimalLeftIdeal S L) : IsIdeal S (minimalIdeal S) := by
  obtain ⟨L₀, hL₀⟩ := h
  obtain ⟨x₀, hx₀⟩ := hL₀.nonempty
  refine ⟨⟨⟨x₀, L₀, hL₀, hx₀⟩, fun s p hp ↦ ?_⟩,
    ⟨⟨x₀, L₀, hL₀, hx₀⟩, fun p hp s ↦ ?_⟩⟩
  · rcases mem_minimalIdeal_iff.mp hp with ⟨L, hL, hpL⟩
    exact mem_minimalIdeal_iff.mpr ⟨L, hL, hL.mul_mem s hpL⟩
  · rcases mem_minimalIdeal_iff.mp hp with ⟨L, hL, hpL⟩
    exact mem_minimalIdeal_iff.mpr ⟨(· * s) '' L, hL.image_mul_right s, ⟨p, hpL, rfl⟩⟩

/-- **Hindman–Strauss minimal ideal theorem**: whenever a semigroup `S` admits at least one minimal
left ideal, `Semigroup.minimalIdeal S` is the minimal ideal of `S`. -/
theorem isMinimalIdeal_minimalIdeal_of_exists_isMinimalLeftIdeal
    (h : ∃ L : Set S, IsMinimalLeftIdeal S L) : IsMinimalIdeal S (minimalIdeal S) := by
  refine ⟨isIdeal_minimalIdeal_of_exists_isMinimalLeftIdeal h, fun J hJK hJ ↦ ?_⟩
  refine Set.Subset.antisymm hJK fun x hx ↦ ?_
  rcases mem_minimalIdeal_iff.mp hx with ⟨L, hL, hxL⟩
  exact hL.subset_of_isIdeal hJ hxL

/-- Any minimal ideal `K` of a semigroup `S` having at least one minimal left ideal coincides with
`Semigroup.minimalIdeal S`. -/
theorem IsMinimalIdeal.eq_minimalIdeal_of_exists_isMinimalLeftIdeal {K : Set S}
    (hK : IsMinimalIdeal S K) (h : ∃ L : Set S, IsMinimalLeftIdeal S L) :
    K = minimalIdeal S :=
  hK.eq_of_isMinimalIdeal (isMinimalIdeal_minimalIdeal_of_exists_isMinimalLeftIdeal h)

/-- Every idempotent belonging to `Semigroup.minimalIdeal S` is a minimal idempotent in any
semigroup `S`. -/
theorem isMinimalIdempotentElem_of_mem_minimalIdeal {e : S} (he : e ∈ minimalIdeal S)
    (heid : IsIdempotentElem e) : IsMinimalIdempotentElem e := by
  rcases mem_minimalIdeal_iff.mp he with ⟨L, hL, heL⟩
  refine isMinimalIdempotentElem_iff.mpr ⟨heid, fun f hf hfe ↦ ?_⟩
  have hfL : f ∈ L := hfe.mul_right ▸ hL.mul_mem f heL
  have : Nonempty S := ⟨e⟩
  have hprin : principalLeftIdeal f = L :=
    hL.eq_of_subset (by rintro _ ⟨s, rfl⟩; exact hL.mul_mem s hfL)
      (isLeftIdeal_principalLeftIdeal f)
  have he_prin : e ∈ principalLeftIdeal f := hprin.symm ▸ heL
  exact hfe.mul_left.symm.trans (mul_eq_self_of_mem_principalLeftIdeal hf he_prin)

end AlgebraicIdealKernel

section CompactHausdorffIdealKernel

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [IsRightTopologicalSemigroup S]

/-- For every minimal left ideal `L` of a compact Hausdorff right topological semigroup `S` and
every `a ∈ L`, there exists an idempotent `e ∈ L` satisfying `e * a = a`. -/
theorem exists_isIdempotentElem_and_mul_eq_self_of_mem_isMinimalLeftIdeal {L : Set S}
    (hL : IsMinimalLeftIdeal S L) {a : S} (ha : a ∈ L) :
    ∃ e ∈ L, IsIdempotentElem e ∧ e * a = a := by
  have hLa : (· * a) '' L = L :=
    hL.eq_of_subset (by rintro _ ⟨x, _hx, rfl⟩; exact hL.mul_mem x ha)
      (hL.image_mul_right a).isLeftIdeal
  obtain ⟨x₀, hx₀L, hx₀a⟩ := show a ∈ (· * a) '' L from hLa.symm ▸ ha
  let M : Set S := {x ∈ L | x * a = a}
  have hMcl : IsClosed M := (isClosed_of_isMinimalLeftIdeal hL).inter
    (isClosed_singleton.preimage (IsRightTopologicalSemigroup.continuous_mul_right a))
  obtain ⟨e, heM, he_idem⟩ := exists_idempotent_in_compact_subsemigroup
    IsRightTopologicalSemigroup.continuous_mul_right M ⟨x₀, hx₀L, hx₀a⟩ hMcl.isCompact
    fun x hx y hy ↦ ⟨hL.mul_mem x hy.1, by rw [mul_assoc, hy.2, hx.2]⟩
  exact ⟨e, heM.1, he_idem, heM.2⟩

private lemma exists_minimal_right_witness {R : Set S} (hR : IsRightIdeal S R) :
    ∃ L : Set S, ∃ e : S, IsMinimalLeftIdeal S L ∧ e ∈ L ∧ IsIdempotentElem e ∧
      principalRightIdeal e ⊆ R ∧ (IsMinimalRightIdeal S R → R = principalRightIdeal e) := by
  obtain ⟨r, hr⟩ := hR.nonempty; have : Nonempty S := ⟨r⟩
  obtain ⟨L, -, hLcl⟩ :=
    exists_isMinimalClosedLeftIdeal_subset (isLeftIdeal_univ (S := S)) isClosed_univ
  have hL : IsMinimalLeftIdeal S L := isMinimalLeftIdeal_iff_isMinimalClosedLeftIdeal.mpr hLcl
  obtain ⟨l, hl⟩ := hL.nonempty
  obtain ⟨e, heL, he_idem, hea⟩ :=
    exists_isIdempotentElem_and_mul_eq_self_of_mem_isMinimalLeftIdeal hL (hL.mul_mem r hl)
  have heS_min := hL.isMinimalRightIdeal_principalRightIdeal heL he_idem
  have heS_eq : principalRightIdeal e = principalRightIdeal (r * l) :=
    (heS_min.eq_of_subset (fun _ hx ↦ let ⟨s, hs⟩ := mem_principalRightIdeal_iff.mp hx
        mem_principalRightIdeal_iff.mpr
          ⟨(r * l) * s, (mul_assoc e _ s).symm.trans (by rw [hea, hs])⟩)
      (isRightIdeal_principalRightIdeal (r * l))).symm
  have hsub : principalRightIdeal e ⊆ R := by
    rw [heS_eq]; rintro _ ⟨s, rfl⟩; exact hR.mul_mem (hR.mul_mem hr l) s
  exact ⟨L, e, hL, heL, he_idem, hsub,
    fun hRmin ↦ (hRmin.eq_of_subset hsub heS_min.isRightIdeal).symm⟩

/-- Every left ideal `I` of a compact Hausdorff right topological semigroup contains a minimal
left ideal `L ⊆ I` (without requiring `I` to be closed). -/
theorem exists_isMinimalLeftIdeal_subset {I : Set S} (hI : IsLeftIdeal S I) :
    ∃ L ⊆ I, IsMinimalLeftIdeal S L := by
  obtain ⟨x, hx⟩ := hI.nonempty
  have _ : Nonempty S := ⟨x⟩
  have hprin_sub : principalLeftIdeal x ⊆ I := by
    rintro _ ⟨s, rfl⟩; exact hI.mul_mem s hx
  obtain ⟨L, hLsub, hLcl⟩ := exists_isMinimalClosedLeftIdeal_subset
    (isLeftIdeal_principalLeftIdeal x) (isClosed_principalLeftIdeal x)
  exact ⟨L, hLsub.trans hprin_sub, isMinimalLeftIdeal_iff_isMinimalClosedLeftIdeal.mpr hLcl⟩

/-- Every right ideal `R` of a compact Hausdorff right topological semigroup contains a minimal
right ideal `R₀ ⊆ R`. -/
theorem exists_isMinimalRightIdeal_subset {R : Set S} (hR : IsRightIdeal S R) :
    ∃ R₀ ⊆ R, IsMinimalRightIdeal S R₀ := by
  obtain ⟨L, e, hL, heL, he_idem, hsub, _⟩ := exists_minimal_right_witness hR
  exact ⟨principalRightIdeal e, hsub, hL.isMinimalRightIdeal_principalRightIdeal heL he_idem⟩

/-- Every minimal right ideal of a compact Hausdorff right topological semigroup contains an
idempotent. -/
theorem exists_isIdempotentElem_mem_of_isMinimalRightIdeal {R : Set S}
    (hR : IsMinimalRightIdeal S R) : ∃ e ∈ R, IsIdempotentElem e := by
  obtain ⟨_, e, _, _, he_idem, _, hReq⟩ := exists_minimal_right_witness hR.isRightIdeal
  exact ⟨e, (hReq hR) ▸ mem_principalRightIdeal_self he_idem, he_idem⟩

/-- A subset `R` of a compact Hausdorff right topological semigroup `S` is a minimal right ideal if
and only if `R = principalRightIdeal e` for some minimal idempotent `e : S`. -/
theorem isMinimalRightIdeal_iff_exists_principalRightIdeal {R : Set S} :
    IsMinimalRightIdeal S R ↔ ∃ e : S, IsMinimalIdempotentElem e ∧ R = principalRightIdeal e := by
  refine ⟨fun hR ↦ ?_, fun ⟨e, he, hR⟩ ↦ ?_⟩
  · obtain ⟨L, e, hL, heL, he_idem, _, hReq⟩ := exists_minimal_right_witness hR.isRightIdeal
    exact ⟨e, isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hL heL he_idem, hReq hR⟩
  · subst hR
    exact (isMinimalLeftIdeal_principalLeftIdeal_of_isMinimalIdempotentElem
      he).isMinimalRightIdeal_principalRightIdeal
      (mem_principalLeftIdeal_self he.isIdempotentElem) he.isIdempotentElem

/-- Every intersection `R ∩ L` of a minimal right ideal and a minimal left ideal in a compact
Hausdorff right topological semigroup contains an idempotent. -/
theorem IsMinimalRightIdeal.exists_isIdempotentElem_mem_inter {R L : Set S}
    (hR : IsMinimalRightIdeal S R) (hL : IsMinimalLeftIdeal S L) :
    ∃ e ∈ R ∩ L, IsIdempotentElem e := by
  obtain ⟨a, haR, haL⟩ := hR.inter_isMinimalLeftIdeal_nonempty hL
  obtain ⟨e, heL, he_idem, hea⟩ :=
    exists_isIdempotentElem_and_mul_eq_self_of_mem_isMinimalLeftIdeal hL haL
  have heS_min := hL.isMinimalRightIdeal_principalRightIdeal heL he_idem
  have hReq : R = principalRightIdeal e := by
    rcases hR.eq_or_disjoint heS_min with heq | hdisj
    · exact heq
    · exact False.elim (Set.disjoint_left.mp hdisj haR (mem_principalRightIdeal_iff.mpr ⟨a, hea⟩))
  exact ⟨e, ⟨hReq ▸ mem_principalRightIdeal_self he_idem, heL⟩, he_idem⟩

/-- Bundled `Group` structure on `{x : S // x ∈ R ∩ L}` for a minimal right ideal `R` and minimal
left ideal `L` of a compact Hausdorff right topological semigroup `S`. -/
@[expose, instance_reducible]
noncomputable def IsMinimalRightIdeal.interMinimalLeftIdealGroup {R L : Set S}
    (hR : IsMinimalRightIdeal S R) (hL : IsMinimalLeftIdeal S L) :
    Group {x : S // x ∈ R ∩ L} :=
  let h_ex := hR.exists_isIdempotentElem_mem_inter hL
  let e := Classical.choose h_ex
  let he_spec := Classical.choose_spec h_ex
  have hR_eq : R = principalRightIdeal e := (hR.principalRightIdeal_eq_of_mem he_spec.1.1).symm
  have hL_eq : L = principalLeftIdeal e := (hL.principalLeftIdeal_eq_of_mem he_spec.1.2).symm
  let hinv := fun (u : {x : S // x ∈ R ∩ L}) ↦
    hR.exists_left_inv_inter hL he_spec.1 he_spec.2 u.property
  { mul := fun a b ↦ ⟨a.val * b.val, hR.mul_mem a.property.1 b.val, hL.mul_mem a.val b.property.2⟩
    mul_assoc := fun _ _ _ ↦ Subtype.ext (mul_assoc _ _ _)
    one := ⟨e, he_spec.1⟩
    one_mul := fun x ↦ Subtype.ext (mul_eq_self_of_mem_principalRightIdeal he_spec.2
      (hR_eq ▸ x.property.1))
    mul_one := fun x ↦ Subtype.ext (mul_eq_self_of_mem_principalLeftIdeal he_spec.2
      (hL_eq ▸ x.property.2))
    inv := fun u ↦ ⟨Classical.choose (hinv u), (Classical.choose_spec (hinv u)).1⟩
    inv_mul_cancel := fun u ↦ Subtype.ext (Classical.choose_spec (hinv u)).2 }

theorem IsMinimalRightIdeal.coe_mul_inter_isMinimalLeftIdeal {R L : Set S}
    (hR : IsMinimalRightIdeal S R) (hL : IsMinimalLeftIdeal S L)
    (a b : {x : S // x ∈ R ∩ L}) :
    (let _ := hR.interMinimalLeftIdealGroup hL; ((a * b : {x : S // x ∈ R ∩ L}) : S)) =
      a.val * b.val := rfl

/-- The underlying element of the identity of `R ∩ L` is idempotent. -/
theorem IsMinimalRightIdeal.isIdempotentElem_coe_one_inter_isMinimalLeftIdeal {R L : Set S}
    (hR : IsMinimalRightIdeal S R) (hL : IsMinimalLeftIdeal S L) :
    IsIdempotentElem
      (let _ := hR.interMinimalLeftIdealGroup hL; ((1 : {x : S // x ∈ R ∩ L}) : S)) := by
  let _ := hR.interMinimalLeftIdealGroup hL
  exact (hR.coe_mul_inter_isMinimalLeftIdeal hL 1 1).symm.trans (congrArg Subtype.val (one_mul 1))

/-- Any idempotent element `f ∈ R ∩ L` coincides with the identity of the group `R ∩ L`. -/
theorem IsMinimalRightIdeal.coe_one_inter_isMinimalLeftIdeal_eq_of_isIdempotentElem {R L : Set S}
    (hR : IsMinimalRightIdeal S R) (hL : IsMinimalLeftIdeal S L) {f : S} (hf : f ∈ R ∩ L)
    (hf_idem : IsIdempotentElem f) :
    (let _ := hR.interMinimalLeftIdealGroup hL; ((1 : {x : S // x ∈ R ∩ L}) : S)) = f := by
  let _ := hR.interMinimalLeftIdealGroup hL
  let u : {x : S // x ∈ R ∩ L} := ⟨f, hf⟩
  have hu : u * u = u := Subtype.ext <|
    (hR.coe_mul_inter_isMinimalLeftIdeal hL u u).trans hf_idem.eq
  exact (congrArg Subtype.val (mul_right_cancel (hu.trans (one_mul u).symm))).symm

/-- Any two intersection groups `R₁ ∩ L₁` and `R₂ ∩ L₂` of minimal right ideals and minimal left
ideals in a compact Hausdorff right topological semigroup are isomorphic as groups. -/
@[expose]
noncomputable def IsMinimalRightIdeal.interMinimalLeftIdealMulEquiv {R₁ R₂ L₁ L₂ : Set S}
    (hR₁ : IsMinimalRightIdeal S R₁) (hL₁ : IsMinimalLeftIdeal S L₁)
    (hR₂ : IsMinimalRightIdeal S R₂) (hL₂ : IsMinimalLeftIdeal S L₂) :
    let _ := hR₁.interMinimalLeftIdealGroup hL₁
    let _ := hR₂.interMinimalLeftIdealGroup hL₂
    {x : S // x ∈ R₁ ∩ L₁} ≃* {x : S // x ∈ R₂ ∩ L₂} := by
  let _ := hR₁.interMinimalLeftIdealGroup hL₁
  let _ := hR₁.interMinimalLeftIdealGroup hL₂
  let _ := hR₂.interMinimalLeftIdealGroup hL₂
  let e₁ : {x : S // x ∈ R₁ ∩ L₁} := 1; let e₁₂ : {x : S // x ∈ R₁ ∩ L₂} := 1
  let e₂ : {x : S // x ∈ R₂ ∩ L₂} := 1
  have he₁ := hR₁.isIdempotentElem_coe_one_inter_isMinimalLeftIdeal hL₁
  have he₁₂ := hR₁.isIdempotentElem_coe_one_inter_isMinimalLeftIdeal hL₂
  have he₂ := hR₂.isIdempotentElem_coe_one_inter_isMinimalLeftIdeal hL₂
  let f₁ : {x : S // x ∈ R₁ ∩ L₁} → {x : S // x ∈ R₁ ∩ L₂} :=
    fun x ↦ ⟨x.val * e₁₂.val, hR₁.mul_mem x.property.1 e₁₂.val, hL₂.mul_mem x.val e₁₂.property.2⟩
  let f₂ : {x : S // x ∈ R₁ ∩ L₂} → {x : S // x ∈ R₂ ∩ L₂} :=
    fun y ↦ ⟨e₂.val * y.val, hR₂.mul_mem e₂.property.1 y.val, hL₂.mul_mem e₂.val y.property.2⟩
  let φ₁ : @MulEquiv {x : S // x ∈ R₁ ∩ L₁} {x : S // x ∈ R₁ ∩ L₂}
      (hR₁.interMinimalLeftIdealGroup hL₁).toMul
      (hR₁.interMinimalLeftIdealGroup hL₂).toMul :=
    { toFun := f₁
      invFun := fun z ↦ ⟨z.val * e₁.val, hR₁.mul_mem z.property.1 e₁.val, hL₁.mul_mem z.val
          e₁.property.2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only [f₁]; rw [mul_assoc, mul_eq_self_of_mem_principalRightIdeal he₁₂
          ((hR₁.principalRightIdeal_eq_of_mem e₁₂.property.1).symm ▸ e₁.property.1),
          mul_eq_self_of_mem_principalLeftIdeal he₁
          ((hL₁.principalLeftIdeal_eq_of_mem e₁.property.2).symm ▸ x.property.2)]
      right_inv := fun z ↦ Subtype.ext <| by
        dsimp only [f₁]; rw [mul_assoc, mul_eq_self_of_mem_principalRightIdeal he₁
          ((hR₁.principalRightIdeal_eq_of_mem e₁.property.1).symm ▸ e₁₂.property.1),
          mul_eq_self_of_mem_principalLeftIdeal he₁₂
          ((hL₂.principalLeftIdeal_eq_of_mem e₁₂.property.2).symm ▸ z.property.2)]
      map_mul' := fun x y ↦ Subtype.ext <| calc
        (f₁ (x * y)).val = (x.val * y.val) * e₁₂.val :=
          congrArg (· * e₁₂.val) (hR₁.coe_mul_inter_isMinimalLeftIdeal hL₁ x y)
        _ = x.val * (e₁₂.val * y.val) * e₁₂.val := by
            rw [mul_eq_self_of_mem_principalRightIdeal he₁₂
          ((hR₁.principalRightIdeal_eq_of_mem e₁₂.property.1).symm ▸ y.property.1), mul_assoc]
        _ = (f₁ x).val * (f₁ y).val := by simp only [f₁, mul_assoc]
        _ = ((f₁ x * f₁ y : {z : S // z ∈ R₁ ∩ L₂}) : S) :=
          (hR₁.coe_mul_inter_isMinimalLeftIdeal hL₂ (f₁ x) (f₁ y)).symm }
  let φ₂ : @MulEquiv {x : S // x ∈ R₁ ∩ L₂} {x : S // x ∈ R₂ ∩ L₂}
      (hR₁.interMinimalLeftIdealGroup hL₂).toMul
      (hR₂.interMinimalLeftIdealGroup hL₂).toMul :=
    { toFun := f₂
      invFun := fun w ↦ ⟨e₁₂.val * w.val, hR₁.mul_mem e₁₂.property.1 w.val, hL₂.mul_mem e₁₂.val
          w.property.2⟩
      left_inv := fun y ↦ Subtype.ext <| by
        dsimp only [f₂]; rw [← mul_assoc, mul_eq_self_of_mem_principalLeftIdeal he₂
          ((hL₂.principalLeftIdeal_eq_of_mem e₂.property.2).symm ▸ e₁₂.property.2),
          mul_eq_self_of_mem_principalRightIdeal he₁₂
          ((hR₁.principalRightIdeal_eq_of_mem e₁₂.property.1).symm ▸ y.property.1)]
      right_inv := fun w ↦ Subtype.ext <| by
        dsimp only [f₂]; rw [← mul_assoc, mul_eq_self_of_mem_principalLeftIdeal he₁₂
          ((hL₂.principalLeftIdeal_eq_of_mem e₁₂.property.2).symm ▸ e₂.property.2),
          mul_eq_self_of_mem_principalRightIdeal he₂
          ((hR₂.principalRightIdeal_eq_of_mem e₂.property.1).symm ▸ w.property.1)]
      map_mul' := fun y₁ y₂ ↦ Subtype.ext <| calc
        (f₂ (y₁ * y₂)).val = e₂.val * (y₁.val * y₂.val) :=
          congrArg (e₂.val * ·) (hR₁.coe_mul_inter_isMinimalLeftIdeal hL₂ y₁ y₂)
        _ = (f₂ y₁).val * (f₂ y₂).val := by
          dsimp only [f₂]; rw [mul_assoc e₂.val y₁.val, ← mul_assoc y₁.val e₂.val y₂.val,
            mul_eq_self_of_mem_principalLeftIdeal he₂
              ((hL₂.principalLeftIdeal_eq_of_mem e₂.property.2).symm ▸ y₁.property.2)]
        _ = ((f₂ y₁ * f₂ y₂ : {z : S // z ∈ R₂ ∩ L₂}) : S) :=
          (hR₂.coe_mul_inter_isMinimalLeftIdeal hL₂ (f₂ y₁) (f₂ y₂)).symm }
  exact φ₁.trans φ₂

/-- The minimal kernel `K(S)` of any nonempty compact Hausdorff right topological semigroup `S` is
nonempty. -/
theorem minimalIdeal_nonempty [Nonempty S] : (minimalIdeal S).Nonempty := by
  obtain ⟨e, he⟩ := exists_isMinimalIdempotentElem (S := S)
  exact ⟨e, (isMinimalLeftIdeal_principalLeftIdeal_of_isMinimalIdempotentElem
    he).subset_minimalIdeal (mem_principalLeftIdeal_self he.isIdempotentElem)⟩

/-- Every minimal right ideal is contained in `minimalIdeal S`. -/
theorem IsMinimalRightIdeal.subset_minimalIdeal {R : Set S} (hR : IsMinimalRightIdeal S R) :
    R ⊆ minimalIdeal S := by
  obtain ⟨r, _⟩ := hR.nonempty; have : Nonempty S := ⟨r⟩
  exact hR.subset_of_isTwoSidedIdeal isTwoSidedIdeal_minimalIdeal minimalIdeal_nonempty

/-- In a compact Hausdorff right topological semigroup, `minimalIdeal S` coincides with the union
of all minimal right ideals of `S`. -/
theorem minimalIdeal_eq_sUnion_isMinimalRightIdeal :
    minimalIdeal S = ⋃₀ {R : Set S | IsMinimalRightIdeal S R} := by
  ext x
  rw [mem_minimalIdeal_iff, Set.mem_sUnion]; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨L, hL, hxL⟩ ↦ ?_, fun ⟨R, hR, hxR⟩ ↦ ?_⟩
  · obtain ⟨e, heL, he_idem, hex⟩ :=
      exists_isIdempotentElem_and_mul_eq_self_of_mem_isMinimalLeftIdeal hL hxL
    exact ⟨principalRightIdeal e, hL.isMinimalRightIdeal_principalRightIdeal heL he_idem,
      mem_principalRightIdeal_iff.mpr ⟨x, hex⟩⟩
  · exact mem_minimalIdeal_iff.mp (hR.subset_minimalIdeal hxR)

/-- An element `e : S` of a compact Hausdorff right topological semigroup is a minimal idempotent
if and only if `e ∈ minimalIdeal S` and `IsIdempotentElem e`. -/
theorem isMinimalIdempotentElem_iff_mem_minimalIdeal {e : S} :
    IsMinimalIdempotentElem e ↔ e ∈ minimalIdeal S ∧ IsIdempotentElem e := by
  refine ⟨fun he ↦ ⟨?_, he.isIdempotentElem⟩, fun ⟨he_mem, he_idem⟩ ↦ ?_⟩
  · exact (isMinimalLeftIdeal_principalLeftIdeal_of_isMinimalIdempotentElem he).subset_minimalIdeal
      (mem_principalLeftIdeal_self he.isIdempotentElem)
  · rcases mem_minimalIdeal_iff.mp he_mem with ⟨L, hL, heL⟩
    exact isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hL heL he_idem

/-- Every nonempty compact Hausdorff right topological semigroup contains a minimal left ideal. -/
theorem exists_isMinimalLeftIdeal_of_isRightTopologicalSemigroup [Nonempty S] :
    ∃ L : Set S, IsMinimalLeftIdeal S L := by
  obtain ⟨f, hf⟩ := exists_isMinimalIdempotentElem (S := S)
  exact ⟨principalLeftIdeal f, isMinimalLeftIdeal_principalLeftIdeal_of_isMinimalIdempotentElem hf⟩

/-- In any nonempty compact Hausdorff right topological semigroup `S`, `Semigroup.minimalIdeal S`
is the unique minimal ideal of `S`. -/
theorem isMinimalIdeal_minimalIdeal [Nonempty S] : IsMinimalIdeal S (minimalIdeal S) :=
  isMinimalIdeal_minimalIdeal_of_exists_isMinimalLeftIdeal
    exists_isMinimalLeftIdeal_of_isRightTopologicalSemigroup

/-- In any compact Hausdorff right topological semigroup `S`, an element `e : S` is a minimal
idempotent if and only if `e ∈ Semigroup.minimalIdempotents S`. -/
theorem isMinimalIdempotentElem_iff_mem_minimalIdempotents {e : S} :
    IsMinimalIdempotentElem e ↔ e ∈ minimalIdempotents S := by
  refine ⟨fun he ↦ mem_minimalIdempotents_iff.mpr ⟨?_, he.isIdempotentElem⟩, fun he ↦ ?_⟩
  · exact mem_minimalIdeal_iff.mpr ⟨principalLeftIdeal e,
      isMinimalLeftIdeal_principalLeftIdeal_of_isMinimalIdempotentElem he,
      mem_principalLeftIdeal_self he.isIdempotentElem⟩
  · obtain ⟨he_min, he_idem⟩ := mem_minimalIdempotents_iff.mp he
    exact isMinimalIdempotentElem_of_mem_minimalIdeal he_min he_idem

/-- Every nonempty compact Hausdorff right topological semigroup contains an element of
`Semigroup.minimalIdempotents S`. -/
theorem exists_mem_minimalIdempotents [Nonempty S] : ∃ e : S, e ∈ minimalIdempotents S := by
  obtain ⟨e, he⟩ := exists_isMinimalIdempotentElem (S := S)
  exact ⟨e, isMinimalIdempotentElem_iff_mem_minimalIdempotents.mp he⟩

end CompactHausdorffIdealKernel

end Semigroup

/-! ### 4. Additive Minimal Ideal and Structure Transport -/

namespace AddSemigroup

section AdditiveKernel

variable {S : Type*}

/-- Transport identifying `Multiplicative.toAdd ⁻¹' AddSemigroup.minimalIdeal S` with
`Semigroup.minimalIdeal (Multiplicative S)`. -/
theorem preimage_minimalIdeal_multiplicative [Add S] :
    (Multiplicative.toAdd ⁻¹' minimalIdeal S : Set (Multiplicative S)) =
      Semigroup.minimalIdeal (Multiplicative S) := by
  ext x; rw [Set.mem_preimage, mem_minimalIdeal_iff, Semigroup.mem_minimalIdeal_iff]
  exact ⟨fun ⟨L, hL, hx⟩ ↦ ⟨Multiplicative.toAdd ⁻¹' L,
      isMinimalLeftIdeal_multiplicative_iff.mpr hL, hx⟩,
    fun ⟨L, hL, hx⟩ ↦ ⟨Multiplicative.ofAdd ⁻¹' L,
      isMinimalLeftIdeal_multiplicative_iff.mp ((preimage_toAdd_eq L).symm ▸ hL),
      by simpa using hx⟩⟩

/-- The additive minimal kernel `K(S)` is an additive two-sided ideal in any additive semigroup
`S`. -/
theorem isTwoSidedIdeal_minimalIdeal [AddSemigroup S] : IsTwoSidedIdeal (minimalIdeal S) := by
  rw [← isTwoSidedIdeal_multiplicative_iff, preimage_minimalIdeal_multiplicative]
  exact Semigroup.isTwoSidedIdeal_minimalIdeal

/-- In any additive semigroup `S`, `minimalIdeal S` is contained in every nonempty additive
two-sided ideal `I`. -/
theorem minimalIdeal_subset_of_isTwoSidedIdeal [AddSemigroup S] {I : Set S} (hI : IsTwoSidedIdeal I)
    (hne : I.Nonempty) : minimalIdeal S ⊆ I := by
  have hsub := Semigroup.minimalIdeal_subset_of_isTwoSidedIdeal
    (isTwoSidedIdeal_multiplicative_iff.mpr hI) (let ⟨x, hx⟩ := hne; ⟨Multiplicative.ofAdd x, hx⟩)
  rw [← preimage_minimalIdeal_multiplicative] at hsub
  exact fun x hx ↦ hsub (show Multiplicative.ofAdd x ∈ Multiplicative.toAdd ⁻¹' minimalIdeal S
    from hx)

section CompactHausdorffAdditive

variable [AddSemigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [IsRightTopologicalSemigroup (Multiplicative S)]

/-- The additive minimal kernel `K(S)` is nonempty whenever `S` is nonempty and `Multiplicative S`
is a compact Hausdorff right topological semigroup. -/
theorem minimalIdeal_nonempty [Nonempty S] : (minimalIdeal S).Nonempty := by
  have _ : T2Space (Multiplicative S) := t2Space_multiplicative
  have _ : Nonempty (Multiplicative S) := ⟨Multiplicative.ofAdd (Classical.arbitrary S)⟩
  obtain ⟨x, hx⟩ := Semigroup.minimalIdeal_nonempty (S := Multiplicative S)
  rw [← preimage_minimalIdeal_multiplicative] at hx; exact ⟨x.toAdd, hx⟩

/-- Every additive left ideal contains a minimal additive left ideal when `Multiplicative S` is
a compact Hausdorff right topological semigroup. -/
theorem exists_isMinimalLeftIdeal_subset {I : Set S} (hI : IsLeftIdeal S I) :
    ∃ L ⊆ I, IsMinimalLeftIdeal S L := by
  have _ : T2Space (Multiplicative S) := t2Space_multiplicative
  obtain ⟨L, hLsub, hLmin⟩ :=
    Semigroup.exists_isMinimalLeftIdeal_subset (isLeftIdeal_multiplicative_iff.mpr hI)
  exact ⟨Multiplicative.ofAdd ⁻¹' L, fun x hx ↦ hLsub hx,
    isMinimalLeftIdeal_multiplicative_iff.mp ((preimage_toAdd_eq L).symm ▸ hLmin)⟩

/-- Every additive right ideal contains a minimal additive right ideal when `Multiplicative S` is
a compact Hausdorff right topological semigroup. -/
theorem exists_isMinimalRightIdeal_subset {R : Set S} (hR : IsRightIdeal S R) :
    ∃ R₀ ⊆ R, IsMinimalRightIdeal S R₀ := by
  have _ : T2Space (Multiplicative S) := t2Space_multiplicative
  obtain ⟨R₀, hR₀sub, hR₀min⟩ :=
    Semigroup.exists_isMinimalRightIdeal_subset (isRightIdeal_multiplicative_iff.mpr hR)
  exact ⟨Multiplicative.ofAdd ⁻¹' R₀, fun x hx ↦ hR₀sub hx,
    isMinimalRightIdeal_multiplicative_iff.mp ((preimage_toAdd_eq R₀).symm ▸ hR₀min)⟩

/-- In a compact Hausdorff right topological additive semigroup, `minimalIdeal S` coincides with
the union of all minimal additive right ideals of `S`. -/
theorem minimalIdeal_eq_sUnion_isMinimalRightIdeal :
    minimalIdeal S = ⋃₀ {R : Set S | IsMinimalRightIdeal S R} := by
  have _ : T2Space (Multiplicative S) := t2Space_multiplicative
  ext x
  have hx := iff_of_eq <| congrArg (Multiplicative.ofAdd x ∈ ·)
    (Semigroup.minimalIdeal_eq_sUnion_isMinimalRightIdeal (S := Multiplicative S))
  rw [← preimage_minimalIdeal_multiplicative, Set.mem_preimage, toAdd_ofAdd, Set.mem_sUnion] at hx
  rw [Set.mem_sUnion]
  simp only [Set.mem_ofPred_eq] at hx ⊢
  exact hx.trans ⟨fun ⟨R, hR, hxR⟩ ↦ ⟨Multiplicative.ofAdd ⁻¹' R,
      isMinimalRightIdeal_multiplicative_iff.mp ((preimage_toAdd_eq R).symm ▸ hR), hxR⟩,
    fun ⟨R, hR, hxR⟩ ↦ ⟨Multiplicative.toAdd ⁻¹' R,
      isMinimalRightIdeal_multiplicative_iff.mpr hR, by simpa using hxR⟩⟩

/-- An element `e : S` is a minimal additive idempotent if and only if `e ∈ minimalIdeal S` and
`e + e = e`. -/
theorem isMinimalIdempotentElem_iff_mem_minimalIdeal {e : S} :
    IsMinimalIdempotentElem e ↔ e ∈ minimalIdeal S ∧ e + e = e := by
  have _ : T2Space (Multiplicative S) := t2Space_multiplicative
  rw [← isMinimalIdempotentElem_multiplicative_iff,
    Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal,
    ← preimage_minimalIdeal_multiplicative, Set.mem_preimage, toAdd_ofAdd, isIdempotentElem_iff]
  exact and_congr Iff.rfl
    ⟨fun h ↦ Multiplicative.ofAdd.injective (by simpa [ofAdd_add] using h),
      fun h ↦ by rw [← ofAdd_add, h]⟩

end CompactHausdorffAdditive

end AdditiveKernel

end AddSemigroup

/-! ### 5. `[Nontrivial]` Positive and Negative Witnesses -/

namespace Semigroup

section Witnesses

private lemma singleton_eq_of_subset_nonempty {α : Type*} {x : α} {J : Set α}
    (hJ : J ⊆ {x}) (hne : J.Nonempty) : J = {x} :=
  let ⟨_, hy⟩ := hne
  Set.Subset.antisymm hJ (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (hJ hy)) ▸ hy))

private lemma isMinimalLeftIdeal_singleton_zero {M : Type*} [MulZeroClass M] :
    IsMinimalLeftIdeal M ({(0 : M)} : Set M) :=
  ⟨⟨Set.singleton_nonempty 0, fun _ _ hp ↦ by rw [Set.mem_singleton_iff.mp hp, mul_zero]; rfl⟩,
    fun _ hJ hJ_id ↦ singleton_eq_of_subset_nonempty hJ hJ_id.nonempty⟩

private lemma isMinimalRightIdeal_singleton_zero {M : Type*} [MulZeroClass M] :
    IsMinimalRightIdeal M ({(0 : M)} : Set M) :=
  ⟨⟨Set.singleton_nonempty 0, fun _ hp _ ↦ by rw [Set.mem_singleton_iff.mp hp, zero_mul]; rfl⟩,
    fun _ hJ hJ_id ↦ singleton_eq_of_subset_nonempty hJ hJ_id.nonempty⟩

/-- `[Nontrivial]` positive and negative witnesses for `IsRightIdeal`, `IsMinimalRightIdeal`,
`minimalIdeal`, `IsMinimalIdempotentElem`, and additive counterparts on
`RightZeroSemigroup (Fin 2)`, `ZMod 2`, and `ℤ`. -/
theorem exists_nontrivial_idealKernel_witnesses :
    (IsMinimalRightIdeal (RightZeroSemigroup (Fin 2)) (Set.univ : Set _) ∧
        ¬ IsRightIdeal (RightZeroSemigroup (Fin 2)) ({⟨0⟩} : Set _) ∧
        minimalIdeal (RightZeroSemigroup (Fin 2)) = (Set.univ : Set _) ∧
        Nontrivial (RightZeroSemigroup (Fin 2))) ∧
      (∃ (S : Type) (_ : Semigroup S) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
          (_ : IsRightTopologicalSemigroup S) (_ : Nontrivial S) (R : Set S) (e : S),
        IsMinimalRightIdeal S R ∧ ¬ IsMinimalRightIdeal S (Set.univ : Set S) ∧
          minimalIdeal S = R ∧ minimalIdeal S ≠ Set.univ ∧
          IsIdempotentElem e ∧ ¬ IsMinimalIdempotentElem e) ∧
      (IsMinimalRightIdeal ℤ ({(0 : ℤ)} : Set ℤ) ∧ minimalIdeal ℤ = ({(0 : ℤ)} : Set ℤ) ∧
        IsIdempotentElem (1 : ℤ) ∧ ¬ IsMinimalIdempotentElem (1 : ℤ)) ∧
      (AddSemigroup.IsMinimalIdempotentElem (0 : ZMod 2) ∧
        ¬ AddSemigroup.IsMinimalIdempotentElem (1 : ZMod 2) ∧
        ¬ AddSemigroup.IsTwoSidedIdeal ({(0 : ZMod 2)} : Set (ZMod 2)) ∧
        AddSemigroup.minimalIdeal (ZMod 2) = (Set.univ : Set (ZMod 2))) := by
  let _ : TopologicalSpace (RightZeroSemigroup (Fin 2)) := ⊥
  have _ : DiscreteTopology (RightZeroSemigroup (Fin 2)) := ⟨rfl⟩
  have _ : IsRightTopologicalSemigroup (RightZeroSemigroup (Fin 2)) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have _ : IsRightTopologicalSemigroup (ZMod 2) := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have hRZ_K : minimalIdeal (RightZeroSemigroup (Fin 2)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ mem_minimalIdeal_iff.mpr ⟨{x},
      ⟨⟨Set.singleton_nonempty x, fun _ _ hp ↦ by
        rw [Set.mem_singleton_iff.mp hp, RightZeroSemigroup.mul_eq]; rfl⟩,
        fun _ hJ hJ_id ↦ singleton_eq_of_subset_nonempty hJ hJ_id.nonempty⟩, rfl⟩
  have hZ2_K : minimalIdeal (ZMod 2) = ({(0 : ZMod 2)} : Set (ZMod 2)) :=
    Set.Subset.antisymm (minimalIdeal_subset_of_isTwoSidedIdeal
        ((isTwoSidedIdeal_iff_isLeftIdeal_and_isRightIdeal (Set.singleton_nonempty 0)).mpr
          ⟨(isMinimalLeftIdeal_singleton_zero (M := ZMod 2)).isLeftIdeal,
            (isMinimalRightIdeal_singleton_zero (M := ZMod 2)).isRightIdeal⟩)
        (Set.singleton_nonempty 0))
      (isMinimalLeftIdeal_singleton_zero (M := ZMod 2)).subset_minimalIdeal
  have hInt_K : minimalIdeal ℤ = ({(0 : ℤ)} : Set ℤ) :=
    Set.Subset.antisymm (minimalIdeal_subset_of_isTwoSidedIdeal
        ⟨fun _ _ h ↦ by simp [Set.mem_singleton_iff.mp h],
          fun _ _ h ↦ by simp [Set.mem_singleton_iff.mp h]⟩ (Set.singleton_nonempty 0))
      (isMinimalLeftIdeal_singleton_zero (M := ℤ)).subset_minimalIdeal
  refine ⟨⟨⟨isRightIdeal_univ, fun _ hRsub hR ↦ Set.Subset.antisymm hRsub fun y _ ↦ by
        obtain ⟨_, hxR⟩ := hR.nonempty
        simpa [RightZeroSemigroup.mul_eq] using hR.mul_mem hxR y⟩,
      fun h ↦ by
        have h1 := h.mul_mem (Set.mem_singleton (⟨0⟩ : RightZeroSemigroup (Fin 2))) ⟨1⟩
        rw [RightZeroSemigroup.mul_eq, Set.mem_singleton_iff] at h1
        exact absurd (congrArg RightZeroSemigroup.val h1) (by decide),
      hRZ_K, inferInstance⟩,
    ⟨ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, {0}, 1, isMinimalRightIdeal_singleton_zero, fun h ↦ by
        have heq := h.eq_of_subset (Set.subset_univ _)
          (isMinimalRightIdeal_singleton_zero (M := ZMod 2)).isRightIdeal
        exact absurd (Set.mem_singleton_iff.mp (heq ▸ Set.mem_univ (1 : ZMod 2))) (by decide),
      hZ2_K, fun h ↦ by
        have h1 : (1 : ZMod 2) ∈ minimalIdeal (ZMod 2) := h ▸ Set.mem_univ 1
        rw [hZ2_K, Set.mem_singleton_iff] at h1; exact absurd h1 (by decide),
      isIdempotentElem_iff.mpr (mul_one 1), fun h ↦ absurd (h.eq_of_idempotentLE
        (isIdempotentElem_iff.mpr (zero_mul 0)) (idempotentLE_iff.mpr ⟨zero_mul 1, mul_zero 1⟩))
        (by decide)⟩,
    ⟨isMinimalRightIdeal_singleton_zero, hInt_K, by norm_num [IsIdempotentElem], fun h ↦
      absurd (h.eq_of_idempotentLE (by norm_num : IsIdempotentElem (0 : ℤ)) (by simp))
        (by norm_num)⟩,
    ⟨⟨add_zero 0, fun _ hf _ _ ↦ by simpa using hf⟩, fun h ↦ absurd h.add_self (by decide),
      fun h ↦ by
        have h1 := h.add_left 1 (Set.mem_singleton 0)
        rw [add_zero, Set.mem_singleton_iff] at h1; exact absurd h1 (by decide),
      Set.eq_univ_iff_forall.mpr fun _ ↦ AddSemigroup.mem_minimalIdeal_iff.mpr ⟨Set.univ,
        ⟨AddSemigroup.isLeftIdeal_univ, fun _ _ hJ ↦ Set.eq_univ_iff_forall.mpr fun y ↦ by
          obtain ⟨z, hz⟩ := hJ.nonempty; simpa using hJ.add_mem (y - z) hz⟩, trivial⟩⟩⟩

/-- In any right-zero semigroup `RightZeroSemigroup α`, every singleton `{a}` is a minimal left
ideal. -/
theorem isMinimalLeftIdeal_singleton_rightZero {α : Type*} (a : RightZeroSemigroup α) :
    IsMinimalLeftIdeal (RightZeroSemigroup α) {a} := by
  refine ⟨⟨Set.singleton_nonempty a, fun s p hp ↦ ?_⟩, fun J hJsub hJ ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hp, RightZeroSemigroup.mul_eq]
    exact Set.mem_singleton a
  · exact hJ.nonempty.subset_singleton_iff.mp hJsub

/-- Whenever `α` is nontrivial, no singleton `{a}` in `RightZeroSemigroup α` is a right ideal. -/
theorem not_isRightIdeal_singleton_rightZero {α : Type*} [Nontrivial α]
    (a : RightZeroSemigroup α) : ¬ IsRightIdeal (RightZeroSemigroup α) {a} := by
  intro hR
  obtain ⟨b, hb⟩ := exists_ne a.val
  have hmem : a * (⟨b⟩ : RightZeroSemigroup α) ∈ ({a} : Set (RightZeroSemigroup α)) :=
    hR.mul_mem (Set.mem_singleton a) ⟨b⟩
  rw [RightZeroSemigroup.mul_eq, Set.mem_singleton_iff] at hmem
  exact hb (congrArg RightZeroSemigroup.val hmem)

/-- In any right-zero semigroup `RightZeroSemigroup α`, `Semigroup.minimalIdeal` equals
`Set.univ`. -/
theorem minimalIdeal_rightZero {α : Type*} :
    minimalIdeal (RightZeroSemigroup α) = Set.univ := by
  ext x
  exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ mem_minimalIdeal_iff.mpr
    ⟨{x}, isMinimalLeftIdeal_singleton_rightZero x, Set.mem_singleton x⟩⟩

/-- In any right-zero semigroup `RightZeroSemigroup α`, `Semigroup.minimalIdempotents` equals
`Set.univ`. -/
theorem minimalIdempotents_rightZero {α : Type*} :
    minimalIdempotents (RightZeroSemigroup α) = Set.univ := by
  ext x
  refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ mem_minimalIdempotents_iff.mpr ⟨?_, ?_⟩⟩
  · rw [minimalIdeal_rightZero]
    exact Set.mem_univ x
  · rw [isIdempotentElem_iff, RightZeroSemigroup.mul_eq]

private theorem isMinimalLeftIdeal_singleton_zero_int : IsMinimalLeftIdeal ℤ ({0} : Set ℤ) := by
  refine ⟨⟨Set.singleton_nonempty 0, fun s p hp ↦ ?_⟩, fun J hJsub hJ ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hp, mul_zero]
    exact Set.mem_singleton 0
  · exact hJ.nonempty.subset_singleton_iff.mp hJsub

/-- In `(ℤ, *)`, `{0}` is a minimal ideal. -/
theorem isMinimalIdeal_singleton_zero_int : IsMinimalIdeal ℤ ({0} : Set ℤ) := by
  refine ⟨⟨isMinimalLeftIdeal_singleton_zero_int.isLeftIdeal,
    ⟨Set.singleton_nonempty 0, fun p hp s ↦ ?_⟩⟩, fun J hJsub hJ ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hp, zero_mul]
    exact Set.mem_singleton 0
  · exact hJ.nonempty.subset_singleton_iff.mp hJsub

/-- In `(ℤ, *)`, `Semigroup.minimalIdeal ℤ = {0}`. -/
theorem minimalIdeal_int : minimalIdeal ℤ = ({0} : Set ℤ) :=
  (isMinimalIdeal_singleton_zero_int.eq_minimalIdeal_of_exists_isMinimalLeftIdeal
    ⟨{0}, isMinimalLeftIdeal_singleton_zero_int⟩).symm

/-- In `(ℤ, *)`, `0` belongs to `Semigroup.minimalIdempotents ℤ`. -/
theorem zero_mem_minimalIdempotents_int : (0 : ℤ) ∈ minimalIdempotents ℤ :=
  mem_minimalIdempotents_iff.mpr ⟨by rw [minimalIdeal_int]; exact Set.mem_singleton 0,
    by rw [isIdempotentElem_iff, mul_zero]⟩

/-- In `(ℤ, *)`, the idempotent `1` does not belong to `Semigroup.minimalIdeal ℤ`. -/
theorem one_notMem_minimalIdeal_int : (1 : ℤ) ∉ minimalIdeal ℤ := by
  rw [minimalIdeal_int, Set.mem_singleton_iff]
  exact one_ne_zero

/-- `[Nontrivial]` positive and negative separation witnesses for minimal left ideals, right
ideals, minimal ideals, and minimal idempotents on `RightZeroSemigroup (Fin 2)` and `(ℤ, *)`. -/
theorem exists_nontrivial_minimalIdeal_witnesses :
    (Nontrivial (RightZeroSemigroup (Fin 2)) ∧
      IsMinimalLeftIdeal (RightZeroSemigroup (Fin 2)) ({⟨0⟩} : Set _) ∧
      ¬ IsRightIdeal (RightZeroSemigroup (Fin 2)) ({⟨0⟩} : Set _) ∧
      minimalIdeal (RightZeroSemigroup (Fin 2)) = Set.univ ∧
      minimalIdempotents (RightZeroSemigroup (Fin 2)) = Set.univ) ∧
    (Nontrivial ℤ ∧
      IsMinimalIdeal ℤ ({0} : Set ℤ) ∧
      minimalIdeal ℤ = ({0} : Set ℤ) ∧
      (0 : ℤ) ∈ minimalIdempotents ℤ ∧
      IsIdempotentElem (1 : ℤ) ∧
      (1 : ℤ) ∉ minimalIdeal ℤ) :=
  ⟨⟨inferInstance, isMinimalLeftIdeal_singleton_rightZero ⟨0⟩,
      not_isRightIdeal_singleton_rightZero ⟨0⟩, minimalIdeal_rightZero,
      minimalIdempotents_rightZero⟩,
    ⟨inferInstance, isMinimalIdeal_singleton_zero_int, minimalIdeal_int,
      zero_mem_minimalIdempotents_int, IsIdempotentElem.one, one_notMem_minimalIdeal_int⟩⟩

end Witnesses

end Semigroup

end
