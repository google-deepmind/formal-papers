module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Separation.Hausdorff

/-!
# Regular Families of Finite Sets and Schreier Operations

This module develops the combinatorial foundations of regular families of finite subsets of the
positive integers `ℕ+` and the inductive operations used to build the Schreier hierarchy
$\mathcal{S}_\alpha$ ($\alpha < \omega_1$).

A family $\mathcal{F} \subseteq [\mathbb{N}_+]^{<\omega}$ is **regular** (`IsRegular`) when it
is simultaneously:
1. **hereditary** (`IsHereditary`): closed under taking subsets;
2. **spreading** (`IsSpreading`): closed under coordinatewise non-decreasing shifts of strictly
   increasing enumerations;
3. **compact** (`IsCompactFamily`): compact (equivalently closed, by Tychonoff's theorem on the
   Cantor space `ℕ+ → Bool`) under the characteristic-function embedding `charVec`.

For hereditary families, compactness in Cantor space is equivalent to the absence of an infinite
strictly increasing chain whose initial segments all belong to the family
(`isCompactFamily_iff_no_infinite_chain`).

We establish regularity of the cardinality-bounded families $\mathcal{A}_n$ (`boundedCardFamily`),
preservation of regularity under the Schreier successor (`schreierSucc`) and limit (`schreierLimit`)
operations, a maximal-block non-membership obstruction for `schreierSucc`
(`not_mem_schreierSucc_insert_of_maximal_blocks`), and the characterization and benchmark checks
for the first Schreier family $\mathcal{S}_1$ (`schreierOne`).

## Main declarations

* `PaperLib.CombinatorialTsirelson.FinsetLt`, `PaperLib.CombinatorialTsirelson.finsetLt_iff`,
  `PaperLib.CombinatorialTsirelson.finsetLt_empty_left`,
  `PaperLib.CombinatorialTsirelson.finsetLt_empty_right`,
  `PaperLib.CombinatorialTsirelson.FinsetLt.disjoint`,
  `PaperLib.CombinatorialTsirelson.FinsetLt.mono`,
  `PaperLib.CombinatorialTsirelson.FinsetLt.trans`,
  `PaperLib.CombinatorialTsirelson.finsetLt_iff_max'_lt_min'`:
  strict block ordering $F < G$ on `Finset ℕ+`.
* `PaperLib.CombinatorialTsirelson.NatLeFinset`,
  `PaperLib.CombinatorialTsirelson.natLeFinset_iff`,
  `PaperLib.CombinatorialTsirelson.natLeFinset_empty`,
  `PaperLib.CombinatorialTsirelson.NatLeFinset.mono`,
  `PaperLib.CombinatorialTsirelson.natLeFinset_one`,
  `PaperLib.CombinatorialTsirelson.natLeFinset_iff_le_min'`:
  lower-bound relation $n \le F$ on `Finset ℕ+`.
* `PaperLib.CombinatorialTsirelson.IsHereditary`,
  `PaperLib.CombinatorialTsirelson.isHereditary_iff`,
  `PaperLib.CombinatorialTsirelson.IsSpreading`,
  `PaperLib.CombinatorialTsirelson.isSpreading_iff`,
  `PaperLib.CombinatorialTsirelson.IsSpreading.image_of_strictMono`,
  `PaperLib.CombinatorialTsirelson.isSpreading_iff_strictMono`,
  `PaperLib.CombinatorialTsirelson.IsSpreading.image_of_strictMonoOn`:
  hereditary and spreading properties of families of finite subsets of `ℕ+`.
* `PaperLib.CombinatorialTsirelson.charVec`, `PaperLib.CombinatorialTsirelson.charVec_def`,
  `PaperLib.CombinatorialTsirelson.charVec_apply`,
  `PaperLib.CombinatorialTsirelson.charVec_injective`,
  `PaperLib.CombinatorialTsirelson.IsCompactFamily`,
  `PaperLib.CombinatorialTsirelson.isCompactFamily_iff`,
  `PaperLib.CombinatorialTsirelson.IsRegular`, `PaperLib.CombinatorialTsirelson.isRegular_iff`,
  `PaperLib.CombinatorialTsirelson.IsRegular.hereditary`,
  `PaperLib.CombinatorialTsirelson.IsRegular.spreading`,
  `PaperLib.CombinatorialTsirelson.IsRegular.compact`,
  `PaperLib.CombinatorialTsirelson.isCompactFamily_iff_isClosed`,
  `PaperLib.CombinatorialTsirelson.isCompactFamily_iff_no_infinite_chain`,
  `PaperLib.CombinatorialTsirelson.IsMaximal`, `PaperLib.CombinatorialTsirelson.isMaximal_iff`,
  `PaperLib.CombinatorialTsirelson.IsMaximal.not_insert_of_lt`:
  Cantor-space compactness, regularity, infinite-chain characterization, and maximality.
* `PaperLib.CombinatorialTsirelson.boundedCardFamily`,
  `PaperLib.CombinatorialTsirelson.boundedCardFamily_def`,
  `PaperLib.CombinatorialTsirelson.mem_boundedCardFamily_iff`,
  `PaperLib.CombinatorialTsirelson.isRegular_boundedCardFamily`,
  `PaperLib.CombinatorialTsirelson.empty_mem_boundedCardFamily`,
  `PaperLib.CombinatorialTsirelson.singleton_mem_boundedCardFamily`,
  `PaperLib.CombinatorialTsirelson.eq_singleton_one_of_one_mem_boundedCardFamily_one`:
  cardinality-bounded regular families $\mathcal{A}_n$.
* `PaperLib.CombinatorialTsirelson.schreierSucc`,
  `PaperLib.CombinatorialTsirelson.schreierSucc_def`,
  `PaperLib.CombinatorialTsirelson.mem_schreierSucc_iff`,
  `PaperLib.CombinatorialTsirelson.empty_mem_schreierSucc`,
  `PaperLib.CombinatorialTsirelson.subset_schreierSucc`,
  `PaperLib.CombinatorialTsirelson.schreierSucc_mono`,
  `PaperLib.CombinatorialTsirelson.isHereditary_schreierSucc`,
  `PaperLib.CombinatorialTsirelson.isSpreading_schreierSucc`,
  `PaperLib.CombinatorialTsirelson.isCompactFamily_schreierSucc`,
  `PaperLib.CombinatorialTsirelson.isRegular_schreierSucc`,
  `PaperLib.CombinatorialTsirelson.eq_singleton_one_of_one_mem_schreierSucc`,
  `PaperLib.CombinatorialTsirelson.not_mem_schreierSucc_insert_of_maximal_blocks`:
  Schreier successor operation, preservation of regularity, and maximal-block obstruction.
* `PaperLib.CombinatorialTsirelson.schreierLimit`,
  `PaperLib.CombinatorialTsirelson.schreierLimit_def`,
  `PaperLib.CombinatorialTsirelson.mem_schreierLimit_iff`,
  `PaperLib.CombinatorialTsirelson.empty_mem_schreierLimit`,
  `PaperLib.CombinatorialTsirelson.subset_schreierLimit_one`,
  `PaperLib.CombinatorialTsirelson.schreierLimit_mono`,
  `PaperLib.CombinatorialTsirelson.isHereditary_schreierLimit`,
  `PaperLib.CombinatorialTsirelson.isSpreading_schreierLimit`,
  `PaperLib.CombinatorialTsirelson.isCompactFamily_schreierLimit`,
  `PaperLib.CombinatorialTsirelson.isRegular_schreierLimit`,
  `PaperLib.CombinatorialTsirelson.eq_singleton_one_of_one_mem_schreierLimit`:
  Schreier diagonal limit operation and preservation of regularity.
* `PaperLib.CombinatorialTsirelson.schreierOne`,
  `PaperLib.CombinatorialTsirelson.schreierOne_def`,
  `PaperLib.CombinatorialTsirelson.mem_schreierOne_iff`,
  `PaperLib.CombinatorialTsirelson.isRegular_schreierOne`,
  `PaperLib.CombinatorialTsirelson.empty_mem_schreierOne`,
  `PaperLib.CombinatorialTsirelson.singleton_mem_schreierOne`,
  `PaperLib.CombinatorialTsirelson.pair_mem_schreierOne`,
  `PaperLib.CombinatorialTsirelson.eq_singleton_one_of_one_mem_schreierOne`,
  `PaperLib.CombinatorialTsirelson.pair_two_three_mem_schreierOne`,
  `PaperLib.CombinatorialTsirelson.pair_one_two_notMem_schreierOne`:
  the first Schreier family $\mathcal{S}_1$ and concrete benchmark checks.

## References

- P. G. Casazza and T. J. Shura, *Tsirelson's Space*, Lecture Notes in Mathematics, Springer,
  1989. DOI: `10.1007/bfb0085267`.
- S. A. Argyros and A. Tolias, *Methods in the theory of hereditarily indecomposable Banach
  spaces*, Memoirs of the American Mathematical Society, vol. 170, no. 806, 2004.
  DOI: `10.1090/memo/0806`.
- J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977.
  DOI: `10.1007/978-3-642-66557-8`.
- F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Graduate Texts in Mathematics,
  Springer, 2016. DOI: `10.1007/978-3-319-31557-7`.
* Natalia Maślany, *Isometries of combinatorial Tsirelson spaces*, arXiv:2209.00113 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.CombinatorialTsirelson

/-! ### Block ordering and lower bounds on `Finset ℕ+` -/

section BlockOrder

/-- Strict block ordering `F < G` on finite subsets of `ℕ+`: every element of `F` is strictly
smaller than every element of `G`. -/
def FinsetLt (F G : Finset ℕ+) : Prop :=
  ∀ a ∈ F, ∀ b ∈ G, a < b

theorem finsetLt_iff {F G : Finset ℕ+} :
    FinsetLt F G ↔ ∀ a ∈ F, ∀ b ∈ G, a < b :=
  Iff.rfl

@[simp]
theorem finsetLt_empty_left (G : Finset ℕ+) : FinsetLt ∅ G :=
  fun _ ha ↦ (Finset.notMem_empty _ ha).elim

@[simp]
theorem finsetLt_empty_right (F : Finset ℕ+) : FinsetLt F ∅ :=
  fun _ _ _ hb ↦ (Finset.notMem_empty _ hb).elim

/-- Strictly ordered finite sets of positive integers are disjoint. -/
theorem FinsetLt.disjoint {F G : Finset ℕ+} (h : FinsetLt F G) : Disjoint F G :=
  Finset.disjoint_left.mpr fun a haF haG ↦ lt_irrefl a (h a haF a haG)

/-- Strict block ordering is downward-monotone in both arguments. -/
theorem FinsetLt.mono {F F' G G' : Finset ℕ+} (h : FinsetLt F G) (hF : F' ⊆ F) (hG : G' ⊆ G) :
    FinsetLt F' G' :=
  fun a ha b hb ↦ h a (hF ha) b (hG hb)

/-- Strict block ordering is transitive across a nonempty intermediate set. -/
theorem FinsetLt.trans {F G H : Finset ℕ+} (hFG : FinsetLt F G) (hGH : FinsetLt G H)
    (hG : G.Nonempty) : FinsetLt F H := by
  obtain ⟨g, hg⟩ := hG
  exact fun a ha c hc ↦ lt_trans (hFG a ha g hg) (hGH g hg c hc)

/-- For nonempty finite sets `F` and `G`, `FinsetLt F G` holds iff `F.max' < G.min'`. -/
theorem finsetLt_iff_max'_lt_min' {F G : Finset ℕ+} (hF : F.Nonempty) (hG : G.Nonempty) :
    FinsetLt F G ↔ F.max' hF < G.min' hG := by
  refine ⟨fun h ↦ h _ (Finset.max'_mem F hF) _ (Finset.min'_mem G hG), fun h a ha b hb ↦ ?_⟩
  exact lt_of_le_of_lt (Finset.le_max' F a ha) (lt_of_lt_of_le h (Finset.min'_le G b hb))

/-- Lower-bound relation `n ≤ F` on finite subsets of `ℕ+`: every element of `F` has natural-number
value at least `n`. -/
def NatLeFinset (n : ℕ) (F : Finset ℕ+) : Prop :=
  ∀ a ∈ F, n ≤ (a : ℕ)

theorem natLeFinset_iff {n : ℕ} {F : Finset ℕ+} :
    NatLeFinset n F ↔ ∀ a ∈ F, n ≤ (a : ℕ) :=
  Iff.rfl

@[simp]
theorem natLeFinset_empty (n : ℕ) : NatLeFinset n ∅ :=
  fun _ ha ↦ (Finset.notMem_empty _ ha).elim

/-- The lower-bound relation `NatLeFinset` is monotone in decreasing the bound and shrinking the
set. -/
theorem NatLeFinset.mono {m n : ℕ} {F G : Finset ℕ+} (h : NatLeFinset n F) (hmn : m ≤ n)
    (hGF : G ⊆ F) : NatLeFinset m G :=
  fun a ha ↦ le_trans hmn (h a (hGF ha))

/-- Every finite subset of `ℕ+` satisfies `NatLeFinset 1 F`. -/
@[simp]
theorem natLeFinset_one (F : Finset ℕ+) : NatLeFinset 1 F :=
  fun a _ ↦ a.pos

/-- For nonempty `F`, `NatLeFinset n F` holds iff `n` is at most the minimum of `F`. -/
theorem natLeFinset_iff_le_min' {n : ℕ} {F : Finset ℕ+} (hF : F.Nonempty) :
    NatLeFinset n F ↔ n ≤ (F.min' hF : ℕ) := by
  refine ⟨fun h ↦ h _ (Finset.min'_mem F hF), fun h a ha ↦ ?_⟩
  exact le_trans h (Finset.min'_le F a ha)

end BlockOrder

/-! ### Regular families of finite subsets of `ℕ+` -/

section RegularFamilies

private theorem image_orderEmbOfFin_eq {s : Finset ℕ+} {k : ℕ} (h : s.card = k) :
    Finset.univ.image (s.orderEmbOfFin h) = s := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem s h i
  · intro hx
    have hx' : x ∈ Set.range (s.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact hx'

/-- A family `ℱ` of finite subsets of `ℕ+` is **hereditary** if it is closed under subsets. -/
def IsHereditary (ℱ : Set (Finset ℕ+)) : Prop :=
  ∀ ⦃F G : Finset ℕ+⦄, F ∈ ℱ → G ⊆ F → G ∈ ℱ

theorem isHereditary_iff {ℱ : Set (Finset ℕ+)} :
    IsHereditary ℱ ↔ ∀ ⦃F G : Finset ℕ+⦄, F ∈ ℱ → G ⊆ F → G ∈ ℱ :=
  Iff.rfl

/-- A family `ℱ` of finite subsets of `ℕ+` is **spreading** if replacing the elements of any
`F ∈ ℱ` in increasing order by coordinatewise larger elements produces a set in `ℱ`. -/
def IsSpreading (ℱ : Set (Finset ℕ+)) : Prop :=
  ∀ ⦃F G : Finset ℕ+⦄, F ∈ ℱ → (h : F.card = G.card) →
    (∀ i : Fin F.card, F.orderEmbOfFin rfl i ≤ G.orderEmbOfFin h.symm i) → G ∈ ℱ

theorem isSpreading_iff {ℱ : Set (Finset ℕ+)} :
    IsSpreading ℱ ↔ ∀ ⦃F G : Finset ℕ+⦄, F ∈ ℱ → (h : F.card = G.card) →
      (∀ i : Fin F.card, F.orderEmbOfFin rfl i ≤ G.orderEmbOfFin h.symm i) → G ∈ ℱ :=
  Iff.rfl

/-- Spreading families are closed under coordinatewise non-decreasing replacements of strictly
increasing `Fin k`-tuples. -/
theorem IsSpreading.image_of_strictMono {ℱ : Set (Finset ℕ+)} (hℱ : IsSpreading ℱ) {k : ℕ}
    {f g : Fin k → ℕ+} (hf : StrictMono f) (hg : StrictMono g) (hle : ∀ i, f i ≤ g i)
    (hmem : Finset.univ.image f ∈ ℱ) : Finset.univ.image g ∈ ℱ := by
  set F := Finset.univ.image f
  set G := Finset.univ.image g
  have hFc : F.card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hGc : G.card = k := by
    rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin]
  have hcard : F.card = G.card := hFc.trans hGc.symm
  have hf_eq : f = F.orderEmbOfFin hFc :=
    Finset.orderEmbOfFin_unique hFc (fun i ↦ Finset.mem_image_of_mem f (Finset.mem_univ i)) hf
  have hg_eq : g = G.orderEmbOfFin hGc :=
    Finset.orderEmbOfFin_unique hGc (fun i ↦ Finset.mem_image_of_mem g (Finset.mem_univ i)) hg
  refine hℱ hmem hcard fun i ↦ ?_
  have h1 : F.orderEmbOfFin rfl i = f (i.cast hFc) := by
    rw [hf_eq, Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
    rfl
  have h2 : G.orderEmbOfFin hcard.symm i = g (i.cast hFc) := by
    rw [hg_eq, Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
    rfl
  rw [h1, h2]
  exact hle (i.cast hFc)

/-- Characterization of `IsSpreading` in terms of strictly increasing maps from `Fin k`. -/
theorem isSpreading_iff_strictMono {ℱ : Set (Finset ℕ+)} :
    IsSpreading ℱ ↔ ∀ ⦃k : ℕ⦄ ⦃f g : Fin k → ℕ+⦄, StrictMono f → StrictMono g →
      (∀ i, f i ≤ g i) → Finset.univ.image f ∈ ℱ → Finset.univ.image g ∈ ℱ := by
  refine ⟨fun h _ _ _ hf hg hle hmem ↦ h.image_of_strictMono hf hg hle hmem,
    fun h F G hF hcard hle ↦ ?_⟩
  have hFimg : Finset.univ.image (F.orderEmbOfFin rfl) = F := image_orderEmbOfFin_eq rfl
  have hGimg : Finset.univ.image (G.orderEmbOfFin hcard.symm) = G :=
    image_orderEmbOfFin_eq hcard.symm
  rw [← hGimg]
  exact h (F.orderEmbOfFin rfl).strictMono (G.orderEmbOfFin hcard.symm).strictMono hle
    (hFimg.symm ▸ hF)

/-- Spreading families are closed under images by inflationary functions that are strictly
increasing on `F`. -/
theorem IsSpreading.image_of_strictMonoOn {ℱ : Set (Finset ℕ+)} (hℱ : IsSpreading ℱ)
    {F : Finset ℕ+} (hF : F ∈ ℱ) {φ : ℕ+ → ℕ+} (hmono : StrictMonoOn φ (F : Set ℕ+))
    (hle : ∀ a ∈ F, a ≤ φ a) : F.image φ ∈ ℱ := by
  let f : Fin F.card → ℕ+ := F.orderEmbOfFin rfl
  have hf : StrictMono f := (F.orderEmbOfFin rfl).strictMono
  have hg : StrictMono (φ ∘ f) := fun i j hij ↦
    hmono (Finset.orderEmbOfFin_mem F rfl i) (Finset.orderEmbOfFin_mem F rfl j) (hf hij)
  have hFimg : Finset.univ.image f = F := image_orderEmbOfFin_eq rfl
  have hGimg : Finset.univ.image (φ ∘ f) = F.image φ := by
    rw [← Finset.image_image, hFimg]
  rw [← hGimg]
  exact hℱ.image_of_strictMono hf hg (fun i ↦ hle (f i) (Finset.orderEmbOfFin_mem F rfl i))
    (hFimg.symm ▸ hF)

/-- Characteristic function embedding `Finset ℕ+ → (ℕ+ → Bool)` into the Cantor space. -/
def charVec (F : Finset ℕ+) : ℕ+ → Bool :=
  fun n ↦ decide (n ∈ F)

/-- Definitional expansion of `PaperLib.CombinatorialTsirelson.charVec`. -/
theorem charVec_def (F : Finset ℕ+) : charVec F = fun n ↦ decide (n ∈ F) := by
  rfl

@[simp]
theorem charVec_apply (F : Finset ℕ+) (n : ℕ+) : charVec F n = decide (n ∈ F) := by
  rfl

/-- The characteristic-function embedding `charVec` is injective. -/
theorem charVec_injective : Function.Injective charVec := by
  intro F G h
  ext n
  have hn := congrFun h n
  simpa [charVec_apply] using hn

/-- A family `ℱ` of finite subsets of `ℕ+` is **compact** if its image under `charVec` is compact
in the product topology on the Cantor space `ℕ+ → Bool`. -/
def IsCompactFamily (ℱ : Set (Finset ℕ+)) : Prop :=
  IsCompact (charVec '' ℱ)

theorem isCompactFamily_iff {ℱ : Set (Finset ℕ+)} :
    IsCompactFamily ℱ ↔ IsCompact (charVec '' ℱ) :=
  Iff.rfl

/-- A family `ℱ` of finite subsets of `ℕ+` is **regular** if it is hereditary, spreading, and
compact in Cantor space. -/
def IsRegular (ℱ : Set (Finset ℕ+)) : Prop :=
  IsHereditary ℱ ∧ IsSpreading ℱ ∧ IsCompactFamily ℱ

theorem isRegular_iff {ℱ : Set (Finset ℕ+)} :
    IsRegular ℱ ↔ IsHereditary ℱ ∧ IsSpreading ℱ ∧ IsCompactFamily ℱ :=
  Iff.rfl

/-- A regular family is hereditary. -/
theorem IsRegular.hereditary {ℱ : Set (Finset ℕ+)} (h : IsRegular ℱ) : IsHereditary ℱ :=
  h.1

/-- A regular family is spreading. -/
theorem IsRegular.spreading {ℱ : Set (Finset ℕ+)} (h : IsRegular ℱ) : IsSpreading ℱ :=
  h.2.1

/-- A regular family is compact in Cantor space. -/
theorem IsRegular.compact {ℱ : Set (Finset ℕ+)} (h : IsRegular ℱ) : IsCompactFamily ℱ :=
  h.2.2

/-- Since the Cantor space `ℕ+ → Bool` is compact Hausdorff, a family `ℱ` is compact iff
`charVec '' ℱ` is closed in `ℕ+ → Bool`. -/
theorem isCompactFamily_iff_isClosed {ℱ : Set (Finset ℕ+)} :
    IsCompactFamily ℱ ↔ IsClosed (charVec '' ℱ) :=
  ⟨IsCompact.isClosed, IsClosed.isCompact⟩

private theorem exists_strictMono_mem_of_infinite {A : Set ℕ+} (hA : A.Infinite) :
    ∃ f : ℕ → ℕ+, StrictMono f ∧ ∀ k, f k ∈ A := by
  have hgt : ∀ n : ℕ+, ∃ a ∈ A, n < a := by
    intro n
    by_contra h
    push Not at h
    have hsub : A ⊆ Set.Iic n := fun a ha ↦ h a ha
    have hIic : (Set.Iic n : Set ℕ+).Finite := by
      have hfin : (Set.Iic (n : ℕ)).Finite := Set.finite_Iic (n : ℕ)
      exact hfin.preimage PNat.coe_injective.injOn
    exact hA (hIic.subset hsub)
  classical
  let step : {a : ℕ+ // a ∈ A} → {a : ℕ+ // a ∈ A} := fun x ↦
    ⟨Classical.choose (hgt x.val), (Classical.choose_spec (hgt x.val)).1⟩
  have hstep_lt : ∀ x : {a : ℕ+ // a ∈ A}, x.val < (step x).val := fun x ↦
    (Classical.choose_spec (hgt x.val)).2
  let x₀ : {a : ℕ+ // a ∈ A} :=
    ⟨Classical.choose hA.nonempty, Classical.choose_spec hA.nonempty⟩
  let seq : ℕ → {a : ℕ+ // a ∈ A} := Nat.rec x₀ (fun _ y ↦ step y)
  refine ⟨fun k ↦ (seq k).val, strictMono_nat_of_lt_succ fun k ↦ hstep_lt (seq k),
    fun k ↦ (seq k).property⟩

/-- A hereditary family `ℱ` is compact in Cantor space if and only if there is no strictly
increasing sequence `f : ℕ → ℕ+` all of whose finite initial segments lie in `ℱ`. -/
theorem isCompactFamily_iff_no_infinite_chain {ℱ : Set (Finset ℕ+)} (hher : IsHereditary ℱ) :
    IsCompactFamily ℱ ↔
      ¬ ∃ f : ℕ → ℕ+, StrictMono f ∧ ∀ k : ℕ, (Finset.range k).image f ∈ ℱ := by
  rw [isCompactFamily_iff_isClosed]
  constructor
  · intro hclosed ⟨f, hf, hmem⟩
    classical
    let x : ℕ+ → Bool := fun n ↦ decide (n ∈ Set.range f)
    have htend : Filter.Tendsto (fun k ↦ charVec ((Finset.range k).image f))
        Filter.atTop (nhds x) := by
      rw [tendsto_pi_nhds]
      intro n
      refine tendsto_atTop_of_eventually_const (i₀ := ?_) ?_
      · exact if h : n ∈ Set.range f then Classical.choose h + 1 else 0
      · intro k hk
        simp only [charVec_apply, x]
        by_cases hn : n ∈ Set.range f
        · rw [dite_eq_left hn] at hk
          have hchoose : f (Classical.choose hn) = n := Classical.choose_spec hn
          have hmem_img : n ∈ (Finset.range k).image f :=
            Finset.mem_image.mpr ⟨Classical.choose hn, Finset.mem_range.mpr (by omega), hchoose⟩
          simp [hmem_img, hn]
        · have hnot : n ∉ (Finset.range k).image f := by
            intro h
            rcases Finset.mem_image.mp h with ⟨m, _, rfl⟩
            exact hn ⟨m, rfl⟩
          simp [hnot, hn]
    have hx : x ∈ charVec '' ℱ :=
      hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ ⟨_, hmem k, rfl⟩)
    rcases hx with ⟨F, _, hFx⟩
    have hsub : Set.range f ⊆ (F : Set ℕ+) := by
      rintro _ ⟨m, rfl⟩
      have hm := congrFun hFx (f m)
      have htrue : x (f m) = true := by simp [x]
      rw [htrue, charVec_apply, decide_eq_true_eq] at hm
      exact hm
    exact (Set.infinite_range_of_injective hf.injective) (F.finite_toSet.subset hsub)
  · intro hno
    rw [← closure_subset_iff_isClosed]
    intro x hx
    let A : Set ℕ+ := {n : ℕ+ | x n = true}
    have hfin_mem : ∀ F : Finset ℕ+, (F : Set ℕ+) ⊆ A → F ∈ ℱ := by
      intro F hFA
      let U : Set (ℕ+ → Bool) := Set.pi (F : Set ℕ+) (fun n ↦ {x n})
      have hU : U ∈ nhds x :=
        set_pi_mem_nhds F.finite_toSet fun n _ ↦ (isOpen_discrete {x n}).mem_nhds rfl
      rcases mem_closure_iff_nhds.mp hx U hU with ⟨y, hyU, G, hG, rfl⟩
      have hFG : F ⊆ G := by
        intro n hnF
        have hyn : charVec G n = x n := hyU n hnF
        have hxn : x n = true := hFA hnF
        rw [hxn, charVec_apply, decide_eq_true_eq] at hyn
        exact hyn
      exact hher hG hFG
    have hAfin : A.Finite := by
      by_contra hAinf
      obtain ⟨f, hf, hfA⟩ := exists_strictMono_mem_of_infinite hAinf
      refine hno ⟨f, hf, fun k ↦ hfin_mem ((Finset.range k).image f) ?_⟩
      intro n hn
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hn) with ⟨m, _, rfl⟩
      exact hfA m
    refine ⟨hAfin.toFinset, hfin_mem hAfin.toFinset (by simp [Set.Finite.coe_toFinset]), ?_⟩
    funext n
    simp only [charVec_apply, Set.Finite.mem_toFinset, A, Set.mem_ofPred_eq, Bool.decide_eq_true]

/-- A set `F ∈ ℱ` is **maximal** in `ℱ` if no element strictly greater than all elements of `F`
can be adjoined while remaining in `ℱ`. -/
def IsMaximal (ℱ : Set (Finset ℕ+)) (F : Finset ℕ+) : Prop :=
  F ∈ ℱ ∧ ∀ n : ℕ+, (∀ a ∈ F, a < n) → insert n F ∉ ℱ

theorem isMaximal_iff {ℱ : Set (Finset ℕ+)} {F : Finset ℕ+} :
    IsMaximal ℱ F ↔ F ∈ ℱ ∧ ∀ n : ℕ+, (∀ a ∈ F, a < n) → insert n F ∉ ℱ :=
  Iff.rfl

/-- In a spreading family, a nonempty maximal set `M` cannot remain in the family after adjoining
an element strictly smaller than every element of `M`. -/
theorem IsMaximal.not_insert_of_lt {ℱ : Set (Finset ℕ+)} (hsp : IsSpreading ℱ)
    {M : Finset ℕ+} (hM : IsMaximal ℱ M) (hMne : M.Nonempty) {z : ℕ+} (hz : ∀ a ∈ M, z < a) :
    insert z M ∉ ℱ := by
  intro hins
  let k := M.card
  have hk : 0 < k := Finset.card_pos.mpr hMne
  let e : Fin k ↪o ℕ+ := M.orderEmbOfFin rfl
  let b : ℕ+ := ⟨(M.max' hMne : ℕ) + 1, Nat.succ_pos _⟩
  have hb : ∀ a ∈ M, a < b := fun a ha ↦
    Nat.lt_succ_of_le (Finset.le_max' M a ha)
  let f : Fin (k + 1) → ℕ+ := fun i ↦
    if _hi : i.val = 0 then z else e ⟨i.val - 1, by omega⟩
  let g : Fin (k + 1) → ℕ+ := fun i ↦
    if hi : i.val < k then e ⟨i.val, hi⟩ else b
  have hf : StrictMono f := by
    intro i j hij
    dsimp only [f]
    split_ifs with hi hj hj
    · omega
    · exact hz _ (Finset.orderEmbOfFin_mem M rfl _)
    · omega
    · exact e.strictMono (by exact Fin.mk_lt_mk.mpr (by omega))
  have hg : StrictMono g := by
    intro i j hij
    dsimp only [g]
    split_ifs with hi hj hj
    · exact e.strictMono (Fin.mk_lt_mk.mpr hij)
    · exact hb _ (Finset.orderEmbOfFin_mem M rfl _)
    · omega
    · omega
  have hle : ∀ i : Fin (k + 1), f i ≤ g i := by
    intro i
    dsimp only [f, g]
    split_ifs with hi hk_i hk_i
    · exact le_of_lt (hz _ (Finset.orderEmbOfFin_mem M rfl _))
    · omega
    · exact le_of_lt (e.strictMono (Fin.mk_lt_mk.mpr (by omega)))
    · exact le_of_lt (hb _ (Finset.orderEmbOfFin_mem M rfl _))
  have hf_img : Finset.univ.image f = insert z M := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [f]
      split_ifs with hi
      · exact Or.inl rfl
      · exact Or.inr (Finset.orderEmbOfFin_mem M rfl _)
    · rintro (rfl | hxM)
      · exact ⟨⟨0, Nat.succ_pos _⟩, by simp [f]⟩
      · have hx : x ∈ Finset.univ.image e := by
          rw [image_orderEmbOfFin_eq rfl]
          exact hxM
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        exact ⟨⟨r.val + 1, by omega⟩, by simp [f]⟩
  have hg_img : Finset.univ.image g = insert b M := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [g]
      split_ifs with hi
      · exact Or.inr (Finset.orderEmbOfFin_mem M rfl _)
      · exact Or.inl rfl
    · rintro (rfl | hxM)
      · exact ⟨⟨k, Nat.lt_succ_self k⟩, by simp [g]⟩
      · have hx : x ∈ Finset.univ.image e := by
          rw [image_orderEmbOfFin_eq rfl]
          exact hxM
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        exact ⟨⟨r.val, by omega⟩, by simp [g, r.isLt]⟩
  have hb_mem : insert b M ∈ ℱ := by
    rw [← hg_img]
    exact hsp.image_of_strictMono hf hg hle (hf_img.symm ▸ hins)
  exact hM.2 b hb hb_mem

end RegularFamilies

/-! ### Cardinality-bounded families $\mathcal{A}_n$ -/

section BoundedCardFamily

/-- The cardinality-bounded family
$\mathcal{A}_n = \{F \in [\mathbb{N}_+]^{<\omega} \mid |F| \le n\}$. -/
def boundedCardFamily (n : ℕ) : Set (Finset ℕ+) :=
  {F : Finset ℕ+ | F.card ≤ n}

/-- Definitional expansion of `PaperLib.CombinatorialTsirelson.boundedCardFamily`. -/
theorem boundedCardFamily_def (n : ℕ) :
    boundedCardFamily n = {F : Finset ℕ+ | F.card ≤ n} := by
  rfl

@[simp]
theorem mem_boundedCardFamily_iff {n : ℕ} {F : Finset ℕ+} :
    F ∈ boundedCardFamily n ↔ F.card ≤ n :=
  Iff.rfl

/-- Every cardinality-bounded family $\mathcal{A}_n$ is regular. -/
theorem isRegular_boundedCardFamily (n : ℕ) : IsRegular (boundedCardFamily n) := by
  have hher : IsHereditary (boundedCardFamily n) := fun F G hF hGF ↦
    le_trans (Finset.card_le_card hGF) hF
  have hsp : IsSpreading (boundedCardFamily n) := fun F G hF hcard _ ↦ by
    rw [mem_boundedCardFamily_iff, ← hcard]
    exact hF
  have hcomp : IsCompactFamily (boundedCardFamily n) := by
    rw [isCompactFamily_iff_no_infinite_chain hher]
    rintro ⟨f, hf, hmem⟩
    have hle : ((Finset.range (n + 1)).image f).card ≤ n := hmem (n + 1)
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range] at hle
    omega
  exact ⟨hher, hsp, hcomp⟩

/-- The empty set belongs to `boundedCardFamily n` for every `n`. -/
theorem empty_mem_boundedCardFamily (n : ℕ) : (∅ : Finset ℕ+) ∈ boundedCardFamily n := by
  simp

/-- Every singleton belongs to `boundedCardFamily n` whenever `1 ≤ n`. -/
theorem singleton_mem_boundedCardFamily {n : ℕ} (hn : 1 ≤ n) (a : ℕ+) :
    ({a} : Finset ℕ+) ∈ boundedCardFamily n := by
  simpa using hn

/-- Any member of `boundedCardFamily 1` containing `1` must equal `{1}`. -/
theorem eq_singleton_one_of_one_mem_boundedCardFamily_one {F : Finset ℕ+}
    (hF : F ∈ boundedCardFamily 1) (h1 : (1 : ℕ+) ∈ F) : F = {1} :=
  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h1) (by simpa using hF)).symm

end BoundedCardFamily

/-! ### Schreier successor and limit operations -/

section SchreierOperations

/-- The Schreier successor operation on a family `ℱ` of finite subsets of `ℕ+`: `F ∈ schreierSucc ℱ`
iff `F = ∅` or `F` is a union of `d ≥ 1` consecutive nonempty sets `S 0 < S 1 < ⋯ < S (d - 1)` in
`ℱ` with `d ≤ a` for all `a ∈ S 0`. -/
def schreierSucc (ℱ : Set (Finset ℕ+)) : Set (Finset ℕ+) :=
  {F : Finset ℕ+ | F = ∅ ∨ ∃ (d : ℕ) (S : Fin d → Finset ℕ+) (hd : 1 ≤ d),
    (∀ i, (S i).Nonempty) ∧ (∀ i, S i ∈ ℱ) ∧
    (∀ a ∈ S ⟨0, hd⟩, d ≤ (a : ℕ)) ∧
    (∀ ⦃i j : Fin d⦄, i < j → FinsetLt (S i) (S j)) ∧
    F = Finset.univ.biUnion S}

/-- Definitional expansion of `PaperLib.CombinatorialTsirelson.schreierSucc`. -/
theorem schreierSucc_def (ℱ : Set (Finset ℕ+)) :
    schreierSucc ℱ = {F : Finset ℕ+ | F = ∅ ∨ ∃ (d : ℕ) (S : Fin d → Finset ℕ+) (hd : 1 ≤ d),
      (∀ i, (S i).Nonempty) ∧ (∀ i, S i ∈ ℱ) ∧
      (∀ a ∈ S ⟨0, hd⟩, d ≤ (a : ℕ)) ∧
      (∀ ⦃i j : Fin d⦄, i < j → FinsetLt (S i) (S j)) ∧
      F = Finset.univ.biUnion S} := by
  rfl

theorem mem_schreierSucc_iff {ℱ : Set (Finset ℕ+)} {F : Finset ℕ+} :
    F ∈ schreierSucc ℱ ↔ F = ∅ ∨ ∃ (d : ℕ) (S : Fin d → Finset ℕ+) (hd : 1 ≤ d),
      (∀ i, (S i).Nonempty) ∧ (∀ i, S i ∈ ℱ) ∧
      (∀ a ∈ S ⟨0, hd⟩, d ≤ (a : ℕ)) ∧
      (∀ ⦃i j : Fin d⦄, i < j → FinsetLt (S i) (S j)) ∧
      F = Finset.univ.biUnion S :=
  Iff.rfl

@[simp]
theorem empty_mem_schreierSucc (ℱ : Set (Finset ℕ+)) : (∅ : Finset ℕ+) ∈ schreierSucc ℱ :=
  Or.inl rfl

/-- Every family `ℱ` is contained in its Schreier successor `schreierSucc ℱ`. -/
theorem subset_schreierSucc (ℱ : Set (Finset ℕ+)) : ℱ ⊆ schreierSucc ℱ := by
  intro F hF
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact empty_mem_schreierSucc ℱ
  · refine Or.inr ⟨1, fun _ ↦ F, le_rfl, fun _ ↦ hne, fun _ ↦ hF, fun a _ ↦ a.pos,
      fun i j hij ↦ (lt_irrefl _ (Subsingleton.elim i j ▸ hij)).elim, by simp⟩

/-- The Schreier successor operation is monotone with respect to inclusion. -/
theorem schreierSucc_mono {ℱ 𝒢 : Set (Finset ℕ+)} (h : ℱ ⊆ 𝒢) :
    schreierSucc ℱ ⊆ schreierSucc 𝒢 := by
  rintro F (rfl | ⟨d, S, hd, hne, hmem, hlow, hlt, hU⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨d, S, hd, hne, fun i ↦ h (hmem i), hlow, hlt, hU⟩

private theorem natLeFinset_of_ordered_blocks {d : ℕ} (hd : 1 ≤ d) {S : Fin d → Finset ℕ+}
    (hne : ∀ i, (S i).Nonempty) (hlow : ∀ a ∈ S ⟨0, hd⟩, d ≤ (a : ℕ))
    (hlt : ∀ ⦃i j : Fin d⦄, i < j → FinsetLt (S i) (S j)) (i : Fin d) :
    NatLeFinset d (S i) := by
  intro a ha
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hd⟩ := Fin.ext hi
    exact hlow a (hi0 ▸ ha)
  · obtain ⟨b, hb⟩ := hne ⟨0, hd⟩
    have hlt0 : (⟨0, hd⟩ : Fin d) < i := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi)
    exact le_trans (hlow b hb) (le_of_lt (hlt hlt0 b hb a ha))

private theorem restrict_ordered_blocks {ℱ : Set (Finset ℕ+)} (hher : IsHereditary ℱ)
    {d : ℕ} {S : Fin d → Finset ℕ+} (hmem : ∀ i, S i ∈ ℱ)
    (hlt : ∀ ⦃i j : Fin d⦄, i < j → FinsetLt (S i) (S j))
    {G : Finset ℕ+} (hGne : G.Nonempty) (hGsub : G ⊆ Finset.univ.biUnion S) :
    ∃ (d' : ℕ) (_ : 1 ≤ d') (T : Fin d' → Finset ℕ+),
      d' ≤ d ∧ (∀ k, (T k).Nonempty) ∧ (∀ k, T k ∈ ℱ) ∧
      (∀ k, ∃ i : Fin d, T k ⊆ S i) ∧
      (∀ ⦃k l : Fin d'⦄, k < l → FinsetLt (T k) (T l)) ∧
      G = Finset.univ.biUnion T := by
  let I : Finset (Fin d) := Finset.univ.filter fun i ↦ (G ∩ S i).Nonempty
  have hIne : I.Nonempty := by
    obtain ⟨x, hxG⟩ := hGne
    rcases Finset.mem_biUnion.mp (hGsub hxG) with ⟨i, _, hxi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, Finset.mem_inter.mpr ⟨hxG, hxi⟩⟩⟩⟩
  let d' := I.card
  have hd' : 1 ≤ d' := Finset.card_pos.mpr hIne
  have hd'le : d' ≤ d := by
    simpa [d'] using I.card_le_univ
  let e : Fin d' ↪o Fin d := I.orderEmbOfFin rfl
  let T : Fin d' → Finset ℕ+ := fun k ↦ G ∩ S (e k)
  refine ⟨d', hd', T, hd'le, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hk : e k ∈ I := Finset.orderEmbOfFin_mem I rfl k
    exact (Finset.mem_filter.mp hk).2
  · intro k
    exact hher (hmem (e k)) Finset.inter_subset_right
  · intro k
    exact ⟨e k, Finset.inter_subset_right⟩
  · intro k l hkl
    exact (hlt (e.strictMono hkl)).mono Finset.inter_subset_right Finset.inter_subset_right
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, T, Finset.mem_inter]
    constructor
    · intro hxG
      rcases Finset.mem_biUnion.mp (hGsub hxG) with ⟨i, _, hxi⟩
      have hiI : i ∈ I :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, Finset.mem_inter.mpr ⟨hxG, hxi⟩⟩⟩
      have hiimg : i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hiI
      rcases hiimg with ⟨k, rfl⟩
      exact ⟨k, hxG, hxi⟩
    · rintro ⟨_, hxG, _⟩
      exact hxG

/-- The Schreier successor of a hereditary family is hereditary. -/
theorem isHereditary_schreierSucc {ℱ : Set (Finset ℕ+)} (hher : IsHereditary ℱ) :
    IsHereditary (schreierSucc ℱ) := by
  intro F G hF hGF
  rcases G.eq_empty_or_nonempty with rfl | hGne
  · exact empty_mem_schreierSucc ℱ
  · rcases hF with rfl | ⟨d, S, hd, hne, hmem, hlow, hlt, hU⟩
    · exact (hGne.ne_empty (Finset.subset_empty.mp hGF)).elim
    · obtain ⟨d', hd', T, hd'le, hTne, hTmem, hTsub, hTlt, hGU⟩ :=
        restrict_ordered_blocks hher hmem hlt hGne (hU ▸ hGF)
      refine Or.inr ⟨d', T, hd', hTne, hTmem, ?_, hTlt, hGU⟩
      intro a ha
      obtain ⟨i, hi⟩ := hTsub ⟨0, hd'⟩
      exact le_trans hd'le (natLeFinset_of_ordered_blocks hd hne hlow hlt i a (hi ha))

/-- The Schreier successor of a spreading family is spreading. -/
theorem isSpreading_schreierSucc {ℱ : Set (Finset ℕ+)} (hsp : IsSpreading ℱ) :
    IsSpreading (schreierSucc ℱ) := by
  intro F G hF hcard hle
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · have hGempty : G = ∅ := Finset.card_eq_zero.mp (by simpa using hcard.symm)
    exact hGempty ▸ empty_mem_schreierSucc ℱ
  · rcases hF with rfl | ⟨d, S, hd, hne, hmem, hlow, hlt, hU⟩
    · exact (hFne.ne_empty rfl).elim
    · let eF : Fin F.card ≃o F := F.orderIsoOfFin rfl
      let eG : Fin F.card ↪o ℕ+ := G.orderEmbOfFin hcard.symm
      let φ : ℕ+ → ℕ+ := fun a ↦ if ha : a ∈ F then eG (eF.symm ⟨a, ha⟩) else a
      have hφ_mono : StrictMonoOn φ (F : Set ℕ+) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe] at ha hb
        dsimp only [φ]
        rw [dite_eq_left ha, dite_eq_left hb]
        exact eG.strictMono (eF.symm.strictMono (Subtype.mk_lt_mk.mpr hab))
      have hφ_le : ∀ a ∈ F, a ≤ φ a := by
        intro a ha
        dsimp only [φ]
        rw [dite_eq_left ha]
        have h1 : F.orderEmbOfFin rfl (eF.symm ⟨a, ha⟩) = a := by
          change (eF (eF.symm ⟨a, ha⟩) : ℕ+) = a
          simp
        simpa [h1] using hle (eF.symm ⟨a, ha⟩)
      have hφ_img : F.image φ = G := by
        ext b
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨a, ha, rfl⟩
          dsimp only [φ]
          rw [dite_eq_left ha]
          exact Finset.orderEmbOfFin_mem G hcard.symm _
        · intro hb
          have hb' : b ∈ Finset.univ.image eG := by
            rw [image_orderEmbOfFin_eq hcard.symm]
            exact hb
          rcases Finset.mem_image.mp hb' with ⟨i, _, rfl⟩
          refine ⟨(eF i : ℕ+), (eF i).property, ?_⟩
          dsimp only [φ]
          rw [dite_eq_left (eF i).property]
          simp
      have hSsub : ∀ i, S i ⊆ F := fun i a ha ↦ by
        rw [hU]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩
      refine Or.inr ⟨d, fun i ↦ (S i).image φ, hd, fun i ↦ (hne i).image φ, ?_, ?_, ?_, ?_⟩
      · intro i
        exact hsp.image_of_strictMonoOn (hmem i) (hφ_mono.mono (Finset.coe_subset.mpr (hSsub i)))
          (fun a ha ↦ hφ_le a (hSsub i ha))
      · intro b hb
        rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
        exact le_trans (hlow a ha) (hφ_le a (hSsub ⟨0, hd⟩ ha))
      · intro i j hij x hx y hy
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        exact hφ_mono (hSsub i ha) (hSsub j hb) (hlt hij a ha b hb)
      · rw [← hφ_img, hU]
        ext y
        simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, ⟨i, hxi⟩, rfl⟩
          exact ⟨i, x, hxi, rfl⟩
        · rintro ⟨i, x, hxi, rfl⟩
          exact ⟨x, ⟨i, hxi⟩, rfl⟩

private theorem no_infinite_chain_bounded_blocks {ℱ : Set (Finset ℕ+)}
    (hher : IsHereditary ℱ) (hcomp : IsCompactFamily ℱ) :
    ∀ m : ℕ, ¬ ∃ g : ℕ → ℕ+, StrictMono g ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (d : ℕ) (S : Fin d → Finset ℕ+),
        d ≤ m ∧ (∀ i, (S i).Nonempty) ∧ (∀ i, S i ∈ ℱ) ∧
        (∀ ⦃i j : Fin d⦄, i < j → FinsetLt (S i) (S j)) ∧
        (Finset.range k).image g = Finset.univ.biUnion S := by
  intro m
  induction m with
  | zero =>
    rintro ⟨g, _, hdecomp⟩
    obtain ⟨d, S, hd0, _, _, _, hU⟩ := hdecomp 1 le_rfl
    have hd : d = 0 := Nat.le_zero.mp hd0
    subst hd
    have h0 : g 0 ∈ (Finset.range 1).image g :=
      Finset.mem_image_of_mem g (Finset.mem_range.mpr Nat.zero_lt_one)
    rw [hU] at h0
    simp at h0
  | succ m ih =>
    rintro ⟨g, hg, hdecomp⟩
    have hnotall : ¬ ∀ N : ℕ, (Finset.range N).image g ∈ ℱ := fun hall ↦
      (isCompactFamily_iff_no_infinite_chain hher).mp hcomp ⟨g, hg, hall⟩
    push Not at hnotall
    obtain ⟨R, hR⟩ := hnotall
    refine ih ⟨fun t ↦ g (t + R), fun a b hab ↦ hg (Nat.add_lt_add_right hab R), fun k hk ↦ ?_⟩
    obtain ⟨d, S, hdm, _, hSmem, hSlt, hU⟩ := hdecomp (k + R) (by omega)
    have hdpos : 0 < d := by
      by_contra hd0
      have hd : d = 0 := by omega
      subst hd
      have h0 : g 0 ∈ (Finset.range (k + R)).image g :=
        Finset.mem_image_of_mem g (Finset.mem_range.mpr (by omega))
      rw [hU] at h0
      simp at h0
    have hnotS0 : ∀ t < k, g (t + R) ∉ S ⟨0, hdpos⟩ := by
      intro t _ht hmem0
      apply hR
      refine hher (hSmem ⟨0, hdpos⟩) ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      have hs_lt : s < k + R := by
        have := Finset.mem_range.mp hs
        omega
      have hs_in : g s ∈ Finset.univ.biUnion S := by
        rw [← hU]
        exact Finset.mem_image_of_mem g (Finset.mem_range.mpr hs_lt)
      rcases Finset.mem_biUnion.mp hs_in with ⟨i, _, hsi⟩
      by_cases hi : i.val = 0
      · exact (Fin.ext hi : i = ⟨0, hdpos⟩) ▸ hsi
      · have hlt0 : (⟨0, hdpos⟩ : Fin d) < i := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi)
        have hgt : g (t + R) < g s := hSlt hlt0 _ hmem0 _ hsi
        have hle : g s ≤ g (t + R) := hg.monotone (by have := Finset.mem_range.mp hs; omega)
        exact (not_lt_of_ge hle hgt).elim
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    let S' : Fin d' → Finset ℕ+ := fun j ↦ S j.succ
    have hsub : (Finset.range k).image (fun t ↦ g (t + R)) ⊆ Finset.univ.biUnion S' := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have ht' : t < k := Finset.mem_range.mp ht
      have hxin : g (t + R) ∈ Finset.univ.biUnion S := by
        rw [← hU]
        exact Finset.mem_image_of_mem g (Finset.mem_range.mpr (by omega))
      rcases Finset.mem_biUnion.mp hxin with ⟨i, _, hxi⟩
      refine Fin.cases ?_ (fun j hxj ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxj⟩) i hxi
      intro hx0
      exact (hnotS0 t ht' hx0).elim
    have hGne : ((Finset.range k).image (fun t ↦ g (t + R))).Nonempty :=
      ⟨g (0 + R), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
    obtain ⟨d'', _, T, hd''le, hTne, hTmem, _, hTlt, hTU⟩ :=
      restrict_ordered_blocks hher (fun j ↦ hSmem j.succ)
        (fun i j hij ↦ hSlt (Fin.succ_lt_succ_iff.mpr hij)) hGne hsub
    exact ⟨d'', T, by omega, hTne, hTmem, hTlt, hTU⟩

/-- The Schreier successor of a hereditary compact family is compact in Cantor space. -/
theorem isCompactFamily_schreierSucc {ℱ : Set (Finset ℕ+)} (hher : IsHereditary ℱ)
    (hcomp : IsCompactFamily ℱ) : IsCompactFamily (schreierSucc ℱ) := by
  rw [isCompactFamily_iff_no_infinite_chain (isHereditary_schreierSucc hher)]
  rintro ⟨f, hf, hmem⟩
  refine no_infinite_chain_bounded_blocks hher hcomp (f 0 : ℕ) ⟨f, hf, fun k hk ↦ ?_⟩
  have hne : ((Finset.range k).image f).Nonempty :=
    ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))⟩
  rcases hmem k with hemp | ⟨d, S, hd, hSne, hSmem, hSlow, hSlt, hU⟩
  · exact (hne.ne_empty hemp).elim
  · have hf0_mem : f 0 ∈ S ⟨0, hd⟩ := by
      have hf0 : f 0 ∈ Finset.univ.biUnion S := by
        rw [← hU]
        exact Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))
      rcases Finset.mem_biUnion.mp hf0 with ⟨i, _, hi⟩
      by_cases hi0 : i.val = 0
      · exact (Fin.ext hi0 : i = ⟨0, hd⟩) ▸ hi
      · obtain ⟨a, ha⟩ := hSne ⟨0, hd⟩
        have haU : a ∈ (Finset.range k).image f := by
          rw [hU]
          exact Finset.mem_biUnion.mpr ⟨⟨0, hd⟩, Finset.mem_univ _, ha⟩
        rcases Finset.mem_image.mp haU with ⟨m, _, rfl⟩
        have hlt0 : (⟨0, hd⟩ : Fin d) < i := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi0)
        exact (not_lt_of_ge (hf.monotone (Nat.zero_le m)) (hSlt hlt0 _ ha _ hi)).elim
    exact ⟨d, S, hSlow (f 0) hf0_mem, hSne, hSmem, hSlt, hU⟩

/-- The Schreier successor of a regular family is regular. -/
theorem isRegular_schreierSucc {ℱ : Set (Finset ℕ+)} (hℱ : IsRegular ℱ) :
    IsRegular (schreierSucc ℱ) :=
  ⟨isHereditary_schreierSucc hℱ.hereditary, isSpreading_schreierSucc hℱ.spreading,
    isCompactFamily_schreierSucc hℱ.hereditary hℱ.compact⟩

/-- If every member of `ℱ` containing `1` equals `{1}`, the same property holds for
`schreierSucc ℱ`. -/
theorem eq_singleton_one_of_one_mem_schreierSucc {ℱ : Set (Finset ℕ+)}
    (h1 : ∀ S ∈ ℱ, (1 : ℕ+) ∈ S → S = {1}) {F : Finset ℕ+} (hF : F ∈ schreierSucc ℱ)
    (hmem : (1 : ℕ+) ∈ F) : F = {1} := by
  rcases hF with rfl | ⟨d, S, hd, hSne, hSmem, hSlow, hSlt, hU⟩
  · exact (Finset.notMem_empty _ hmem).elim
  · have h1_in_0 : (1 : ℕ+) ∈ S ⟨0, hd⟩ := by
      have h1U : (1 : ℕ+) ∈ Finset.univ.biUnion S := hU ▸ hmem
      rcases Finset.mem_biUnion.mp h1U with ⟨i, _, hi⟩
      by_cases hi0 : i.val = 0
      · exact (Fin.ext hi0 : i = ⟨0, hd⟩) ▸ hi
      · obtain ⟨a, ha⟩ := hSne ⟨0, hd⟩
        have hlt0 : (⟨0, hd⟩ : Fin d) < i := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi0)
        have ha1 : a < 1 := hSlt hlt0 a ha 1 hi
        have hpos : 1 ≤ (a : ℕ) := a.pos
        exact (not_lt_of_ge hpos ha1).elim
    have hd1 : d = 1 := le_antisymm (hSlow 1 h1_in_0) hd
    subst hd1
    have hFS : F = S ⟨0, Nat.zero_lt_one⟩ := by
      rw [hU]
      ext x
      simp
    rw [hFS]
    exact h1 _ (hSmem ⟨0, Nat.zero_lt_one⟩) h1_in_0

/-- Maximal-block obstruction for `schreierSucc`: if `M 0 < M 1 < ⋯ < M (n - 1)` are `n ≥ 1`
nonempty consecutive maximal sets in a hereditary spreading family `ℱ`, and `j : ℕ+` satisfies
`j ≤ n` and `j < a` for all `a ∈ M 0`, then `insert j (⋃ r, M r) ∉ schreierSucc ℱ`. -/
theorem not_mem_schreierSucc_insert_of_maximal_blocks {ℱ : Set (Finset ℕ+)}
    (hher : IsHereditary ℱ) (hsp : IsSpreading ℱ) {n : ℕ} (hn : 1 ≤ n)
    {M : Fin n → Finset ℕ+} (hne : ∀ r, (M r).Nonempty) (hmax : ∀ r, IsMaximal ℱ (M r))
    (hlt : ∀ ⦃r s : Fin n⦄, r < s → FinsetLt (M r) (M s))
    {j : ℕ+} (hj : (j : ℕ) ≤ n) (hjlt : ∀ a ∈ M ⟨0, hn⟩, j < a) :
    insert j (Finset.univ.biUnion M) ∉ schreierSucc ℱ := by
  set A := insert j (Finset.univ.biUnion M)
  intro hA
  rcases hA with hemp | ⟨d, S, hd, hSne, hSmem, hSlow, hSlt, hU⟩
  · exact (Finset.insert_nonempty j _).ne_empty hemp
  · have hj_lt_M : ∀ (r : Fin n), ∀ a ∈ M r, j < a := by
      intro r a ha
      by_cases hr : r.val = 0
      · exact hjlt a ((Fin.ext hr : r = ⟨0, hn⟩) ▸ ha)
      · obtain ⟨b, hb⟩ := hne ⟨0, hn⟩
        exact lt_trans (hjlt b hb) (hlt (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hr)) b hb a ha)
    have hj_le_A : ∀ x ∈ A, j ≤ x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxU
      · exact le_rfl
      · rcases Finset.mem_biUnion.mp hxU with ⟨r, _, hxr⟩
        exact le_of_lt (hj_lt_M r x hxr)
    have hj_in_S0 : j ∈ S ⟨0, hd⟩ := by
      have hjU : j ∈ Finset.univ.biUnion S := hU ▸ Finset.mem_insert_self j _
      rcases Finset.mem_biUnion.mp hjU with ⟨i, _, hji⟩
      by_cases hi0 : i.val = 0
      · exact (Fin.ext hi0 : i = ⟨0, hd⟩) ▸ hji
      · obtain ⟨a, ha⟩ := hSne ⟨0, hd⟩
        have haA : a ∈ A := hU ▸ Finset.mem_biUnion.mpr ⟨⟨0, hd⟩, Finset.mem_univ _, ha⟩
        exact (not_lt_of_ge (hj_le_A a haA)
          (hSlt (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi0)) a ha j hji)).elim
    have hdn : d ≤ n := le_trans (hSlow j hj_in_S0) hj
    have hstep : ∀ (k : ℕ) (hkd : k < d),
        (S ⟨k, hkd⟩).max' (hSne ⟨k, hkd⟩) < (M ⟨k, lt_of_lt_of_le hkd hdn⟩).max'
          (hne ⟨k, lt_of_lt_of_le hkd hdn⟩) := by
      intro k
      induction k with
      | zero =>
        intro hkd
        by_contra hnot
        push Not at hnot
        have hsub : insert j (M ⟨0, hn⟩) ⊆ S ⟨0, hkd⟩ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxM
          · exact hj_in_S0
          · have hxU : x ∈ Finset.univ.biUnion S := by
              rw [← hU]
              exact Finset.mem_insert_of_mem
                (Finset.mem_biUnion.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, hxM⟩)
            rcases Finset.mem_biUnion.mp hxU with ⟨i, _, hxi⟩
            by_cases hi0 : i.val = 0
            · exact (Fin.ext hi0 : i = ⟨0, hkd⟩) ▸ hxi
            · have hlt0 : (⟨0, hkd⟩ : Fin d) < i := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi0)
              have hlt_x : (S ⟨0, hkd⟩).max' (hSne ⟨0, hkd⟩) < x :=
                hSlt hlt0 _ (Finset.max'_mem _ _) x hxi
              have hle_x : x ≤ (S ⟨0, hkd⟩).max' (hSne ⟨0, hkd⟩) :=
                le_trans (Finset.le_max' (M ⟨0, hn⟩) x hxM) hnot
              exact (not_lt_of_ge hle_x hlt_x).elim
        exact (hmax ⟨0, hn⟩).not_insert_of_lt hsp (hne ⟨0, hn⟩) hjlt
          (hher (hSmem ⟨0, hkd⟩) hsub)
      | succ k ih =>
        intro hkd
        have hk_prev : k < d := Nat.lt_of_succ_lt hkd
        have hprev := ih hk_prev
        have hkn : k < n := lt_of_lt_of_le hk_prev hdn
        have hk1n : k + 1 < n := lt_of_lt_of_le hkd hdn
        set z := (S ⟨k + 1, hkd⟩).min' (hSne ⟨k + 1, hkd⟩)
        have hz_mem : z ∈ S ⟨k + 1, hkd⟩ := Finset.min'_mem _ _
        have hz_le : z ≤ (M ⟨k, hkn⟩).max' (hne ⟨k, hkn⟩) := by
          have hmA : (M ⟨k, hkn⟩).max' (hne ⟨k, hkn⟩) ∈ Finset.univ.biUnion S := by
            rw [← hU]
            exact Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨⟨k, hkn⟩, Finset.mem_univ _, Finset.max'_mem _ _⟩)
          rcases Finset.mem_biUnion.mp hmA with ⟨i, _, hi⟩
          by_cases hle_k : i.val ≤ k
          · rcases lt_or_eq_of_le hle_k with hlt_k | heq_k
            · have hlt_m : (M ⟨k, hkn⟩).max' (hne ⟨k, hkn⟩) <
                  (S ⟨k, hk_prev⟩).max' (hSne ⟨k, hk_prev⟩) :=
                hSlt (Fin.mk_lt_mk.mpr hlt_k) _ hi _ (Finset.max'_mem _ _)
              exact (lt_asymm hprev hlt_m).elim
            · have hi_eq : i = ⟨k, hk_prev⟩ := Fin.ext heq_k
              have hle_m : (M ⟨k, hkn⟩).max' (hne ⟨k, hkn⟩) ≤
                  (S ⟨k, hk_prev⟩).max' (hSne ⟨k, hk_prev⟩) :=
                Finset.le_max' _ _ (hi_eq ▸ hi)
              exact (not_lt_of_ge hle_m hprev).elim
          · rcases lt_or_eq_of_le (show k + 1 ≤ i.val by omega) with hgt | heq
            · exact le_of_lt (hSlt (Fin.mk_lt_mk.mpr hgt) z hz_mem _ hi)
            · exact Finset.min'_le _ _ ((Fin.ext heq.symm : i = ⟨k + 1, hkd⟩) ▸ hi)
        have hz_lt : ∀ a ∈ M ⟨k + 1, hk1n⟩, z < a := fun a ha ↦
          lt_of_le_of_lt hz_le
            (hlt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)) _ (Finset.max'_mem _ _) a ha)
        by_contra hnot
        push Not at hnot
        have hsub : insert z (M ⟨k + 1, hk1n⟩) ⊆ S ⟨k + 1, hkd⟩ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxM
          · exact hz_mem
          · have hxU : x ∈ Finset.univ.biUnion S := by
              rw [← hU]
              exact Finset.mem_insert_of_mem
                (Finset.mem_biUnion.mpr ⟨⟨k + 1, hk1n⟩, Finset.mem_univ _, hxM⟩)
            rcases Finset.mem_biUnion.mp hxU with ⟨i, _, hxi⟩
            rcases lt_trichotomy i ⟨k + 1, hkd⟩ with hlt_i | rfl | hgt_i
            · exact (lt_asymm (hz_lt x hxM) (hSlt hlt_i x hxi z hz_mem)).elim
            · exact hxi
            · have hlt_x : (S ⟨k + 1, hkd⟩).max' (hSne ⟨k + 1, hkd⟩) < x :=
                hSlt hgt_i _ (Finset.max'_mem _ _) x hxi
              have hle_x : x ≤ (S ⟨k + 1, hkd⟩).max' (hSne ⟨k + 1, hkd⟩) :=
                le_trans (Finset.le_max' (M ⟨k + 1, hk1n⟩) x hxM) hnot
              exact (not_lt_of_ge hle_x hlt_x).elim
        exact (hmax ⟨k + 1, hk1n⟩).not_insert_of_lt hsp (hne ⟨k + 1, hk1n⟩) hz_lt
          (hher (hSmem ⟨k + 1, hkd⟩) hsub)
    have hlast_lt : d - 1 < d := by omega
    have hlast := hstep (d - 1) hlast_lt
    have hm_in : (M ⟨d - 1, lt_of_lt_of_le hlast_lt hdn⟩).max'
        (hne ⟨d - 1, lt_of_lt_of_le hlast_lt hdn⟩) ∈ Finset.univ.biUnion S := by
      rw [← hU]
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨⟨d - 1, lt_of_lt_of_le hlast_lt hdn⟩, Finset.mem_univ _,
          Finset.max'_mem _ _⟩)
    rcases Finset.mem_biUnion.mp hm_in with ⟨i, _, hi⟩
    rcases lt_or_eq_of_le (show i.val ≤ d - 1 by omega) with hlt_i | heq_i
    · exact lt_asymm hlast
        (hSlt (Fin.mk_lt_mk.mpr hlt_i) _ hi _ (Finset.max'_mem _ _))
    · exact not_lt_of_ge
        (Finset.le_max' _ _ ((Fin.ext heq_i : i = ⟨d - 1, hlast_lt⟩) ▸ hi)) hlast

/-- The Schreier diagonal limit operation on a sequence `G : ℕ+ → Set (Finset ℕ+)` of families:
`F ∈ schreierLimit G` iff `F = ∅` or `F ∈ G n` with `NatLeFinset n F` for some `n : ℕ+`. -/
def schreierLimit (G : ℕ+ → Set (Finset ℕ+)) : Set (Finset ℕ+) :=
  {F : Finset ℕ+ | F = ∅ ∨ ∃ n : ℕ+, F ∈ G n ∧ NatLeFinset n F}

/-- Definitional expansion of `PaperLib.CombinatorialTsirelson.schreierLimit`. -/
theorem schreierLimit_def (G : ℕ+ → Set (Finset ℕ+)) :
    schreierLimit G = {F : Finset ℕ+ | F = ∅ ∨ ∃ n : ℕ+, F ∈ G n ∧ NatLeFinset n F} := by
  rfl

theorem mem_schreierLimit_iff {G : ℕ+ → Set (Finset ℕ+)} {F : Finset ℕ+} :
    F ∈ schreierLimit G ↔ F = ∅ ∨ ∃ n : ℕ+, F ∈ G n ∧ NatLeFinset n F :=
  Iff.rfl

@[simp]
theorem empty_mem_schreierLimit (G : ℕ+ → Set (Finset ℕ+)) : (∅ : Finset ℕ+) ∈ schreierLimit G :=
  Or.inl rfl

/-- The first family `G 1` is always contained in `schreierLimit G`. -/
theorem subset_schreierLimit_one (G : ℕ+ → Set (Finset ℕ+)) : G 1 ⊆ schreierLimit G :=
  fun F hF ↦ Or.inr ⟨1, hF, natLeFinset_one F⟩

/-- The Schreier limit operation is monotone in the sequence of families. -/
theorem schreierLimit_mono {G H : ℕ+ → Set (Finset ℕ+)} (h : ∀ n, G n ⊆ H n) :
    schreierLimit G ⊆ schreierLimit H := by
  rintro F (rfl | ⟨n, hFn, hlow⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨n, h n hFn, hlow⟩

/-- The Schreier limit of hereditary families is hereditary. -/
theorem isHereditary_schreierLimit {G : ℕ+ → Set (Finset ℕ+)} (hher : ∀ n, IsHereditary (G n)) :
    IsHereditary (schreierLimit G) := by
  intro F H hF hHF
  rcases hF with rfl | ⟨n, hFn, hlow⟩
  · exact (Finset.subset_empty.mp hHF) ▸ empty_mem_schreierLimit G
  · exact Or.inr ⟨n, hher n hFn hHF, hlow.mono le_rfl hHF⟩

/-- The Schreier limit of spreading families is spreading. -/
theorem isSpreading_schreierLimit {G : ℕ+ → Set (Finset ℕ+)} (hsp : ∀ n, IsSpreading (G n)) :
    IsSpreading (schreierLimit G) := by
  intro F H hF hcard hle
  rcases hF with rfl | ⟨n, hFn, hlow⟩
  · have hH : H = ∅ := Finset.card_eq_zero.mp (by simpa using hcard.symm)
    exact hH ▸ empty_mem_schreierLimit G
  · refine Or.inr ⟨n, hsp n hFn hcard hle, fun b hb ↦ ?_⟩
    have hb' : b ∈ Finset.univ.image (H.orderEmbOfFin hcard.symm) := by
      rw [image_orderEmbOfFin_eq hcard.symm]
      exact hb
    rcases Finset.mem_image.mp hb' with ⟨i, _, rfl⟩
    exact le_trans (hlow _ (Finset.orderEmbOfFin_mem F rfl i)) (hle i)

/-- The Schreier limit of hereditary compact families is compact in Cantor space. -/
theorem isCompactFamily_schreierLimit {G : ℕ+ → Set (Finset ℕ+)}
    (hher : ∀ n, IsHereditary (G n)) (hcomp : ∀ n, IsCompactFamily (G n)) :
    IsCompactFamily (schreierLimit G) := by
  rw [isCompactFamily_iff_no_infinite_chain (isHereditary_schreierLimit hher)]
  rintro ⟨f, hf, hmem⟩
  have hex : ∀ k : ℕ, ∃ n : ℕ+, (Finset.range (k + 1)).image f ∈ G n ∧ (n : ℕ) ≤ (f 0 : ℕ) := by
    intro k
    have hne : ((Finset.range (k + 1)).image f).Nonempty :=
      ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.succ_pos k))⟩
    rcases hmem (k + 1) with hemp | ⟨n, hGn, hlow⟩
    · exact (hne.ne_empty hemp).elim
    · exact ⟨n, hGn, hlow (f 0) (Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.succ_pos k)))⟩
  classical
  let idx : ℕ → Fin (f 0 : ℕ) := fun k ↦
    ⟨((Classical.choose (hex k) : ℕ+) : ℕ) - 1, by
      have hpos := (Classical.choose (hex k)).pos
      have hle := (Classical.choose_spec (hex k)).2
      omega⟩
  obtain ⟨r, hr_inf⟩ := Finite.exists_infinite_fiber idx
  let n₀ : ℕ+ := ⟨r.val + 1, Nat.succ_pos r.val⟩
  refine (isCompactFamily_iff_no_infinite_chain (hher n₀)).mp (hcomp n₀) ⟨f, hf, fun m ↦ ?_⟩
  have hgt : ∃ k ∈ idx ⁻¹' {r}, m ≤ k + 1 := by
    by_contra h
    push Not at h
    have hsub : idx ⁻¹' {r} ⊆ Set.Iio m := fun k hk ↦ by
      have hkm : k + 1 < m := h k hk
      change k < m
      omega
    exact Set.infinite_coe_iff.mp hr_inf ((Set.finite_Iio m).subset hsub)
  obtain ⟨k, hk, hmk⟩ := hgt
  have hn_eq : Classical.choose (hex k) = n₀ := by
    apply Subtype.ext
    have hidx : (idx k).val = r.val := congrArg Fin.val hk
    dsimp only [idx] at hidx
    have hpos := (Classical.choose (hex k)).pos
    change ((Classical.choose (hex k) : ℕ+) : ℕ) = r.val + 1
    omega
  have hGk : (Finset.range (k + 1)).image f ∈ G n₀ :=
    hn_eq ▸ (Classical.choose_spec (hex k)).1
  exact hher n₀ hGk (Finset.image_subset_image (Finset.range_mono hmk))

/-- The Schreier limit of regular families is regular. -/
theorem isRegular_schreierLimit {G : ℕ+ → Set (Finset ℕ+)} (hG : ∀ n, IsRegular (G n)) :
    IsRegular (schreierLimit G) :=
  ⟨isHereditary_schreierLimit fun n ↦ (hG n).hereditary,
    isSpreading_schreierLimit fun n ↦ (hG n).spreading,
    isCompactFamily_schreierLimit (fun n ↦ (hG n).hereditary) (fun n ↦ (hG n).compact)⟩

/-- If every member of `G 1` containing `1` equals `{1}`, the same property holds for
`schreierLimit G`. -/
theorem eq_singleton_one_of_one_mem_schreierLimit {G : ℕ+ → Set (Finset ℕ+)}
    (h1 : ∀ S ∈ G 1, (1 : ℕ+) ∈ S → S = {1}) {F : Finset ℕ+} (hF : F ∈ schreierLimit G)
    (hmem : (1 : ℕ+) ∈ F) : F = {1} := by
  rcases hF with rfl | ⟨n, hGn, hlow⟩
  · exact (Finset.notMem_empty _ hmem).elim
  · have hn1 : n = 1 := Subtype.ext (le_antisymm (hlow 1 hmem) n.pos)
    exact h1 F (hn1 ▸ hGn) hmem

end SchreierOperations

/-! ### The first Schreier family $\mathcal{S}_1$ -/

section SchreierOne

/-- The first Schreier family $\mathcal{S}_1 = \mathrm{schreierSucc}(\mathcal{A}_1)$. -/
def schreierOne : Set (Finset ℕ+) :=
  schreierSucc (boundedCardFamily 1)

/-- Definitional expansion of `PaperLib.CombinatorialTsirelson.schreierOne`. -/
theorem schreierOne_def : schreierOne = schreierSucc (boundedCardFamily 1) := by
  rfl

/-- Explicit characterization of the first Schreier family $\mathcal{S}_1$: a finite set
`F : Finset ℕ+` lies in `schreierOne` iff `F = ∅` or `F.card ≤ a` for every `a ∈ F`. -/
theorem mem_schreierOne_iff {F : Finset ℕ+} :
    F ∈ schreierOne ↔ F = ∅ ∨ ∀ a ∈ F, F.card ≤ (a : ℕ) := by
  constructor
  · rintro (rfl | ⟨d, S, hd, hSne, hSmem, hSlow, hSlt, hU⟩)
    · exact Or.inl rfl
    · refine Or.inr fun a ha ↦ ?_
      have hcard : F.card ≤ d := by
        calc
          F.card = (Finset.univ.biUnion S).card := congrArg Finset.card hU
          _ ≤ ∑ i : Fin d, (S i).card := Finset.card_biUnion_le
          _ ≤ ∑ _ : Fin d, 1 := Finset.sum_le_sum fun i _ ↦ hSmem i
          _ = d := by simp
      rcases Finset.mem_biUnion.mp (hU ▸ ha) with ⟨i, _, hai⟩
      exact le_trans hcard (natLeFinset_of_ordered_blocks hd hSne hSlow hSlt i a hai)
  · rintro (rfl | hcard)
    · exact empty_mem_schreierSucc _
    · rcases F.eq_empty_or_nonempty with rfl | hFne
      · exact empty_mem_schreierSucc _
      · let d := F.card
        have hd : 1 ≤ d := Finset.card_pos.mpr hFne
        let e : Fin d ↪o ℕ+ := F.orderEmbOfFin rfl
        refine Or.inr ⟨d, fun i ↦ {e i}, hd, fun i ↦ Finset.singleton_nonempty (e i),
          fun i ↦ by simp [boundedCardFamily], ?_, ?_, ?_⟩
        · intro a ha
          rw [Finset.mem_singleton.mp ha]
          exact hcard (e ⟨0, hd⟩) (Finset.orderEmbOfFin_mem F rfl _)
        · intro i j hij a ha b hb
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
          exact e.strictMono hij
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hx
            have hx' : x ∈ Finset.univ.image e := by
              rw [image_orderEmbOfFin_eq rfl]
              exact hx
            rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
            exact ⟨i, rfl⟩
          · rintro ⟨i, rfl⟩
            exact Finset.orderEmbOfFin_mem F rfl i

/-- The first Schreier family $\mathcal{S}_1$ is regular. -/
theorem isRegular_schreierOne : IsRegular schreierOne :=
  isRegular_schreierSucc (isRegular_boundedCardFamily 1)

@[simp]
theorem empty_mem_schreierOne : (∅ : Finset ℕ+) ∈ schreierOne :=
  empty_mem_schreierSucc _

@[simp]
theorem singleton_mem_schreierOne (a : ℕ+) : ({a} : Finset ℕ+) ∈ schreierOne :=
  mem_schreierOne_iff.mpr (Or.inr fun b hb ↦ by
    rw [Finset.mem_singleton.mp hb, Finset.card_singleton]
    exact a.pos)

/-- Every two-element (or degenerate) pair `{a, b}` with `2 ≤ a` and `2 ≤ b` belongs to
`schreierOne`. -/
theorem pair_mem_schreierOne {a b : ℕ+} (ha : 2 ≤ (a : ℕ)) (hb : 2 ≤ (b : ℕ)) :
    ({a, b} : Finset ℕ+) ∈ schreierOne := by
  rw [mem_schreierOne_iff]
  refine Or.inr fun x hx ↦ le_trans Finset.card_le_two ?_
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact ha
  · rw [Finset.mem_singleton.mp hx']
    exact hb

/-- Any member of `schreierOne` containing `1` must equal `{1}`. -/
theorem eq_singleton_one_of_one_mem_schreierOne {F : Finset ℕ+} (hF : F ∈ schreierOne)
    (h1 : (1 : ℕ+) ∈ F) : F = {1} :=
  eq_singleton_one_of_one_mem_schreierSucc
    (fun _ ↦ eq_singleton_one_of_one_mem_boundedCardFamily_one) hF h1

/-- Benchmark witness: `{2, 3}` belongs to the first Schreier family `schreierOne`. -/
theorem pair_two_three_mem_schreierOne : ({2, 3} : Finset ℕ+) ∈ schreierOne :=
  pair_mem_schreierOne (by decide) (by decide)

/-- Benchmark counterexample: `{1, 2}` does not belong to the first Schreier family
`schreierOne`. -/
theorem pair_one_two_notMem_schreierOne : ({1, 2} : Finset ℕ+) ∉ schreierOne := by
  intro h
  have h1 : ({1, 2} : Finset ℕ+) = {1} :=
    eq_singleton_one_of_one_mem_schreierOne h (by simp)
  have h2 : (2 : ℕ+) ∈ ({1} : Finset ℕ+) := h1 ▸ (by simp)
  exact absurd (Finset.mem_singleton.mp h2) (by decide)

end SchreierOne

end PaperLib.CombinatorialTsirelson
