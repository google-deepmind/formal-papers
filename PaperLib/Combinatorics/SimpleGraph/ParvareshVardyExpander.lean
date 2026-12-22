module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbalanced Bipartite Vertex Expanders from Parvaresh–Vardy Codes

This module formalizes bipartite `(k, a)`-vertex expanders, canonical lexicographically
smallest matchings via Hall's marriage theorem, and the explicit algebraic construction of
unbalanced bipartite vertex expanders from Parvaresh–Vardy codes due to Guruswami, Umans,
and Vadhan (2009), proved completely under standard Lean axioms.

Given a finite field `Fq`, a monic irreducible polynomial `E ∈ Fq[X]` of degree `ℓ ≥ 1`, a
folding parameter `h ≥ 2`, and a multiplicity parameter `t ≥ 1`, left vertices are
polynomials `f ∈ Fq[X]` of degree `< ℓ`, right vertices are tuples in `Fq × (Fin t → Fq)`,
and for each `y ∈ Fq` the `y`-th neighbor of `f` evaluates the reduced powers
`f ^ (h ^ i) mod E` at `y`. When `t * (h - 1) * (ℓ - 1) < |Fq|`, polynomial interpolation in
base-`h` monomial order combined with reduction in the extension field `Fq[X] / (E)` shows
that every left subset `L` of size at most `h ^ t` has at least `|L|` right neighbors.

Choosing `ℓ = ⌊log₂ n⌋ + 1`, `h = max 2 ⌈(2 ℓ²)^(1/α)⌉`, `t = ⌊log_h k⌋ + 1`, and a binary
field `Fq` of cardinality `q = 2 ^ (⌊log₂ (ℓ² h)⌋ + 1)` yields, for every `α > 0`, `n : ℕ`,
and `k ≤ n`, a `(k, 1)`-vertex expander `Γ ⊆ Fin n × Fin m` with `|Γ| ≤ C n (log₂(n + 2))^d₁`
and `m ≤ C (log₂(n + 2))^d₂ k^(1 + α)` for constants `C, d₁, d₂` depending only on `α`.

## Main definitions

* `PaperLib.bipartiteRightNeighbors`: the right neighborhood of a left subset `L` in a
  bipartite edge set `Γ : Finset (U × V)`.
* `PaperLib.IsBipartiteVertexExpander`: the `(k, a)`-vertex expansion predicate requiring
  `a * |L| ≤ |N_Γ(L)|` for all left subsets `L` with `|L| ≤ k`.
* `PaperLib.lexMinMatching`, `PaperLib.lexMinMatchingInv`: the lexicographically smallest
  bipartite matching of a subset `L` in a `(k, 1)`-expander, and its partial inverse on `V`.
* `PaperLib.parvareshVardyNeighbor`, `PaperLib.parvareshVardyGraph`: the
  Guruswami–Umans–Vadhan bipartite graph constructed from Parvaresh–Vardy polynomial codes.
* `PaperLib.guvRightSize`, `PaperLib.guvExpander`: parameterized unbalanced `(k, 1)`-vertex
  expander on `Fin n × Fin (guvRightSize α n k)`.

## Main results

* `PaperLib.IsBipartiteVertexExpander.exists_matching`: Hall's marriage theorem guarantees an
  injective matching for every `L` with `|L| ≤ k` in a `(k, a)`-expander with `1 ≤ a`.
* `PaperLib.lexMinMatching_injective`, `PaperLib.lexMinMatching_mem`,
  `PaperLib.lexMinMatching_le`: injectivity, edge-validity, and lexicographic minimality of
  `lexMinMatching`.
* `PaperLib.exists_monic_irreducible_galoisField`: existence of a monic irreducible
  polynomial of every positive degree `ℓ` over `GaloisField p r`.
* `PaperLib.isBipartiteVertexExpander_parvareshVardyGraph`: the Parvaresh–Vardy bipartite
  graph is a `(k, 1)`-vertex expander for all `k ≤ h ^ t` whenever
  `t * (h - 1) * (ℓ - 1) < |Fq|`.
* `PaperLib.isBipartiteVertexExpander_guvExpander`,
  `PaperLib.exists_polylog_bounds_guvExpander`: for every `α > 0`, `guvExpander α n k` is a
  `(k, 1)`-vertex expander with near-linear edge count `O(n polylog n)` and right side size
  `O(polylog(n) · k^(1 + α))` for all `n` and `k ≤ n`.

## References

* V. Guruswami, C. Umans, and S. Vadhan, *Unbalanced expanders and randomness extractors
  from Parvaresh–Vardy codes*, J. ACM 56 (2009), no. 4, Art. 20, 1–34,
  doi:10.1145/1538902.1538904.
* P. Hall, *On representatives of subsets*, J. London Math. Soc. 10 (1935), no. 1, 26–30,
  doi:10.1112/jlms/s1-10.37.26.
* S. P. Vadhan, *Pseudorandomness*, Found. Trends Theor. Comput. Sci. 7 (2012), no. 1–3,
  1–336, Theorem 6.22, doi:10.1561/0400000010.
* Huacheng Yu, Wei Zhan, *Randomized vs. Deterministic Separation in Time-Space Tradeoffs of
  Multi-Output Functions*, arXiv:2306.15817 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Finset Polynomial

/-! ### Bipartite `(k, a)`-vertex expanders and lexicographically smallest matchings -/

/-- The right neighborhood `{v : V | ∃ u ∈ L, (u, v) ∈ Γ}` of a left subset `L : Finset U`
in a finite bipartite graph `Γ : Finset (U × V)`. -/
def bipartiteRightNeighbors {U V : Type*} [DecidableEq U] [DecidableEq V]
    (Γ : Finset (U × V)) (L : Finset U) : Finset V :=
  (Γ.filter fun e ↦ e.1 ∈ L).image Prod.snd

@[simp]
theorem mem_bipartiteRightNeighbors {U V : Type*} [DecidableEq U] [DecidableEq V]
    {Γ : Finset (U × V)} {L : Finset U} {v : V} :
    v ∈ bipartiteRightNeighbors Γ L ↔ ∃ u ∈ L, (u, v) ∈ Γ := by
  simp only [bipartiteRightNeighbors, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, _, ⟨hab, ha⟩, rfl⟩
    exact ⟨a, ha, hab⟩
  · rintro ⟨a, ha, hav⟩
    exact ⟨a, v, ⟨hav, ha⟩, rfl⟩

@[simp]
theorem bipartiteRightNeighbors_empty {U V : Type*} [DecidableEq U] [DecidableEq V]
    (Γ : Finset (U × V)) :
    bipartiteRightNeighbors Γ ∅ = ∅ := by
  ext v
  simp

/-- A finite bipartite graph `Γ : Finset (U × V)` is a `(k, a)`-vertex expander if every left
subset `L : Finset U` of cardinality at most `k` has at least `a * |L|` right neighbors. -/
def IsBipartiteVertexExpander {U V : Type*} [DecidableEq U] [DecidableEq V]
    (Γ : Finset (U × V)) (k : ℕ) (a : ℝ) : Prop :=
  ∀ L : Finset U, #L ≤ k → a * (#L : ℝ) ≤ (#(bipartiteRightNeighbors Γ L) : ℝ)

/-- Characterization of `IsBipartiteVertexExpander`. -/
theorem isBipartiteVertexExpander_iff {U V : Type*} [DecidableEq U] [DecidableEq V]
    {Γ : Finset (U × V)} {k : ℕ} {a : ℝ} :
    IsBipartiteVertexExpander Γ k a ↔
      ∀ L : Finset U, #L ≤ k → a * (#L : ℝ) ≤ (#(bipartiteRightNeighbors Γ L) : ℝ) :=
  Iff.rfl

/-- Monotonicity of `(k, a)`-vertex expansion in `k` and `a`. -/
theorem IsBipartiteVertexExpander.mono {U V : Type*} [DecidableEq U] [DecidableEq V]
    {Γ : Finset (U × V)} {k k' : ℕ} {a a' : ℝ}
    (h : IsBipartiteVertexExpander Γ k a) (hk : k' ≤ k) (ha : a' ≤ a) :
    IsBipartiteVertexExpander Γ k' a' := by
  intro L hL
  refine (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans ?_
  exact h L (hL.trans hk)

/-- Predicate stating that `M : L → V` is a left-saturating matching of `L` in `Γ`:
`M` is injective and maps every `u ∈ L` to a neighbor of `u` in `Γ`. -/
def IsBipartiteMatching {U V : Type*} (Γ : Finset (U × V)) (L : Finset U) (M : L → V) :
    Prop :=
  Function.Injective M ∧ ∀ u : L, (u.val, M u) ∈ Γ

/-- By Hall's marriage theorem, in any `(k, a)`-vertex expander with `1 ≤ a`, every left
subset `L` of size at most `k` admits a matching `M : L → V` in `Γ`. -/
theorem IsBipartiteVertexExpander.exists_matching {U V : Type*} [DecidableEq U] [DecidableEq V]
    {Γ : Finset (U × V)} {k : ℕ} {a : ℝ}
    (hΓ : IsBipartiteVertexExpander Γ k a) (ha : 1 ≤ a) {L : Finset U} (hL : #L ≤ k) :
    ∃ M : L → V, IsBipartiteMatching Γ L M := by
  let adj : L → Finset V := fun x ↦ bipartiteRightNeighbors Γ {x.val}
  have hhall : ∀ S : Finset L, #S ≤ #(S.biUnion adj) := by
    intro S
    let S' : Finset U := S.image Subtype.val
    have hcard : #S' = #S := Finset.card_image_of_injective S Subtype.val_injective
    have hsub : S' ⊆ L := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      exact y.property
    have hS'le : #S' ≤ k := (Finset.card_le_card hsub).trans hL
    have heq : S.biUnion adj = bipartiteRightNeighbors Γ S' := by
      ext v
      simp only [adj, S', Finset.mem_biUnion, mem_bipartiteRightNeighbors,
        Finset.mem_singleton, Finset.mem_image, Subtype.exists]
      constructor
      · rintro ⟨x, hxL, hxS, x', hxx', hxv⟩
        exact ⟨x, ⟨x, hxL, hxS, rfl⟩, hxx' ▸ hxv⟩
      · rintro ⟨x, ⟨x', hxL, hxS, hxx'⟩, hxv⟩
        exact ⟨x', hxL, hxS, x', rfl, hxx'.symm ▸ hxv⟩
    rw [heq, ← hcard]
    have hreal : (#S' : ℝ) ≤ (#(bipartiteRightNeighbors Γ S') : ℝ) := by
      calc (#S' : ℝ) = 1 * (#S' : ℝ) := (one_mul _).symm
        _ ≤ a * (#S' : ℝ) := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
        _ ≤ (#(bipartiteRightNeighbors Γ S') : ℝ) := hΓ S' hS'le
    exact_mod_cast hreal
  obtain ⟨M, hMinj, hMmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp hhall
  refine ⟨M, hMinj, fun z ↦ ?_⟩
  have hz := hMmem z
  simp only [adj, mem_bipartiteRightNeighbors, Finset.mem_singleton, exists_eq_left] at hz
  exact hz

/-- The value sequence `[M u₁, ..., M u_s]` of a candidate map `M : L → V` listed along the
strictly increasing enumeration `L.sort (· ≤ ·)` of `L`. -/
def matchingValueList {U V : Type*} [LinearOrder U] (L : Finset U) (M : L → V) : List V :=
  (L.sort (· ≤ ·)).attach.map fun x ↦ M ⟨x.val, (Finset.mem_sort (· ≤ ·)).mp x.property⟩

private theorem matchingValueList_injective {U V : Type*} [LinearOrder U] (L : Finset U) :
    Function.Injective (matchingValueList L : (L → V) → List V) := by
  intro M₁ M₂ h
  funext ⟨u, hu⟩
  have hmem : u ∈ L.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hu
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
  have hcongr := congrArg (fun l : List V ↦ l[idx]?) h
  have hlen : (L.sort (· ≤ ·)).attach.length = (L.sort (· ≤ ·)).length := List.length_attach
  simp only [matchingValueList, List.getElem?_map,
    List.getElem?_eq_getElem (hlen ▸ hidx), Option.map_some, Option.some.injEq,
    List.getElem_attach] at hcongr
  simpa [hget] using hcongr

/-- The lexicographically smallest matching `M : L → V` of `L` in `Γ` (given a witness that
at least one matching exists), comparing candidate matchings along the sorted order of `L`. -/
noncomputable def lexMinMatching {U V : Type*} [LinearOrder U] [LinearOrder V] [Fintype V]
    (Γ : Finset (U × V)) (L : Finset U) (hex : ∃ M : L → V, IsBipartiteMatching Γ L M) :
    L → V := by
  classical
  let allMatchings : Finset (L → V) := Finset.univ.filter (IsBipartiteMatching Γ L)
  let lists : Finset (List V) := allMatchings.image (matchingValueList L)
  have hne : lists.Nonempty := by
    rcases hex with ⟨M, hM⟩
    exact ⟨matchingValueList L M,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩)⟩
  let minList : List V := lists.min' (α := List V) hne
  have hmin : minList ∈ lists := Finset.min'_mem lists hne
  exact (Finset.mem_image.mp hmin).choose

/-- `lexMinMatching Γ L hex` is a valid bipartite matching of `L` in `Γ`. -/
theorem isBipartiteMatching_lexMinMatching {U V : Type*} [LinearOrder U] [LinearOrder V]
    [Fintype V] (Γ : Finset (U × V)) (L : Finset U)
    (hex : ∃ M : L → V, IsBipartiteMatching Γ L M) :
    IsBipartiteMatching Γ L (lexMinMatching Γ L hex) := by
  classical
  have hspec := (Finset.mem_image.mp (Finset.min'_mem
    ((Finset.univ.filter (IsBipartiteMatching Γ L)).image (matchingValueList L))
    (let ⟨M, hM⟩ := hex
     ⟨matchingValueList L M,
       Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩)⟩))).choose_spec
  exact (Finset.mem_filter.mp hspec.1).2

/-- `lexMinMatching` is injective. -/
theorem lexMinMatching_injective {U V : Type*} [LinearOrder U] [LinearOrder V] [Fintype V]
    (Γ : Finset (U × V)) (L : Finset U) (hex : ∃ M : L → V, IsBipartiteMatching Γ L M) :
    Function.Injective (lexMinMatching Γ L hex) :=
  (isBipartiteMatching_lexMinMatching Γ L hex).1

/-- Every vertex `u ∈ L` is matched by `lexMinMatching` along an edge of `Γ`. -/
theorem lexMinMatching_mem {U V : Type*} [LinearOrder U] [LinearOrder V] [Fintype V]
    (Γ : Finset (U × V)) (L : Finset U) (hex : ∃ M : L → V, IsBipartiteMatching Γ L M)
    (u : L) :
    (u.val, lexMinMatching Γ L hex u) ∈ Γ :=
  (isBipartiteMatching_lexMinMatching Γ L hex).2 u

/-- `lexMinMatching` is lexicographically at most every matching `M` of `L` in `Γ`. -/
theorem lexMinMatching_le {U V : Type*} [LinearOrder U] [LinearOrder V] [Fintype V]
    (Γ : Finset (U × V)) (L : Finset U) (hex : ∃ M : L → V, IsBipartiteMatching Γ L M)
    {M : L → V} (hM : IsBipartiteMatching Γ L M) :
    matchingValueList L (lexMinMatching Γ L hex) ≤ matchingValueList L M := by
  classical
  let allMatchings : Finset (L → V) := Finset.univ.filter (IsBipartiteMatching Γ L)
  let lists : Finset (List V) := allMatchings.image (matchingValueList L)
  have hne : lists.Nonempty :=
    ⟨matchingValueList L M,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩)⟩
  have hspec := (Finset.mem_image.mp (Finset.min'_mem lists hne)).choose_spec
  have heq : matchingValueList L (lexMinMatching Γ L hex) = lists.min' hne := hspec.2
  rw [heq]
  exact Finset.min'_le lists _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩))

/-- Partial inverse `M⁻¹(y) ∈ Option U` of the lexicographically smallest matching of `L`
in a `(k, 1)`-vertex expander `Γ`, returning `none` when `y` is unmatched (or `#L > k`). -/
noncomputable def lexMinMatchingInv {U V : Type*} [LinearOrder U] [LinearOrder V] [Fintype V]
    (Γ : Finset (U × V)) (L : Finset U) (y : V) : Option U := by
  classical
  exact
    if hex : ∃ M : L → V, IsBipartiteMatching Γ L M then
      let M := lexMinMatching Γ L hex
      if hy : ∃ u : L, M u = y then some hy.choose.val else none
    else
      none

/-- In a `(k, 1)`-expander, `lexMinMatchingInv Γ L y = some u` iff `u ∈ L` is matched to `y`
by `lexMinMatching`. -/
theorem lexMinMatchingInv_eq_some_iff {U V : Type*} [LinearOrder U] [LinearOrder V] [Fintype V]
    {Γ : Finset (U × V)} {k : ℕ} (hΓ : IsBipartiteVertexExpander Γ k 1)
    {L : Finset U} (hL : #L ≤ k) {y : V} {u : U} :
    lexMinMatchingInv Γ L y = some u ↔
      ∃ hu : u ∈ L,
        lexMinMatching Γ L (hΓ.exists_matching le_rfl hL) ⟨u, hu⟩ = y := by
  have hex : ∃ M : L → V, IsBipartiteMatching Γ L M := hΓ.exists_matching le_rfl hL
  dsimp only [lexMinMatchingInv]
  rw [dite_eq_left hex]
  by_cases hy : ∃ w : L, lexMinMatching Γ L hex w = y
  · rw [dite_eq_left hy, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨hy.choose.property, hy.choose_spec⟩
    · rintro ⟨hu, hMu⟩
      have heq : hy.choose = ⟨u, hu⟩ :=
        lexMinMatching_injective Γ L hex (hy.choose_spec.trans hMu.symm)
      exact congrArg Subtype.val heq
  · rw [dite_eq_right hy]
    simp only [reduceCtorEq, false_iff, not_exists]
    intro hu hMu
    exact hy ⟨⟨u, hu⟩, hMu⟩

/-- Whenever `lexMinMatchingInv Γ L y = some u` in a `(k, 1)`-expander with `#L ≤ k`,
`(u, y)` is an edge of `Γ`. -/
theorem mem_of_lexMinMatchingInv_eq_some {U V : Type*} [LinearOrder U] [LinearOrder V]
    [Fintype V] {Γ : Finset (U × V)} {k : ℕ} (hΓ : IsBipartiteVertexExpander Γ k 1)
    {L : Finset U} (hL : #L ≤ k) {y : V} {u : U}
    (h : lexMinMatchingInv Γ L y = some u) :
    (u, y) ∈ Γ := by
  obtain ⟨hu, rfl⟩ := (lexMinMatchingInv_eq_some_iff hΓ hL).mp h
  exact lexMinMatching_mem Γ L _ ⟨u, hu⟩

/-- In a `(k, 1)`-expander with `#L ≤ k`, every `u ∈ L` appears as `lexMinMatchingInv Γ L y`
for some right vertex `y : V`. -/
theorem exists_lexMinMatchingInv_eq_some {U V : Type*} [LinearOrder U] [LinearOrder V]
    [Fintype V] {Γ : Finset (U × V)} {k : ℕ} (hΓ : IsBipartiteVertexExpander Γ k 1)
    {L : Finset U} (hL : #L ≤ k) {u : U} (hu : u ∈ L) :
    ∃ y : V, lexMinMatchingInv Γ L y = some u := by
  refine ⟨lexMinMatching Γ L (hΓ.exists_matching le_rfl hL) ⟨u, hu⟩, ?_⟩
  exact (lexMinMatchingInv_eq_some_iff hΓ hL).mpr ⟨hu, rfl⟩

/-! ### Monic irreducible polynomials of arbitrary degree over finite fields -/

/-- Over any finite field `GaloisField p r` (`r ≥ 1`), for every positive degree `ℓ ≥ 1`
there exist an extension field `K` (`GaloisField p (r * ℓ)`) and a primitive element `θ : K`
whose minimal polynomial over `GaloisField p r` is monic, irreducible, and of degree `ℓ`. -/
theorem exists_monic_irreducible_galoisField (p : ℕ) [Fact p.Prime] {r ℓ : ℕ}
    (hr : 0 < r) (hℓ : 0 < ℓ) :
    ∃ E : Polynomial (GaloisField p r), E.Monic ∧ Irreducible E ∧ E.natDegree = ℓ := by
  let Fq := GaloisField p r
  let K := GaloisField p (r * ℓ)
  have hr0 : r ≠ 0 := hr.ne'
  have hrℓ0 : r * ℓ ≠ 0 := (Nat.mul_pos hr hℓ).ne'
  have hdvd : Module.finrank (ZMod p) Fq ∣ Module.finrank (ZMod p) K := by
    rw [GaloisField.finrank p hr0, GaloisField.finrank p hrℓ0]
    exact dvd_mul_right r ℓ
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_iff_finrank_dvd.mpr hdvd
  let alg : Algebra Fq K := φ.toRingHom.toAlgebra
  have hscalar : IsScalarTower (ZMod p) Fq K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have hfinK : FiniteDimensional Fq K := Module.Finite.of_restrictScalars_finite (ZMod p) Fq K
  have hrank : Module.finrank Fq K = ℓ := by
    have hmul := Module.finrank_mul_finrank (ZMod p) Fq K
    rw [GaloisField.finrank p hr0, GaloisField.finrank p hrℓ0] at hmul
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let θ : K := (g : K)
  have hint : IsIntegral Fq θ := Algebra.IsIntegral.isIntegral θ
  have hadj : IntermediateField.adjoin Fq ({θ} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    · obtain ⟨n, hn⟩ := hg (Units.mk0 x hx)
      have hxθ : x = θ ^ n := by
        have hv := congrArg Units.val hn
        simpa [θ] using hv.symm
      rw [hxθ]
      exact zpow_mem (IntermediateField.mem_adjoin_simple_self Fq θ) n
  have hdeg : (minpoly Fq θ).natDegree = ℓ := by
    rw [← IntermediateField.adjoin.finrank hint, hadj,
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq, hrank]
  exact ⟨minpoly Fq θ, minpoly.monic hint, minpoly.irreducible hint, hdeg⟩

/-! ### Base-`h` digit representation and Parvaresh–Vardy unbalanced expanders -/

/-- The `i`-th base-`h` digit `(d / h ^ i) % h` of a natural number `d`. -/
def baseDigit (h d i : ℕ) : ℕ :=
  (d / h ^ i) % h

private theorem baseDigit_lt {h : ℕ} (hh : 0 < h) (d i : ℕ) :
    baseDigit h d i < h :=
  Nat.mod_lt _ hh

private theorem sum_baseDigit_mul_pow {h : ℕ} (hh : 0 < h) :
    ∀ (t d : ℕ), d < h ^ t → ∑ i : Fin t, baseDigit h d i.val * h ^ i.val = d
  | 0, d, hd => by
    simp only [pow_zero, Nat.lt_one_iff] at hd
    simp [hd]
  | t + 1, d, hd => by
    rw [Fin.sum_univ_succ]
    have h0 : baseDigit h d 0 * h ^ 0 = d % h := by simp [baseDigit]
    have hsucc : ∀ i : Fin t, baseDigit h d i.succ.val * h ^ i.succ.val =
        (baseDigit h (d / h) i.val * h ^ i.val) * h := by
      intro i
      dsimp only [baseDigit]
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    simp only [Fin.val_zero, h0, hsucc]
    rw [← Finset.sum_mul]
    have hdiv : d / h < h ^ t := by
      rw [Nat.div_lt_iff_lt_mul hh]
      simpa [pow_succ] using hd
    rw [sum_baseDigit_mul_pow hh t (d / h) hdiv]
    have hdm := Nat.mod_add_div d h
    linarith [mul_comm h (d / h)]

/-- The `y`-th right neighbor `(y, i ↦ (f ^ (h ^ i) mod E)(y))` of a polynomial `f ∈ Fq[X]`
in the Guruswami–Umans–Vadhan Parvaresh–Vardy bipartite graph. -/
noncomputable def parvareshVardyNeighbor {Fq : Type*} [Field Fq]
    (E : Polynomial Fq) (h t : ℕ) (f : Polynomial Fq) (y : Fq) :
    Fq × (Fin t → Fq) :=
  (y, fun i ↦ ((f ^ (h ^ i.val)) %ₘ E).eval y)

/-- The finite bipartite edge set of the Parvaresh–Vardy graph over a left vertex set
`leftSet : Finset U` embedded into `Polynomial Fq` via `enc : U → Polynomial Fq`. -/
noncomputable def parvareshVardyGraph {Fq U : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [DecidableEq U]
    (enc : U → Polynomial Fq) (E : Polynomial Fq) (h t : ℕ) (leftSet : Finset U) :
    Finset (U × (Fq × (Fin t → Fq))) :=
  leftSet.biUnion fun u ↦ Finset.univ.image fun y : Fq ↦ (u, parvareshVardyNeighbor E h t (enc u) y)

@[simp]
theorem mem_parvareshVardyGraph {Fq U : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [DecidableEq U]
    {enc : U → Polynomial Fq} {E : Polynomial Fq} {h t : ℕ} {leftSet : Finset U}
    {u : U} {w : Fq × (Fin t → Fq)} :
    (u, w) ∈ parvareshVardyGraph enc E h t leftSet ↔
      u ∈ leftSet ∧ ∃ y : Fq, parvareshVardyNeighbor E h t (enc u) y = w := by
  simp only [parvareshVardyGraph, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨u', hu', y, rfl, rfl⟩
    exact ⟨hu', y, rfl⟩
  · rintro ⟨hu, y, rfl⟩
    exact ⟨u, hu, y, rfl, rfl⟩

/-- Exact edge count of `parvareshVardyGraph`: every left vertex has degree `|Fq|`. -/
theorem card_parvareshVardyGraph {Fq U : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [DecidableEq U]
    (enc : U → Polynomial Fq) (E : Polynomial Fq) (h t : ℕ) (leftSet : Finset U) :
    #(parvareshVardyGraph enc E h t leftSet) = #leftSet * Fintype.card Fq := by
  dsimp only [parvareshVardyGraph]
  rw [Finset.card_biUnion]
  · have hdeg : ∀ u ∈ leftSet,
        #(Finset.univ.image fun y : Fq ↦ (u, parvareshVardyNeighbor E h t (enc u) y)) =
          Fintype.card Fq := by
      intro u _
      rw [Finset.card_image_of_injective]
      · exact Finset.card_univ
      · intro y₁ y₂ hy
        exact congrArg (fun p ↦ p.2.1) hy
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

/-- Helper bounding the `natDegree` of a product of reduced powers `∏ i, g_i ^ e_i`. -/
private theorem natDegree_prod_pow_le {Fq : Type*} [Field Fq] {t h ℓ : ℕ} (hh : 1 ≤ h)
    (hℓ : 1 ≤ ℓ) (g : Fin t → Polynomial Fq) (e : Fin t → ℕ)
    (hg : ∀ i, (g i).natDegree ≤ ℓ - 1) (he : ∀ i, e i ≤ h - 1) :
    (∏ i : Fin t, g i ^ e i).natDegree ≤ t * (h - 1) * (ℓ - 1) := by
  let _ := hh
  let _ := hℓ
  calc
    (∏ i : Fin t, g i ^ e i).natDegree
      ≤ ∑ i : Fin t, (g i ^ e i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i : Fin t, e i * (g i).natDegree :=
        Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le
    _ ≤ ∑ _i : Fin t, (h - 1) * (ℓ - 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul (he i) (hg i)
    _ = t * (h - 1) * (ℓ - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- A polynomial over a finite field of `natDegree < |Fq|` that vanishes everywhere on `Fq`
is identically zero. -/
private theorem poly_eq_zero_of_eval_zero {Fq : Type*} [Field Fq] [Fintype Fq]
    {R : Polynomial Fq} (hdeg : R.natDegree < Fintype.card Fq) (heval : ∀ y : Fq, R.eval y = 0) :
    R = 0 := by
  classical
  by_contra hR
  have hsub : (Finset.univ : Finset Fq).val ≤ R.roots := by
    refine (Multiset.le_iff_subset Finset.univ.nodup).mpr fun y _ ↦ ?_
    exact (Polynomial.mem_roots hR).mpr (heval y)
  have hcard : Fintype.card Fq ≤ R.natDegree :=
    (Multiset.card_le_card hsub).trans (Polynomial.card_roots' R)
  omega

/-- **Guruswami–Umans–Vadhan (2009) Parvaresh–Vardy Vertex Expansion Theorem.**
Let `Fq` be a finite field, `E ∈ Fq[X]` a monic irreducible polynomial of degree `ℓ ≥ 1`,
`h ≥ 2`, and `t ≥ 1`. If `enc : U → Fq[X]` is injective on `leftSet` and maps every vertex
in `leftSet` to a polynomial of `degree < ℓ`, and if `t * (h - 1) * (ℓ - 1) < |Fq|`, then
for every `k ≤ h ^ t`, `parvareshVardyGraph enc E h t leftSet` is a `(k, 1)`-vertex expander
with respect to all subsets `L ⊆ leftSet` of cardinality at most `k`. -/
theorem card_le_rightNeighbors_parvareshVardyGraph {Fq U : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [DecidableEq U]
    {enc : U → Polynomial Fq} {E : Polynomial Fq} {ℓ h t : ℕ} {leftSet : Finset U}
    (hE_monic : E.Monic) (hE_irred : Irreducible E) (hE_deg : E.natDegree = ℓ)
    (hℓ : 1 ≤ ℓ) (hh : 2 ≤ h) (hq : t * (h - 1) * (ℓ - 1) < Fintype.card Fq)
    (henc_inj : Set.InjOn enc leftSet)
    (henc_deg : ∀ u ∈ leftSet, (enc u).degree < (ℓ : WithBot ℕ))
    {L : Finset U} (hL_sub : L ⊆ leftSet) (hL_card : #L ≤ h ^ t) :
    #L ≤ #(bipartiteRightNeighbors (parvareshVardyGraph enc E h t leftSet) L) := by
  classical
  set N := bipartiteRightNeighbors (parvareshVardyGraph enc E h t leftSet) L
  by_contra! hlt
  set r := #N
  have hr1_le : r + 1 ≤ h ^ t := (Nat.succ_le_of_lt hlt).trans hL_card
  have hh_pos : 0 < h := by omega
  -- Step 1: Linear interpolation of a nonzero base-`h` polynomial `Q(Z)` vanishing on `N`.
  let Φ : (Fin (r + 1) → Fq) →ₗ[Fq] (N → Fq) :=
    { toFun := fun c w ↦
        ∑ d : Fin (r + 1), c d * ∏ i : Fin t, (w.val.2 i) ^ baseDigit h d.val i.val
      map_add' := fun c₁ c₂ ↦ by
        funext w
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        funext w
        simp [mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬Function.Injective Φ := by
    intro hinj
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at hfr
    omega
  have hex_c : ∃ c : Fin (r + 1) → Fq, c ≠ 0 ∧ Φ c = 0 := by
    by_contra! hall
    refine hnot_inj ((injective_iff_map_eq_zero Φ).mpr fun c hc ↦ ?_)
    by_contra hc0
    exact hall c hc0 hc
  obtain ⟨c, hc_ne, hc_zero⟩ := hex_c
  -- Step 2: For every `u ∈ L`, the univariate composition `R_u(Y)` vanishes identically.
  let gPoly : U → Fin t → Polynomial Fq := fun u i ↦ ((enc u) ^ (h ^ i.val)) %ₘ E
  have hg_deg : ∀ u i, (gPoly u i).natDegree ≤ ℓ - 1 := by
    intro u i
    by_cases h0 : gPoly u i = 0
    · simp [h0]
    · have hltE : (gPoly u i).degree < E.degree := Polynomial.degree_modByMonic_lt _ hE_monic
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hE_monic.ne_zero,
        hE_deg] at hltE
      have hnat : (gPoly u i).natDegree < ℓ := WithBot.coe_lt_coe.mp hltE
      omega
  let Rpoly : U → Polynomial Fq := fun u ↦
    ∑ d : Fin (r + 1), Polynomial.C (c d) *
      ∏ i : Fin t, (gPoly u i) ^ baseDigit h d.val i.val
  have hR_zero : ∀ u ∈ L, Rpoly u = 0 := by
    intro u hu
    have hRdeg : (Rpoly u).natDegree < Fintype.card Fq := by
      refine lt_of_le_of_lt ?_ hq
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ ↦ ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact natDegree_prod_pow_le (by omega) hℓ (gPoly u) (fun i ↦ baseDigit h d.val i.val)
        (hg_deg u) (fun i ↦ Nat.le_sub_one_of_lt (baseDigit_lt hh_pos d.val i.val))
    refine poly_eq_zero_of_eval_zero hRdeg fun y ↦ ?_
    have hw_mem : parvareshVardyNeighbor E h t (enc u) y ∈ N := by
      rw [mem_bipartiteRightNeighbors]
      exact ⟨u, hu, mem_parvareshVardyGraph.mpr ⟨hL_sub hu, y, rfl⟩⟩
    have hΦw : Φ c ⟨parvareshVardyNeighbor E h t (enc u) y, hw_mem⟩ = 0 :=
      congrFun hc_zero ⟨parvareshVardyNeighbor E h t (enc u) y, hw_mem⟩
    rw [← hΦw]
    change (Polynomial.evalRingHom y) (Rpoly u) = _
    simp only [Rpoly, Φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, map_prod, map_pow,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, parvareshVardyNeighbor, gPoly]
  -- Step 3: Reduce modulo the irreducible polynomial `E` into the field `K = AdjoinRoot E`.
  have : Fact (Irreducible E) := ⟨hE_irred⟩
  let Qhat : Polynomial (AdjoinRoot E) :=
    ∑ d : Fin (r + 1), Polynomial.monomial d.val (AdjoinRoot.of E (c d))
  have hQhat_ne : Qhat ≠ 0 := by
    obtain ⟨d₀, hd₀⟩ : ∃ d₀, c d₀ ≠ 0 := Function.ne_iff.mp hc_ne
    intro h0
    have hcoeff : (Polynomial.lcoeff (AdjoinRoot E) d₀.val) Qhat = 0 := by
      rw [h0, map_zero]
    simp only [Qhat, map_sum, Polynomial.lcoeff_apply] at hcoeff
    have hsum : (∑ x : Fin (r + 1),
        (Polynomial.monomial x.val (AdjoinRoot.of E (c x))).coeff d₀.val) =
        AdjoinRoot.of E (c d₀) := by
      rw [Finset.sum_eq_single d₀]
      · simp [Polynomial.coeff_monomial]
      · intro x _ hx
        exact Polynomial.coeff_monomial_of_ne _ (Fin.val_ne_of_ne hx).symm
      · intro hmem; exact (hmem (Finset.mem_univ d₀)).elim
    rw [hsum, map_eq_zero] at hcoeff
    exact hd₀ hcoeff
  have hQhat_deg : Qhat.natDegree ≤ r := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ ↦ ?_
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ d.isLt)
  have hmod_mk : ∀ p : Polynomial Fq, AdjoinRoot.mk E (p %ₘ E) = AdjoinRoot.mk E p := by
    intro p
    conv_rhs => rw [← Polynomial.modByMonic_add_div p E]
    simp [map_add, map_mul, AdjoinRoot.mk_self]
  have hQhat_root : ∀ u ∈ L, Qhat.eval (AdjoinRoot.mk E (enc u)) = 0 := by
    intro u hu
    have hmk0 : AdjoinRoot.mk E (Rpoly u) = 0 := by rw [hR_zero u hu, map_zero]
    rw [← hmk0]
    change (Polynomial.evalRingHom (AdjoinRoot.mk E (enc u))) Qhat = _
    simp only [Qhat, Rpoly, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
      map_mul, AdjoinRoot.mk_C, map_prod, map_pow, gPoly, hmod_mk]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    have hpow : ∏ i : Fin t, (AdjoinRoot.mk E (enc u)) ^ (h ^ i.val * baseDigit h d.val i.val) =
        (AdjoinRoot.mk E (enc u)) ^ (∑ i : Fin t, baseDigit h d.val i.val * h ^ i.val) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_comm]
    simp_rw [← pow_mul]
    rw [hpow, sum_baseDigit_mul_pow hh_pos t d.val (d.isLt.trans_le hr1_le)]
  have hmk_inj : Set.InjOn (fun u ↦ AdjoinRoot.mk E (enc u)) L := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hsub0 : AdjoinRoot.mk E (enc u₁ - enc u₂) = 0 := by
      rw [map_sub, sub_eq_zero]; exact heq
    have hdvd : E ∣ enc u₁ - enc u₂ := AdjoinRoot.mk_eq_zero.mp hsub0
    have hdiff_zero : enc u₁ - enc u₂ = 0 := by
      by_contra hne
      have hdeg_le : E.natDegree ≤ (enc u₁ - enc u₂).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hne
      have hdeg_lt : (enc u₁ - enc u₂).degree < (ℓ : WithBot ℕ) :=
        (Polynomial.degree_sub_le _ _).trans_lt
          (max_lt (henc_deg u₁ (hL_sub hu₁)) (henc_deg u₂ (hL_sub hu₂)))
      rw [Polynomial.degree_eq_natDegree hne] at hdeg_lt
      have hnat_lt : (enc u₁ - enc u₂).natDegree < ℓ := WithBot.coe_lt_coe.mp hdeg_lt
      omega
    exact henc_inj (hL_sub hu₁) (hL_sub hu₂) (sub_eq_zero.mp hdiff_zero)
  -- Step 4: `Qhat ≠ 0` has degree `≤ r` yet vanishes on `#L > r` distinct field elements.
  let rootsSet : Finset (AdjoinRoot E) := L.image fun u ↦ AdjoinRoot.mk E (enc u)
  have hroots_card : #rootsSet = #L := Finset.card_image_of_injOn hmk_inj
  have hroots_le : rootsSet.val ≤ Qhat.roots := by
    refine (Multiset.le_iff_subset rootsSet.nodup).mpr fun z hz ↦ ?_
    rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
    exact (Polynomial.mem_roots hQhat_ne).mpr (hQhat_root u hu)
  have hbound : #L ≤ r := by
    rw [← hroots_card]
    exact ((Multiset.card_le_card hroots_le).trans (Polynomial.card_roots' Qhat)).trans hQhat_deg
  omega

/-- The Parvaresh–Vardy bipartite graph on `Finset.univ` is a `(k, 1)`-vertex expander for
every `k ≤ h ^ t` under the Guruswami–Umans–Vadhan field-size condition
`t * (h - 1) * (ℓ - 1) < |Fq|`. -/
theorem isBipartiteVertexExpander_parvareshVardyGraph {Fq U : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Fintype U] [DecidableEq U]
    {enc : U → Polynomial Fq} {E : Polynomial Fq} {ℓ h t k : ℕ}
    (hE_monic : E.Monic) (hE_irred : Irreducible E) (hE_deg : E.natDegree = ℓ)
    (hℓ : 1 ≤ ℓ) (hh : 2 ≤ h) (hq : t * (h - 1) * (ℓ - 1) < Fintype.card Fq)
    (henc_inj : Function.Injective enc)
    (henc_deg : ∀ u : U, (enc u).degree < (ℓ : WithBot ℕ))
    (hk : k ≤ h ^ t) :
    IsBipartiteVertexExpander (parvareshVardyGraph enc E h t (Finset.univ : Finset U)) k 1 := by
  intro L hL
  rw [one_mul]
  exact_mod_cast card_le_rightNeighbors_parvareshVardyGraph hE_monic hE_irred hE_deg hℓ hh hq
    (fun _ _ _ _ h ↦ henc_inj h) (fun u _ ↦ henc_deg u) (Finset.subset_univ L) (hL.trans hk)

/-! ### Parameterized unbalanced `(k, 1)`-vertex expanders (`Γ_{α, n, k}`) -/

/-- Degree parameter `ℓ(n) = ⌊log₂ n⌋ + 1` of the GUV expander construction. -/
def guvDegreeParam (n : ℕ) : ℕ :=
  Nat.log 2 n + 1

/-- Folding parameter `h(α, n) = max 2 ⌈(2 · ℓ(n)²)^(1/α)⌉` of the GUV expander. -/
noncomputable def guvFoldParam (α : ℝ) (n : ℕ) : ℕ :=
  max 2 ⌈(2 * (guvDegreeParam n : ℝ) ^ 2) ^ (1 / α)⌉₊

/-- Multiplicity parameter `t(α, n, k) = ⌊log_{h(α, n)} k⌋ + 1` of the GUV expander. -/
noncomputable def guvMultParam (α : ℝ) (n k : ℕ) : ℕ :=
  Nat.log (guvFoldParam α n) k + 1

/-- Binary field exponent `r(α, n) = ⌊log₂ (ℓ(n)² · h(α, n))⌋ + 1`, so `q = 2 ^ r`. -/
noncomputable def guvFieldExp (α : ℝ) (n : ℕ) : ℕ :=
  Nat.log 2 (guvDegreeParam n ^ 2 * guvFoldParam α n) + 1

/-- Right vertex count `m(α, n, k)` of the unbalanced bipartite expander `guvExpander α n k`:
`0` when `k = 0` or `n = 0`, and `q ^ (t + 1)` with `q = 2 ^ guvFieldExp α n` otherwise. -/
noncomputable def guvRightSize (α : ℝ) (n k : ℕ) : ℕ :=
  if n = 0 ∨ k = 0 then 0
  else (2 ^ guvFieldExp α n) ^ (guvMultParam α n k + 1)

/-- Encode a left vertex `u : Fin n` as a binary-coefficient polynomial
`∑ j : Fin ℓ, monomial j (bit_j(u))` of degree `< ℓ` over any field `Fq` of
characteristic `2` (or any field with `0 ≠ 1`). -/
noncomputable def encodeVertexPoly (Fq : Type*) [Field Fq] (ℓ : ℕ) (u : ℕ) : Polynomial Fq :=
  ∑ j : Fin ℓ, Polynomial.monomial j.val (if baseDigit 2 u j.val = 1 then (1 : Fq) else 0)

private theorem encodeVertexPoly_degree_lt (Fq : Type*) [Field Fq] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u : ℕ) :
    (encodeVertexPoly Fq ℓ u).degree < (ℓ : WithBot ℕ) := by
  let _ := hℓ
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe ℓ)).mpr ?_
  intro j _
  exact lt_of_le_of_lt (Polynomial.degree_monomial_le j.val _) (WithBot.coe_lt_coe.mpr j.isLt)

private theorem encodeVertexPoly_injOn (Fq : Type*) [Field Fq] (ℓ : ℕ) :
    ∀ {u₁ u₂ : ℕ}, u₁ < 2 ^ ℓ → u₂ < 2 ^ ℓ →
      encodeVertexPoly Fq ℓ u₁ = encodeVertexPoly Fq ℓ u₂ → u₁ = u₂ := by
  intro u₁ u₂ hu₁ hu₂ heq
  rw [← sum_baseDigit_mul_pow (by norm_num : 0 < 2) ℓ u₁ hu₁,
    ← sum_baseDigit_mul_pow (by norm_num : 0 < 2) ℓ u₂ hu₂]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hc := congrArg (fun p ↦ p.coeff j.val) heq
  have hcoeff : ∀ u, (encodeVertexPoly Fq ℓ u).coeff j.val =
      if baseDigit 2 u j.val = 1 then (1 : Fq) else 0 := by
    intro u
    change (Polynomial.lcoeff Fq j.val) (encodeVertexPoly Fq ℓ u) = _
    simp only [encodeVertexPoly, map_sum, Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single j]
    · simp [Polynomial.coeff_monomial]
    · intro x _ hx; exact Polynomial.coeff_monomial_of_ne _ (Fin.val_ne_of_ne hx).symm
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  rw [hcoeff u₁, hcoeff u₂] at hc
  have hd₁ : baseDigit 2 u₁ j.val < 2 := baseDigit_lt (by norm_num) u₁ j.val
  have hd₂ : baseDigit 2 u₂ j.val < 2 := baseDigit_lt (by norm_num) u₂ j.val
  by_cases h1 : baseDigit 2 u₁ j.val = 1 <;> by_cases h2 : baseDigit 2 u₂ j.val = 1
  · omega
  · simp [h1, h2] at hc
  · simp [h1, h2] at hc
  · omega

/-- Parameterized Guruswami–Umans–Vadhan unbalanced bipartite `(k, 1)`-vertex expander
`Γ_{α, n, k} ⊆ Fin n × Fin (guvRightSize α n k)`. -/
noncomputable def guvExpander (α : ℝ) (n k : ℕ) :
    Finset (Fin n × Fin (guvRightSize α n k)) := by
  classical
  by_cases hnk : n = 0 ∨ k = 0
  · exact ∅
  · let ℓ := guvDegreeParam n
    let h := guvFoldParam α n
    let t := guvMultParam α n k
    let r := guvFieldExp α n
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let Fq := GaloisField 2 r
    let : Fintype Fq := Fintype.ofFinite Fq
    have hr : 0 < r := Nat.succ_pos _
    have hℓ : 0 < ℓ := Nat.succ_pos _
    let E := (exists_monic_irreducible_galoisField 2 hr hℓ).choose
    let raw := parvareshVardyGraph (fun u : Fin n ↦ encodeVertexPoly Fq ℓ u.val) E h t Finset.univ
    have hcardFq : Fintype.card Fq = 2 ^ r := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 r hr.ne']
    have hcardRight : Fintype.card (Fq × (Fin t → Fq)) = guvRightSize α n k := by
      simp only [guvRightSize, ite_eq_right hnk, Fintype.card_prod, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcardFq, r, t]
      rw [pow_succ']
    let eR : (Fq × (Fin t → Fq)) ≃ Fin (guvRightSize α n k) :=
      Fintype.equivOfCardEq (by rw [hcardRight, Fintype.card_fin])
    exact raw.image fun p ↦ (p.1, eR p.2)

/-- For every `α : ℝ`, `n : ℕ`, and `k ≤ n`, `guvExpander α n k` is a `(k, 1)`-vertex
expander. -/
theorem isBipartiteVertexExpander_guvExpander (α : ℝ) {n k : ℕ} (hk : k ≤ n) :
    IsBipartiteVertexExpander (guvExpander α n k) k 1 := by
  classical
  by_cases hnk : n = 0 ∨ k = 0
  · intro L hL
    have hL0 : #L = 0 := by
      rcases hnk with rfl | rfl
      · exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty L)
      · omega
    simp [hL0]
  · have hn0 : n ≠ 0 := fun h ↦ hnk (Or.inl h)
    have hk0 : k ≠ 0 := fun h ↦ hnk (Or.inr h)
    let ℓ := guvDegreeParam n
    let h := guvFoldParam α n
    let t := guvMultParam α n k
    let r := guvFieldExp α n
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let Fq := GaloisField 2 r
    let : Fintype Fq := Fintype.ofFinite Fq
    have hr : 0 < r := Nat.succ_pos _
    have hℓ_pos : 0 < ℓ := Nat.succ_pos _
    have hE := (exists_monic_irreducible_galoisField 2 hr hℓ_pos).choose_spec
    have hh2 : 2 ≤ h := le_max_left 2 _
    have hn_lt : n < 2 ^ ℓ := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have hk_lt_ht : k < h ^ t := Nat.lt_pow_succ_log_self (by omega : 1 < h) k
    have ht_le_ℓ : t ≤ ℓ := by
      have hpow1 : 2 ^ (t - 1) ≤ h ^ (t - 1) := Nat.pow_le_pow_left hh2 (t - 1)
      have hpow2 : h ^ (t - 1) ≤ k := Nat.pow_log_le_self h hk0
      have hlt2 : 2 ^ (t - 1) < 2 ^ ℓ := lt_of_le_of_lt ((hpow1.trans hpow2).trans hk) hn_lt
      have hsub : t - 1 < ℓ := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hlt2
      have ht_pos : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
      omega
    have hcardFq : Fintype.card Fq = 2 ^ r := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 r hr.ne']
    have hq_bound : t * (h - 1) * (ℓ - 1) < Fintype.card Fq := by
      rw [hcardFq]
      have h1 : t * (h - 1) * (ℓ - 1) ≤ ℓ * h * ℓ :=
        Nat.mul_le_mul (Nat.mul_le_mul ht_le_ℓ (Nat.sub_le h 1)) (Nat.sub_le ℓ 1)
      have h2 : ℓ * h * ℓ = ℓ ^ 2 * h := by ring
      have h3 : ℓ ^ 2 * h < 2 ^ r := Nat.lt_pow_succ_log_self Nat.one_lt_two (ℓ ^ 2 * h)
      omega
    have henc_inj : Function.Injective (fun u : Fin n ↦ encodeVertexPoly Fq ℓ u.val) := by
      intro u₁ u₂ heq
      exact Fin.ext (encodeVertexPoly_injOn Fq ℓ
        (u₁.isLt.trans hn_lt) (u₂.isLt.trans hn_lt) heq)
    have hexp_raw := isBipartiteVertexExpander_parvareshVardyGraph
      hE.1 hE.2.1 hE.2.2 hℓ_pos hh2 hq_bound henc_inj
      (fun u ↦ encodeVertexPoly_degree_lt Fq hℓ_pos u.val) hk_lt_ht.le
    intro L hL
    have hrawL := hexp_raw L hL
    suffices heq : #(bipartiteRightNeighbors (guvExpander α n k) L) =
        #(bipartiteRightNeighbors
          (parvareshVardyGraph (fun u : Fin n ↦ encodeVertexPoly Fq ℓ u.val)
            (exists_monic_irreducible_galoisField 2 hr hℓ_pos).choose h t Finset.univ) L) by
      rwa [heq]
    dsimp only [guvExpander]
    rw [dite_eq_right hnk]
    set eR : (Fq × (Fin t → Fq)) ≃ Fin (guvRightSize α n k) := _
    set raw := parvareshVardyGraph (fun u : Fin n ↦ encodeVertexPoly Fq ℓ u.val)
      (exists_monic_irreducible_galoisField 2 hr hℓ_pos).choose h t Finset.univ
    have himg : bipartiteRightNeighbors (raw.image fun p ↦ (p.1, eR p.2)) L =
        (bipartiteRightNeighbors raw L).image eR := by
      ext z
      simp only [mem_bipartiteRightNeighbors, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, ⟨u', w⟩, huw, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨w, ⟨u', hu, huw⟩, rfl⟩
      · rintro ⟨w, ⟨u, hu, huw⟩, rfl⟩
        exact ⟨u, hu, (u, w), huw, rfl⟩
    rw [himg, Finset.card_image_of_injective _ eR.injective]

/-- Exact edge count of `guvExpander α n k`: `0` when `n = 0` or `k = 0`, and
`n * 2 ^ guvFieldExp α n` otherwise. -/
theorem card_guvExpander (α : ℝ) (n k : ℕ) :
    #(guvExpander α n k) = if n = 0 ∨ k = 0 then 0 else n * 2 ^ guvFieldExp α n := by
  classical
  by_cases hnk : n = 0 ∨ k = 0
  · simp [guvExpander, hnk]
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let Fq := GaloisField 2 (guvFieldExp α n)
    let : Fintype Fq := Fintype.ofFinite Fq
    dsimp only [guvExpander]
    rw [dite_eq_right hnk, ite_eq_right hnk]
    set eR : (Fq × (Fin (guvMultParam α n k) → Fq)) ≃ Fin (guvRightSize α n k) := _
    have hinj : Function.Injective
        (fun p : Fin n × (Fq × (Fin (guvMultParam α n k) → Fq)) ↦ (p.1, eR p.2)) := by
      intro p₁ p₂ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext h1 (eR.injective h2)
    rw [Finset.card_image_of_injective _ hinj, card_parvareshVardyGraph, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    have hrne : guvFieldExp α n ≠ 0 := Nat.succ_ne_zero _
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (guvFieldExp α n) hrne]

/-- **Explicit Polylogarithmic Size Bounds for Guruswami–Umans–Vadhan Expanders.**
For every constant `α > 0`, there exist `C > 0` and exponents `d₁ d₂ : ℕ` (depending only on
`α`) such that for every `n : ℕ` and `k ≤ n`:
1. `guvExpander α n k` is a `(k, 1)`-vertex expander on `Fin n × Fin (guvRightSize α n k)`;
2. `#(guvExpander α n k) ≤ C * n * (log₂ (n + 2)) ^ d₁` (i.e. `|Γ_{α, n, k}| = Õ(n)`);
3. `guvRightSize α n k ≤ C * (log₂ (n + 2)) ^ d₂ * k ^ (1 + α)` (i.e. `m ≤ Õ(k^(1 + α))`). -/
theorem exists_polylog_bounds_guvExpander {α : ℝ} (hα : 0 < α) :
    ∃ (C : ℝ) (d₁ d₂ : ℕ), 0 < C ∧
      ∀ (n k : ℕ), k ≤ n →
        IsBipartiteVertexExpander (guvExpander α n k) k 1 ∧
        (#(guvExpander α n k) : ℝ) ≤ C * (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d₁ ∧
        (guvRightSize α n k : ℝ) ≤
          C * (Real.logb 2 ((n : ℝ) + 2)) ^ d₂ * (k : ℝ) ^ (1 + α) := by
  let e₁ : ℕ := ⌈2 / α⌉₊
  let e₂ : ℕ := ⌈2 * (1 + α)⌉₊
  let A : ℝ := 2 + (2 : ℝ) ^ (1 / α)
  let d₁ : ℕ := e₁ + 2
  let d₂ : ℕ := e₁ * e₂
  let C₁ : ℝ := 2 * A * (2 : ℝ) ^ d₁
  let C₂ : ℝ := A ^ e₂ * (2 : ℝ) ^ d₂
  let C : ℝ := max 1 (max C₁ C₂)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hh_bound : ∀ n : ℕ,
      (guvFoldParam α n : ℝ) ≤ A * (guvDegreeParam n : ℝ) ^ e₁ := by
    intro n
    have hℓr : (1 : ℝ) ≤ (guvDegreeParam n : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le (Nat.log 2 n))
    have hx_le : (2 * (guvDegreeParam n : ℝ) ^ 2) ^ (1 / α) ≤
        (2 : ℝ) ^ (1 / α) * (guvDegreeParam n : ℝ) ^ e₁ := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
        ← Real.rpow_natCast (guvDegreeParam n : ℝ) 2, ← Real.rpow_mul (by positivity)]
      gcongr
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hℓr ?_
      calc ((2 : ℕ) : ℝ) * (1 / α) = 2 / α := by push_cast; ring
        _ ≤ (e₁ : ℝ) := Nat.le_ceil (2 / α)
    have hceil_le : (⌈(2 * (guvDegreeParam n : ℝ) ^ 2) ^ (1 / α)⌉₊ : ℝ) ≤
        (2 * (guvDegreeParam n : ℝ) ^ 2) ^ (1 / α) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hpow_ge : (1 : ℝ) ≤ (guvDegreeParam n : ℝ) ^ e₁ := one_le_pow₀ hℓr
    rw [guvFoldParam, Nat.cast_max, Nat.cast_ofNat]
    refine max_le ?_ ?_
    · dsimp [A]
      have h2p : 0 ≤ (2 : ℝ) ^ (1 / α) := by positivity
      nlinarith
    · dsimp [A]
      nlinarith
  have hℓ_bound : ∀ {n : ℕ}, n ≠ 0 →
      (guvDegreeParam n : ℝ) ≤ 2 * Real.logb 2 ((n : ℝ) + 2) := by
    intro n hn0
    have hlog_ge : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((n : ℝ) + 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity)
              (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      have h1r : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hn0
      rw [Nat.cast_pow, Nat.cast_ofNat] at h1r
      calc (Nat.log 2 n : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 n) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 ((n : ℝ) + 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hℓ_cast : (guvDegreeParam n : ℝ) = (Nat.log 2 n : ℝ) + 1 := by
      simp [guvDegreeParam]
    linarith
  have hq_bound : ∀ n : ℕ,
      ((2 ^ guvFieldExp α n : ℕ) : ℝ) ≤
        2 * (guvDegreeParam n : ℝ) ^ 2 * (guvFoldParam α n : ℝ) := by
    intro n
    have hprod_ne : guvDegreeParam n ^ 2 * guvFoldParam α n ≠ 0 := by
      have hh2 : 2 ≤ guvFoldParam α n := le_max_left 2 _
      have hℓ1 : 1 ≤ guvDegreeParam n := Nat.succ_le_succ (Nat.zero_le _)
      positivity
    have hnat : 2 ^ guvFieldExp α n ≤ 2 * (guvDegreeParam n ^ 2 * guvFoldParam α n) := by
      dsimp [guvFieldExp]
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hprod_ne)
    calc ((2 ^ guvFieldExp α n : ℕ) : ℝ)
        ≤ ((2 * (guvDegreeParam n ^ 2 * guvFoldParam α n) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = 2 * (guvDegreeParam n : ℝ) ^ 2 * (guvFoldParam α n : ℝ) := by push_cast; ring
  refine ⟨C, d₁, d₂, hC_pos, fun n k hk ↦ ⟨isBipartiteVertexExpander_guvExpander α hk, ?_, ?_⟩⟩
  · -- Edge count bound: `#(guvExpander α n k) ≤ C * n * (log₂ (n + 2)) ^ d₁`.
    by_cases hnk : n = 0 ∨ k = 0
    · rw [card_guvExpander, ite_eq_left hnk, Nat.cast_zero]
      have hlog0 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      positivity
    · rw [card_guvExpander, ite_eq_right hnk, Nat.cast_mul]
      have hn0 : n ≠ 0 := fun h ↦ hnk (Or.inl h)
      have hℓ_log := hℓ_bound hn0
      have hC₁ : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_right 1 _)
      have hlog0 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hq_poly : ((2 ^ guvFieldExp α n : ℕ) : ℝ) ≤
          C * (Real.logb 2 ((n : ℝ) + 2)) ^ d₁ := by
        calc ((2 ^ guvFieldExp α n : ℕ) : ℝ)
            ≤ 2 * (guvDegreeParam n : ℝ) ^ 2 * (A * (guvDegreeParam n : ℝ) ^ e₁) :=
              (hq_bound n).trans (mul_le_mul_of_nonneg_left (hh_bound n) (by positivity))
          _ = 2 * A * (guvDegreeParam n : ℝ) ^ d₁ := by dsimp [d₁]; rw [pow_add]; ring
          _ ≤ 2 * A * (2 * Real.logb 2 ((n : ℝ) + 2)) ^ d₁ := by gcongr
          _ = C₁ * (Real.logb 2 ((n : ℝ) + 2)) ^ d₁ := by dsimp [C₁]; rw [mul_pow]; ring
          _ ≤ C * (Real.logb 2 ((n : ℝ) + 2)) ^ d₁ := by gcongr
      calc (n : ℝ) * ((2 ^ guvFieldExp α n : ℕ) : ℝ)
          ≤ (n : ℝ) * (C * (Real.logb 2 ((n : ℝ) + 2)) ^ d₁) :=
            mul_le_mul_of_nonneg_left hq_poly (Nat.cast_nonneg n)
        _ = C * (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d₁ := by ring
  · -- Right size bound: `guvRightSize α n k ≤ C * (log₂ (n + 2)) ^ d₂ * k ^ (1 + α)`.
    by_cases hnk : n = 0 ∨ k = 0
    · rw [guvRightSize, ite_eq_left hnk, Nat.cast_zero]
      have h1a : 0 ≤ (k : ℝ) ^ (1 + α) := Real.rpow_nonneg (Nat.cast_nonneg k) _
      have hlog0 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      positivity
    · rw [guvRightSize, ite_eq_right hnk]
      have hn0 : n ≠ 0 := fun h ↦ hnk (Or.inl h)
      have hk0 : k ≠ 0 := fun h ↦ hnk (Or.inr h)
      have hℓ_log := hℓ_bound hn0
      have hh2_nat : 2 ≤ guvFoldParam α n := le_max_left 2 _
      have hh_ge : (2 : ℝ) ≤ (guvFoldParam α n : ℝ) := by exact_mod_cast hh2_nat
      have hh_pos : (0 : ℝ) < (guvFoldParam α n : ℝ) := by linarith
      have hlog0 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      -- Key GUV inequality: `2 * ℓ ^ 2 ≤ h ^ α`, hence `q ≤ 2 * ℓ ^ 2 * h ≤ h ^ (1 + α)`.
      have h2ℓ_le_hα : 2 * (guvDegreeParam n : ℝ) ^ 2 ≤ (guvFoldParam α n : ℝ) ^ α := by
        have hbase : (2 * (guvDegreeParam n : ℝ) ^ 2) ^ (1 / α) ≤ (guvFoldParam α n : ℝ) := by
          have hc : ⌈(2 * (guvDegreeParam n : ℝ) ^ 2) ^ (1 / α)⌉₊ ≤ guvFoldParam α n :=
            le_max_right 2 _
          exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
        calc 2 * (guvDegreeParam n : ℝ) ^ 2
            = ((2 * (guvDegreeParam n : ℝ) ^ 2) ^ (1 / α)) ^ α := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
          _ ≤ (guvFoldParam α n : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hbase hα.le
      have hq_le_h : ((2 ^ guvFieldExp α n : ℕ) : ℝ) ≤ (guvFoldParam α n : ℝ) ^ (1 + α) := by
        calc ((2 ^ guvFieldExp α n : ℕ) : ℝ)
            ≤ 2 * (guvDegreeParam n : ℝ) ^ 2 * (guvFoldParam α n : ℝ) := hq_bound n
          _ ≤ (guvFoldParam α n : ℝ) ^ α * (guvFoldParam α n : ℝ) :=
              mul_le_mul_of_nonneg_right h2ℓ_le_hα hh_pos.le
          _ = (guvFoldParam α n : ℝ) ^ (1 + α) := by
              rw [add_comm, Real.rpow_add hh_pos, Real.rpow_one]
      have hht_le : (guvFoldParam α n : ℝ) ^ guvMultParam α n k ≤
          (guvFoldParam α n : ℝ) * (k : ℝ) := by
        have hnat : guvFoldParam α n ^ guvMultParam α n k ≤ guvFoldParam α n * k := by
          dsimp [guvMultParam]
          rw [pow_succ']
          exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hk0)
        exact_mod_cast hnat
      have hm_le_hk :
          (((2 ^ guvFieldExp α n) ^ (guvMultParam α n k + 1) : ℕ) : ℝ) ≤
            (guvFoldParam α n : ℝ) ^ (2 * (1 + α)) * (k : ℝ) ^ (1 + α) := by
        rw [Nat.cast_pow, pow_succ']
        calc ((2 ^ guvFieldExp α n : ℕ) : ℝ) *
              ((2 ^ guvFieldExp α n : ℕ) : ℝ) ^ guvMultParam α n k
            ≤ (guvFoldParam α n : ℝ) ^ (1 + α) *
                ((guvFoldParam α n : ℝ) ^ (1 + α)) ^ guvMultParam α n k := by gcongr
          _ = (guvFoldParam α n : ℝ) ^ (1 + α) *
                ((guvFoldParam α n : ℝ) ^ guvMultParam α n k) ^ (1 + α) := by
              congr 1
              rw [← Real.rpow_natCast ((guvFoldParam α n : ℝ) ^ (1 + α)) _,
                ← Real.rpow_mul hh_pos.le, mul_comm (1 + α),
                Real.rpow_mul hh_pos.le, Real.rpow_natCast]
          _ ≤ (guvFoldParam α n : ℝ) ^ (1 + α) *
                ((guvFoldParam α n : ℝ) * (k : ℝ)) ^ (1 + α) := by gcongr
          _ = (guvFoldParam α n : ℝ) ^ (2 * (1 + α)) * (k : ℝ) ^ (1 + α) := by
              rw [Real.mul_rpow hh_pos.le (Nat.cast_nonneg k), ← mul_assoc,
                ← Real.rpow_add hh_pos]
              congr 2
              ring
      have hC₂ : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_right 1 _)
      have hh_poly : (guvFoldParam α n : ℝ) ^ (2 * (1 + α)) ≤
          C * (Real.logb 2 ((n : ℝ) + 2)) ^ d₂ := by
        calc (guvFoldParam α n : ℝ) ^ (2 * (1 + α))
            ≤ (guvFoldParam α n : ℝ) ^ (e₂ : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
          _ = (guvFoldParam α n : ℝ) ^ e₂ := Real.rpow_natCast _ _
          _ ≤ (A * (guvDegreeParam n : ℝ) ^ e₁) ^ e₂ :=
              pow_le_pow_left₀ hh_pos.le (hh_bound n) e₂
          _ = A ^ e₂ * (guvDegreeParam n : ℝ) ^ d₂ := by rw [mul_pow, ← pow_mul]
          _ ≤ A ^ e₂ * (2 * Real.logb 2 ((n : ℝ) + 2)) ^ d₂ := by gcongr
          _ = C₂ * (Real.logb 2 ((n : ℝ) + 2)) ^ d₂ := by dsimp [C₂]; rw [mul_pow]; ring
          _ ≤ C * (Real.logb 2 ((n : ℝ) + 2)) ^ d₂ := by gcongr
      exact hm_le_hk.trans
        (mul_le_mul_of_nonneg_right hh_poly (Real.rpow_nonneg (Nat.cast_nonneg k) _))

end PaperLib
